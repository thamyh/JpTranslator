# -*- coding: utf-8 -*-
"""
日文遊戲即時翻譯器 (Windows)

流程：
  截取框選區域
  -> 只比對「文字筆畫」有沒有改變（背景光點、柔焦動畫不算）
  -> 文字停止變動後才用 Windows 日文 OCR 辨識（過濾振假名）
  -> 背景執行緒翻譯（永遠只翻最新一句，先顯示原文、譯文隨後補上）
  -> 懸浮字幕

遊戲請使用「視窗化」或「無邊框視窗」模式，獨佔全螢幕模式無法被截圖。
"""
import ctypes
import difflib
import json
import os
import queue
import re
import sys
import threading
import time
import tkinter as tk
from collections import deque
from tkinter import ttk

try:
    from PIL import Image, ImageChops, ImageFilter, ImageOps
except ImportError:  # start.bat 會安裝；這裡只是讓錯誤訊息顯示在視窗上
    Image = None

# 讓座標與實際像素一致（高 DPI 螢幕必要）
try:
    ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception:
    try:
        ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass

def new_screen_capture():
    """mss 10 起改名為 mss.MSS，舊版只有 mss.mss，兩種都支援。"""
    import mss
    return (getattr(mss, "MSS", None) or mss.mss)()


CONFIG_PATH = os.path.join(os.path.expanduser("~"), ".jp_game_translator.json")
CONFIG_VERSION = 3
UI_FONT = "Microsoft JhengHei UI"

LANGS = {
    "繁體中文": "zh-TW",
    "簡體中文": "zh-CN",
    "English": "en",
}
ENGINES = {
    "Google（免費）": "google",
    "Groq（需 API 金鑰，品質較好）": "groq",
}
LAYOUTS = {
    "逐行對照（每行日文下方）": "lines",
    "字幕框（框選區域下方）": "box",
}

# ================================================================ 文字處理
_CJK = r"　-〿぀-ヿ㐀-䶿一-鿿＀-￯"
_GAP = re.compile(rf"(?<=[{_CJK}])[ \t]+(?=[{_CJK}])")
_HAS_JA = re.compile(r"[぀-ヿ一-鿿]")
# 比對「是不是同一句」時只看這些字，標點與 OCR 雜訊（・°. 等）一律忽略
_KEEP = re.compile(
    r"[぀-ヿ㐀-䶿一-鿿0-9A-Za-z"
    r"０-９Ａ-Ｚａ-ｚ]")


def clean_line(s: str) -> str:
    """Windows OCR 會在日文字之間插入空白，這裡移除。"""
    return _GAP.sub("", s).strip()


def clean_ocr_text(text: str) -> str:
    lines = [clean_line(ln) for ln in text.splitlines()]
    return "\n".join(ln for ln in lines if ln)


def has_japanese(text: str) -> bool:
    return bool(_HAS_JA.search(text))


def norm_key(text: str) -> str:
    return "".join(_KEEP.findall(text))


def is_new_text(new: str, old: str) -> bool:
    """new 跟 old 是不是不同的句子（容忍 OCR 的少量誤差）。"""
    a, b = norm_key(new), norm_key(old)
    if not a:
        return False
    if not b:
        return True
    if a == b:
        return False
    if len(a) > len(b) + 1:  # 文字變長：逐字顯示還在補字，或換成更長的新句子
        return True
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    longest = max(len(a), len(b))
    diff = longest - sum(blk.size for blk in sm.get_matching_blocks())
    allow = 0 if longest <= 3 else max(1, int(longest * 0.12))  # 容許幾個字辨識錯
    if diff <= allow:
        return False
    return sm.ratio() < 0.88


_KANJI = re.compile(r"[㐀-䶿一-鿿]")


def drop_ruby_lines(lines):
    """
    lines: OCR 行（dict，含 text 與字高 ch），由上到下。移除漢字上方的振假名行：
    振假名只有假名、沒有漢字，而且明顯比下一行（它標注的那行）小。
    """
    items = [ln for ln in lines if ln["text"]]
    if len(items) <= 1:
        return items
    kanji_h = sorted(ln["ch"] for ln in items if _KANJI.search(ln["text"]) and ln["ch"] > 0)
    ref = kanji_h[len(kanji_h) // 2] if kanji_h else 0
    out = []
    for i, ln in enumerate(items):
        h = ln["ch"]
        nxt = items[i + 1]["ch"] if i + 1 < len(items) else 0
        if not _KANJI.search(ln["text"]) and h > 0 and (h < 0.7 * nxt or h < 0.6 * ref):
            continue
        out.append(ln)
    return out


_BREAK_AFTER = "，。！？、；：」』）】…—,.!?;:"


def split_by_ratio(text: str, weights):
    """把一段譯文依各行日文的長度比例切成幾行，盡量在標點後斷開。"""
    text = text.replace("\n", "")
    n = len(weights)
    if n <= 1:
        return [text]
    total = sum(weights) or n
    out, pos, acc = [], 0, 0
    for w in weights[:-1]:
        acc += w
        target = round(len(text) * acc / total)
        cut = target
        for d in range(4):  # 在附近 ±3 個字內找標點
            hit = next((c for c in (target + d, target - d)
                        if pos < c < len(text) and text[c - 1] in _BREAK_AFTER), None)
            if hit:
                cut = hit
                break
        cut = min(max(cut, pos), len(text))
        out.append(text[pos:cut])
        pos = cut
    out.append(text[pos:])
    return out


def split_chunks(text: str, limit: int = 150):
    """依句號切段，每段不超過 limit 個字。"""
    parts = re.split(r"(?<=[。！？!?])", text)
    chunks, cur = [], ""
    for p in parts:
        while len(p) > limit:
            if cur:
                chunks.append(cur)
                cur = ""
            chunks.append(p[:limit])
            p = p[limit:]
        if len(cur) + len(p) > limit and cur:
            chunks.append(cur)
            cur = ""
        cur += p
    if cur:
        chunks.append(cur)
    return [c for c in chunks if c.strip()]


# ================================================================ 設定檔
def load_config() -> dict:
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            cfg = json.load(f)
    except Exception:
        cfg = {}
    if cfg.get("ver", 0) < CONFIG_VERSION:
        # 舊版的預設值會拖慢速度，升級時重設
        cfg["interval"] = 0.2
        cfg["invert"] = False
        cfg["ver"] = CONFIG_VERSION
    return cfg


def save_config(cfg: dict) -> None:
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


# ================================================================ 文字變動偵測
class TextChangeDetector:
    """
    把畫面轉成「靜止的銳利筆畫」密度網格。
    1. 只留銳利邊緣：柔焦光點、漸層、霧氣的邊緣很弱，直接被濾掉。
    2. 只留「連續兩張畫面都在同一個位置」的邊緣：文字是靜止的，
       飄動的粒子、閃爍的亮點位置一直在變，取交集後就消失了。
    3. 切成網格比密度：零星雜點只會讓單格小幅變動，文字換句會讓大量格子明顯改變。
    """
    CELL = 24        # 每格代表的原始像素大小（約一個字）
    EDGE_T = 60      # 局部對比超過這個值才算「銳利邊緣」
    CELL_T = 48      # 單格邊緣密度變化超過約 19% 才算這格有變
    MIN_CELLS = 2    # 至少幾格改變才算「文字變了」（背景雜訊多時會自動提高）
    MAX_AREA = 350_000

    def __init__(self):
        self._edge_lut = [255 if i >= self.EDGE_T else 0 for i in range(256)]
        self._cell_lut = [255 if i >= self.CELL_T else 0 for i in range(256)]
        self._prev_mask = None

    def edge_mask(self, img):
        g = img.convert("L")
        factor = 1
        area = g.width * g.height
        if area > self.MAX_AREA:
            factor = max(1, round((area / self.MAX_AREA) ** 0.5))
            if factor > 1:
                g = g.reduce(factor)
        edge = ImageChops.subtract(g.filter(ImageFilter.MaxFilter(3)),
                                   g.filter(ImageFilter.MinFilter(3)))
        return edge.point(self._edge_lut), factor

    def signature(self, img):
        """回傳這一張（與上一張交集後）的網格簽章。每張畫面呼叫一次。"""
        mask, factor = self.edge_mask(img)
        prev = self._prev_mask
        self._prev_mask = mask
        if prev is not None and prev.size == mask.size:
            mask = ImageChops.darker(mask, prev)  # 兩張都有的筆畫才保留
        cell = max(4, round(self.CELL / factor))
        size = (max(1, mask.width // cell), max(1, mask.height // cell))
        return mask.resize(size, Image.BOX)

    def changed_cells(self, a, b) -> int:
        if a is None or b is None or a.size != b.size:
            return 10 ** 9
        return ImageChops.difference(a, b).point(self._cell_lut).histogram()[255]


class ScanPolicy:
    """決定這一張畫面要不要做 OCR，以及原因。"""
    FORCE_AFTER = 0.9    # 文字區一直在動超過這個秒數，就先辨識看看
    FORCE_EVERY = 0.6    # 持續變動時，最快每隔多久辨識一次
    SAFETY_EVERY = 2.0   # 畫面看似沒變時，每隔多久保險確認一次

    def __init__(self, detector):
        self.det = detector
        self.prev_sig = None
        self.ocr_sig = None
        self.dirty_since = None
        self.last_ocr = -1e9
        self.motion = 0
        # 文字沒變時，背景動畫造成的變化量：
        #   noise_m = 相鄰兩張之間；noise_s = 跟上次辨識時的畫面相比
        self.noise_m = deque(maxlen=40)
        self.noise_s = deque(maxlen=40)
        self.recent = []                    # 上次辨識後，各張畫面的 (motion, since)
        self.check_at = None                # 排定的「再確認一次」時間
        self.now = 0.0

    @staticmethod
    def _p90(d) -> int:
        if len(d) < 6:
            return 0
        vals = sorted(d)
        return vals[int(len(vals) * 0.9)]

    def noise(self) -> int:
        return self._p90(self.noise_m)

    def thresholds(self):
        """依背景雜訊量自動調整：(判定「已靜止」的上限, 判定「文字變了」的下限)。"""
        m = self.det.MIN_CELLS
        nm, ns = self._p90(self.noise_m), self._p90(self.noise_s)
        return max(m, nm + 1), max(m, nm + 2, ns + 2)

    def feedback(self, noise_only: bool):
        """OCR 後回報：文字確定沒變 → 剛才的畫面變化只是背景動畫，記下來當雜訊基準。"""
        if noise_only:
            for mo, si in self.recent[-12:]:
                self.noise_m.append(mo)
                self.noise_s.append(si)
            self.dirty_since = None
        self.recent.clear()

    def schedule(self, delay: float):
        """排定 delay 秒後再辨識一次（0 = 下一張）。"""
        t = self.now + delay
        if self.check_at is None or t < self.check_at:
            self.check_at = t

    def step(self, sig, now):
        """回傳 None（不用辨識）、'stable'（文字變了且已停止變動）、'moving'、'confirm' 或 'safety'。"""
        self.now = now
        stable_t, change_t = self.thresholds()
        self.motion = self.det.changed_cells(sig, self.prev_sig)
        since = self.det.changed_cells(sig, self.ocr_sig)
        first = self.prev_sig is None
        self.prev_sig = sig
        if not first and self.ocr_sig is not None:
            if self.dirty_since is None and since < change_t:
                self.noise_m.append(self.motion)
                self.noise_s.append(since)
            else:
                self.recent.append((self.motion, since))
        reason = None
        if self.check_at is not None and now >= self.check_at:
            self.check_at = None
            reason = "confirm"
        elif since >= change_t:
            if self.dirty_since is None:
                self.dirty_since = now
            if self.motion < stable_t:
                reason = "stable"
            elif (now - self.dirty_since >= self.FORCE_AFTER
                  and now - self.last_ocr >= self.FORCE_EVERY):
                reason = "moving"
        else:
            self.dirty_since = None
            if now - self.last_ocr >= self.SAFETY_EVERY:
                reason = "safety"
        if reason:
            self.last_ocr = now
            self.ocr_sig = sig
            if reason == "stable":
                self.dirty_since = None
        return reason


class TextGate:
    """根據辨識結果決定：送出新句子翻譯（'submit'）、清除字幕（'clear'），或不動作（None）。"""

    def __init__(self, policy):
        self.policy = policy
        self.prev_text = ""   # 上一次 OCR 的結果
        self.last_sent = ""   # 上一次送去翻譯的句子
        self.empties = 0
        self.shown = False

    def on_ocr(self, reason, text):
        if not has_japanese(text):
            self.policy.feedback(self.prev_text == "" and not self.shown)
            self.prev_text = ""
            self.empties += 1
            if self.shown and (reason == "stable" or self.empties >= 2):
                self.shown, self.last_sent = False, ""
                return "clear"
            return None
        self.empties = 0
        same = bool(self.prev_text) and not is_new_text(text, self.prev_text)
        grew = self._grew(self.prev_text, text)
        new = is_new_text(text, self.last_sent)
        self.policy.feedback(same and not new)
        self.prev_text = text
        if not new:
            return None  # 同一句（或只是 OCR 抖動），不重翻
        # 連續兩次辨識到同一句 → 翻；畫面已靜止且是全新句子（不是正在逐字補字）→ 立刻翻
        if same or (reason == "stable" and not grew):
            self.last_sent = text
            self.shown = True
            self.policy.schedule(0.6)  # 0.6 秒後再看一次，補上逐字顯示的最後幾個字
            return "submit"
        # 還在打字或不確定 → 很快再辨識一次確認
        self.policy.schedule(0.4 if reason == "confirm" else 0.0)
        return None

    @staticmethod
    def _grew(old, new) -> bool:
        """new 是不是 old 後面再多了幾個字（逐字顯示進行中）。"""
        a, b = norm_key(old), norm_key(new)
        if not a or len(b) <= len(a) + 1:
            return False
        return difflib.SequenceMatcher(None, b[:len(a)], a, autojunk=False).ratio() >= 0.85


# ================================================================ OCR
class FastOCR:
    """直接呼叫 Windows OCR：引擎只建立一次，回傳每行文字與字高。"""

    def __init__(self, lang="ja"):
        import asyncio
        from winrt.windows.media.ocr import OcrEngine
        from winrt.windows.globalization import Language
        from winrt.windows.storage.streams import DataWriter
        from winrt.windows.graphics.imaging import SoftwareBitmap, BitmapPixelFormat

        if not OcrEngine.is_language_supported(Language(lang)):
            raise RuntimeError(
                "找不到日文 OCR 語言包。請到 設定→時間與語言→語言與地區 安裝『日本語』"
                "（含光學字元辨識）。")
        self._engine = OcrEngine.try_create_from_language(Language(lang))
        try:
            self._max_dim = int(OcrEngine.max_image_dimension)
        except Exception:
            self._max_dim = 2600
        self._DataWriter = DataWriter
        self._SoftwareBitmap = SoftwareBitmap
        self._fmt = BitmapPixelFormat.RGBA8
        self._loop = asyncio.new_event_loop()

    def recognize(self, img):
        rgba = img.convert("RGBA")
        if max(rgba.size) > self._max_dim:
            ratio = self._max_dim / max(rgba.size)
            rgba = rgba.resize((int(rgba.width * ratio), int(rgba.height * ratio)))
        writer = self._DataWriter()
        writer.write_bytes(rgba.tobytes())
        bitmap = self._SoftwareBitmap.create_copy_from_buffer(
            writer.detach_buffer(), self._fmt, rgba.width, rgba.height)

        async def go():
            return await self._engine.recognize_async(bitmap)

        result = self._loop.run_until_complete(go())
        back = img.width / rgba.width  # 若有縮小，座標換回原圖
        lines = []
        for line in result.lines:
            rects = []
            for w in line.words:
                try:
                    r = w.bounding_rect
                    rects.append((r.x, r.y, r.width, r.height))
                except Exception:
                    pass
            lines.append(make_line(clean_line(line.text), rects, back))
        return lines


class LegacyOCR:
    """備用：FastOCR 無法使用時退回 winocr（較慢）。"""

    def recognize(self, img):
        import winocr
        result = winocr.recognize_pil_sync(img, "ja")
        lines = []
        for ln in result.get("lines") or []:
            rects = []
            for w in ln.get("words", []):
                r = w.get("bounding_rect") or {}
                rects.append((r.get("x", 0), r.get("y", 0), r.get("width", 0), r.get("height", 0)))
            lines.append(make_line(clean_line(ln.get("text", "")), rects, 1.0))
        if not lines and result.get("text"):
            lines = [make_line(clean_line(result["text"]), [], 1.0)]
        return lines


def make_line(text, rects, scale=1.0):
    """把一行 OCR 結果整理成 dict：文字、外框 (x, y, w, h)、字高 ch（單一字詞的最大高度）。"""
    rects = [r for r in rects if r[2] > 0 and r[3] > 0]
    if not rects:
        return {"text": text, "x": 0, "y": 0, "w": 0, "h": 0, "ch": 0}
    x0 = min(r[0] for r in rects)
    y0 = min(r[1] for r in rects)
    x1 = max(r[0] + r[2] for r in rects)
    y1 = max(r[1] + r[3] for r in rects)
    return {"text": text, "x": x0 * scale, "y": y0 * scale, "w": (x1 - x0) * scale,
            "h": (y1 - y0) * scale, "ch": max(r[3] for r in rects) * scale}


# ================================================================ 翻譯引擎
class RateLimited(Exception):
    def __init__(self, wait=120, msg="限流"):
        super().__init__(msg)
        self.wait = wait


class AuthError(Exception):
    pass


def _looks_limited(e) -> bool:
    m = str(e).lower()
    return any(k in m for k in ("429", "too many", "rate limit", "quota", "blocked"))


class GoogleFast:
    """Google 翻譯的輕量 API 端點，持久連線，比網頁版快。"""
    name = "Google"
    min_gap = 0.4
    URL = "https://translate.googleapis.com/translate_a/single"

    def __init__(self):
        import requests
        self.s = requests.Session()
        self.s.headers["User-Agent"] = (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")

    def translate(self, text, target, context=None):
        out = []
        for chunk in split_chunks(text, 800):
            r = self.s.get(self.URL, timeout=6, params={
                "client": "gtx", "sl": "ja", "tl": target, "dt": "t", "q": chunk})
            if r.status_code == 429:
                raise RateLimited(120, "Google 限流")
            r.raise_for_status()
            try:
                data = r.json()
            except ValueError:  # 被導到驗證頁面
                raise RateLimited(120, "Google 要求驗證")
            out.append("".join(seg[0] for seg in (data[0] or []) if seg and seg[0]))
        return "".join(out)


class GoogleWeb:
    name = "Google(網頁)"
    min_gap = 0.8

    def __init__(self):
        from deep_translator import GoogleTranslator
        self.cls = GoogleTranslator
        self.inst = {}

    def translate(self, text, target, context=None):
        tr = self.inst.get(target)
        if tr is None:
            tr = self.inst[target] = self.cls(source="ja", target=target)
        try:
            return tr.translate(text)
        except Exception as e:
            if _looks_limited(e):
                raise RateLimited(180, "Google(網頁) 限流")
            raise


class MyMemory:
    name = "MyMemory"
    min_gap = 1.0
    CODES = {"zh-TW": "zh-TW", "zh-CN": "zh-CN", "en": "en-GB"}

    def __init__(self):
        from deep_translator import MyMemoryTranslator
        self.cls = MyMemoryTranslator
        self.inst = {}

    def translate(self, text, target, context=None):
        tr = self.inst.get(target)
        if tr is None:
            tr = self.inst[target] = self.cls(
                source="ja-JP", target=self.CODES.get(target, "en-GB"))
        outs = []
        for ch in split_chunks(text, 150):
            try:
                o = tr.translate(ch) or ""
            except Exception as e:
                if _looks_limited(e):
                    raise RateLimited(600, "MyMemory 額度用完")
                raise
            if "MYMEMORY WARNING" in o.upper():
                raise RateLimited(3600, "MyMemory 今日額度用完")
            outs.append(o)
        return "".join(outs)


class GroqLLM:
    """用 Groq 上的大型語言模型翻譯：理解上下文、語氣自然，速度也快。"""
    name = "Groq"
    min_gap = 0.5
    BASE = "https://api.groq.com/openai/v1"
    PREFER = [
        "moonshotai/kimi-k2-instruct-0905",
        "moonshotai/kimi-k2-instruct",
        "llama-3.3-70b-versatile",
        "openai/gpt-oss-120b",
        "qwen/qwen3-32b",
        "llama-3.1-8b-instant",
    ]
    LANG_NAME = {
        "zh-TW": "台灣繁體中文（使用台灣慣用詞彙）",
        "zh-CN": "简体中文",
        "en": "English",
    }
    _SKIP = ("whisper", "guard", "tts", "playai", "orpheus", "compound",
             "prompt", "distil", "embed", "vision")

    def __init__(self, key, model=""):
        import requests
        self.s = requests.Session()
        self.s.headers["Authorization"] = f"Bearer {key}"
        self.model = model
        self.to_tw = None
        try:
            from opencc import OpenCC
            self.to_tw = OpenCC("s2twp")
        except Exception:
            pass

    def _check(self, r):
        if r.status_code == 401:
            raise AuthError("Groq API 金鑰無效，請重新確認")
        if r.status_code == 429:
            try:
                wait = float(r.headers.get("retry-after") or 20)
            except ValueError:
                wait = 20
            raise RateLimited(min(max(wait, 3), 600), "Groq 限流")
        r.raise_for_status()

    def _pick_model(self):
        r = self.s.get(f"{self.BASE}/models", timeout=8)
        self._check(r)
        ids = [m.get("id", "") for m in r.json().get("data", [])]
        for m in self.PREFER:
            if m in ids:
                return m
        cands = [i for i in ids if i and not any(k in i.lower() for k in self._SKIP)]
        if not cands:
            raise RuntimeError("Groq 帳號沒有可用的文字模型")
        return cands[0]

    def _system(self, target, context, extra=""):
        lang = self.LANG_NAME.get(target, target)
        system = (
            f"你是專業的日本遊戲在地化譯者。把使用者給的日文遊戲文字翻譯成自然流暢的{lang}，"
            "保留角色的語氣與口吻。文字來自畫面辨識，可能夾雜少量錯字或雜訊，請依語意推斷修正。"
            "只輸出譯文本身，不要解釋、不要加引號、不要附上日文原文或拼音。" + extra)
        if context:
            system += "\n\n前面的對話（只供理解劇情，不要翻譯）：\n" + "\n".join(context)
        return system

    def translate(self, text, target, context=None):
        return self._chat(self._system(target, context), text, target)

    def translate_lines(self, lines, target, context=None):
        """逐行翻譯：每行譯文對應同一行日文，方便貼在該行下方。"""
        n = len(lines)
        extra = (
            f"\n這次要逐行翻譯：輸入共有 {n} 行，每行格式為「編號|日文」。"
            f"請輸出剛好 {n} 行，格式為「編號|譯文」，編號與輸入一一對應，"
            "每行譯文只翻譯該行日文的內容。一句話被拆成好幾行時，可以在相鄰行之間"
            "稍微調整語序讓整段讀起來通順，但行數與編號不能改變。")
        user = "\n".join(f"{i + 1}|{t}" for i, t in enumerate(lines))
        out = self._chat(self._system(target, context, extra), user, target)
        got = {}
        for row in out.splitlines():
            m = re.match(r"\s*(\d+)\s*[|｜:：.．、]\s*(.*)$", row)
            if m and 1 <= int(m.group(1)) <= n:
                got[int(m.group(1))] = m.group(2).strip()
        if len(got) == n:
            return [got[i + 1] for i in range(n)]
        plain = re.sub(r"^\s*\d+\s*[|｜:：.．、]\s*", "", out, flags=re.M)
        return split_by_ratio(plain, [len(t) for t in lines])

    def _chat(self, system, user, target):
        if not self.model:
            self.model = self._pick_model()
        body = {
            "model": self.model,
            "temperature": 0.2,
            "max_tokens": 1024,
            "messages": [{"role": "system", "content": system},
                         {"role": "user", "content": user}],
        }
        if "gpt-oss" in self.model:
            body["reasoning_effort"] = "low"
        r = self.s.post(f"{self.BASE}/chat/completions", json=body, timeout=20)
        if r.status_code in (400, 404) and "model" in r.text.lower():
            self.model = ""  # 模型可能已下架，下次自動重挑
            raise RuntimeError("Groq 模型無法使用，下一句會自動改用其他模型")
        self._check(r)
        out = r.json()["choices"][0]["message"].get("content") or ""
        out = re.sub(r"<think>.*?</think>", "", out, flags=re.S).strip()
        if target == "zh-TW" and self.to_tw:
            out = self.to_tw.convert(out)  # 保證是繁體
        return out


class EngineChain:
    """依序嘗試多個翻譯引擎；被限流的引擎會暫停一段時間，自動改用下一個。"""

    def __init__(self, engines):
        self.engines = engines
        self.cool = {}
        self.last = {}

    def next_ready_in(self) -> float:
        now = time.time()
        waits = [max(0.0, self.cool.get(e.name, 0) - now) for e in self.engines]
        return min(waits) if waits else 5.0

    def translate(self, text, target, context=None):
        """整段翻譯，回傳 (譯文, 引擎名稱)。"""
        def call(eng):
            out = (eng.translate(text, target, context) or "").strip()
            return out or None
        return self._run(call)

    def translate_lines(self, lines, target, context=None):
        """逐行翻譯，回傳 ([每行譯文], 引擎名稱)。"""
        weights = [len(t) for t in lines]

        def call(eng):
            if hasattr(eng, "translate_lines"):
                res = eng.translate_lines(lines, target, context)
                joined = "".join(res)
            else:  # 一般引擎：用換行分隔一次送出，換行對不齊就按比例切
                joined = eng.translate("\n".join(lines), target, context) or ""
                res = joined.split("\n")
            res = [s.strip() for s in res]
            if not "".join(res).strip():
                return None
            broken = len(res) != len(lines) or any(
                not r and len(src) >= 2 for r, src in zip(res, lines))
            return split_by_ratio(joined, weights) if broken else res
        return self._run(call)

    def _run(self, call):
        errors = []
        for eng in self.engines:
            now = time.time()
            if now < self.cool.get(eng.name, 0):
                continue
            gap = eng.min_gap - (now - self.last.get(eng.name, 0))
            if gap > 0:
                time.sleep(gap)
            self.last[eng.name] = time.time()
            try:
                out = call(eng)
                if out:
                    return out, eng.name
                errors.append(f"{eng.name} 沒有回傳結果")
            except RateLimited as e:
                self.cool[eng.name] = time.time() + e.wait
                errors.append(str(e))
            except AuthError as e:
                self.cool[eng.name] = time.time() + 10 ** 9
                errors.append(str(e))
            except Exception as e:
                self.cool[eng.name] = time.time() + 5
                errors.append(f"{eng.name}: {str(e)[:60]}")
        raise RuntimeError("；".join(errors) or "所有翻譯引擎暫停中")


class TranslateThread(threading.Thread):
    """背景翻譯。永遠只處理最新的一句，舊的還沒翻就直接丟掉，不會塞車。"""

    def __init__(self, chain, out_q):
        super().__init__(daemon=True)
        self.chain = chain
        self.out_q = out_q
        self.cond = threading.Condition()
        self.job = None
        self.stopped = False
        self.cache = {}
        self.history = deque(maxlen=3)

    @staticmethod
    def _key(text, target, layout):
        # 逐行模式的快取要連行數一起比對，換行位置不同就要重翻
        return (norm_key(text), target, layout, text.count("\n") if layout == "lines" else 0)

    def submit(self, seq, text, target, layout="box"):
        """layout='lines' 逐行翻譯（結果是 list），'box' 整段翻譯（結果是 str）。"""
        key = self._key(text, target, layout)
        if key in self.cache:
            self.out_q.put(("result", seq, text, self.cache[key], "快取", 0))
            return
        with self.cond:
            self.job = (seq, text, target, layout)
            self.cond.notify()

    def stop(self):
        with self.cond:
            self.stopped = True
            self.cond.notify()

    def run(self):
        while True:
            with self.cond:
                while self.job is None and not self.stopped:
                    self.cond.wait()
                if self.stopped:
                    return
                job = self.job
                seq, text, target, layout = job
                self.job = None
            t0 = time.time()
            try:
                if layout == "lines":
                    out, eng = self.chain.translate_lines(
                        text.split("\n"), target, list(self.history))
                else:
                    out, eng = self.chain.translate(
                        text.replace("\n", ""), target, list(self.history))
                ms = int((time.time() - t0) * 1000)
                self.cache[self._key(text, target, layout)] = out
                if len(self.cache) > 800:
                    self.cache.pop(next(iter(self.cache)))
                self.history.append(text.replace("\n", ""))
                self.out_q.put(("result", seq, text, out, eng, ms))
            except Exception as e:
                retry = min(max(self.chain.next_ready_in(), 2.0), 30.0)
                self.out_q.put(("tr_error", seq, f"{e}（{int(retry)} 秒後自動重試）"))
                with self.cond:  # 等待重試；期間有新句子就改翻新句子
                    if self.job is None and not self.stopped:
                        self.cond.wait(retry)
                        if self.job is None and not self.stopped:
                            self.job = job


# ================================================================ 掃描執行緒
def to_screen(lines, scale, region):
    """把 OCR 圖上的行座標換成螢幕座標（OCR 圖可能放大過 scale 倍）。"""
    out = []
    for ln in lines:
        out.append({
            "text": ln["text"],
            "x": int(region["left"] + ln["x"] / scale),
            "y": int(region["top"] + ln["y"] / scale),
            "w": int(ln["w"] / scale),
            "h": int(ln["h"] / scale),
            "ch": int(ln["ch"] / scale),
        })
    return out


class Worker(threading.Thread):
    def __init__(self, region, get_opts, out_q, chain):
        super().__init__(daemon=True)
        self.region = region
        self.get_opts = get_opts
        self.out_q = out_q
        self.chain = chain
        self.stop_flag = threading.Event()
        self.translator = None

    def stop(self):
        self.stop_flag.set()
        if self.translator:
            self.translator.stop()

    def run(self):
        try:
            self._run()
        except Exception as e:  # 任何意外都回報到狀態列，而不是默默停止
            self.out_q.put(("error", f"掃描中斷：{type(e).__name__}: {str(e)[:120]}"))
            if self.translator:
                self.translator.stop()

    def _run(self):
        try:
            import mss  # noqa: F401  只檢查套件是否已安裝
        except Exception as e:
            self.out_q.put(("error", f"缺少套件：{e}\n請執行 start.bat 安裝。"))
            return
        if Image is None:
            self.out_q.put(("error", "缺少 Pillow 套件，請執行 start.bat 安裝。"))
            return
        try:
            ocr = FastOCR("ja")
        except (ImportError, AttributeError):
            ocr = LegacyOCR()
        except Exception as e:
            self.out_q.put(("error", f"OCR 初始化失敗：{e}"))
            return

        self.translator = TranslateThread(self.chain, self.out_q)
        self.translator.start()
        if self.stop_flag.is_set():
            self.translator.stop()
            return

        sct = new_screen_capture()
        policy = ScanPolicy(TextChangeDetector())
        gate = TextGate(policy)
        seq = 0
        last_target = None

        self.out_q.put(("status", "執行中…等待遊戲文字"))
        while not self.stop_flag.is_set():
            t0 = time.time()
            opts = self.get_opts()
            try:
                if (opts["target"], opts["layout"]) != last_target:  # 換語言或顯示方式：同一句也要重翻
                    last_target, gate.last_sent = (opts["target"], opts["layout"]), ""

                shot = sct.grab(self.region)
                img = Image.frombytes("RGB", shot.size, shot.bgra, "raw", "BGRX")
                reason = policy.step(policy.det.signature(img), t0)
                if reason is None:  # 只有背景在動，或畫面完全沒變
                    self._sleep(opts["interval"], t0)
                    continue

                ocr_img = ImageOps.invert(img) if opts["invert"] else img
                if img.width * img.height < 300_000:  # 小區域放大，辨識較準
                    ocr_img = ocr_img.resize((img.width * 2, img.height * 2), Image.LANCZOS)
                t_ocr = time.time()
                lines = ocr.recognize(ocr_img)
                ocr_ms = int((time.time() - t_ocr) * 1000)
                lines = [ln for ln in lines if norm_key(ln["text"])]  # 去掉「・」「°」之類的雜訊行
                if opts["drop_ruby"]:
                    lines = drop_ruby_lines(lines)
                text = "\n".join(ln["text"] for ln in lines)
                screen_lines = to_screen(lines, ocr_img.width / img.width, self.region)

                action = gate.on_ocr(reason, text)
                if action == "clear":
                    self.out_q.put(("clear",))
                elif action == "submit":
                    seq += 1
                    self.out_q.put(("ocr", seq, text, ocr_ms, screen_lines))
                    self.translator.submit(seq, text, opts["target"], opts["layout"])
            except ImportError as e:
                self.out_q.put(("error", f"缺少套件：{e}\n請重新執行 start.bat 安裝。"))
                break
            except Exception as e:
                msg = str(e)
                if "language" in msg.lower() or "ocr" in msg.lower():
                    msg += "\n（請確認已安裝 Windows 日文語言包，見 README）"
                self.out_q.put(("status", f"錯誤：{msg[:150]}"))
                self.stop_flag.wait(1.5)
            self._sleep(opts["interval"], t0)
        self.translator.stop()

    def _sleep(self, interval, t0):
        remain = interval - (time.time() - t0)
        if remain > 0:
            self.stop_flag.wait(remain)


# ================================================================ 區域選取
class RegionSelector:
    """全螢幕半透明遮罩，拖曳框選要辨識的區域。"""

    def __init__(self, master, virtual_rect, on_done):
        left, top, width, height = virtual_rect
        self.on_done = on_done
        self.win = tk.Toplevel(master)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.attributes("-alpha", 0.3)
        self.win.configure(bg="black", cursor="crosshair")
        self.win.geometry(f"{width}x{height}+{left}+{top}")
        self.canvas = tk.Canvas(self.win, bg="black", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.create_text(
            width // 2, 60,
            text="拖曳滑鼠框選遊戲對話框（只框文字的地方，Esc 取消）",
            fill="white", font=(UI_FONT, 20, "bold"))
        self.left, self.top = left, top
        self.start = None
        self.rect = None
        self.canvas.bind("<ButtonPress-1>", self._press)
        self.canvas.bind("<B1-Motion>", self._drag)
        self.canvas.bind("<ButtonRelease-1>", self._release)
        self.win.bind("<Escape>", lambda e: self._cancel())
        self.win.focus_force()

    def _press(self, e):
        self.start = (e.x, e.y)
        self.rect = self.canvas.create_rectangle(
            e.x, e.y, e.x, e.y, outline="#00ff88", width=3)

    def _drag(self, e):
        if self.rect:
            self.canvas.coords(self.rect, self.start[0], self.start[1], e.x, e.y)

    def _release(self, e):
        if not self.start:
            return
        x1, y1 = self.start
        x2, y2 = e.x, e.y
        self.win.destroy()
        x, y = min(x1, x2), min(y1, y2)
        w, h = abs(x2 - x1), abs(y2 - y1)
        if w < 20 or h < 10:
            self.on_done(None)
            return
        self.on_done({"left": x + self.left, "top": y + self.top,
                      "width": w, "height": h})

    def _cancel(self):
        self.win.destroy()
        self.on_done(None)


# ================================================================ 懸浮字幕
class Overlay:
    BG = "#111111"

    def __init__(self, master, font_size=18, on_moved=None):
        self.on_moved = on_moved
        self.win = tk.Toplevel(master)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        self.win.attributes("-alpha", 0.9)
        self.win.configure(bg=self.BG)
        self.show_original = True
        self.width, self.x, self.y = 600, 100, 100
        self.orig = tk.Label(self.win, bg=self.BG, fg="#9aa0a6", justify="left", anchor="w")
        self.trans = tk.Label(self.win, bg=self.BG, fg="#ffffff", justify="left", anchor="w")
        self.orig.pack(fill="x", padx=14, pady=(10, 0))
        self.trans.pack(fill="x", padx=14, pady=(2, 10))
        self.set_style(font_size, True)
        for w in (self.win, self.orig, self.trans):
            w.bind("<ButtonPress-1>", self._drag_start)
            w.bind("<B1-Motion>", self._drag_move)
            w.bind("<ButtonRelease-1>", self._drag_end)
        self._dx = self._dy = 0
        self.visible = False
        self.win.withdraw()
        self.win.update_idletasks()
        self._exclude_from_capture()

    def _exclude_from_capture(self):
        """讓字幕視窗不會被截圖抓到（Windows 10 2004+），OCR 才不會辨識到自己的字幕。"""
        try:
            hwnd = ctypes.windll.user32.GetAncestor(self.win.winfo_id(), 2)
            ctypes.windll.user32.SetWindowDisplayAffinity(hwnd, 0x11)
        except Exception:
            pass

    def _drag_start(self, e):
        self._dx, self._dy = e.x_root - self.win.winfo_x(), e.y_root - self.win.winfo_y()

    def _drag_move(self, e):
        self.x, self.y = e.x_root - self._dx, e.y_root - self._dy
        self.win.geometry(f"+{self.x}+{self.y}")

    def _drag_end(self, e):
        if self.on_moved:
            self.on_moved(self.x, self.y, self.width)

    def _apply_width(self):
        wrap = max(200, self.width - 28)
        self.orig.configure(wraplength=wrap)
        self.trans.configure(wraplength=wrap)

    def move_to(self, x, y, width):
        self.x, self.y, self.width = int(x), int(y), int(width)
        self._apply_width()
        self._refresh_geometry()

    def place_near(self, region):
        """放在選取區域正下方；放不下就放上方；都放不下就疊在區域底部（不會被 OCR 讀到）。"""
        self.width = max(min(region["width"], 1100), 500)
        self._apply_width()
        self.win.update_idletasks()
        est_h = 150
        screen_h = self.win.winfo_screenheight()
        below = region["top"] + region["height"] + 8
        above = region["top"] - est_h - 8
        if below + est_h <= screen_h:
            y = below
        elif above >= 0:
            y = above
        else:
            y = region["top"] + region["height"] - est_h - 10
        self.x, self.y = region["left"], y
        self._refresh_geometry()

    def set_style(self, font_size, show_original):
        self.show_original = show_original
        self.trans.configure(font=(UI_FONT, font_size, "bold"))
        self.orig.configure(font=(UI_FONT, max(9, font_size - 6)))

    def _refresh_geometry(self):
        self.win.update_idletasks()
        self.win.geometry(f"{self.width}x{self.win.winfo_reqheight()}+{self.x}+{self.y}")

    def show(self, original, translated, pending=False):
        self.trans.configure(text=translated, fg="#8f8f8f" if pending else "#ffffff")
        if self.show_original:
            self.orig.configure(text=original.replace("\n", " "))
            self.orig.pack(fill="x", padx=14, pady=(10, 0), before=self.trans)
        else:
            self.orig.pack_forget()
        self._refresh_geometry()
        if not self.visible:
            self.win.deiconify()
            self.win.attributes("-topmost", True)
            self._exclude_from_capture()
            self.visible = True
        self.win.lift()

    def hide(self):
        if self.visible:
            self.win.withdraw()
            self.visible = False


# ================================================================ 逐行譯文覆蓋層
def capture_exclusion_supported() -> bool:
    """「視窗不被截圖」需要 Windows 10 2004（build 19041）以上。"""
    if os.name != "nt":
        return False
    try:
        return sys.getwindowsversion().build >= 19041
    except Exception:
        return False


class LineOverlay:
    """
    蓋在遊戲畫面上的透明圖層，把每行譯文畫在對應日文的正下方。
    滑鼠可以穿透（照常點遊戲推進對話），也不會被截圖抓到（OCR 不會讀到自己的譯文）。
    """
    KEY = "#010203"   # 這個顏色會變成完全透明
    BG = "#141414"
    FG = "#ffffff"
    DIM = "#9a9a9a"

    def __init__(self, master):
        self.win = tk.Toplevel(master)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        try:
            self.win.attributes("-transparentcolor", self.KEY)
        except tk.TclError:  # 非 Windows 平台沒有透明色
            pass
        self.win.attributes("-alpha", 0.93)
        self.win.configure(bg=self.KEY)
        self.canvas = tk.Canvas(self.win, bg=self.KEY, highlightthickness=0, bd=0)
        self.canvas.pack(fill="both", expand=True)
        self.scale = 1.0
        self.visible = False
        self.win.withdraw()
        self.win.update_idletasks()
        self.excluded = self._setup_window() and capture_exclusion_supported()

    def _setup_window(self) -> bool:
        """滑鼠穿透、不出現在工作列、不搶焦點、不被截圖。回傳「不被截圖」是否設定成功。"""
        try:
            user32 = ctypes.windll.user32
            hwnd = user32.GetAncestor(self.win.winfo_id(), 2)
            style = user32.GetWindowLongW(hwnd, -20)  # GWL_EXSTYLE
            # WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE
            user32.SetWindowLongW(hwnd, -20, style | 0x80000 | 0x20 | 0x80 | 0x08000000)
            return bool(user32.SetWindowDisplayAffinity(hwnd, 0x11))
        except Exception:
            return False

    def show(self, lines, texts, region, pending=False):
        """lines：螢幕座標的日文行；texts：每行要顯示的譯文（空字串就不畫）。"""
        if not lines or not region or not any(texts):
            self.hide()
            return
        left, top, width = region["left"], region["top"], region["width"]
        self.canvas.delete("all")
        bottom = 0
        for ln, t in zip(lines, texts):
            if not t:
                continue
            ch = ln["ch"] or ln["h"] or 20
            px = max(12, int(ch * 0.72 * self.scale))
            x = max(0, ln["x"] - left)
            y = ln["y"] + ln["h"] - top + 1
            wrap = max(width - x - 12, px * 6)
            tid = self.canvas.create_text(
                x + 4, y + 1, text=t, anchor="nw", width=wrap,
                fill=self.DIM if pending else self.FG, font=(UI_FONT, -px))
            x0, y0, x1, y1 = self.canvas.bbox(tid)
            rid = self.canvas.create_rectangle(x0 - 4, y0 - 1, x1 + 4, y1 + 1,
                                               fill=self.BG, outline="")
            self.canvas.tag_lower(rid, tid)
            bottom = max(bottom, y1 + 2)
        height = max(region["height"], bottom + 2)
        self.win.geometry(f"{width}x{height}+{left}+{top}")
        if not self.visible:
            self.win.deiconify()
            self.win.attributes("-topmost", True)
            self._setup_window()
            self.visible = True
        self.win.lift()  # 有些遊戲視窗本身也是置頂，每次更新都確保譯文在最上層

    def hide(self):
        if self.visible:
            self.win.withdraw()
            self.visible = False


# ================================================================ 主視窗
class App:
    def __init__(self):
        self.cfg = load_config()
        self.root = tk.Tk()
        self.root.title("日文遊戲即時翻譯")
        self.root.attributes("-topmost", True)
        self.root.resizable(False, False)

        self.region = self.cfg.get("region")
        self.worker = None
        self.q = queue.Queue()
        self.cur_seq = -1
        self.cur_text = ""
        self.cur_lines = []
        self.cur_region = None
        self.ocr_ms = 0
        self._opts = {}

        pad = {"padx": 10, "pady": 4}
        frm = ttk.Frame(self.root, padding=8)
        frm.grid()
        row = 0

        ttk.Button(frm, text="① 框選翻譯區域", command=self.pick_region).grid(
            row=row, column=0, columnspan=2, sticky="ew", **pad)
        row += 1
        self.lbl_region = ttk.Label(frm, text=self._region_text())
        self.lbl_region.grid(row=row, column=0, columnspan=2, **pad)
        row += 1
        self.btn_run = ttk.Button(frm, text="② 開始翻譯", command=self.toggle)
        self.btn_run.grid(row=row, column=0, columnspan=2, sticky="ew", **pad)
        row += 1

        ttk.Label(frm, text="翻譯成").grid(row=row, column=0, sticky="w", **pad)
        self.var_lang = tk.StringVar(value=self.cfg.get("lang", "繁體中文"))
        ttk.Combobox(frm, textvariable=self.var_lang, values=list(LANGS),
                     state="readonly", width=24).grid(row=row, column=1, sticky="w", **pad)
        row += 1

        ttk.Label(frm, text="顯示方式").grid(row=row, column=0, sticky="w", **pad)
        layout_names = list(LAYOUTS)
        saved_layout = self.cfg.get("layout", "lines")
        self.var_layout = tk.StringVar(value=next(
            (k for k, v in LAYOUTS.items() if v == saved_layout), layout_names[0]))
        cb_layout = ttk.Combobox(frm, textvariable=self.var_layout, values=layout_names,
                                 state="readonly", width=24)
        cb_layout.grid(row=row, column=1, sticky="w", **pad)
        cb_layout.bind("<<ComboboxSelected>>", lambda e: self.on_layout_change())
        row += 1

        ttk.Label(frm, text="翻譯引擎").grid(row=row, column=0, sticky="w", **pad)
        engine_names = list(ENGINES)
        saved_engine = self.cfg.get("engine", "google")
        self.var_engine = tk.StringVar(value=next(
            (k for k, v in ENGINES.items() if v == saved_engine), engine_names[0]))
        cb = ttk.Combobox(frm, textvariable=self.var_engine, values=engine_names,
                          state="readonly", width=24)
        cb.grid(row=row, column=1, sticky="w", **pad)
        cb.bind("<<ComboboxSelected>>", lambda e: self.on_engine_change())
        row += 1

        ttk.Label(frm, text="Groq 金鑰").grid(row=row, column=0, sticky="w", **pad)
        self.var_key = tk.StringVar(value=self.cfg.get("groq_key", ""))
        self.ent_key = ttk.Entry(frm, textvariable=self.var_key, show="•", width=26)
        self.ent_key.grid(row=row, column=1, sticky="w", **pad)
        row += 1

        ttk.Label(frm, text="掃描間隔(秒)").grid(row=row, column=0, sticky="w", **pad)
        self.var_interval = tk.DoubleVar(value=self.cfg.get("interval", 0.2))
        ttk.Spinbox(frm, from_=0.15, to=2.0, increment=0.05, width=8,
                    textvariable=self.var_interval).grid(row=row, column=1, sticky="w", **pad)
        row += 1

        ttk.Label(frm, text="字幕大小").grid(row=row, column=0, sticky="w", **pad)
        self.var_font = tk.IntVar(value=self.cfg.get("font", 18))
        ttk.Spinbox(frm, from_=10, to=40, width=8, textvariable=self.var_font,
                    command=self.apply_style).grid(row=row, column=1, sticky="w", **pad)
        row += 1

        self.var_orig = tk.BooleanVar(value=self.cfg.get("show_original", True))
        ttk.Checkbutton(frm, text="字幕框裡同時顯示日文原文", variable=self.var_orig,
                        command=self.apply_style).grid(
            row=row, column=0, columnspan=2, sticky="w", **pad)
        row += 1
        self.var_ruby = tk.BooleanVar(value=self.cfg.get("drop_ruby", True))
        ttk.Checkbutton(frm, text="忽略漢字上方的小字注音（振假名）",
                        variable=self.var_ruby).grid(
            row=row, column=0, columnspan=2, sticky="w", **pad)
        row += 1
        self.var_invert = tk.BooleanVar(value=self.cfg.get("invert", False))
        ttk.Checkbutton(frm, text="反白辨識（只在『白底黑字』辨識不到時才勾）",
                        variable=self.var_invert).grid(
            row=row, column=0, columnspan=2, sticky="w", **pad)
        row += 1

        self.lbl_status = ttk.Label(frm, text="就緒", foreground="#555", wraplength=330)
        self.lbl_status.grid(row=row, column=0, columnspan=2, **pad)

        self.overlay = Overlay(self.root, self.var_font.get(), on_moved=self.on_overlay_moved)
        self.line_overlay = LineOverlay(self.root)
        self.apply_style()
        pos = self.cfg.get("overlay_pos")
        if pos and len(pos) == 3:
            self.overlay.move_to(*pos)
        elif self.region:
            self.overlay.place_near(self.region)
        self.update_key_state()

        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.after(80, self.poll_queue)

    # ---------------------------------------------------------- helpers
    def _region_text(self):
        r = self.region
        return f"目前區域：{r['width']}×{r['height']}" if r else "尚未選取區域"

    def engine_id(self):
        return ENGINES.get(self.var_engine.get(), "google")

    def update_key_state(self):
        self.ent_key.configure(state="normal" if self.engine_id() == "groq" else "disabled")

    def read_opts(self):
        """只能在主執行緒呼叫（Tk 變數不能跨執行緒讀取）。"""
        try:
            interval = max(0.15, float(self.var_interval.get()))
        except Exception:
            interval = 0.2
        self._opts = {
            "interval": interval,
            "target": LANGS.get(self.var_lang.get(), "zh-TW"),
            "invert": self.var_invert.get(),
            "drop_ruby": self.var_ruby.get(),
            "layout": self.effective_layout(),
        }
        return self._opts

    def layout_id(self):
        return LAYOUTS.get(self.var_layout.get(), "lines")

    def effective_layout(self):
        """逐行模式需要「譯文不被截圖」，舊版 Windows 不支援時自動改用字幕框。"""
        if self.layout_id() == "lines" and os.name == "nt" and not self.line_overlay.excluded:
            return "box"
        return self.layout_id()

    def get_opts(self):
        """給掃描執行緒用：回傳主執行緒最近一次讀到的設定。"""
        return self._opts

    def apply_style(self):
        try:
            size = int(self.var_font.get())
            self.overlay.set_style(size, self.var_orig.get())
            self.line_overlay.scale = size / 18  # 逐行模式：18 = 日文字高的 0.72 倍
        except Exception:
            pass

    def _display(self, text, translated, pending=False):
        """依顯示方式把譯文畫出來。translated 可能是整段（str）或逐行（list）。"""
        if self._opts.get("layout") == "lines":
            self.overlay.hide()
            n = len(self.cur_lines)
            if pending:
                texts = [translated] + [""] * (n - 1)
            elif isinstance(translated, list) and len(translated) == n:
                texts = translated
            else:
                whole = "".join(translated) if isinstance(translated, list) else translated
                texts = split_by_ratio(whole, [len(ln["text"]) for ln in self.cur_lines])
            self.line_overlay.show(self.cur_lines, texts, self.cur_region, pending)
        else:
            self.line_overlay.hide()
            if isinstance(translated, list):
                translated = "".join(translated)
            self.overlay.show(text, translated, pending)

    def hide_all(self):
        self.overlay.hide()
        self.line_overlay.hide()

    def build_chain(self):
        free = [GoogleFast(), GoogleWeb(), MyMemory()]
        if self.engine_id() == "groq":
            key = self.var_key.get().strip() or os.environ.get("GROQ_API_KEY", "")
            if not key:
                raise ValueError("請先在「Groq 金鑰」欄位貼上你的 API 金鑰")
            return EngineChain([GroqLLM(key, self.cfg.get("groq_model", ""))] + free)
        return EngineChain(free)

    def _virtual_screen(self):
        with new_screen_capture() as sct:
            m = sct.monitors[0]
            return m["left"], m["top"], m["width"], m["height"]

    # ---------------------------------------------------------- actions
    def on_engine_change(self):
        self.update_key_state()
        if self.worker:  # 執行中換引擎：自動重新啟動
            self.stop()
            self.start()

    def on_layout_change(self):
        self.hide_all()
        self.read_opts()
        if self.worker:  # 執行中切換：重新啟動，讓目前這句立刻用新方式顯示
            self.stop()
            self.start()
        if self.layout_id() == "lines" and self.effective_layout() != "lines":
            self.lbl_status.configure(
                text="這台電腦的 Windows 版本太舊（需要 Windows 10 2004 以上），"
                     "逐行對照無法使用，已改用字幕框。")
        self.save()

    def on_overlay_moved(self, x, y, width):
        self.cfg["overlay_pos"] = [x, y, width]
        self.save()

    def pick_region(self):
        was_running = self.worker is not None
        if was_running:
            self.stop()
        self.root.withdraw()
        self.hide_all()
        self.root.update()
        time.sleep(0.2)

        def done(region):
            self.root.deiconify()
            if region:
                self.region = region
                self.lbl_region.configure(text=self._region_text())
                self.cfg.pop("overlay_pos", None)
                self.overlay.place_near(region)
                self.save()
            if was_running and self.region:
                self.start()

        RegionSelector(self.root, self._virtual_screen(), done)

    def start(self):
        if not self.region:
            self.lbl_status.configure(text="請先框選翻譯區域")
            return
        try:
            chain = self.build_chain()
        except Exception as e:
            self.lbl_status.configure(text=f"無法啟動：{e}")
            return
        self.save()
        self.read_opts()
        self.cur_region = dict(self.region)
        self.worker = Worker(self.region, self.get_opts, self.q, chain)
        self.worker.start()
        self.btn_run.configure(text="■ 停止翻譯")

    def stop(self):
        if self.worker:
            self.worker.stop()
            self.worker = None
        self.btn_run.configure(text="② 開始翻譯")
        self.lbl_status.configure(text="已停止")
        self.hide_all()

    def toggle(self):
        if self.worker:
            self.stop()
        else:
            self.start()

    def poll_queue(self):
        try:
            while True:
                msg = self.q.get_nowait()
                kind = msg[0]
                if kind == "ocr":
                    _, seq, text, self.ocr_ms, self.cur_lines = msg
                    self.cur_seq, self.cur_text = seq, text
                    self._display(text, "翻譯中…", pending=True)
                elif kind == "result":
                    _, seq, text, translated, engine, ms = msg
                    if seq == self.cur_seq:
                        self._display(text, translated)
                        self.lbl_status.configure(
                            text=f"執行中｜{engine}｜OCR {self.ocr_ms}ms｜翻譯 {ms}ms")
                elif kind == "tr_error":
                    _, seq, err = msg
                    if seq == self.cur_seq:
                        self._display(self.cur_text, "（翻譯暫時失敗，稍後自動重試）",
                                      pending=True)
                    self.lbl_status.configure(text=f"翻譯失敗：{err}")
                elif kind == "clear":
                    self.hide_all()
                elif kind == "status":
                    self.lbl_status.configure(text=msg[1])
                elif kind == "error":
                    self.lbl_status.configure(text=msg[1])
                    if self.worker:
                        self.worker = None
                        self.btn_run.configure(text="② 開始翻譯")
        except queue.Empty:
            pass
        self.read_opts()
        self.root.after(80, self.poll_queue)

    def save(self):
        try:
            interval = float(self.var_interval.get())
        except Exception:
            interval = 0.2
        try:
            font = int(self.var_font.get())
        except Exception:
            font = 18
        self.cfg.update({
            "ver": CONFIG_VERSION,
            "region": self.region,
            "lang": self.var_lang.get(),
            "engine": self.engine_id(),
            "layout": self.layout_id(),
            "groq_key": self.var_key.get().strip(),
            "interval": interval,
            "font": font,
            "show_original": self.var_orig.get(),
            "drop_ruby": self.var_ruby.get(),
            "invert": self.var_invert.get(),
        })
        save_config(self.cfg)

    def on_close(self):
        self.save()
        if self.worker:
            self.worker.stop()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


if __name__ == "__main__":
    App().run()
