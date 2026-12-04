@echo off
rem Run with a console window so error messages stay visible.
cd /d "%~dp0"
python -m pip install --disable-pip-version-check -r requirements.txt
python game_translator.py
pause
