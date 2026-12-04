@echo off
cd /d "%~dp0"
where python >nul 2>nul
if errorlevel 1 (
  echo Python not found. Please install Python 3.10+ from https://www.python.org/downloads/
  echo and check "Add python.exe to PATH" during setup.
  pause
  exit /b 1
)
python -m pip install -q --disable-pip-version-check -r requirements.txt
if errorlevel 1 (
  echo Failed to install dependencies. Run debug.bat to see the details.
  pause
  exit /b 1
)
start "" pythonw game_translator.py
