@echo off
setlocal
cd /d "%~dp0"
echo Tao khoa ma hoa backup cho UNDER...
python -c "import secrets; print(secrets.token_urlsafe(48))"
if errorlevel 1 (
  echo.
  echo Khong tao duoc khoa. Hay cai Python truoc.
  pause
  exit /b 1
)
echo.
echo Sao chep toan bo khoa vua tao vao Render Environment:
echo UNDER_BACKUP_ENCRYPTION_KEY
echo.
echo Khoa phai duoc giu bi mat. Khong gui khoa vao Discord, GitHub hoac chat.
echo Neu dang dung cau hinh cu, ma bot van ho tro MOCHI_BACKUP_ENCRYPTION_KEY.
pause
