"""Checks for the rules, saves and online play, and for fixed bugs. Uses a temporary folder, never your real saves.
Run: python test_fixes.py"""
import os
import socket
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

os.environ["SDL_VIDEODRIVER"] = "dummy"
import pygame

import tetrisnew as T

folder = tempfile.TemporaryDirectory()
T.HISTORY_FILE = Path(folder.name, "history.json")
T.KEYBINDS_FILE = Path(folder.name, "keybinds.json")
T.LEGACY_HIGHSCORE_FILE = Path(folder.name, "old.json")


def online():
    app = T.App()
    app.net = SimpleNamespace(my_name="A", opp_name="B", role="join", closed=False, link=None,
                              state="ready", send=lambda msg: None, poll=list, close=lambda: None)
    app.net_begin_match(5)
    app.vs.waiting, app.vs.start_in = False, 0
    return app, app.vs


# restarting from the pause screen keeps a new high score
app = T.App()
app.begin_game(new=True)
app.game.score, app.game.pieces, app.game.paused = 5000, 3, True
app.update(0.01)
app.on_key(pygame.K_r)
assert T.load_high_score() == app.game.high_score == 5000

# a superscript digit in the Port box is ignored
app.open_net()
app.net_row, app.last_unicode = 1, "\u00b2"
app.on_key(178)
assert app.net_cfg["port"] == T.NET_DEFAULT_PORT

# keys do nothing while a CPU plays your online board
app, match = online()
match.set_level(0, "easy")
app.on_key(pygame.K_LEFT)

# R on an online pause screen doesn't ask for a rematch
app, match = online()
match.pause_me()
app.update(0.01)
app.on_key(pygame.K_r)
assert not match.rematch_me

# the opponent's numbers arrive after my pause screen opens: it shows them
app, match = online()
match.pause_me()
app.update(0.01)
numbers = dict(T.vs_player_data(match.players[0], 1.0), score=777)
app.net.poll = lambda: [{"t": "pstats", "d": numbers}]
app.update(0.01)
assert app.overview["players"][1]["score"] == 777

# topping out with a hard drop waits for the opponent's numbers before logging
app, match = online()
game = match.players[0]
game.board = [[None] * T.COLS] * 2 + [[T.GARBAGE_COLOR] * 9 + [None] for _ in range(18)]
while not match.over:
    app.on_key(pygame.K_RETURN)
assert not match.logged

# both players topping out at the same moment is a draw for both
match.handle({"t": "over"})
assert match.winner == 0

# a pause that arrives while my countdown is still finishing counts
app, match = online()
match.resume_in = 0.05
match.handle({"t": "pause", "pz": 2})
assert match.paused

# malformed messages are ignored
snap, stats = match.snapshot(), T.vs_player_data(match.players[0], 1.0)
for bad in (dict(snap, p=[[1], 0, 0, [[0, 0]] * 4]), dict(snap, q=[{}]), dict(snap, h=[1]),
            {"t": "stats", "d": dict(stats, score_curve=[10 ** 400] * (T.VS_SAMPLES + 1))}):
    match.handle(bad)
assert match.remote_data is None
ours, theirs = socket.socketpair()
link = T.NetLink(ours)
theirs.sendall(b"[" * 100000 + b'\n{"t":"po","ts":1' + b"0" * 400 + b'}\n{"t":"ready"}\n')
got, deadline = [], time.monotonic() + 5
while not got and time.monotonic() < deadline:
    got = link.poll()
assert got == [{"t": "ready"}]
ours.close()
theirs.close()

# damaged save files don't stop the game
T.merge_history_files({"games": 5}, {"games": [{"when": ["x"]}]}, True)
assert T.clean_game({"mode": "pve", "vs": {"ai": [1]}})["vs"] is None
T.update_config(keybinds={"left": [10 ** 20, None]})
assert T.Bindings().map["left"] == [None, None]

# a damaged save file is kept aside, not overwritten
T.HISTORY_FILE.write_text('{"high_score": 9000, "games": [')
T.save_problems.clear()
T.update_history(high_score=10)
assert Path(folder.name, "history.json.bad").read_text().startswith('{"high_score": 9000')
assert T.load_high_score() == 10 and len(T.save_problems) == 1
app = T.App()
app.update(0.01)
assert "history.json.bad" in app.toast.detail and not T.save_problems

# a save file that won't open is never written over, even once it opens again
T.HISTORY_FILE.write_text('{"high_score": 9000}')
read_text = Path.read_text
def locked(path, *args, **kwargs):
    raise PermissionError
Path.read_text = locked
app = T.App()
Path.read_text = read_text
app.game.score, app.game.pieces = 20, 1
app.game.end_game()
assert T.load_high_score() == 9000 and "Can't open" in T.save_problems[0]
T.unreadable.clear()

# a legacy file is only deleted once its contents are saved
old_file = Path(folder.name, "x.json")
old_file.write_text('{"high_score": 5}')
new_file = Path(folder.name, ".x.json")
new_file.write_text("{}")
T.unreadable.add(new_file)
T.migrate_legacy_file(new_file, T.merge_history_files)
assert old_file.exists()
T.unreadable.clear()

# mashing hard drop doesn't skip the solo game-over screen
app = T.App()
app.begin_game(new=True)
while not app.game.game_over:
    app.on_key(pygame.K_RETURN)
app.on_key(pygame.K_RETURN)              # once more in the same frame
app.update(0.01)
for key in (pygame.K_RETURN, pygame.K_SPACE, pygame.K_r):
    app.on_key(key)
assert app.state == "overview" and app.game.game_over
app.vs_end_at -= 1000                    # a second later Enter restarts
app.on_key(pygame.K_RETURN)
assert app.state == "playing" and not app.game.game_over

# scoring and levels: points grow with the level, which rises every 10 lines
game = T.Game()
for total, count in enumerate((4, 4, 4, 1, 2, 3), 1):
    before, level, lines = game.score, game.level, game.lines
    game.board = [[None] * T.COLS for _ in range(T.ROWS)]
    for y in range(T.ROWS - count, T.ROWS):
        game.board[y] = [T.GARBAGE_COLOR] * (T.COLS - 1) + [None]
    game.piece = T.Piece("I")                # upright in the gap in the last column
    game.piece.cells = [(0, n) for n in range(4)]
    game.piece.x, game.piece.y = T.COLS - 1, T.ROWS - 4
    game.lock()
    assert game.score - before == {1: 100, 2: 300, 3: 500, 4: 800}[count] * (level + 1)
    assert game.lines == lines + count and game.level == game.lines // 10
    assert sum(map(bool, sum(game.board, []))) == 4 - count and game.pieces == total

# garbage: a clear cancels what is waiting first and sends the rest
match = T.VsMatch()
me, other = match.players
me.pending = 3
me.after_lock(4)                         # a Tetris attacks with 4
assert (me.pending, me.blocked, me.sent, other.pending) == (0, 3, 1, 1)
other.after_lock(0)                      # no clear: the garbage lands
assert other.pending == 0 and other.received == 1
assert sum(c == T.GARBAGE_COLOR for c in other.board[-1]) == T.COLS - 1

# saving one part keeps the others, and the history keeps only the newest games
T.update_config(keybinds={"left": [1, None]})
T.save_setting("history_size", 7)
T.save_setting("net", {"name": "A"})
assert T.read_config()["keybinds"] == {"left": [1, None]}
assert T.load_history_size() == 7 and T.load_net_settings()["name"] == "A"
T.update_config(remove=("keybinds",))
T.update_history(high_score=9000, games=[])
for n in range(4):
    T.add_game({"score": n}, 3)
assert [g["score"] for g in T.load_games()] == [3, 2, 1] and T.load_high_score() == 9000

# a lower score from a second window doesn't replace the high score
T.update_history(high_score=0)
one, two = T.Game(), T.Game()
one.score, two.score = 9000, 2000
one.record_score()
two.record_score()
assert one.new_record and not two.new_record
assert T.load_high_score() == two.high_score == 9000

# Reset Keybinds leaves the 2 player keys alone, and the other way round
keys = T.Bindings()
keys.map["left"][0] = keys.map["p1_left"][0] = pygame.K_f
keys.reset()
assert keys.map["left"] == T.DEFAULT_BINDINGS["left"] and keys.map["p1_left"][0] == pygame.K_f
keys.map["left"][0] = pygame.K_g
keys.reset_vs()
assert keys.map["left"][0] == pygame.K_g and keys.map["p1_left"] == T.DEFAULT_VS_BINDINGS["p1_left"]

# an absurd game time in a damaged history opens
entry = dict(score=1, time=1e12, events=[], heights=[[0, 1, 1]], piece_counts={}, clear_counts=[])
T.update_history(games=[entry])
app = T.App()
app.open_history()
app.open_game_detail(0)
app.draw()

# hosting survives strangers: one that leaves, one that stays silent
def until(check, *sessions):
    end = time.monotonic() + 5
    while not check() and time.monotonic() < end:
        for session in sessions:
            session.poll()
        time.sleep(0.005)
    assert check()


def host():
    session = T.NetSession("host", "A")
    session.listen(0)
    return session, session.listener.getsockname()[1]


hosting, port = host()
stranger = socket.create_connection(("127.0.0.1", port))
until(lambda: hosting.link, hosting)
stranger.close()
until(lambda: not hosting.link, hosting)
silent = socket.create_connection(("127.0.0.1", port))
until(lambda: hosting.link, hosting)
joining = T.NetSession("join", "B")
joining.connect("127.0.0.1", port)
hosting.hello_by = 0                     # the silent one had its time
until(lambda: hosting.state == joining.state == "ready", hosting, joining)
assert hosting.opp_name == "B" and joining.opp_name == "A" and hosting.listener is None
silent.close()

# the host leaving before the start is noticed by the joining player
app = T.App()
app.net, app.state = joining, "net_wait"
hosting.close()
until(lambda: joining.closed, joining)
app.update(0.01)
assert app.state == "net" and app.net is None and app.toast.title == "Connection failed"

# two games can't host on the same port
hosting, port = host()
second = T.NetSession("host", "A")
try:
    second.listen(port)
    raise AssertionError("two hosts on one port")
except OSError:
    hosting.close()

# an online pause that ends while I'm on the 2 player keys page brings me back
app, match = online()
match.pause_me()
app.update(0.01)
app.open_settings(from_pause=True)
app.open_vskeys()
match.pause_elapsed = T.NET_PAUSE_LIMIT
app.update(0.01)
assert app.state == "vs" and not match.paused

# a different version of the game is refused
hosting, port = host()
visitor = socket.create_connection(("127.0.0.1", port))
visitor.sendall(b'{"t":"hello","v":-1,"name":"X"}\n')
until(lambda: hosting.state == "failed", hosting)
assert "different version" in hosting.error
visitor.close()

# leaving right after an online match still saves it, once
T.update_history(games=[])
app, match = online()
match.forfeit()
app.go_menu()
assert app.vs is None and [g["result"] for g in T.load_games()] == ["p2 won"]

# leaving an online match partway is a loss in my own history; before the start it is nothing
for waiting, saved in ((False, ["p2 won"]), (True, [])):
    T.update_history(games=[])
    app, match = online()
    sent = []
    match.waiting, app.net.send = waiting, sent.append
    app.go_menu()
    assert app.vs is None and [g["result"] for g in T.load_games()] == saved
    assert any(msg["t"] == "over" for msg in sent) != waiting
# ... but if the opponent's connection dropped first, I win
app, match = online()
app.net.closed = True
app.net_close()
assert T.load_games()[0]["result"] == "p1 won"

# an opponent who leaves before the start isn't a win
T.update_history(games=[])
app, match = online()
match.waiting = True
match.opponent_left()
app.update(0.01)
assert match.logged and not T.load_games()

# a CPU test game's score is never shown as the best score
app = T.App()
app.solo_level = "easy"
app.begin_game(new=True)
app.game.score = 10 ** 9
assert app.game.best == app.game.high_score == T.load_high_score()

# games a bot played are in the history, marked, and never touch the high score
T.update_history(high_score=50, games=[])
app.game.pieces = 1
app.game.end_game()                      # the solo test game above
app.begin_vs("hard", "easy")             # bot against bot
app.vs.start_in, app.vs.players[0].game_over = 0, True
app.update(0.01)
app, match = online()                    # a bot plays my online board
match.set_level(0, "easy")
match.forfeit()
app.net_close()
app.open_history()
app.draw()
assert [g["bot"] for g in app.history_games] == [True] * 3 and T.load_high_score() == 50
assert [g["result"] for g in app.history_games] == ["p2 won", "p2 won", "topped out"]
assert app.history_games[1]["vs"]["names"] == ["CPU Easy", "CPU Hard"]
for index in range(3):
    app.open_game_detail(index)
    app.draw()

# an online match keeps running when the test menu is hidden behind the fake editor
app, match = online()
app.open_live_dev()
app.enter_hidden()
app.update(0.1)
assert match.time > 0

# local matches left partway are saved as unfinished, once; ones without a piece aren't
T.update_history(high_score=50, games=[])
app = T.App()
app.begin_vs("easy")
app.begin_vs(None)                       # nothing was placed in the first one
app.vs.players[1].hard_drop()
app.begin_vs("hard", "easy")             # replaces it
app.vs.players[0].hard_drop()
pygame_quit, pygame.quit = pygame.quit, lambda: None      # (the rest still needs pygame)
try:
    app.quit()
except SystemExit:
    pass
pygame.quit = pygame_quit
assert [(g["result"], g["bot"]) for g in T.load_games()] == [("unfinished", True), ("unfinished", False)]
app = T.App()
app.open_history()
app.draw()
app.open_game_detail(0)
app.draw()
assert app.overview["note"] == "Unfinished"

# History: delete one game or all of them, only after a yes; the high score stays
def click(app, rect):
    app.on_mouse_down(SimpleNamespace(pos=rect.center, button=1))


T.update_history(high_score=9000, games=[{"score": n} for n in range(4)])
app = T.App()
app.open_history()
scores = lambda: [g["score"] for g in T.load_games()]
app.history_sel = 1
app.on_key(pygame.K_DELETE)
app.draw()
app.on_key(pygame.K_RETURN)              # Cancel is highlighted first
assert scores() == [0, 1, 2, 3] and app.state == "history"
click(app, T.trash_rect(1))
T.add_game({"score": 7}, 9)              # another window adds a game meanwhile
click(app, app.question_buttons()[0][2])
assert scores() == [7, 0, 2, 3] == [g["score"] for g in app.history_games]
click(app, T.history_button_rects(app.history_games)[1])
app.on_key(pygame.K_ESCAPE)
assert len(scores()) == 4
app.on_key(pygame.K_END)
app.on_key(pygame.K_DOWN)                # Back
app.on_key(pygame.K_DOWN)                # Delete all
app.on_key(pygame.K_RETURN)
app.on_key(pygame.K_LEFT)
app.on_key(pygame.K_RETURN)
app.draw()
assert scores() == [] and T.load_high_score() == 9000 and app.history_sel == 0
app.on_key(pygame.K_DELETE)              # nothing to delete
assert not app.question

# settings change only when saved
T.update_config(keybinds=dict(T.DEFAULT_BINDINGS), settings={})
app = T.App()
app.open_settings()
app.assign("left", 0, pygame.K_f)
app.change_history_size(3)
app.open_vskeys()
app.assign("p1_left", 0, pygame.K_g)
app.on_key(pygame.K_ESCAPE)              # back to Settings: nothing is lost, so no question
assert app.state == "settings" and not app.question and app.unsaved()
assert T.Bindings().map == app.bindings.map == T.DEFAULT_BINDINGS and T.load_history_size() == 5
app.on_key(pygame.K_ESCAPE)
app.on_key(pygame.K_ESCAPE)              # keep editing
assert app.state == "settings" and app.unsaved()
app.on_key(pygame.K_ESCAPE)
app.on_key(pygame.K_RIGHT)               # discard
app.on_key(pygame.K_RETURN)
assert app.state == "menu" and app.bindings.map == T.DEFAULT_BINDINGS
app.open_settings()
assert not app.unsaved()
app.assign("left", 0, pygame.K_f)
app.change_history_size(3)
app.settings_activate(len(T.ACTIONS) + 3)
assert T.Bindings().map["left"][0] == app.bindings.map["left"][0] == pygame.K_f and not app.unsaved()
assert T.load_history_size() == app.history_size == app.game.history_size == 8
app.assign("left", 0, pygame.K_h)
assert app.bindings.map["left"][0] == pygame.K_f     # the draft is a copy
app.close_window()                       # closing the window asks too
assert app.question
app.on_key(pygame.K_ESCAPE)
app.on_key(pygame.K_ESCAPE)
app.on_key(pygame.K_RETURN)              # save
assert app.state == "menu" and T.Bindings().map["left"][0] == pygame.K_h

# match rules too
app.state = "mode3"
app.open_rules()
app.rules_change(0, 1)
assert app.rules == T.load_rules() == T.RULE_DEFAULTS
app.on_key(pygame.K_ESCAPE)
app.on_key(pygame.K_RETURN)
assert app.state == "mode3" and app.rules["a1"] == T.load_rules()["a1"] == 1
T.update_config(keybinds=dict(T.DEFAULT_BINDINGS), settings={})

# an online pause ending while I'm being asked about unsaved settings says they weren't saved
app, match = online()
match.pause_me()
app.update(0.01)
app.open_settings(from_pause=True)
app.assign("left", 0, pygame.K_f)
app.on_key(pygame.K_ESCAPE)
match.pause_elapsed = T.NET_PAUSE_LIMIT
app.update(0.01)
assert app.state == "vs" and not app.question and app.toast.title == "Settings not saved"
assert app.bindings.map["left"] == T.DEFAULT_BINDINGS["left"]

# a record saved on a trip to the menu is still announced when the game ends
T.update_history(high_score=50, games=[])
app = T.App()
app.begin_game(new=True)
app.game.score, app.game.pieces = 900, 3
app.go_menu()
app.begin_game(new=False)
app.game.end_game()
assert app.game.new_record and T.load_high_score() == 900
app.begin_game(new=True)
app.game.end_game()
assert not app.game.new_record

# lots of tiny messages don't freeze the game, and all of them arrive in order
ours, theirs = socket.socketpair()
link = T.NetLink(ours)
link.inbuf = b"".join(b'{"t":"x","n":%d}\n' % n for n in range(40000)) + b'{"t":"x"'
began = time.time()
got = link.poll()
assert [m["n"] for m in got] == list(range(40000)) and time.time() - began < 2      # (was over 3 s)
theirs.sendall(b',"n":-1}\n')                 # the rest of a message cut in half
time.sleep(0.05)
assert [m["n"] for m in link.poll()] == [-1]
link.close()
theirs.close()

# "Keep editing" doesn't leave Settings waiting for a key
app = T.App()
app.open_settings()
app.change_history_size(1)
app.capturing = True
app.close_window()
app.on_key(pygame.K_ESCAPE)
assert app.state == "settings" and not app.question and not app.capturing

# Ctrl shortcuts in the editor's text boxes stay out of the file
C, S, A = pygame.KMOD_CTRL, pygame.KMOD_SHIFT, pygame.KMOD_ALT
for box in ("find", "search", "commit", "terminal"):
    ed = T.FakeEditor()
    ed.typing, ed.clip = True, "abc"
    ed.tab.caret = (2, 0)
    ed.tab.insert_text("one", "paste")
    ed.tab.do_undo()                             # (so undo and redo both have work)
    ed.tab.insert_text("two", "paste")
    ed.run_command({"search": "v_search", "commit": "v_git"}.get(box, box))
    before = [line for line, _ in ed.tab.buf]
    for ch in "git status":
        ed.key(ord(ch), ch, 0)
    ed.key(pygame.K_BACKSPACE, "", pygame.KMOD_CTRL)
    ed.key(pygame.K_v, "", pygame.KMOD_CTRL)
    ed.key(pygame.K_x, "", pygame.KMOD_CTRL)
    ed.key(pygame.K_DELETE, "", pygame.KMOD_CTRL)
    typed = {"find": ed.find and ed.find["q"], "search": ed.search_q, "commit": ed.commit_msg,
             "terminal": ed.term_input}[box]
    assert typed == "git abc" and [line for line, _ in ed.tab.buf] == before
    for key, mods in ((pygame.K_z, C), (pygame.K_z, C | S), (pygame.K_y, C), (pygame.K_SLASH, C),
                      (pygame.K_LEFTBRACKET, C), (pygame.K_RIGHTBRACKET, C), (pygame.K_v, C | S),
                      (pygame.K_BACKSPACE, C | S), (pygame.K_k, C | S), (pygame.K_RETURN, C),
                      (pygame.K_RETURN, C | S), (pygame.K_DELETE, 0), (pygame.K_UP, A),
                      (pygame.K_DOWN, A), (pygame.K_DOWN, A | S), (pygame.K_TAB, 0)):
        ed.key(key, "", mods)
        assert [line for line, _ in ed.tab.buf] == before, (box, pygame.key.name(key), mods)
    typed_last = ed.find["q"] if box == "find" else ed.search_q + ed.commit_msg + ed.term_input
    typed_last += "abc"                          # (the menu's Paste goes into the box)
    for command in ("undo", "cut", "paste", "comment", "moveup", "dup", "delline"):      # the menus
        ed.run_command(command)
        assert [line for line, _ in ed.tab.buf] == before, (box, command)
    ed.clip = ""
    ed.key(pygame.K_v, "", C)                    # pasting nothing changes nothing
    ed.clip = "abc"
    assert (ed.find["q"] if box == "find" else ed.search_q + ed.commit_msg + ed.term_input) == typed_last
    ed.ctx_command("paste")                      # a right-click in the file means the file
    assert [line for line, _ in ed.tab.buf] != before

# brackets that span lines, and comments, aren't errors; real mistakes still are
def errors(text):
    tab = T.EditorTab("a.py", prefill=False)
    tab.insert_text(text + "\n\n")
    return [(line, col) for line, severity, _, col in tab.problems() if severity == "error"]

for good in ("LIMITS = {\n    1: 2,\n}", "x = 1  # don't use (yet", 'y = "a"  # say "hi',
             "total = add(first,\n            second)", "x = {'a': [1,\n  2], 'b': 2}", "LIMITS = {"):
    assert not errors(good), good
for wrong, where in (("x = (1 + 2", (0, 4)), ("x = 1)", (0, 5)), ('x = "abc', (0, 4)), ("a = 1\n}", (1, 0)),
                     ("x = [1, 2  # ]", (0, 4)), ("f([1, 2)", (0, 2)), ("x = 1\ny = f(2, [3]", (1, 5))):
    assert errors(wrong) == [where], (wrong, errors(wrong))

# a file whose changes are viewed first keeps its folder
ed = T.FakeEditor()
ed.open_diff("utils.py")
assert ed.file_tab("utils.py", "src").folder == "src"

# the fake editor never mentions the game
words = repr((ed.MENUS, ed.COMMANDS)).lower()
ed.term_run("git log")
ed.term_run("pip list")
words += repr(ed.term_lines).lower()
assert not [w for w in ("boss", "tetris", "pygame", "garbage", "lock delay", "pve", "match rules") if w in words]

# Ctrl+Enter in the commit box commits
editor = T.FakeEditor()
editor.show_view("git")
editor.commit_msg = "done"
editor.key(pygame.K_RETURN, "\r", pygame.KMOD_LCTRL)
assert not editor.git and not editor.commit_msg

# editor: the cursor stays inside the file
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("one\n\ntwo\n")
tab.sel, tab.caret = ((1, 0), (3, 0)), (3, 0)
tab.move_lines(1)                        # the highlight ended on the last line
assert tab.caret == (3, 3) and tab.selected_text() == "\ntwo"
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("one\n\ntwo")
tab.sel, tab.caret = ((1, 0), (2, 3)), (2, 3)
tab.indent_lines()                       # the blank line isn't indented
assert tab.sel == ((1, 0), (2, 7)) and tab.caret == (2, 7)
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("long line\n\nabc\nabcd")
tab.sel, tab.caret = ((3, 0), (3, 4)), (2, 3)
tab.move_lines(-1)                       # a caret outside the block lands on a shorter line
assert tab.caret == (1, 0)
editor = T.FakeEditor()
editor.draw(pygame.Surface((640, 600)))
tab = editor.tab
tab.buf = tab.buf[:1]                    # cut away since the last frame, mouse still held
tab.sel, tab.caret, tab.dragging = ((0, 0), (0, 0)), (0, 0), True
editor.mouse_move((300, 400))
assert tab.caret[0] == 0
tab = T.EditorTab("a.py", prefill=False)
tab.insert_text("one\n\n    two")
editor = T.FakeEditor()
editor.tabs, editor.active = [tab], 0
tab.sel, tab.caret = ((2, 4), (2, 7)), (2, 7)
editor.open_find(True)
editor.find["r"] = ""
editor.find_replace(everything=True)
assert tab.text(2) == "    " and tab.caret == (2, 4) and tab.sel is None
# complete strings of any length aren't marked as errors, unfinished ones are
assert not T.line_problem('x = "abc" + "ab"') and not T.line_problem("x = 'abc'")
assert not errors('x = "(" + "#["')
assert "unterminated" in T.line_problem('x = "abc')[1]

# held Backspace deletes in the box I'm typing in, not in the file behind it
editor = T.FakeEditor()
editor.open_find()
editor.find["q"] = "abcdef"
before = list(editor.tab.buf)
editor.hold_delete(0.5, True, False)
editor.hold_delete(0.1, True, False)
assert len(editor.find["q"]) < 6 and editor.tab.buf == before

# a word suggestion left over from before a paste or a jump is dropped
for shortcut in (pygame.K_v, pygame.K_LEFT):
    editor = T.FakeEditor()
    editor.new_file()
    editor.typing, editor.clip = True, "xyz"
    for ch in "x pri":
        editor.key(ord(ch), ch, 0)
    assert editor.tab.popup
    editor.key(shortcut, "", pygame.KMOD_LCTRL)
    editor.key(pygame.K_RETURN, "\r", 0)
    assert "print" not in editor.tab.text(0) + editor.tab.text(1)

folder.cleanup()
print("ok")
