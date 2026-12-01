/* global THREE */

let scene = null;
let camera = null;
let renderer = null;
let clock = null;
let loader = null;
let controls = null;

let zombies = [];
let emergingZombies = [];
let dirtPatches = [];
let bullets = [];
let trees = [];
let bushes = [];
let grassBlades = [];
let bloodParticles = [];
let stars = [];
let clouds = [];
let fallingLeaves = [];

// Текстури матеріалів
let sharedWoodTex = null;
let sharedCabinWoodTex = null;
let sharedStoneTex = null;

// Колізії стін будинку, сараю та межа карти
let wallColliders = [];
let cabinDoorColliders = [];
const CABIN_POS = { x: 16, z: -14 };
const CABIN_SIZE = { halfW: 4.5, halfD: 4.5 };

// Сарай (сейв-зона) неподалік будинку
const SHED_POS = { x: -14, z: -12 };
const SHED_SIZE = { halfW: 3.1, halfD: 2.7 };
const shedDoorPos = { x: SHED_POS.x, z: SHED_POS.z + SHED_SIZE.halfD };
let shedHealAccumulator = 0;
let wasPlayerInShed = false;

// Стан дверей будинку (E + 6 сек зламу зомбі)
let cabinDoorGroup = null;
const cabinDoorClosedAngle = -Math.PI / 2.6;
const cabinDoorOpenAngle = 0.08;
let cabinDoorTargetAngle = -Math.PI / 2.6;
let cabinDoorIsOpen = false;
let cabinDoorBroken = false;
let cabinDoorBreachTimer = 0;
const CABIN_DOOR_BREAK_TIME = 6.0;
const cabinDoorPos = { x: CABIN_POS.x, z: CABIN_POS.z + CABIN_SIZE.halfD };

const MAP_LIMIT = 90;

// Бос, атаки, ключ та двері виходу
const BOSS_SPAWN_TIME = 90;
const BOSS_MAX_HP = 50;
const BOSS_RAGE_HITS = 35;

let bossSpawned = false;
let bossDefeated = false;
let bossMesh = null;
let bossState = {
    hp: BOSS_MAX_HP,
    hitsTaken: 0,
    enraged: false,
    attackTimer: 4.0,
    nextAttackIndex: 0,
    summonTimer: 7.0,
    dying: false,
    deathTimer: 0,
    jumping: false,
    jumpTimer: 0,
    crouching: false,
    crouchTimer: 0,
    jumpStart: null,
    jumpTarget: null,
    jumpHeight: 6.5,
    lastTouchTime: 0
};

let thrownRocks = [];
let warningZones = [];
let shardParticles = [];

let keyPickupMesh = null;
let hasExitKey = false;
let exitDoorGroup = null;
let exitDoorLeaf = null;
const exitDoorPos = { x: 0, z: -MAP_LIMIT + 1.4 };
let doorOpeningStarted = false;
let doorOpenTimer = 0;
let doorOpened = false;
let victoryTriggered = false;
let winRedirectInterval = null;

// Граната та Бандаж (передача на G)
let grenadeCount = 0;
let grenadePickup = null;
let grenadeRespawnTimer = 0;
let thrownGrenades = [];
let explosionParticles = [];

let bandageCount = 1;
let bandageHandModel = null;
let bandagePickups = [];
let bandageSpawnTimer = 0;

// Ліхтарик на клавішу F
let flashlight = null;
let flashlightTarget = null;
let isFlashlightOn = false;

// Налаштування сенси та яскравості
let mouseSensitivity = 1.0;
let gameBrightness = 100;

// Стан застави та меню
let introFinished = false;
let isInMenu = true;
let introTimers = [];
let topAlertTimeout = null;

let playerHealth = 5;
let kills = 0;
let gameTime = 0;
let lastShootTime = 0;
const BLASTER_COOLDOWN = 500;
const FIST_COOLDOWN = 300;
const BANDAGE_COOLDOWN = 650;

// Стадії спавну
const PHASE_DURATION = 15;
const MAX_PHASES = 5;
let currentPhase = 0;
let spawnTimer = 0;

const PHASE_CONFIG = {
    1: { interval: 6.2, count: 1, title: 'FAZA 1 / 5', subtitle: 'Powolne przebudzenie w lesie...' },
    2: { interval: 4.8, count: 1, title: 'FAZA 2 / 5', subtitle: 'Coraz wiecej cieni wychodzi spod ziemi...' },
    3: { interval: 3.6, count: 1, title: 'FAZA 3 / 5', subtitle: 'Zagrozenie rosnie z kazda sekunda!' },
    4: { interval: 2.6, count: 2, title: 'FAZA 4 / 5', subtitle: 'Horda nadciaga ze wszystkich stron!' },
    5: { interval: 12.0, count: 1, title: 'FAZA 5 / 5', subtitle: 'Cisza przed nadejściem giganta...' }
};

let redirectInterval = null;
let phaseBannerTimeout = null;
let isGameOver = false;

// --- ОНЛАЙН-КІМНАТИ (МАКС. 3 ГРАВЦІ) ТА МОДЕЛІ ГРАВЦІВ ---
const MAX_ROOM_PLAYERS = 3;
const FRIENDLY_FIRE = false;

const localPlayerId = 'player_' + Math.random().toString(36).slice(2, 8);
const remotePlayers = new Map();
let onlineState = {
    mode: 'solo',
    roomCode: '',
    roomPassword: '',
    isHost: false,
    matchStarted: true,
    players: []
};

const roomChannel =
    typeof BroadcastChannel !== 'undefined' ?
    new BroadcastChannel('forest_survival_rooms_v1') :
    null;

function getHpValue(val) {
    return typeof val === 'number' && !Number.isNaN(val) ? val : 5;
}

function loadRoomsRegistry() {
    try {
        const raw = sessionStorage.getItem('forest_online_rooms');
        return raw ? JSON.parse(raw) : [];
    } catch (err) {
        return [];
    }
}

function saveRoomsRegistry(rooms) {
    try {
        sessionStorage.setItem('forest_online_rooms', JSON.stringify(rooms));
    } catch (err) {
        // Ігноруємо помилки сховища
    }
}

function broadcastRoomEvent(payload) {
    if (roomChannel) {
        roomChannel.postMessage(payload);
    }
}

// Музика та процедурний вітер + шелестіння трави
const bgMusic = new Audio('music.mp3');
bgMusic.loop = true;
bgMusic.volume = 0.4;
let isMusicEnabled = true;

let windGainNode = null;
let windFilterNode = null;
let grassRustleGainNode = null;
let grassRustleFilterNode = null;

// Стаміна, біг та стрибок
let stamina = 100;
const maxStamina = 100;
let isRunning = false;
let staminaExhausted = false;

let verticalVelocity = 0;
let isGrounded = true;
const GRAVITY = 28.0;
const JUMP_FORCE = 9.2;
const JUMP_FORWARD_BOOST = 8.5;
const EYE_HEIGHT = 1.6;

let currentWeapon = 'blaster';
let weaponModel = null;
let fistModel = null;
let grenadeHandModel = null;
let isAnimating = false;

let audioCtx = null;

let moveForward = false;
let moveBackward = false;
let moveLeft = false;
let moveRight = false;
let shiftPressed = false;
let velocity = null;
let direction = null;

// DOM елементи
const introCutsceneEl = document.getElementById('intro-cutscene');
const introLine1El = document.getElementById('intro-line-1');
const introLine2El = document.getElementById('intro-line-2');
const introLine3El = document.getElementById('intro-line-3');
const skipIntroBtn = document.getElementById('skip-intro-btn');
const topSpawnAlertEl = document.getElementById('top-spawn-alert');
const uiEl = document.getElementById('ui');
const mainMenuEl = document.getElementById('main-menu');
const playGameBtn = document.getElementById('play-game-btn');
const backToMenuBtn = document.getElementById('back-to-menu-btn');

const healthEl = document.getElementById('health');
const grenadeCountEl = document.getElementById('grenade-count');
const bandageCountEl = document.getElementById('bandage-count');
const keyStatusEl = document.getElementById('key-status');
const flashlightStatusEl = document.getElementById('flashlight-status');
const phaseIndicatorEl = document.getElementById('phase-indicator');
const staminaBarEl = document.getElementById('stamina-bar');
const weaponEl = document.getElementById('current-weapon');
const killsEl = document.getElementById('kills');
const timerEl = document.getElementById('timer');

// Елементи онлайн-меню та лобі
const createRoomNameEl = document.getElementById('room-name-input');
const createRoomPassEl = document.getElementById('room-pass-input');
const createRoomBtn = document.getElementById('create-room-btn');
const refreshRoomsBtn = document.getElementById('refresh-rooms-btn');
const roomsListEl = document.getElementById('rooms-list');
const joinRoomPassEl = document.getElementById('join-room-pass-input');
const activeRoomPanelEl = document.getElementById('active-room-panel');
const activeRoomTitleEl = document.getElementById('active-room-title');
const roomPlayersListEl = document.getElementById('room-players-list');
const startRoomMatchBtn = document.getElementById('start-room-match-btn');
const leaveRoomBtn = document.getElementById('leave-room-btn');
const onlineStatusBadgeEl = document.getElementById('online-status-badge');

const bossHudEl = document.getElementById('boss-hud');
const bossHpTextEl = document.getElementById('boss-hp-text');
const bossHpBarEl = document.getElementById('boss-hp-bar');
const escapePromptEl = document.getElementById('escape-prompt');

const victoryScreenEl = document.getElementById('victory-screen');
const winScoreEl = document.getElementById('win-score');
const winTimeEl = document.getElementById('win-time');
const winRedirectTimerEl = document.getElementById('win-redirect-timer');

const gameOverEl = document.getElementById('game-over');
const finalScoreEl = document.getElementById('final-score');
const finalTimeEl = document.getElementById('final-time');
const redirectTimerEl = document.getElementById('redirect-timer');
const restartBtn = document.getElementById('restart-btn');
const musicToggleBtn = document.getElementById('music-toggle-btn');
const highScoresList = document.getElementById('high-scores-list');
const gameOverScores = document.getElementById('game-over-scores');

const sensSliderEl = document.getElementById('sens-slider');
const sensValueEl = document.getElementById('sens-value');
const brightnessSliderEl = document.getElementById('brightness-slider');
const brightnessValueEl = document.getElementById('brightness-value');
const resetSettingsBtn = document.getElementById('reset-settings-btn');

const phaseBannerEl = document.getElementById('phase-banner');
const phaseWarningEl = document.getElementById('phase-warning');
const phaseTitleEl = document.getElementById('phase-title');
const phaseSubtitleEl = document.getElementById('phase-subtitle');

function init() {
    if (typeof THREE === 'undefined') {
        return;
    }

    velocity = new THREE.Vector3();
    direction = new THREE.Vector3();
    bossState.jumpStart = new THREE.Vector3();
    bossState.jumpTarget = new THREE.Vector3();

    clock = new THREE.Clock();

    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x030806);
    scene.fog = new THREE.FogExp2(0x030806, 0.023);

    camera = new THREE.PerspectiveCamera(75, window.innerWidth / window.innerHeight, 0.1, 1000);

    renderer = new THREE.WebGLRenderer({ antialias: true });
    renderer.setSize(window.innerWidth, window.innerHeight);
    renderer.shadowMap.enabled = true;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.08;
    document.body.appendChild(renderer.domElement);

    createProceduralTextures();

    controls = new THREE.PointerLockControls(camera, document.body);
    scene.add(controls.getObject());
    controls.getObject().position.set(0, EYE_HEIGHT, 12);

    setupFlashlight();
    setupMenuAndSettingsUI();
    setupOnlineRoomsUI();
    setupIntroCutscene();

    controls.addEventListener('lock', function() {
        isInMenu = false;
        if (mainMenuEl) mainMenuEl.classList.add('hidden');
        if (uiEl) uiEl.classList.remove('hidden');
        if (currentPhase === 0 && !isGameOver && !victoryTriggered) {
            triggerPhase(1);
        }
    });

    controls.addEventListener('unlock', function() {
        if (!isGameOver && !victoryTriggered && playerHealth > 0 && introFinished) {
            openMainMenu();
        }
    });

    document.addEventListener('keydown', onKeyDown);
    document.addEventListener('keyup', onKeyUp);

    if (musicToggleBtn) {
        musicToggleBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            toggleMusic();
        });
    }

    loader = new THREE.GLTFLoader();

    const ambientLight = new THREE.AmbientLight(0x16291f, 0.85);
    scene.add(ambientLight);

    const moonLight = new THREE.DirectionalLight(0x7aa38b, 1.15);
    moonLight.position.set(75, 65, -80);
    scene.add(moonLight);

    const eerieRedLight = new THREE.PointLight(0x990f24, 1.45, 65);
    eerieRedLight.position.set(-35, 6, -35);
    scene.add(eerieRedLight);

    createSkyAndStars();
    createCabin();
    createShedSafeZone();
    createExitFrameAndDoor();
    spawnGrenadePickup();
    spawnInitialBandages();
    createRealisticForestAndGrass();
    createDenseWindGrass();
    createFallingLeaves();
    loadWeapons();

    window.addEventListener('resize', onWindowResize);
    window.addEventListener('click', performAction);
    if (restartBtn) {
        restartBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            returnToMainMenu();
        });
    }

    updateLeaderboards();
    animate();
}

// --- ГАРНА МОДЕЛЬ ГРАВЦЯ З АНІМАЦІЄЮ ---
function createPlayerCharacterMesh(accentHex) {
    const colorCode = typeof accentHex === 'number' ? accentHex : 0x2c6e91;
    const group = new THREE.Group();

    const suitMat = new THREE.MeshStandardMaterial({
        color: colorCode,
        roughness: 0.65,
        metalness: 0.2
    });
    const vestMat = new THREE.MeshStandardMaterial({
        color: 0x1c211e,
        roughness: 0.78,
        metalness: 0.35
    });
    const skinMat = new THREE.MeshStandardMaterial({
        color: 0xc99270,
        roughness: 0.72
    });
    const visorMat = new THREE.MeshStandardMaterial({
        color: 0x39e5ff,
        emissive: 0x0c4a5e,
        emissiveIntensity: 0.55,
        roughness: 0.2,
        metalness: 0.6
    });

    const torso = new THREE.Mesh(new THREE.BoxGeometry(0.52, 0.68, 0.28), suitMat);
    torso.position.y = 1.12;
    group.add(torso);

    const vest = new THREE.Mesh(new THREE.BoxGeometry(0.56, 0.52, 0.32), vestMat);
    vest.position.y = 1.16;
    group.add(vest);

    const headGroup = new THREE.Group();
    headGroup.position.set(0, 1.66, 0);

    const head = new THREE.Mesh(new THREE.BoxGeometry(0.32, 0.34, 0.32), skinMat);
    headGroup.add(head);

    const hair = new THREE.Mesh(
        new THREE.BoxGeometry(0.34, 0.14, 0.34),
        new THREE.MeshStandardMaterial({ color: 0x4b2e19, roughness: 0.85 })
    );
    hair.position.set(0, 0.14, -0.01);
    headGroup.add(hair);

    const visor = new THREE.Mesh(new THREE.BoxGeometry(0.3, 0.08, 0.06), visorMat);
    visor.position.set(0, 0.02, 0.16);
    headGroup.add(visor);

    group.add(headGroup);

    const leftArmPivot = new THREE.Group();
    leftArmPivot.position.set(-0.34, 1.38, 0);
    const leftArm = new THREE.Mesh(new THREE.BoxGeometry(0.14, 0.54, 0.14), suitMat);
    leftArm.position.y = -0.24;
    leftArmPivot.add(leftArm);
    group.add(leftArmPivot);

    const rightArmPivot = new THREE.Group();
    rightArmPivot.position.set(0.34, 1.38, 0);
    const rightArm = new THREE.Mesh(new THREE.BoxGeometry(0.14, 0.54, 0.14), suitMat);
    rightArm.position.y = -0.24;
    const rifle = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.1, 0.42), vestMat);
    rifle.position.set(0, -0.36, 0.16);
    rightArmPivot.add(rightArm, rifle);
    group.add(rightArmPivot);

    const leftLegPivot = new THREE.Group();
    leftLegPivot.position.set(-0.14, 0.78, 0);
    const leftLeg = new THREE.Mesh(new THREE.BoxGeometry(0.17, 0.76, 0.18), vestMat);
    leftLeg.position.y = -0.38;
    leftLegPivot.add(leftLeg);
    group.add(leftLegPivot);

    const rightLegPivot = new THREE.Group();
    rightLegPivot.position.set(0.14, 0.78, 0);
    const rightLeg = new THREE.Mesh(new THREE.BoxGeometry(0.17, 0.76, 0.18), vestMat);
    rightLeg.position.y = -0.38;
    rightLegPivot.add(rightLeg);
    group.add(rightLegPivot);

    group.userData = {
        headGroup: headGroup,
        leftArmPivot: leftArmPivot,
        rightArmPivot: rightArmPivot,
        leftLegPivot: leftLegPivot,
        rightLegPivot: rightLegPivot,
        walkPhase: 0
    };

    return group;
}

function animateCharacterLimbs(charMesh, speedFactor, delta) {
    if (!charMesh || !charMesh.userData) return;
    const ud = charMesh.userData;
    if (speedFactor > 0.05) {
        ud.walkPhase += delta * (7 + speedFactor * 6);
        const swing = Math.sin(ud.walkPhase) * Math.min(0.65, speedFactor * 0.45);
        ud.leftLegPivot.rotation.x = swing;
        ud.rightLegPivot.rotation.x = -swing;
        ud.leftArmPivot.rotation.x = -swing * 0.7;
        ud.rightArmPivot.rotation.x = -0.35 + swing * 0.4;
    } else {
        ud.leftLegPivot.rotation.x = THREE.MathUtils.lerp(ud.leftLegPivot.rotation.x, 0, delta * 10);
        ud.rightLegPivot.rotation.x = THREE.MathUtils.lerp(ud.rightLegPivot.rotation.x, 0, delta * 10);
        ud.leftArmPivot.rotation.x = THREE.MathUtils.lerp(ud.leftArmPivot.rotation.x, 0, delta * 10);
        ud.rightArmPivot.rotation.x = THREE.MathUtils.lerp(ud.rightArmPivot.rotation.x, -0.35, delta * 10);
    }
}

// --- ОНЛАЙН-МЕНЮ, КІМНАТИ (МАКС. 3 ГРАВЦІ) ТА СИНХРОНІЗАЦІЯ ---
function setupOnlineRoomsUI() {
    if (roomChannel) {
        roomChannel.onmessage = function(event) {
            const msg = event && event.data ? event.data : null;
            if (!msg || !msg.type) return;

            if (msg.type === 'rooms_updated') {
                renderRoomsList();
            } else if (msg.type === 'room_start' && msg.roomCode === onlineState.roomCode) {
                onlineState.matchStarted = true;
                startOnlineMatchSession();
            } else if (
                msg.type === 'player_sync' &&
                msg.roomCode === onlineState.roomCode &&
                msg.playerId !== localPlayerId
            ) {
                syncRemotePlayerState(msg);
            } else if (
                msg.type === 'item_drop' &&
                msg.roomCode === onlineState.roomCode &&
                msg.senderId !== localPlayerId
            ) {
                spawnDroppedWorldItem(
                    msg.itemType,
                    new THREE.Vector3(msg.x, msg.y, msg.z),
                    new THREE.Vector3(msg.vx, msg.vy, msg.vz),
                    msg.itemId
                );
            } else if (msg.type === 'item_pickup' && msg.roomCode === onlineState.roomCode) {
                removeDroppedWorldItemById(msg.itemId);
            }
        };
    }

    if (createRoomBtn) {
        createRoomBtn.addEventListener('click', function() {
            const rawTitle = createRoomNameEl ? createRoomNameEl.value.trim() : '';
            const title = rawTitle || 'Squad_' + localPlayerId.slice(-4);
            const password = createRoomPassEl ? createRoomPassEl.value.trim() : '';

            const rooms = loadRoomsRegistry();
            const roomCode = 'RM-' + Math.floor(1000 + Math.random() * 9000);
            const newRoom = {
                code: roomCode,
                title: title,
                password: password,
                maxPlayers: MAX_ROOM_PLAYERS,
                started: false,
                players: [{
                    id: localPlayerId,
                    name: 'Host (' + localPlayerId.slice(-4) + ')',
                    isHost: true,
                    hp: 5,
                    inDoor: false
                }]
            };

            rooms.unshift(newRoom);
            saveRoomsRegistry(rooms);
            broadcastRoomEvent({ type: 'rooms_updated' });

            onlineState = {
                mode: 'host',
                roomCode: roomCode,
                roomPassword: password,
                isHost: true,
                matchStarted: false,
                players: newRoom.players
            };

            updateOnlineRoomUI();
            renderRoomsList();
        });
    }

    if (refreshRoomsBtn) {
        refreshRoomsBtn.addEventListener('click', function() {
            renderRoomsList();
        });
    }

    if (startRoomMatchBtn) {
        startRoomMatchBtn.addEventListener('click', function() {
            if (!onlineState.isHost || !onlineState.roomCode) return;

            const rooms = loadRoomsRegistry();
            const room = rooms.find(function(r) {
                return r.code === onlineState.roomCode;
            });
            if (room) {
                room.started = true;
                saveRoomsRegistry(rooms);
            }

            onlineState.matchStarted = true;
            broadcastRoomEvent({ type: 'room_start', roomCode: onlineState.roomCode });
            startOnlineMatchSession();
        });
    }

    if (leaveRoomBtn) {
        leaveRoomBtn.addEventListener('click', function() {
            leaveCurrentOnlineRoom();
        });
    }

    renderRoomsList();
    updateOnlineRoomUI();
}

function renderRoomsList() {
    if (!roomsListEl) return;
    const rooms = loadRoomsRegistry();

    if (rooms.length === 0) {
        roomsListEl.innerHTML =
            '<div class="empty-rooms">Немає активних кімнат. Створіть свою (до 3 гравців).</div>';
        return;
    }

    roomsListEl.innerHTML = '';
    rooms.forEach(function(room) {
        const count = room.players && room.players.length ? room.players.length : 1;
        const isFull = count >= MAX_ROOM_PLAYERS;
        const lockIcon = room.password ? '🔒' : '🔓';

        const row = document.createElement('div');
        row.className = 'room-item';

        const info = document.createElement('div');
        info.innerHTML =
            '<strong>' +
            room.title +
            '</strong> [' +
            room.code +
            '] — ' +
            count +
            '/' +
            MAX_ROOM_PLAYERS +
            ' гравців ' +
            lockIcon;

        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'join-room-btn';
        btn.disabled = isFull;
        btn.textContent = isFull ? 'Повна (3/3)' : 'Підключитись';
        btn.addEventListener('click', function() {
            joinExistingRoom(room.code);
        });

        row.appendChild(info);
        row.appendChild(btn);
        roomsListEl.appendChild(row);
    });
}

function joinExistingRoom(roomCode) {
    const rooms = loadRoomsRegistry();
    const room = rooms.find(function(r) {
        return r.code === roomCode;
    });
    if (!room) {
        renderRoomsList();
        return;
    }

    const enteredPass = joinRoomPassEl ? joinRoomPassEl.value.trim() : '';
    if (room.password && room.password !== enteredPass) {
        window.alert('Невірний пароль кімнати!');
        return;
    }

    room.players = room.players || [];
    const existing = room.players.find(function(p) {
        return p.id === localPlayerId;
    });
    if (!existing) {
        if (room.players.length >= MAX_ROOM_PLAYERS) {
            window.alert('У кімнаті вже максимум 3 гравці!');
            return;
        }
        room.players.push({
            id: localPlayerId,
            name: 'Player_' + localPlayerId.slice(-4),
            isHost: false,
            hp: 5,
            inDoor: false
        });
    }

    saveRoomsRegistry(rooms);
    broadcastRoomEvent({ type: 'rooms_updated' });

    onlineState = {
        mode: 'guest',
        roomCode: room.code,
        roomPassword: room.password,
        isHost: false,
        matchStarted: Boolean(room.started),
        players: room.players
    };

    ensureRemotePlayerMeshes();
    updateOnlineRoomUI();
    renderRoomsList();

    if (room.started) {
        startOnlineMatchSession();
    }
}

function leaveCurrentOnlineRoom() {
    if (onlineState.roomCode) {
        const rooms = loadRoomsRegistry();
        const room = rooms.find(function(r) {
            return r.code === onlineState.roomCode;
        });
        if (room && Array.isArray(room.players)) {
            room.players = room.players.filter(function(p) {
                return p.id !== localPlayerId;
            });
            if (room.players.length === 0) {
                const idx = rooms.indexOf(room);
                if (idx >= 0) {
                    rooms.splice(idx, 1);
                }
            }
            saveRoomsRegistry(rooms);
            broadcastRoomEvent({ type: 'rooms_updated' });
        }
    }

    remotePlayers.forEach(function(rp) {
        if (rp.mesh && scene) scene.remove(rp.mesh);
    });
    remotePlayers.clear();

    onlineState = {
        mode: 'solo',
        roomCode: '',
        roomPassword: '',
        isHost: false,
        matchStarted: true,
        players: []
    };

    updateOnlineRoomUI();
    renderRoomsList();
}

function updateOnlineRoomUI() {
    const inRoom = Boolean(onlineState.roomCode);
    if (activeRoomPanelEl) {
        activeRoomPanelEl.classList.toggle('hidden', !inRoom);
    }
    if (activeRoomTitleEl && inRoom) {
        activeRoomTitleEl.textContent =
            'Кімната ' + onlineState.roomCode + ' (' + onlineState.players.length + '/' + MAX_ROOM_PLAYERS + ')';
    }
    if (roomPlayersListEl && inRoom) {
        roomPlayersListEl.innerHTML = onlineState.players
            .map(function(p) {
                const hostTag = p.isHost ? '(Хост)' : '';
                return '<li>' + p.name + ' ' + hostTag + ' — HP: ' + getHpValue(p.hp) + '/5</li>';
            })
            .join('');
    }
    if (startRoomMatchBtn) {
        startRoomMatchBtn.classList.toggle('hidden', !onlineState.isHost);
    }
    if (onlineStatusBadgeEl) {
        onlineStatusBadgeEl.textContent = inRoom ?
            onlineState.roomCode + ' (' + onlineState.players.length + '/3)' :
            'SOLO';
    }
}

function ensureRemotePlayerMeshes() {
    if (!scene) return;
    const colors = [0x2f80ed, 0x27ae60, 0x9b51e0];
    let colorIdx = 0;

    onlineState.players.forEach(function(p) {
        if (p.id === localPlayerId) return;
        if (!remotePlayers.has(p.id)) {
            const mesh = createPlayerCharacterMesh(colors[colorIdx % colors.length]);
            mesh.position.set(1.5 * (colorIdx + 1), 0, 12);
            scene.add(mesh);
            remotePlayers.set(p.id, {
                id: p.id,
                name: p.name,
                position: mesh.position.clone(),
                prevPosition: mesh.position.clone(),
                yaw: 0,
                hp: getHpValue(p.hp),
                inDoor: false,
                mesh: mesh,
                isBot: false
            });
            colorIdx++;
        }
    });
}

function startOnlineMatchSession() {
    initAudio();
    resetGameState();
    ensureRemotePlayerMeshes();
    isInMenu = false;
    if (mainMenuEl) mainMenuEl.classList.add('hidden');
    if (uiEl) uiEl.classList.remove('hidden');
    if (controls) controls.lock();
}

function syncRemotePlayerState(msg) {
    if (!scene) return;
    let rp = remotePlayers.get(msg.playerId);
    const safeY = typeof msg.y === 'number' ? msg.y : EYE_HEIGHT;
    if (!rp) {
        rp = {
            id: msg.playerId,
            name: msg.name || 'Teammate',
            position: new THREE.Vector3(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z),
            prevPosition: new THREE.Vector3(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z),
            yaw: msg.yaw || 0,
            hp: getHpValue(msg.hp),
            inDoor: Boolean(msg.inDoor),
            mesh: createPlayerCharacterMesh(0x27ae60),
            isBot: false
        };
        scene.add(rp.mesh);
        remotePlayers.set(msg.playerId, rp);
    }
    rp.prevPosition.copy(rp.position);
    rp.position.set(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z);
    rp.yaw = msg.yaw || 0;
    rp.hp = getHpValue(msg.hp);
    rp.inDoor = Boolean(msg.inDoor);
}

function updateRemotePlayers(delta) {
    if (!controls) return;
    const playerPos = controls.getObject().position;
    const distDoorLocal = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);
    const localInDoor = doorOpened && distDoorLocal < 2.8;

    if (onlineState.roomCode && controls.isLocked && !isGameOver && !victoryTriggered) {
        broadcastRoomEvent({
            type: 'player_sync',
            roomCode: onlineState.roomCode,
            playerId: localPlayerId,
            name: 'Player_' + localPlayerId.slice(-4),
            x: playerPos.x,
            y: playerPos.y,
            z: playerPos.z,
            yaw: controls.getObject().rotation.y,
            hp: playerHealth,
            inDoor: localInDoor
        });
    }

    remotePlayers.forEach(function(rp) {
        if (!rp.mesh) return;
        const movedDist = rp.mesh.position.distanceTo(rp.position);
        rp.mesh.position.lerp(rp.position, Math.min(1, delta * 12));
        rp.mesh.rotation.y = rp.yaw;

        const speedFactor = movedDist / Math.max(delta, 0.016);
        animateCharacterLimbs(rp.mesh, speedFactor, delta);

        const distDoorRemote = Math.hypot(rp.mesh.position.x - exitDoorPos.x, rp.mesh.position.z - exitDoorPos.z);
        rp.inDoor = doorOpened && distDoorRemote < 2.8;
    });
}

function getAllAlivePlayerTargets() {
    const targets = [];
    if (!controls) return targets;
    const localPos = controls.getObject().position;
    if (playerHealth > 0 && !isGameOver) {
        targets.push({
            id: localPlayerId,
            pos: localPos,
            inShed: isPlayerInShedZone(),
            isLocal: true
        });
    }

    remotePlayers.forEach(function(rp) {
        if (getHpValue(rp.hp) > 0 && rp.mesh) {
            targets.push({
                id: rp.id,
                pos: rp.mesh.position,
                inShed: isInsideShedArea(rp.mesh.position.x, rp.mesh.position.z, -0.2),
                isLocal: false
            });
        }
    });

    return targets;
}

function findNearestTargetForPoint(fromX, fromZ, allowShedFallback) {
    const targets = getAllAlivePlayerTargets();
    const activeTargets = targets.filter(function(t) {
        return !t.inShed;
    });
    let pool = activeTargets;
    if (pool.length === 0 && allowShedFallback) {
        pool = targets;
    }

    if (pool.length === 0) return null;

    let best = pool[0];
    let bestDist = Math.hypot(best.pos.x - fromX, best.pos.z - fromZ);

    for (let i = 1; i < pool.length; i++) {
        const d = Math.hypot(pool[i].pos.x - fromX, pool[i].pos.z - fromZ);
        if (d < bestDist) {
            bestDist = d;
            best = pool[i];
        }
    }
    return { target: best, distance: bestDist };
}

// --- БАНДАЖ ТА ПЕРЕДАЧА ПРЕДМЕТІВ НА КЛАВІШУ G ---
function createBandageMesh() {
    const group = new THREE.Group();
    const gauzeMat = new THREE.MeshStandardMaterial({
        color: 0xf4f1ea,
        roughness: 0.75
    });
    const redCrossMat = new THREE.MeshStandardMaterial({
        color: 0xd92638,
        roughness: 0.4
    });

    const roll = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.11, 0.18, 14), gauzeMat);
    roll.rotation.z = Math.PI / 2;
    group.add(roll);

    const stripe = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.23, 0.23), redCrossMat);
    group.add(stripe);

    return group;
}

function spawnInitialBandages() {
    if (!scene) return;
    const spots = [
        { x: CABIN_POS.x + 1.5, z: CABIN_POS.z + 1.4 },
        { x: SHED_POS.x, z: SHED_POS.z - 0.8 }
    ];
    spots.forEach(function(s) {
        spawnDroppedWorldItem('bandage', new THREE.Vector3(s.x, 0.35, s.z), new THREE.Vector3(0, 0, 0));
    });
}

function spawnDroppedWorldItem(itemType, startPos, vel, customId) {
    if (!scene) return;
    const id = customId || 'item_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6);
    const mesh = itemType === 'grenade' ? createGrenadeMesh() : createBandageMesh();
    mesh.scale.setScalar(1.35);
    mesh.position.copy(startPos);
    scene.add(mesh);

    bandagePickups.push({
        id: id,
        type: itemType,
        mesh: mesh,
        velocity: vel.clone(),
        grounded: false,
        pickupCooldown: 0.35
    });
}

function removeDroppedWorldItemById(itemId) {
    if (!scene) return;
    for (let i = bandagePickups.length - 1; i >= 0; i--) {
        if (bandagePickups[i].id === itemId) {
            scene.remove(bandagePickups[i].mesh);
            bandagePickups.splice(i, 1);
        }
    }
}

function tossCurrentItemToPartner() {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered || !camera) return;

    let itemToThrow = null;
    if (currentWeapon === 'bandage' && bandageCount > 0) {
        bandageCount--;
        itemToThrow = 'bandage';
        if (bandageCountEl) bandageCountEl.textContent = bandageCount;
        if (bandageCount === 0) equipWeapon('blaster');
        else equipWeapon('bandage');
    } else if (currentWeapon === 'grenade' && grenadeCount > 0) {
        grenadeCount--;
        itemToThrow = 'grenade';
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
        if (grenadeCount === 0) equipWeapon('blaster');
        else equipWeapon('grenade');
    } else if (bandageCount > 0) {
        bandageCount--;
        itemToThrow = 'bandage';
        if (bandageCountEl) bandageCountEl.textContent = bandageCount;
    } else if (grenadeCount > 0) {
        grenadeCount--;
        itemToThrow = 'grenade';
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
    }

    if (!itemToThrow) return;

    const playerPos = controls.getObject().position;
    const forward = new THREE.Vector3();
    camera.getWorldDirection(forward);
    forward.y = 0;
    if (forward.lengthSq() < 0.0001) forward.set(0, 0, -1);
    forward.normalize();

    const spawnPos = new THREE.Vector3(
        playerPos.x + forward.x * 1.1,
        playerPos.y - 0.35,
        playerPos.z + forward.z * 1.1
    );
    const tossVel = new THREE.Vector3(forward.x * 6.5, 4.2, forward.z * 6.5);

    const id = 'item_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6);
    spawnDroppedWorldItem(itemToThrow, spawnPos, tossVel, id);
    playSound('pickup');

    if (onlineState.roomCode) {
        broadcastRoomEvent({
            type: 'item_drop',
            roomCode: onlineState.roomCode,
            senderId: localPlayerId,
            itemId: id,
            itemType: itemToThrow,
            x: spawnPos.x,
            y: spawnPos.y,
            z: spawnPos.z,
            vx: tossVel.x,
            vy: tossVel.y,
            vz: tossVel.z
        });
    }
}

function useBandageHeal() {
    if (bandageCount <= 0) return;
    if (playerHealth >= 5) {
        showBannerAlert('ПОВНЕ ЗДОРОВʼЯ', '5 / 5 HP', 'Бандаж збережено');
        return;
    }

    bandageCount--;
    playerHealth = Math.min(5, playerHealth + 2);
    if (bandageCountEl) bandageCountEl.textContent = bandageCount;
    if (healthEl) healthEl.textContent = playerHealth + '/5';
    playSound('pickup');

    if (bandageCount === 0) {
        equipWeapon('blaster');
    } else {
        equipWeapon('bandage');
    }
}

function updateWorldPickups(delta) {
    if (!controls || !scene) return;
    bandageSpawnTimer += delta;
    if (bandageSpawnTimer >= 22 && bandagePickups.length < 4) {
        bandageSpawnTimer = 0;
        const angle = Math.random() * Math.PI * 2;
        const bx = Math.max(-MAP_LIMIT + 5, Math.min(MAP_LIMIT - 5, Math.cos(angle) * 24));
        const bz = Math.max(-MAP_LIMIT + 5, Math.min(MAP_LIMIT - 5, Math.sin(angle) * 24));
        if (!isInsideCabinArea(bx, bz, 2) && !isInsideShedArea(bx, bz, 2)) {
            spawnDroppedWorldItem('bandage', new THREE.Vector3(bx, 0.35, bz), new THREE.Vector3(0, 0, 0));
        }
    }

    const playerPos = controls.getObject().position;

    for (let i = bandagePickups.length - 1; i >= 0; i--) {
        const item = bandagePickups[i];
        if (item.pickupCooldown > 0) {
            item.pickupCooldown -= delta;
        }

        if (!item.grounded) {
            item.velocity.y -= 18.0 * delta;
            item.mesh.position.addScaledVector(item.velocity, delta);
            item.mesh.rotation.x += 5 * delta;
            item.mesh.rotation.z += 4 * delta;

            if (item.mesh.position.y <= 0.25) {
                item.mesh.position.y = 0.25;
                item.velocity.y = 0;
                item.velocity.x *= 0.2;
                item.velocity.z *= 0.2;
                item.grounded = true;
            }
        } else {
            item.mesh.rotation.y += delta * 1.8;
            item.mesh.position.y = 0.25 + Math.sin(gameTime * 3.5 + i) * 0.05;
        }

        const distPlayer = Math.hypot(playerPos.x - item.mesh.position.x, playerPos.z - item.mesh.position.z);
        if (item.pickupCooldown <= 0 && distPlayer < 1.65 && !isGameOver && playerHealth > 0) {
            if (item.type === 'bandage') {
                bandageCount++;
                if (bandageCountEl) bandageCountEl.textContent = bandageCount;
                equipWeapon('bandage');
            } else {
                grenadeCount++;
                if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
                equipWeapon('grenade');
            }
            playSound('pickup');

            if (onlineState.roomCode) {
                broadcastRoomEvent({
                    type: 'item_pickup',
                    roomCode: onlineState.roomCode,
                    itemId: item.id
                });
            }

            scene.remove(item.mesh);
            bandagePickups.splice(i, 1);
        }
    }
}

// --- САРАЙ З ЛІХТАРЯМИ ТА СЕЙВ-ЗОНОЮ ---
function isInsideShedArea(x, z, padding) {
    const pad = typeof padding === 'number' ? padding : 1.6;
    return (
        Math.abs(x - SHED_POS.x) < SHED_SIZE.halfW + pad &&
        Math.abs(z - SHED_POS.z) < SHED_SIZE.halfD + pad
    );
}

function isPlayerInShedZone() {
    if (!controls) return false;
    const p = controls.getObject().position;
    return (
        Math.abs(p.x - SHED_POS.x) < SHED_SIZE.halfW - 0.35 &&
        Math.abs(p.z - SHED_POS.z) < SHED_SIZE.halfD - 0.35
    );
}

function createShedSafeZone() {
    if (!scene) return;
    const sx = SHED_POS.x;
    const sz = SHED_POS.z;
    const hw = SHED_SIZE.halfW;
    const hd = SHED_SIZE.halfD;
    const wallH = 3.1;
    const wallT = 0.38;
    const doorW = 1.9;

    const shedWallMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x8a6443,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.05,
        roughness: 0.85
    });
    const shedTrimMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x4b321e,
        roughness: 0.9
    });
    const shedRoofMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        color: 0x3b3532,
        roughness: 0.9
    });
    const warmGlassMat = new THREE.MeshStandardMaterial({
        color: 0xffcf7d,
        emissive: 0x995212,
        emissiveIntensity: 0.75,
        roughness: 0.2
    });

    const floor = new THREE.Mesh(new THREE.BoxGeometry(hw * 2, 0.14, hd * 2), shedTrimMat);
    floor.position.set(sx, 0.07, sz);
    scene.add(floor);

    addWallWithCollider(sx, wallH / 2 + 0.1, sz - hd, hw * 2 + wallT, wallH, wallT, shedWallMat);
    addWallWithCollider(sx - hw, wallH / 2 + 0.1, sz, wallT, wallH, hd * 2, shedWallMat);
    addWallWithCollider(sx + hw, wallH / 2 + 0.1, sz, wallT, wallH, hd * 2, shedWallMat);

    const sideW = (hw * 2 - doorW) / 2;
    addWallWithCollider(sx - hw + sideW / 2, wallH / 2 + 0.1, sz + hd, sideW, wallH, wallT, shedWallMat);
    addWallWithCollider(sx + hw - sideW / 2, wallH / 2 + 0.1, sz + hd, sideW, wallH, wallT, shedWallMat);

    const lintel = new THREE.Mesh(new THREE.BoxGeometry(doorW, 0.75, wallT), shedTrimMat);
    lintel.position.set(sx, wallH + 0.1 - 0.375, sz + hd);
    scene.add(lintel);

    const roof = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.1, 0.22, hd * 2 + 1.1), shedRoofMat);
    roof.position.set(sx, wallH + 0.55, sz);
    roof.rotation.x = -0.14;
    scene.add(roof);

    for (const side of[-1, 1]) {
        const win = new THREE.Mesh(new THREE.BoxGeometry(0.95, 0.75, 0.1), warmGlassMat);
        win.position.set(sx + side * (hw + 0.14), 1.75, sz);
        win.rotation.y = side * (Math.PI / 2);
        scene.add(win);
    }

    const lampPostMat = new THREE.MeshStandardMaterial({ color: 0x262b28, metalness: 0.7, roughness: 0.35 });
    const bulbMat = new THREE.MeshBasicMaterial({ color: 0xffc670 });

    const lampConfigs = [
        { x: sx - hw - 1.2, z: sz + hd + 1.1, lightY: 3.1, intensity: 1.55, dist: 15 },
        { x: sx + hw + 1.2, z: sz + hd + 1.1, lightY: 3.1, intensity: 1.55, dist: 15 }
    ];

    for (const cfg of lampConfigs) {
        const lampGroup = new THREE.Group();
        const pole = new THREE.Mesh(new THREE.CylinderGeometry(0.06, 0.09, 3.2, 8), lampPostMat);
        pole.position.y = 1.6;
        const lantern = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.15, 0.36, 6), bulbMat);
        lantern.position.y = 3.3;
        lampGroup.add(pole, lantern);
        lampGroup.position.set(cfg.x, 0, cfg.z);
        scene.add(lampGroup);

        const pLight = new THREE.PointLight(0xffad42, cfg.intensity, cfg.dist);
        pLight.position.set(cfg.x, cfg.lightY, cfg.z);
        scene.add(pLight);
    }

    const insideLight = new THREE.PointLight(0xffb85c, 1.35, 11);
    insideLight.position.set(sx, 2.45, sz);
    scene.add(insideLight);

    if (shedDoorPos) {
        // Координата входу в сарай зафіксована
    }
}

function updateShedSafeZone(delta) {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered) return;

    const inShed = isPlayerInShedZone();

    if (inShed && !wasPlayerInShed) {
        showBannerAlert(
            'БЕЗПЕЧНА ЗОНА',
            'САРАЙ — СЕЙВ-ЗОНА',
            'Здоровʼя відновлюється, зомбі втратили інтерес!'
        );
        playSound('pickup');
    } else if (!inShed && wasPlayerInShed) {
        showBannerAlert(
            'УВАГА!',
            'ВИ ВИЙШЛИ З САРАЮ',
            'Зомбі знову помітили вас!'
        );
    }
    wasPlayerInShed = inShed;

    if (inShed && playerHealth < 5) {
        shedHealAccumulator += delta;
        if (shedHealAccumulator >= 1.5) {
            shedHealAccumulator = 0;
            playerHealth = Math.min(5, playerHealth + 1);
            if (healthEl) healthEl.textContent = playerHealth + '/5';
            playSound('pickup');
        }
    } else {
        shedHealAccumulator = 0;
    }
}

// --- ТЕМНА РАМКА ТА ДВЕРІ ВИХОДУ БІЛЯ МЕЖІ КАРТИ ---
function createExitFrameAndDoor() {
    if (!scene) return;
    const dx = exitDoorPos.x;
    const dz = exitDoorPos.z;

    exitDoorGroup = new THREE.Group();
    exitDoorGroup.position.set(dx, 0, dz);

    const darkFrameMat = new THREE.MeshStandardMaterial({
        color: 0x09080a,
        roughness: 0.7,
        metalness: 0.4
    });

    const leftPillar = new THREE.Mesh(new THREE.BoxGeometry(0.55, 4.4, 0.65), darkFrameMat);
    leftPillar.position.set(-1.55, 2.2, 0);

    const rightPillar = new THREE.Mesh(new THREE.BoxGeometry(0.55, 4.4, 0.65), darkFrameMat);
    rightPillar.position.set(1.55, 2.2, 0);

    const topArch = new THREE.Mesh(new THREE.BoxGeometry(3.65, 0.6, 0.72), darkFrameMat);
    topArch.position.set(0, 4.2, 0);

    const lockGlow = new THREE.Mesh(
        new THREE.SphereGeometry(0.14, 10, 10),
        new THREE.MeshBasicMaterial({ color: 0xff1e42 })
    );
    lockGlow.position.set(1.05, 1.65, 0.36);

    const doorLeafMat = new THREE.MeshStandardMaterial({
        color: 0x161215,
        roughness: 0.65,
        metalness: 0.35
    });
    exitDoorLeaf = new THREE.Group();
    exitDoorLeaf.position.set(-1.25, 0, 0);

    const doorSlab = new THREE.Mesh(new THREE.BoxGeometry(2.5, 3.85, 0.22), doorLeafMat);
    doorSlab.position.set(1.25, 1.925, 0);
    exitDoorLeaf.add(doorSlab);

    exitDoorGroup.add(leftPillar, rightPillar, topArch, lockGlow, exitDoorLeaf);
    exitDoorGroup.userData = { lockGlow: lockGlow };
    scene.add(exitDoorGroup);
}

// --- ГІГАНТСЬКИЙ БОС, АТАКИ, ЛЮТЬ ТА КЛЮЧ ---
function showBannerAlert(warningText, titleText, subtitleText) {
    if (!phaseBannerEl) return;
    if (phaseWarningEl) phaseWarningEl.textContent = warningText;
    if (phaseTitleEl) phaseTitleEl.textContent = titleText;
    if (phaseSubtitleEl) phaseSubtitleEl.textContent = subtitleText;

    phaseBannerEl.classList.remove('hidden', 'active');
    void phaseBannerEl.offsetWidth;
    phaseBannerEl.classList.add('active');

    if (phaseBannerTimeout) clearTimeout(phaseBannerTimeout);
    phaseBannerTimeout = setTimeout(function() {
        phaseBannerEl.classList.add('hidden');
        phaseBannerEl.classList.remove('active');
    }, 2400);
}

function spawnGiantBoss() {
    if (bossSpawned || bossDefeated || isGameOver || !controls || !scene) return;
    bossSpawned = true;
    spawnTimer = 0;

    const nearest = findNearestTargetForPoint(0, 0, true);
    const refPos = nearest ? nearest.target.pos : controls.getObject().position;
    const angle = Math.random() * Math.PI * 2;
    let bx = refPos.x + Math.sin(angle) * 20;
    let bz = refPos.z + Math.cos(angle) * 20;
    bx = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, bx));
    bz = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, bz));
    if (isInsideCabinArea(bx, bz, 4.0) || isInsideShedArea(bx, bz, 3.0)) {
        bx = 0;
        bz = 0;
    }

    const group = new THREE.Group();
    const fleshMat = new THREE.MeshStandardMaterial({ color: 0x3b593f, roughness: 0.78 });
    const armorMat = new THREE.MeshStandardMaterial({ color: 0x1e1619, roughness: 0.65, metalness: 0.35 });
    const eyeMat = new THREE.MeshBasicMaterial({ color: 0xff1e42 });

    const torso = new THREE.Mesh(new THREE.CylinderGeometry(0.95, 0.85, 2.7, 12), armorMat);
    torso.position.y = 2.05;
    group.add(torso);

    const head = new THREE.Mesh(new THREE.SphereGeometry(0.66, 16, 16), fleshMat);
    head.position.y = 3.95;
    group.add(head);

    for (const side of[-1, 1]) {
        const eye = new THREE.Mesh(new THREE.SphereGeometry(0.11, 8, 8), eyeMat);
        eye.position.set(side * 0.22, 4.02, 0.58);
        group.add(eye);

        const arm = new THREE.Mesh(new THREE.CylinderGeometry(0.24, 0.2, 2.1, 10), fleshMat);
        arm.position.set(side * 1.18, 2.35, 0.35);
        arm.rotation.x = Math.PI / 4;
        group.add(arm);

        const leg = new THREE.Mesh(new THREE.CylinderGeometry(0.28, 0.24, 1.35, 10), armorMat);
        leg.position.set(side * 0.45, 0.68, 0);
        group.add(leg);
    }

    group.position.set(bx, 0, bz);
    scene.add(group);
    bossMesh = group;

    bossState = {
        hp: BOSS_MAX_HP,
        hitsTaken: 0,
        enraged: false,
        attackTimer: 5.0,
        nextAttackIndex: 0,
        summonTimer: 7.0,
        dying: false,
        deathTimer: 0,
        jumping: false,
        jumpTimer: 0,
        crouching: false,
        crouchTimer: 0,
        jumpStart: new THREE.Vector3(),
        jumpTarget: new THREE.Vector3(),
        jumpHeight: 6.5,
        lastTouchTime: 0
    };

    if (bossHudEl) {
        bossHudEl.classList.remove('hidden');
        updateBossHud();
    }

    showTopSpawnAlert(bx, bz);
    showBannerAlert(
        'UWAGA!!!!',
        'GIGANTYCZNY ZOMBIE NADCHODZI!',
        'Pokonaj giganta (50 HP) i zdobądź klucz!'
    );
    playPhaseSound(5);
}

function updateBossHud() {
    if (bossHpTextEl) bossHpTextEl.textContent = Math.max(0, bossState.hp) + ' / ' + BOSS_MAX_HP;
    if (bossHpBarEl) {
        const pct = Math.max(0, (bossState.hp / BOSS_MAX_HP) * 100);
        bossHpBarEl.style.width = pct + '%';
    }
}

function createWarningZone(x, z, radius, duration) {
    if (!scene) return;
    const geo = new THREE.CircleGeometry(radius, 28);
    geo.rotateX(-Math.PI / 2);
    const mat = new THREE.MeshBasicMaterial({
        color: 0xff1436,
        transparent: true,
        opacity: 0.42,
        side: THREE.DoubleSide
    });
    const mesh = new THREE.Mesh(geo, mat);
    mesh.position.set(x, 0.04, z);
    scene.add(mesh);
    warningZones.push({ mesh: mesh, timer: duration, maxDuration: duration, radius: radius });
}

function launchBossBoulder(targetPos) {
    if (!bossMesh || !scene) return;
    const startPos = bossMesh.position.clone().add(new THREE.Vector3(0, 4.2, 0));
    const landingX = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, targetPos.x));
    const landingZ = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, targetPos.z));
    const landingPos = new THREE.Vector3(landingX, 0.55, landingZ);

    createWarningZone(landingX, landingZ, 3.2, 1.35);

    const rockGeo = new THREE.DodecahedronGeometry(0.95, 1);
    const rockMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        color: 0x574c45,
        roughness: 0.9
    });
    const rockMesh = new THREE.Mesh(rockGeo, rockMat);
    rockMesh.position.copy(startPos);
    scene.add(rockMesh);

    thrownRocks.push({
        mesh: rockMesh,
        start: startPos,
        target: landingPos,
        elapsed: 0,
        duration: 1.35
    });
}

function spawnShardBurst(pos) {
    if (!scene) return;
    playSound('explosion');
    const shardGeo = new THREE.TetrahedronGeometry(0.26, 0);
    const shardMat = new THREE.MeshStandardMaterial({
        color: 0x6b5b53,
        roughness: 0.7,
        metalness: 0.2
    });

    for (let i = 0; i < 24; i++) {
        const shard = new THREE.Mesh(shardGeo, shardMat);
        shard.position.set(pos.x, 0.35, pos.z);
        scene.add(shard);

        const ang = (i / 24) * Math.PI * 2 + Math.random() * 0.2;
        const speed = 0.16 + Math.random() * 0.26;
        const vel = new THREE.Vector3(
            Math.cos(ang) * speed,
            0.18 + Math.random() * 0.28,
            Math.sin(ang) * speed
        );
        shardParticles.push({ mesh: shard, velocity: vel, life: 36 });
    }
}

function summonMinionsAroundBoss() {
    if (!bossMesh || bossState.dying || !bossState.enraged || isGameOver || victoryTriggered) return;
    for (let i = 0; i < 3; i++) {
        const ang = (i / 3) * Math.PI * 2 + Math.random() * 0.5;
        const sx = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, bossMesh.position.x + Math.cos(ang) * 4.2));
        const sz = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, bossMesh.position.z + Math.sin(ang) * 4.2));
        createDiggingEffect(sx, sz);

        const behaviorData = {
            hp: 3,
            lastAttackTime: 0,
            mixer: null,
            zigzagPhase: Math.random() * Math.PI * 2,
            zigzagFreq: 2.6 + Math.random() * 2.0,
            zigzagAmp: 0.5,
            dodgeTimer: 1.0,
            dodgeDir: Math.random() > 0.5 ? 1 : -1,
            wanderAngle: Math.random() * Math.PI * 2,
            wanderTimer: 0.8
        };
        createFallbackZombie(sx, sz, behaviorData);
    }
}

function damageBoss(amount) {
    const dmg = typeof amount === 'number' ? amount : 1;
    if (!bossMesh || bossState.dying || bossDefeated) return;
    bossState.hp -= dmg;
    bossState.hitsTaken += dmg;
    updateBossHud();
    createBloodSplatter(bossMesh.position.clone().add(new THREE.Vector3(0, 1.5, 0)));

    if (!bossState.enraged && bossState.hitsTaken >= BOSS_RAGE_HITS) {
        bossState.enraged = true;
        bossState.summonTimer = 2.0;
        showBannerAlert(
            'ALARM! FURIA GIGANTA!',
            'GIGANT ROZLUTYŁ SIĘ!',
            'Co 7 sekund przyzywa wokół siebie po 3 zombie!'
        );
        playPhaseSound(5);
    }

    if (bossState.hp <= 0) {
        bossState.hp = 0;
        bossState.dying = true;
        bossState.deathTimer = 1.6;
        if (bossHudEl) bossHudEl.classList.add('hidden');
        playSound('explosion');
    }
}

function spawnExitKeyAt(pos) {
    if (!scene) return;
    if (keyPickupMesh) scene.remove(keyPickupMesh);

    const keyGroup = new THREE.Group();
    const goldMat = new THREE.MeshStandardMaterial({
        color: 0xffd13b,
        emissive: 0x7a5200,
        emissiveIntensity: 0.6,
        metalness: 0.85,
        roughness: 0.2
    });

    const ring = new THREE.Mesh(new THREE.TorusGeometry(0.24, 0.06, 10, 20), goldMat);
    ring.position.set(0, 0.22, 0);

    const shaft = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.05, 0.55, 8), goldMat);
    shaft.position.set(0, -0.18, 0);

    const tooth1 = new THREE.Mesh(new THREE.BoxGeometry(0.16, 0.07, 0.06), goldMat);
    tooth1.position.set(0.08, -0.36, 0);

    const tooth2 = new THREE.Mesh(new THREE.BoxGeometry(0.12, 0.07, 0.06), goldMat);
    tooth2.position.set(0.06, -0.24, 0);

    keyGroup.add(ring, shaft, tooth1, tooth2);
    keyGroup.position.set(pos.x, 0.9, pos.z);
    scene.add(keyGroup);
    keyPickupMesh = keyGroup;
}

function areAllPlayersInExitDoor() {
    if (!controls) return false;
    const playerPos = controls.getObject().position;
    const distLocal = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);
    const localOk = playerHealth <= 0 || distLocal < 3.0;

    if (!localOk) return false;

    for (const rp of remotePlayers.values()) {
        if (getHpValue(rp.hp) > 0 && rp.mesh) {
            const distRemote = Math.hypot(rp.mesh.position.x - exitDoorPos.x, rp.mesh.position.z - exitDoorPos.z);
            if (distRemote >= 3.0) {
                return false;
            }
        }
    }
    return true;
}

function updateBossAndEscape(delta) {
    if (!controls || !scene) return;
    const playerPos = controls.getObject().position;
    const playerInShed = isPlayerInShedZone();

    for (let i = warningZones.length - 1; i >= 0; i--) {
        const wz = warningZones[i];
        wz.timer -= delta;
        const pulse = 0.35 + 0.25 * Math.sin(gameTime * 18);
        wz.mesh.material.opacity = Math.max(0.05, pulse);
        if (wz.timer <= 0) {
            scene.remove(wz.mesh);
            warningZones.splice(i, 1);
        }
    }

    for (let i = thrownRocks.length - 1; i >= 0; i--) {
        const r = thrownRocks[i];
        r.elapsed += delta;
        const t = Math.min(r.elapsed / r.duration, 1);

        r.mesh.position.lerpVectors(r.start, r.target, t);
        r.mesh.position.y += Math.sin(t * Math.PI) * 3.8;
        r.mesh.rotation.x += 6 * delta;
        r.mesh.rotation.z += 5 * delta;

        if (t >= 1) {
            spawnShardBurst(r.target);
            const distPlayer = Math.hypot(playerPos.x - r.target.x, playerPos.z - r.target.z);
            if (!playerInShed && distPlayer <= 3.3 && !isGameOver && playerHealth > 0) {
                playerHealth = Math.max(0, playerHealth - 2);
                if (healthEl) healthEl.textContent = playerHealth + '/5';
                document.body.style.backgroundColor = '#880000';
                setTimeout(function() {
                    document.body.style.backgroundColor = '#010302';
                }, 180);
                if (playerHealth <= 0) gameOver();
            }
            scene.remove(r.mesh);
            thrownRocks.splice(i, 1);
        }
    }

    for (let i = shardParticles.length - 1; i >= 0; i--) {
        const sp = shardParticles[i];
        sp.mesh.position.add(sp.velocity);
        sp.velocity.y -= 0.015;
        sp.life--;
        if (sp.life <= 0) {
            scene.remove(sp.mesh);
            shardParticles.splice(i, 1);
        }
    }

    if (bossMesh && !bossDefeated) {
        if (bossState.dying) {
            bossState.deathTimer -= delta;
            const p = Math.max(0, bossState.deathTimer / 1.6);
            bossMesh.rotation.x = THREE.MathUtils.lerp(Math.PI / 2.2, 0, p);
            bossMesh.position.y = THREE.MathUtils.lerp(-1.4, 0, p);
            bossMesh.scale.setScalar(0.5 + 0.5 * p);

            if (bossState.deathTimer <= 0) {
                const dropPos = bossMesh.position.clone();
                dropPos.y = 0;
                scene.remove(bossMesh);
                bossMesh = null;
                bossDefeated = true;
                spawnExitKeyAt(dropPos);
                showBannerAlert(
                    'KLUCZ UPADŁ!',
                    'GIGANT POKONANY!',
                    'Візьміть ключ і зайдіть ВСІМА гравцями у двері виходу!'
                );
            }
            return;
        }

        if (bossState.enraged) {
            bossState.summonTimer -= delta;
            if (bossState.summonTimer <= 0) {
                bossState.summonTimer = 7.0;
                summonMinionsAroundBoss();
            }
        }

        const bossTargetInfo = findNearestTargetForPoint(bossMesh.position.x, bossMesh.position.z, true);
        const bossTargetPos = bossTargetInfo ? bossTargetInfo.target.pos : playerPos;

        if (bossState.crouching) {
            bossState.crouchTimer -= delta;
            bossMesh.scale.y = THREE.MathUtils.lerp(bossMesh.scale.y, 0.62, delta * 12);
            if (bossState.crouchTimer <= 0) {
                bossState.crouching = false;
                bossState.jumping = true;
                bossState.jumpTimer = 0;
                bossMesh.scale.y = 1.0;
                bossState.jumpStart.copy(bossMesh.position);
                const dirToTarget = new THREE.Vector3(
                    bossTargetPos.x - bossMesh.position.x,
                    0,
                    bossTargetPos.z - bossMesh.position.z
                );
                if (dirToTarget.length() < 0.01) dirToTarget.set(0, 0, 1);
                dirToTarget.normalize();
                const jumpDist = Math.min(
                    18,
                    Math.max(9, Math.hypot(bossTargetPos.x - bossMesh.position.x, bossTargetPos.z - bossMesh.position.z))
                );
                bossState.jumpTarget.set(
                    Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, bossMesh.position.x + dirToTarget.x * jumpDist)),
                    0,
                    Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, bossMesh.position.z + dirToTarget.z * jumpDist))
                );
            }
        } else if (bossState.jumping) {
            bossState.jumpTimer += delta;
            const jumpDuration = 1.05;
            const jt = Math.min(bossState.jumpTimer / jumpDuration, 1);
            bossMesh.position.lerpVectors(bossState.jumpStart, bossState.jumpTarget, jt);
            bossMesh.position.y = Math.sin(jt * Math.PI) * bossState.jumpHeight;

            if (jt >= 1) {
                bossState.jumping = false;
                bossMesh.position.y = 0;
                spawnShardBurst(bossMesh.position);
                const distPlayer = Math.hypot(playerPos.x - bossMesh.position.x, playerPos.z - bossMesh.position.z);
                if (!playerInShed && distPlayer <= 4.2 && !isGameOver && playerHealth > 0) {
                    playerHealth = Math.max(0, playerHealth - 2);
                    if (healthEl) healthEl.textContent = playerHealth + '/5';
                    document.body.style.backgroundColor = '#880000';
                    setTimeout(function() {
                        document.body.style.backgroundColor = '#010302';
                    }, 180);
                    if (playerHealth <= 0) gameOver();
                }
            }
        } else {
            const dx = bossTargetPos.x - bossMesh.position.x;
            const dz = bossTargetPos.z - bossMesh.position.z;
            const dist = Math.hypot(dx, dz);
            if (dist > 0.1) {
                const dir = new THREE.Vector3(dx, 0, dz).normalize();
                const walkSpeed = bossState.enraged ? 2.45 : 1.85;
                bossMesh.position.addScaledVector(dir, walkSpeed * delta);
                resolveWallCollisions(bossMesh.position, 1.1);
                bossMesh.lookAt(bossTargetPos.x, 0, bossTargetPos.z);
            }

            bossState.attackTimer -= delta;
            if (bossState.attackTimer <= 0) {
                bossState.attackTimer = 8.0;
                const attackMode = bossState.nextAttackIndex % 2;
                bossState.nextAttackIndex++;

                if (attackMode === 0) {
                    launchBossBoulder(bossTargetPos);
                } else {
                    bossState.crouching = true;
                    bossState.crouchTimer = 0.65;
                }
            }

            const distLocal = Math.hypot(playerPos.x - bossMesh.position.x, playerPos.z - bossMesh.position.z);
            if (!playerInShed && distLocal < 2.4 && !isGameOver && playerHealth > 0) {
                if (nowOrElapsed(bossState.lastTouchTime) > 1200) {
                    bossState.lastTouchTime = Date.now();
                    playerHealth = Math.max(0, playerHealth - 1);
                    if (healthEl) healthEl.textContent = playerHealth + '/5';
                    document.body.style.backgroundColor = '#550000';
                    setTimeout(function() {
                        document.body.style.backgroundColor = '#010302';
                    }, 100);
                    if (playerHealth <= 0) gameOver();
                }
            }
        }
    }

    if (keyPickupMesh && !hasExitKey) {
        keyPickupMesh.rotation.y += delta * 2.5;
        keyPickupMesh.position.y = 0.9 + Math.sin(gameTime * 4) * 0.12;

        const dKey = Math.hypot(playerPos.x - keyPickupMesh.position.x, playerPos.z - keyPickupMesh.position.z);
        if (dKey < 2.2) {
            scene.remove(keyPickupMesh);
            keyPickupMesh = null;
            hasExitKey = true;
            if (keyStatusEl) keyStatusEl.textContent = 'YES (EXIT NORTH)';
            playSound('pickup');
        }
    }

    if (exitDoorGroup && !victoryTriggered) {
        const distDoor = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);

        if (escapePromptEl) {
            if (!bossDefeated) {
                escapePromptEl.classList.add('hidden');
            } else if (!hasExitKey) {
                escapePromptEl.textContent = 'ZNAJDŹ KLUCZ PO GIGANCIE, ABY OTWORZYĆ DRZWI!';
                escapePromptEl.classList.remove('hidden');
            } else if (!doorOpened && !doorOpeningStarted) {
                escapePromptEl.textContent =
                    distDoor < 6.0 ?
                    'WŁÓŻ KLUCZ — DRZWI OTWORZĄ SIĘ ZA 2s...' :
                    'BIEGNIJ DO DRZWI PRZY GRANICY (Z KLUCZEM)!';
                escapePromptEl.classList.remove('hidden');
            } else if (doorOpeningStarted && !doorOpened) {
                escapePromptEl.textContent = 'OTWIERANIE DRZWI...';
                escapePromptEl.classList.remove('hidden');
            } else {
                escapePromptEl.textContent =
                    remotePlayers.size > 0 ?
                    'УСІ ГРАВЦІ МАЮТЬ ЗАЙТИ У ДВЕРІ ВИХОДУ!' :
                    'WEJDŹ W DRZWI, ABY UCIEKĆ!';
                escapePromptEl.classList.remove('hidden');
            }
        }

        if (hasExitKey && distDoor < 4.5 && !doorOpeningStarted && !doorOpened) {
            doorOpeningStarted = true;
            doorOpenTimer = 2.0;
            playSound('pickup');
            if (exitDoorGroup.userData.lockGlow) {
                exitDoorGroup.userData.lockGlow.material.color.setHex(0x22ff88);
            }
        }

        if (doorOpeningStarted && !doorOpened) {
            doorOpenTimer -= delta;
            const openProgress = 1 - Math.max(0, doorOpenTimer / 2.0);
            if (exitDoorLeaf) {
                exitDoorLeaf.rotation.y = -openProgress * (Math.PI * 0.52);
            }
            if (doorOpenTimer <= 0) {
                doorOpened = true;
            }
        }

        if (doorOpened && areAllPlayersInExitDoor()) {
            triggerHorrorVictory();
        }
    }
}

function nowOrElapsed(lastMs) {
    return Date.now() - (lastMs || 0);
}

function triggerHorrorVictory() {
    if (victoryTriggered) return;
    victoryTriggered = true;

    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');
    if (phaseBannerEl) phaseBannerEl.classList.add('hidden');

    if (controls) controls.unlock();
    saveScore();
    updateLeaderboards();

    if (winScoreEl) winScoreEl.textContent = kills;
    const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
    const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
    if (winTimeEl) winTimeEl.textContent = mins + ':' + secs;

    if (uiEl) uiEl.classList.add('hidden');
    if (victoryScreenEl) victoryScreenEl.classList.remove('hidden');

    let countdown = 4;
    if (winRedirectTimerEl) winRedirectTimerEl.textContent = countdown;
    if (winRedirectInterval) clearInterval(winRedirectInterval);
    winRedirectInterval = setInterval(function() {
        countdown--;
        if (winRedirectTimerEl) winRedirectTimerEl.textContent = countdown;
        if (countdown <= 0) {
            clearInterval(winRedirectInterval);
            winRedirectInterval = null;
            if (victoryScreenEl) victoryScreenEl.classList.add('hidden');
            resetGameState();
            openMainMenu();
        }
    }, 1000);
}

// --- ПРОЦЕДУРНІ ТЕКСТУРИ ---
function createProceduralTextures() {
    if (typeof THREE === 'undefined') return;

    const cabinCanvas = document.createElement('canvas');
    cabinCanvas.width = 512;
    cabinCanvas.height = 512;
    const cCtx = cabinCanvas.getContext('2d');
    cCtx.fillStyle = '#4a2c18';
    cCtx.fillRect(0, 0, 512, 512);

    for (let y = 0; y < 512; y += 32) {
        cCtx.fillStyle = y % 64 === 0 ? '#3a2111' : '#58351e';
        cCtx.fillRect(0, y, 512, 30);
        cCtx.fillStyle = '#241309';
        cCtx.fillRect(0, y + 30, 512, 2);

        for (let x = 0; x < 512; x += 6) {
            cCtx.fillStyle = Math.random() > 0.5 ? 'rgba(20,10,4,0.22)' : 'rgba(130,85,48,0.12)';
            cCtx.fillRect(x, y + 2, 3, 26);
        }
    }
    sharedCabinWoodTex = new THREE.CanvasTexture(cabinCanvas);
    sharedCabinWoodTex.wrapS = THREE.RepeatWrapping;
    sharedCabinWoodTex.wrapT = THREE.RepeatWrapping;

    const barkCanvas = document.createElement('canvas');
    barkCanvas.width = 256;
    barkCanvas.height = 256;
    const bCtx = barkCanvas.getContext('2d');
    bCtx.fillStyle = '#26170d';
    bCtx.fillRect(0, 0, 256, 256);
    for (let x = 0; x < 256; x += 5) {
        bCtx.fillStyle = x % 10 === 0 ? '#160d07' : '#362113';
        bCtx.fillRect(x, 0, 3, 256);
    }
    sharedWoodTex = new THREE.CanvasTexture(barkCanvas);
    sharedWoodTex.wrapS = THREE.RepeatWrapping;
    sharedWoodTex.wrapT = THREE.RepeatWrapping;
    sharedWoodTex.repeat.set(2, 3);

    const stoneCanvas = document.createElement('canvas');
    stoneCanvas.width = 256;
    stoneCanvas.height = 256;
    const sCtx = stoneCanvas.getContext('2d');
    sCtx.fillStyle = '#2d312f';
    sCtx.fillRect(0, 0, 256, 256);
    for (let i = 0; i < 600; i++) {
        sCtx.fillStyle = Math.random() > 0.5 ? '#3d423f' : '#1c201e';
        sCtx.fillRect(Math.random() * 256, Math.random() * 256, 6 + Math.random() * 10, 4 + Math.random() * 8);
    }
    sharedStoneTex = new THREE.CanvasTexture(stoneCanvas);
    sharedStoneTex.wrapS = THREE.RepeatWrapping;
    sharedStoneTex.wrapT = THREE.RepeatWrapping;
    sharedStoneTex.repeat.set(2, 2);
}

// --- ЗАСТАВА З ЕФЕКТАМИ ТА МЕНЮ З ВКЛАДКАМИ ---
function setupIntroCutscene() {
    if (!introCutsceneEl) {
        openMainMenu();
        return;
    }

    introCutsceneEl.addEventListener('click', function() {
        initAudio();
        if (introLine1El && !introLine1El.classList.contains('show')) {
            introLine1El.classList.add('show');
        }
    });

    if (skipIntroBtn) {
        skipIntroBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            initAudio();
            finishIntroCutscene();
        });
    }

    introTimers.push(
        setTimeout(function() {
            if (introLine1El) introLine1El.classList.add('show');
        }, 450)
    );

    introTimers.push(
        setTimeout(function() {
            if (introLine2El) introLine2El.classList.add('show');
        }, 1900)
    );

    introTimers.push(
        setTimeout(function() {
            if (introLine3El) introLine3El.classList.add('show');
        }, 3300)
    );

    introTimers.push(
        setTimeout(function() {
            finishIntroCutscene();
        }, 5600)
    );
}

function finishIntroCutscene() {
    if (introFinished) return;
    introFinished = true;
    introTimers.forEach(function(t) {
        clearTimeout(t);
    });
    introTimers = [];

    if (introCutsceneEl) {
        introCutsceneEl.classList.add('fade-out');
        setTimeout(function() {
            introCutsceneEl.classList.add('hidden');
            openMainMenu();
        }, 850);
    } else {
        openMainMenu();
    }
}

function openMainMenu() {
    isInMenu = true;
    if (uiEl) uiEl.classList.add('hidden');
    if (mainMenuEl) mainMenuEl.classList.remove('hidden');
    renderRoomsList();
    updateOnlineRoomUI();
}

function setupMenuAndSettingsUI() {
    const tabButtons = document.querySelectorAll('.tab-btn');
    const menuPages = document.querySelectorAll('.menu-page');

    tabButtons.forEach(function(btn) {
        btn.addEventListener('click', function() {
            const targetId = btn.getAttribute('data-page');
            tabButtons.forEach(function(b) {
                b.classList.remove('active');
            });
            menuPages.forEach(function(p) {
                p.classList.remove('active');
            });

            btn.classList.add('active');
            const targetPage = targetId ? document.getElementById(targetId) : null;
            if (targetPage) targetPage.classList.add('active');
        });
    });

    if (playGameBtn) {
        playGameBtn.addEventListener('click', function() {
            initAudio();
            if (isGameOver || victoryTriggered) resetGameState();
            isInMenu = false;
            if (mainMenuEl) mainMenuEl.classList.add('hidden');
            if (uiEl) uiEl.classList.remove('hidden');
            if (controls) controls.lock();
        });
    }

    if (backToMenuBtn) {
        backToMenuBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            if (controls) controls.unlock();
            openMainMenu();
        });
    }

    if (sensSliderEl && sensValueEl) {
        sensSliderEl.addEventListener('input', function() {
            mouseSensitivity = parseFloat(sensSliderEl.value);
            sensValueEl.textContent = mouseSensitivity.toFixed(2);
            if (controls) controls.pointerSpeed = mouseSensitivity;
        });
    }

    if (brightnessSliderEl && brightnessValueEl) {
        brightnessSliderEl.addEventListener('input', function() {
            gameBrightness = parseInt(brightnessSliderEl.value, 10);
            brightnessValueEl.textContent = gameBrightness + '%';
            applyBrightness();
        });
    }

    if (resetSettingsBtn) {
        resetSettingsBtn.addEventListener('click', function() {
            mouseSensitivity = 1.0;
            gameBrightness = 100;
            if (sensSliderEl) sensSliderEl.value = '1.0';
            if (sensValueEl) sensValueEl.textContent = '1.00';
            if (brightnessSliderEl) brightnessSliderEl.value = '100';
            if (brightnessValueEl) brightnessValueEl.textContent = '100%';
            if (controls) controls.pointerSpeed = 1.0;
            applyBrightness();
        });
    }
}

function applyBrightness() {
    document.body.style.filter = 'brightness(' + gameBrightness / 100 + ')';
}

// --- ЛІХТАРИК НА КЛАВІШУ F ---
function setupFlashlight() {
    if (!camera) return;
    flashlight = new THREE.SpotLight(0xd9f2e2, 0, 14.5, Math.PI / 3.4, 0.88, 1.35);
    flashlight.position.set(0, -0.05, 0);

    flashlightTarget = new THREE.Object3D();
    flashlightTarget.position.set(0, -0.35, -8);

    camera.add(flashlight);
    camera.add(flashlightTarget);
    flashlight.target = flashlightTarget;
}

function toggleFlashlight() {
    if (!flashlight) return;
    isFlashlightOn = !isFlashlightOn;
    flashlight.intensity = isFlashlightOn ? 2.4 : 0;
    if (flashlightStatusEl) {
        flashlightStatusEl.textContent = isFlashlightOn ? 'ON' : 'OFF';
    }
    playSound('click');
}

// --- ВЕРХНІЙ ЧЕРВОНИЙ ІНДИКАТОР СПАВНУ ЗОМБІ ---
function showTopSpawnAlert(spawnX, spawnZ) {
    if (!topSpawnAlertEl || !controls || !camera) return;
    const playerPos = controls.getObject().position;
    const forward = new THREE.Vector3();
    camera.getWorldDirection(forward);
    forward.y = 0;
    forward.normalize();

    const right = new THREE.Vector3().crossVectors(forward, new THREE.Vector3(0, 1, 0)).normalize();
    const toZombie = new THREE.Vector3(spawnX - playerPos.x, 0, spawnZ - playerPos.z).normalize();

    const sideDot = toZombie.dot(right);
    const percentX = Math.max(12, Math.min(88, 50 + sideDot * 38));

    topSpawnAlertEl.style.background =
        'radial-gradient(ellipse at ' +
        percentX +
        '% 0%, rgba(255, 18, 50, 0.88) 0%, rgba(155, 0, 22, 0.35) 45%, transparent 75%)';
    topSpawnAlertEl.classList.add('active');

    if (topAlertTimeout) clearTimeout(topAlertTimeout);
    topAlertTimeout = setTimeout(function() {
        topSpawnAlertEl.classList.remove('active');
    }, 1150);
}

// --- ГУСТА ТА ВЕЛИКА ТРАВА З КОЛИВАННЯМ ВІД ВІТРУ ---
function createDenseWindGrass() {
    if (!scene) return;
    const bladeGeo = new THREE.ConeGeometry(0.085, 0.95, 4);
    bladeGeo.translate(0, 0.475, 0);

    const grassMats = [
        new THREE.MeshStandardMaterial({ color: 0x133318, roughness: 0.88 }),
        new THREE.MeshStandardMaterial({ color: 0x1b421e, roughness: 0.85 }),
        new THREE.MeshStandardMaterial({ color: 0x0f2613, roughness: 0.92 })
    ];

    let clusterCenterX = 0;
    let clusterCenterZ = 0;

    for (let i = 0; i < 750; i++) {
        const isClusterCenter = i % 10 === 0;

        if (isClusterCenter) {
            clusterCenterX = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
            clusterCenterZ = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        }

        const rawX = isClusterCenter ? clusterCenterX : clusterCenterX + (Math.random() - 0.5) * 3.8;
        const rawZ = isClusterCenter ? clusterCenterZ : clusterCenterZ + (Math.random() - 0.5) * 3.8;

        const gx = Math.max(-MAP_LIMIT + 1, Math.min(MAP_LIMIT - 1, rawX));
        const gz = Math.max(-MAP_LIMIT + 1, Math.min(MAP_LIMIT - 1, rawZ));

        if (isInsideCabinArea(gx, gz, 1.4) || isInsideShedArea(gx, gz, 1.2)) continue;

        const mat = grassMats[i % grassMats.length];
        const blade = new THREE.Mesh(bladeGeo, mat);
        const scaleY = 0.75 + Math.random() * 1.15;
        blade.scale.set(0.8 + Math.random() * 0.7, scaleY, 0.8 + Math.random() * 0.7);
        blade.position.set(gx, 0, gz);
        blade.rotation.y = Math.random() * Math.PI * 2;
        scene.add(blade);

        grassBlades.push({
            mesh: blade,
            baseX: gx,
            baseZ: gz,
            phase: gx * 0.14 + gz * 0.11 + Math.random() * 1.5,
            bendAmount: 0.14 + Math.random() * 0.14
        });
    }
}

function updateWindGrass() {
    const windTime = gameTime * 2.35;
    const gust = 0.75 + 0.35 * Math.sin(gameTime * 0.85);

    for (let i = 0; i < grassBlades.length; i++) {
        const gb = grassBlades[i];
        const swayX = Math.sin(windTime + gb.phase) * gb.bendAmount * gust;
        const swayZ = Math.cos(windTime * 0.78 + gb.phase) * (gb.bendAmount * 0.65) * gust;

        gb.mesh.rotation.z = swayX;
        gb.mesh.rotation.x = swayZ;
    }
}

// --- ШЕЛЕСТІННЯ ВІТРУ ТА ТРАВИ + ПАДАЮЧЕ ЛИСТЯ ---
function createFallingLeaves() {
    if (!scene) return;
    const leafGeo = new THREE.PlaneGeometry(0.2, 0.12);
    const leafColors = [0x37521d, 0x5c3615, 0x6e2719, 0x24421b];

    for (let i = 0; i < 95; i++) {
        const mat = new THREE.MeshBasicMaterial({
            color: leafColors[i % leafColors.length],
            side: THREE.DoubleSide
        });
        const leaf = new THREE.Mesh(leafGeo, mat);
        leaf.position.set(
            (Math.random() - 0.5) * 90,
            1 + Math.random() * 14,
            (Math.random() - 0.5) * 90
        );
        scene.add(leaf);
        fallingLeaves.push({
            mesh: leaf,
            fallSpeed: 0.55 + Math.random() * 0.65,
            swayPhase: Math.random() * Math.PI * 2,
            swaySpeed: 1.4 + Math.random() * 1.6,
            spinSpeed: (Math.random() - 0.5) * 3.5
        });
    }
}

function updateFallingLeaves(delta) {
    if (!controls) return;
    const playerPos = controls.getObject().position;
    for (const lf of fallingLeaves) {
        lf.swayPhase += lf.swaySpeed * delta;
        lf.mesh.position.y -= lf.fallSpeed * delta;
        lf.mesh.position.x += (1.1 + Math.sin(lf.swayPhase) * 1.4) * delta;
        lf.mesh.position.z += Math.cos(lf.swayPhase * 0.8) * 0.9 * delta;
        lf.mesh.rotation.x += lf.spinSpeed * delta;
        lf.mesh.rotation.y += lf.spinSpeed * 0.7 * delta;

        if (lf.mesh.position.y < 0.08 || lf.mesh.position.distanceTo(playerPos) > 55) {
            lf.mesh.position.set(
                playerPos.x + (Math.random() - 0.5) * 44,
                7 + Math.random() * 9,
                playerPos.z + (Math.random() - 0.5) * 44
            );
        }
    }
}

function initWindSound() {
    if (!audioCtx || windGainNode) return;

    const bufferSize = audioCtx.sampleRate * 2;
    const noiseBuffer = audioCtx.createBuffer(1, bufferSize, audioCtx.sampleRate);
    const output = noiseBuffer.getChannelData(0);
    let lastOut = 0.0;
    for (let i = 0; i < bufferSize; i++) {
        const white = Math.random() * 2 - 1;
        output[i] = (lastOut + 0.02 * white) / 1.02;
        lastOut = output[i];
        output[i] *= 2.6;
    }

    const whiteNoise = audioCtx.createBufferSource();
    whiteNoise.buffer = noiseBuffer;
    whiteNoise.loop = true;

    windFilterNode = audioCtx.createBiquadFilter();
    windFilterNode.type = 'bandpass';
    windFilterNode.frequency.value = 340;
    windFilterNode.Q.value = 1.6;

    windGainNode = audioCtx.createGain();
    windGainNode.gain.value = isMusicEnabled ? 0.032 : 0;

    whiteNoise.connect(windFilterNode);
    windFilterNode.connect(windGainNode);
    windGainNode.connect(audioCtx.destination);
    whiteNoise.start();

    const grassNoise = audioCtx.createBufferSource();
    grassNoise.buffer = noiseBuffer;
    grassNoise.loop = true;

    grassRustleFilterNode = audioCtx.createBiquadFilter();
    grassRustleFilterNode.type = 'bandpass';
    grassRustleFilterNode.frequency.value = 1850;
    grassRustleFilterNode.Q.value = 2.2;

    grassRustleGainNode = audioCtx.createGain();
    grassRustleGainNode.gain.value = isMusicEnabled ? 0.018 : 0;

    grassNoise.connect(grassRustleFilterNode);
    grassRustleFilterNode.connect(grassRustleGainNode);
    grassRustleGainNode.connect(audioCtx.destination);
    grassNoise.start();
}

function updateWindSound() {
    if (!audioCtx || !windGainNode || !windFilterNode || !controls) return;
    if (!isMusicEnabled || isInMenu || isGameOver || victoryTriggered) {
        windGainNode.gain.setTargetAtTime(0, audioCtx.currentTime, 0.15);
        if (grassRustleGainNode) grassRustleGainNode.gain.setTargetAtTime(0, audioCtx.currentTime, 0.15);
        return;
    }
    const playerPos = controls.getObject().position;
    const insideShelter =
        isInsideCabinArea(playerPos.x, playerPos.z, -0.2) || isInsideShedArea(playerPos.x, playerPos.z, -0.2);
    const gustWave = Math.sin(gameTime * 1.35);

    const targetVol = insideShelter ? 0.01 : 0.036 + gustWave * 0.014;
    const targetFreq = insideShelter ? 180 : 320 + gustWave * 110;

    windGainNode.gain.setTargetAtTime(targetVol, audioCtx.currentTime, 0.2);
    windFilterNode.frequency.setTargetAtTime(targetFreq, audioCtx.currentTime, 0.2);

    if (grassRustleGainNode && grassRustleFilterNode) {
        const moveBoost = moveForward || moveBackward || moveLeft || moveRight ? 0.014 : 0;
        const rustleVol = insideShelter ? 0.002 : Math.max(0.004, 0.02 + gustWave * 0.011 + moveBoost);
        const rustleFreq = 1750 + gustWave * 420;
        grassRustleGainNode.gain.setTargetAtTime(rustleVol, audioCtx.currentTime, 0.14);
        grassRustleFilterNode.frequency.setTargetAtTime(rustleFreq, audioCtx.currentTime, 0.14);
    }
}

// --- ПРОКАЧАНИЙ БУДИНОК ТА ДВЕРІ З МЕХАНІКОЮ E І ЗЛАМОМ ---
function isInsideCabinArea(x, z, padding) {
    const pad = typeof padding === 'number' ? padding : 2.0;
    return (
        Math.abs(x - CABIN_POS.x) < CABIN_SIZE.halfW + pad &&
        Math.abs(z - CABIN_POS.z) < CABIN_SIZE.halfD + pad
    );
}

function addWallWithCollider(centerX, centerY, centerZ, width, height, depth, material) {
    if (!scene) return;
    const geo = new THREE.BoxGeometry(width, height, depth);
    const mesh = new THREE.Mesh(geo, material);
    mesh.position.set(centerX, centerY, centerZ);
    scene.add(mesh);

    wallColliders.push({
        minX: centerX - width / 2,
        maxX: centerX + width / 2,
        minZ: centerZ - depth / 2,
        maxZ: centerZ + depth / 2
    });
}

function createCabin() {
    if (!scene) return;
    const cx = CABIN_POS.x;
    const cz = CABIN_POS.z;
    const hw = CABIN_SIZE.halfW;
    const hd = CABIN_SIZE.halfD;
    const wallH = 3.8;
    const wallT = 0.5;
    const doorWidth = 2.3;

    const woodWallMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.06,
        roughness: 0.85,
        metalness: 0.05
    });

    const darkWoodMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x69503e,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.08,
        roughness: 0.9
    });

    const stoneMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        bumpMap: sharedStoneTex,
        bumpScale: 0.09,
        roughness: 0.92
    });

    const glassMat = new THREE.MeshStandardMaterial({
        color: 0xffb85c,
        emissive: 0x663300,
        emissiveIntensity: 0.45,
        roughness: 0.2,
        metalness: 0.1
    });

    const foundation = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 0.8, 0.35, hd * 2 + 0.8), stoneMat);
    foundation.position.set(cx, 0.15, cz);
    scene.add(foundation);

    const porch = new THREE.Mesh(new THREE.BoxGeometry(3.4, 0.22, 1.8), darkWoodMat);
    porch.position.set(cx, 0.11, cz + hd + 0.9);
    scene.add(porch);

    const floor = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 - 0.1, 0.16, hd * 2 - 0.1), woodWallMat);
    floor.position.set(cx, 0.22, cz);
    scene.add(floor);

    addWallWithCollider(cx, wallH / 2 + 0.15, cz - hd, hw * 2 + wallT, wallH, wallT, woodWallMat);
    addWallWithCollider(cx - hw, wallH / 2 + 0.15, cz, wallT, wallH, hd * 2, woodWallMat);
    addWallWithCollider(cx + hw, wallH / 2 + 0.15, cz, wallT, wallH, hd * 2, woodWallMat);

    const sideSegmentW = (hw * 2 - doorWidth) / 2;
    addWallWithCollider(cx - hw + sideSegmentW / 2, wallH / 2 + 0.15, cz + hd, sideSegmentW, wallH, wallT, woodWallMat);
    addWallWithCollider(cx + hw - sideSegmentW / 2, wallH / 2 + 0.15, cz + hd, sideSegmentW, wallH, wallT, woodWallMat);

    const headerH = 1.0;
    const header = new THREE.Mesh(new THREE.BoxGeometry(doorWidth, headerH, wallT), darkWoodMat);
    header.position.set(cx, wallH + 0.15 - headerH / 2, cz + hd);
    scene.add(header);

    const postPositions = [
        [cx - hw, cz - hd],
        [cx + hw, cz - hd],
        [cx - hw, cz + hd],
        [cx + hw, cz + hd]
    ];
    for (const posPair of postPositions) {
        const post = new THREE.Mesh(new THREE.BoxGeometry(0.62, wallH + 0.3, 0.62), darkWoodMat);
        post.position.set(posPair[0], wallH / 2 + 0.2, posPair[1]);
        scene.add(post);
    }

    const doorH = wallH - headerH;
    cabinDoorGroup = new THREE.Group();
    const doorPanel = new THREE.Mesh(new THREE.BoxGeometry(doorWidth - 0.12, doorH, 0.18), darkWoodMat);
    doorPanel.position.set((doorWidth - 0.12) / 2, 0, 0);
    cabinDoorGroup.add(doorPanel);

    const doorHandle = new THREE.Mesh(
        new THREE.SphereGeometry(0.065, 8, 8),
        new THREE.MeshStandardMaterial({ color: 0xc9a24c, metalness: 0.8, roughness: 0.25 })
    );
    doorHandle.position.set(doorWidth - 0.32, -0.1, 0.13);
    cabinDoorGroup.add(doorHandle);

    cabinDoorGroup.position.set(cx - doorWidth / 2 + 0.06, doorH / 2 + 0.15, cz + hd + 0.08);
    cabinDoorIsOpen = false;
    cabinDoorBroken = false;
    cabinDoorTargetAngle = cabinDoorClosedAngle;
    cabinDoorGroup.rotation.y = cabinDoorClosedAngle;
    scene.add(cabinDoorGroup);

    const winGroup = new THREE.Group();
    const pane = new THREE.Mesh(new THREE.BoxGeometry(1.3, 1.1, 0.08), glassMat);
    winGroup.add(pane);
    const frameTop = new THREE.Mesh(new THREE.BoxGeometry(1.46, 0.12, 0.22), darkWoodMat);
    frameTop.position.y = 0.56;
    const frameBot = new THREE.Mesh(new THREE.BoxGeometry(1.52, 0.14, 0.28), darkWoodMat);
    frameBot.position.y = -0.56;
    const frameLeft = new THREE.Mesh(new THREE.BoxGeometry(0.12, 1.2, 0.22), darkWoodMat);
    frameLeft.position.x = -0.66;
    const frameRight = new THREE.Mesh(new THREE.BoxGeometry(0.12, 1.2, 0.22), darkWoodMat);
    frameRight.position.x = 0.66;
    const crossBar = new THREE.Mesh(new THREE.BoxGeometry(1.3, 0.06, 0.14), darkWoodMat);
    winGroup.add(frameTop, frameBot, frameLeft, frameRight, crossBar);
    winGroup.position.set(cx + hw + 0.22, 2.2, cz);
    winGroup.rotation.y = Math.PI / 2;
    scene.add(winGroup);

    const roofLeft = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.5, 0.28, hd * 1.48), darkWoodMat);
    roofLeft.position.set(cx, wallH + 1.25, cz - hd * 0.45);
    roofLeft.rotation.x = Math.PI / 5.5;
    scene.add(roofLeft);

    const roofRight = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.5, 0.28, hd * 1.48), darkWoodMat);
    roofRight.position.set(cx, wallH + 1.25, cz + hd * 0.45);
    roofRight.rotation.x = -Math.PI / 5.5;
    scene.add(roofRight);

    const chimney = new THREE.Mesh(new THREE.BoxGeometry(1.0, 2.6, 1.0), stoneMat);
    chimney.position.set(cx - 2.2, wallH + 1.7, cz - 1.5);
    scene.add(chimney);

    const cabinLight = new THREE.PointLight(0xff8833, 1.65, 16);
    cabinLight.position.set(cx, 3.1, cz);
    scene.add(cabinLight);

    const lampBulb = new THREE.Mesh(
        new THREE.SphereGeometry(0.16, 10, 10),
        new THREE.MeshBasicMaterial({ color: 0xffb866 })
    );
    lampBulb.position.set(cx, 3.25, cz);
    scene.add(lampBulb);
}

function toggleCabinDoorByPlayer() {
    if (!cabinDoorGroup || cabinDoorBroken || !controls) return;
    const playerPos = controls.getObject().position;
    const distDoor = Math.hypot(playerPos.x - cabinDoorPos.x, playerPos.z - cabinDoorPos.z);
    if (distDoor > 3.6) return;

    cabinDoorIsOpen = !cabinDoorIsOpen;
    cabinDoorTargetAngle = cabinDoorIsOpen ? cabinDoorOpenAngle : cabinDoorClosedAngle;
    playSound('click');
}

function updateCabinDoor(delta) {
    cabinDoorColliders = [];

    if (!cabinDoorGroup) return;

    if (cabinDoorBroken) {
        cabinDoorGroup.rotation.z = THREE.MathUtils.lerp(cabinDoorGroup.rotation.z, -Math.PI / 2.2, delta * 9);
        cabinDoorGroup.position.y = THREE.MathUtils.lerp(cabinDoorGroup.position.y, 0.2, delta * 9);
        return;
    }

    cabinDoorGroup.rotation.y = THREE.MathUtils.lerp(cabinDoorGroup.rotation.y, cabinDoorTargetAngle, delta * 10);

    if (cabinDoorBreachTimer > 0) {
        cabinDoorGroup.rotation.z = Math.sin(gameTime * 45) * 0.035;
    } else {
        cabinDoorGroup.rotation.z = THREE.MathUtils.lerp(cabinDoorGroup.rotation.z, 0, delta * 10);
    }

    if (!cabinDoorIsOpen) {
        cabinDoorColliders.push({
            minX: CABIN_POS.x - 1.15,
            maxX: CABIN_POS.x + 1.15,
            minZ: CABIN_POS.z + CABIN_SIZE.halfD - 0.25,
            maxZ: CABIN_POS.z + CABIN_SIZE.halfD + 0.25
        });
    }
}

function resolveWallCollisions(pos, radius) {
    const allColliders = cabinDoorColliders.length > 0 ? wallColliders.concat(cabinDoorColliders) : wallColliders;
    for (const w of allColliders) {
        const closestX = Math.max(w.minX, Math.min(pos.x, w.maxX));
        const closestZ = Math.max(w.minZ, Math.min(pos.z, w.maxZ));

        const dx = pos.x - closestX;
        const dz = pos.z - closestZ;
        const distSq = dx * dx + dz * dz;

        if (distSq < radius * radius) {
            const dist = Math.sqrt(distSq);
            if (dist > 0.0001) {
                const overlap = radius - dist;
                pos.x += (dx / dist) * overlap;
                pos.z += (dz / dist) * overlap;
            } else {
                const leftPen = Math.abs(pos.x - w.minX);
                const rightPen = Math.abs(w.maxX - pos.x);
                const topPen = Math.abs(pos.z - w.minZ);
                const bottomPen = Math.abs(w.maxZ - pos.z);
                const minPen = Math.min(leftPen, rightPen, topPen, bottomPen);

                if (minPen === leftPen) pos.x = w.minX - radius;
                else if (minPen === rightPen) pos.x = w.maxX + radius;
                else if (minPen === topPen) pos.z = w.minZ - radius;
                else pos.z = w.maxZ + radius;
            }
        }
    }
}

// --- ГРАНАТА ---
function createGrenadeMesh() {
    const group = new THREE.Group();
    const metalMat = new THREE.MeshStandardMaterial({
        color: 0x456334,
        roughness: 0.45,
        metalness: 0.45
    });
    const darkSteelMat = new THREE.MeshStandardMaterial({
        color: 0x2a2e2b,
        roughness: 0.35,
        metalness: 0.8
    });

    const body = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.11, 0.24, 12), metalMat);
    group.add(body);

    for (const r of[-0.06, 0, 0.06]) {
        const rib = new THREE.Mesh(new THREE.TorusGeometry(0.115, 0.012, 6, 14), darkSteelMat);
        rib.rotation.x = Math.PI / 2;
        rib.position.y = r;
        group.add(rib);
    }

    const cap = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.06, 0.07, 10), darkSteelMat);
    cap.position.y = 0.15;
    group.add(cap);

    const pinRing = new THREE.Mesh(
        new THREE.TorusGeometry(0.035, 0.008, 6, 12),
        new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.9, roughness: 0.2 })
    );
    pinRing.position.set(0.06, 0.16, 0);
    group.add(pinRing);

    const glowRing = new THREE.Mesh(
        new THREE.TorusGeometry(0.12, 0.014, 6, 12),
        new THREE.MeshBasicMaterial({ color: 0xff2a00 })
    );
    glowRing.rotation.x = Math.PI / 2;
    glowRing.position.y = 0.03;
    group.add(glowRing);

    return group;
}

function spawnGrenadePickup() {
    if (!scene) return;
    if (grenadePickup) {
        scene.remove(grenadePickup);
        grenadePickup = null;
    }

    const crateMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x7a5230,
        roughness: 0.85
    });
    const crate = new THREE.Mesh(new THREE.BoxGeometry(0.85, 0.72, 0.85), crateMat);
    crate.position.set(CABIN_POS.x, 0.56, CABIN_POS.z - 1.8);
    scene.add(crate);

    const mesh = createGrenadeMesh();
    mesh.scale.set(1.55, 1.55, 1.55);
    mesh.position.set(CABIN_POS.x, 1.15, CABIN_POS.z - 1.8);
    scene.add(mesh);
    grenadePickup = mesh;
}

function updateGrenadePickup(delta) {
    if (!controls || !scene) return;
    if (!grenadePickup) {
        if (grenadeCount === 0 && thrownGrenades.length === 0) {
            grenadeRespawnTimer += delta;
            if (grenadeRespawnTimer >= 15) {
                grenadeRespawnTimer = 0;
                const mesh = createGrenadeMesh();
                mesh.scale.set(1.55, 1.55, 1.55);
                mesh.position.set(CABIN_POS.x, 1.15, CABIN_POS.z - 1.8);
                scene.add(mesh);
                grenadePickup = mesh;
            }
        }
        return;
    }

    grenadePickup.rotation.y += delta * 2.2;
    grenadePickup.position.y = 1.15 + Math.sin(gameTime * 3.5) * 0.08;

    const playerPos = controls.getObject().position;
    const dist = Math.hypot(playerPos.x - grenadePickup.position.x, playerPos.z - grenadePickup.position.z);

    if (dist < 1.8 && !isGameOver && playerHealth > 0) {
        scene.remove(grenadePickup);
        grenadePickup = null;
        grenadeCount++;
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
        playSound('pickup');
        equipWeapon('grenade');
    }
}

function throwGrenade() {
    if (grenadeCount <= 0 || !camera || !scene) return;

    grenadeCount--;
    if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;

    const gMesh = createGrenadeMesh();
    gMesh.position.copy(camera.position);

    const dir = new THREE.Vector3();
    camera.getWorldDirection(dir);
    const throwVel = dir.multiplyScalar(15.5);
    throwVel.y += 4.5;

    scene.add(gMesh);
    thrownGrenades.push({
        mesh: gMesh,
        velocity: throwVel,
        timer: 2.0
    });

    if (grenadeCount === 0) {
        equipWeapon('blaster');
    }
}

function detonateGrenade(pos) {
    if (!scene || !controls) return;
    playSound('explosion');

    for (let i = 0; i < 36; i++) {
        const isFire = i % 2 === 0;
        const pGeo = new THREE.SphereGeometry(isFire ? 0.18 : 0.1, 6, 6);
        const pMat = new THREE.MeshBasicMaterial({ color: isFire ? 0xff5500 : 0xffcc22 });
        const p = new THREE.Mesh(pGeo, pMat);
        p.position.copy(pos);
        p.position.y += 0.3;
        scene.add(p);

        const vel = new THREE.Vector3(
            (Math.random() - 0.5) * 0.75,
            Math.random() * 0.55 + 0.15,
            (Math.random() - 0.5) * 0.75
        );
        explosionParticles.push({ mesh: p, velocity: vel, life: 28 });
    }

    if (bossMesh && !bossState.dying) {
        const dBoss = bossMesh.position.distanceTo(pos);
        if (dBoss <= 8.0) {
            damageBoss(6);
        }
    }

    const blastRadius = 7.5;
    for (let j = zombies.length - 1; j >= 0; j--) {
        const z = zombies[j];
        const dist = z.position.distanceTo(pos);
        if (dist <= blastRadius) {
            createBloodSplatter(z.position);
            scene.remove(z);
            zombies.splice(j, 1);
            kills++;
            if (killsEl) killsEl.textContent = kills;
        }
    }

    if (FRIENDLY_FIRE) {
        const playerPos = controls.getObject().position;
        const distToPlayer = Math.hypot(playerPos.x - pos.x, playerPos.z - pos.z);
        if (!isPlayerInShedZone() && distToPlayer < 6.5 && !isGameOver && playerHealth > 0) {
            const selfDamage = distToPlayer < 3.2 ? 3 : 2;
            playerHealth = Math.max(0, playerHealth - selfDamage);
            if (healthEl) healthEl.textContent = playerHealth + '/5';
            if (playerHealth <= 0) gameOver();
        }
    }
}

function updateThrownGrenades(delta) {
    if (!scene) return;
    for (let i = thrownGrenades.length - 1; i >= 0; i--) {
        const g = thrownGrenades[i];
        g.timer -= delta;

        g.velocity.y -= 24.0 * delta;
        g.mesh.position.addScaledVector(g.velocity, delta);
        g.mesh.rotation.x += 10 * delta;
        g.mesh.rotation.z += 8 * delta;

        if (g.mesh.position.y < 0.15) {
            g.mesh.position.y = 0.15;
            g.velocity.y = -g.velocity.y * 0.35;
            g.velocity.x *= 0.65;
            g.velocity.z *= 0.65;
        }

        for (const w of wallColliders) {
            if (
                g.mesh.position.x > w.minX - 0.15 &&
                g.mesh.position.x < w.maxX + 0.15 &&
                g.mesh.position.z > w.minZ - 0.15 &&
                g.mesh.position.z < w.maxZ + 0.15
            ) {
                g.velocity.x = -g.velocity.x * 0.5;
                g.velocity.z = -g.velocity.z * 0.5;
            }
        }

        if (g.timer <= 0) {
            detonateGrenade(g.mesh.position.clone());
            scene.remove(g.mesh);
            thrownGrenades.splice(i, 1);
        }
    }

    for (let i = explosionParticles.length - 1; i >= 0; i--) {
        const ep = explosionParticles[i];
        ep.mesh.position.add(ep.velocity);
        ep.velocity.y -= 0.015;
        ep.life--;
        if (ep.life <= 0) {
            scene.remove(ep.mesh);
            explosionParticles.splice(i, 1);
        }
    }
}

function triggerPhase(phaseNum) {
    if (isGameOver || playerHealth <= 0 || bossSpawned) return;
    currentPhase = Math.min(phaseNum, MAX_PHASES);
    if (phaseIndicatorEl) {
        phaseIndicatorEl.textContent = currentPhase + ' / ' + MAX_PHASES;
    }

    const cfg = PHASE_CONFIG[currentPhase];
    if (cfg) {
        showBannerAlert('UWAGA!!!!', cfg.title, cfg.subtitle);
    }

    playPhaseSound(currentPhase);
    spawnTimer = 0;
}

function playPhaseSound(phaseNum) {
    if (!audioCtx || !isMusicEnabled) return;
    const now = audioCtx.currentTime;
    const osc = audioCtx.createOscillator();
    const gain = audioCtx.createGain();

    osc.type = 'triangle';
    const baseFreq = 190 + phaseNum * 35;
    osc.frequency.setValueAtTime(baseFreq, now);
    osc.frequency.exponentialRampToValueAtTime(baseFreq * 1.25, now + 0.16);

    gain.gain.setValueAtTime(0.001, now);
    gain.gain.linearRampToValueAtTime(0.045, now + 0.02);
    gain.gain.exponentialRampToValueAtTime(0.0008, now + 0.18);

    osc.connect(gain);
    gain.connect(audioCtx.destination);
    osc.start(now);
    osc.stop(now + 0.19);
}

function toggleMusic() {
    isMusicEnabled = !isMusicEnabled;
    if (isMusicEnabled) {
        if (musicToggleBtn) musicToggleBtn.textContent = '🔊 MUSIC: ON (M)';
        bgMusic.play().catch(function() {});
    } else {
        if (musicToggleBtn) musicToggleBtn.textContent = '🔇 MUSIC: OFF (M)';
        bgMusic.pause();
    }
    updateWindSound();
}

function initAudio() {
    if (isMusicEnabled) {
        bgMusic.play().catch(function() {});
    }
    if (!audioCtx) {
        const AudioContextClass = window.AudioContext || window.webkitAudioContext;
        if (AudioContextClass) {
            audioCtx = new AudioContextClass();
            const osc = audioCtx.createOscillator();
            const gain = audioCtx.createGain();
            osc.type = 'sine';
            osc.frequency.setValueAtTime(55, audioCtx.currentTime);
            gain.gain.setValueAtTime(0.05, audioCtx.currentTime);
            osc.connect(gain);
            gain.connect(audioCtx.destination);
            osc.start();
        }
    }
    initWindSound();
}

function playSound(type) {
    if (!audioCtx) return;
    const osc = audioCtx.createOscillator();
    const gain = audioCtx.createGain();
    osc.connect(gain);
    gain.connect(audioCtx.destination);

    if (type === 'laser') {
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(600, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(100, audioCtx.currentTime + 0.15);
        gain.gain.setValueAtTime(0.1, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.15);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.15);
    } else if (type === 'punch') {
        osc.type = 'square';
        osc.frequency.setValueAtTime(150, audioCtx.currentTime);
        osc.frequency.linearRampToValueAtTime(40, audioCtx.currentTime + 0.1);
        gain.gain.setValueAtTime(0.15, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.1);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.1);
    } else if (type === 'hit') {
        osc.type = 'triangle';
        osc.frequency.setValueAtTime(300, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(80, audioCtx.currentTime + 0.08);
        gain.gain.setValueAtTime(0.15, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.08);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.08);
    } else if (type === 'pickup') {
        osc.type = 'sine';
        osc.frequency.setValueAtTime(420, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(760, audioCtx.currentTime + 0.12);
        gain.gain.setValueAtTime(0.12, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.12);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.12);
    } else if (type === 'explosion') {
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(120, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(22, audioCtx.currentTime + 0.45);
        gain.gain.setValueAtTime(0.28, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.45);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.45);
    } else if (type === 'click') {
        osc.type = 'sine';
        osc.frequency.setValueAtTime(880, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(520, audioCtx.currentTime + 0.04);
        gain.gain.setValueAtTime(0.06, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.04);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.04);
    }
}

function createSkyAndStars() {
    if (!scene) return;
    const skyCanvas = document.createElement('canvas');
    skyCanvas.width = 512;
    skyCanvas.height = 512;
    const sCtx = skyCanvas.getContext('2d');
    const grad = sCtx.createLinearGradient(0, 0, 0, 512);
    grad.addColorStop(0.0, '#010305');
    grad.addColorStop(0.5, '#050d0b');
    grad.addColorStop(0.82, '#0a1814');
    grad.addColorStop(1.0, '#14080c');
    sCtx.fillStyle = grad;
    sCtx.fillRect(0, 0, 512, 512);

    const skyTex = new THREE.CanvasTexture(skyCanvas);
    const skyGeo = new THREE.SphereGeometry(650, 32, 20);
    const skyMat = new THREE.MeshBasicMaterial({ map: skyTex, side: THREE.BackSide, fog: false });
    const sky = new THREE.Mesh(skyGeo, skyMat);
    scene.add(sky);

    const moonGeo = new THREE.SphereGeometry(22, 24, 24);
    const moonMat = new THREE.MeshBasicMaterial({ color: 0xc5d9cd, fog: false });
    const moon = new THREE.Mesh(moonGeo, moonMat);
    moon.position.set(170, 145, -240);
    scene.add(moon);

    const haloGeo = new THREE.SphereGeometry(34, 24, 24);
    const haloMat = new THREE.MeshBasicMaterial({
        color: 0x4c7a64,
        transparent: true,
        opacity: 0.14,
        fog: false
    });
    const halo = new THREE.Mesh(haloGeo, haloMat);
    halo.position.copy(moon.position);
    scene.add(halo);

    const starGeo = new THREE.BufferGeometry();
    const starCount = 550;
    const starPositions = [];
    for (let i = 0; i < starCount; i++) {
        starPositions.push(
            (Math.random() - 0.5) * 950,
            Math.random() * 420 + 60,
            (Math.random() - 0.5) * 950
        );
    }
    starGeo.setAttribute('position', new THREE.Float32BufferAttribute(starPositions, 3));
    const starMat = new THREE.PointsMaterial({
        color: 0xc4dec9,
        size: 2.0,
        transparent: true,
        opacity: 0.45,
        fog: false
    });
    const starField = new THREE.Points(starGeo, starMat);
    scene.add(starField);
    stars.push({ mesh: starField, mat: starMat });

    const cloudMat = new THREE.MeshBasicMaterial({
        color: 0x0c1814,
        transparent: true,
        opacity: 0.32,
        fog: false
    });
    for (let c = 0; c < 18; c++) {
        const cloudGroup = new THREE.Group();
        for (let p = 0; p < 3; p++) {
            const puff = new THREE.Mesh(new THREE.DodecahedronGeometry(14 + Math.random() * 10, 1), cloudMat);
            puff.position.set((p - 1) * 14, (Math.random() - 0.5) * 3, (Math.random() - 0.5) * 8);
            puff.scale.y = 0.35;
            cloudGroup.add(puff);
        }
        cloudGroup.position.set(
            (Math.random() - 0.5) * 420,
            95 + Math.random() * 45,
            (Math.random() - 0.5) * 420
        );
        scene.add(cloudGroup);
        clouds.push({ mesh: cloudGroup, speed: 0.8 + Math.random() * 1.2 });
    }
}

function createTreeMesh(x, z, trunkMat, leavesMat1, leavesMat2, isBorder) {
    if (!scene) return;
    const tree = new THREE.Group();
    const scaleMod = isBorder ? 1.35 : 1.0;
    const trunkHeight = (5.2 + Math.random() * 2.2) * scaleMod;
    const trunkRadius = isBorder ? 0.85 : 0.55;

    const trunkGeo = new THREE.CylinderGeometry(trunkRadius * 0.58, trunkRadius * 1.15, trunkHeight, 10);
    const trunk = new THREE.Mesh(trunkGeo, trunkMat);
    trunk.position.y = trunkHeight / 2;
    trunk.rotation.z = (Math.random() - 0.5) * 0.05;
    tree.add(trunk);

    for (let r = 0; r < 4; r++) {
        const rootAng = (r / 4) * Math.PI * 2 + Math.random() * 0.4;
        const root = new THREE.Mesh(
            new THREE.CylinderGeometry(trunkRadius * 0.2, trunkRadius * 0.42, 1.35 * scaleMod, 6),
            trunkMat
        );
        root.position.set(
            Math.cos(rootAng) * trunkRadius * 0.7,
            0.35 * scaleMod,
            Math.sin(rootAng) * trunkRadius * 0.7
        );
        root.rotation.z = Math.cos(rootAng) * 0.45;
        root.rotation.x = -Math.sin(rootAng) * 0.45;
        tree.add(root);
    }

    const levels = isBorder ? 5 : 4;
    for (let l = 0; l < levels; l++) {
        const radius = (3.3 - l * 0.55) * scaleMod * (0.85 + Math.random() * 0.3);
        const height = 2.5 * scaleMod;
        const mat = l % 2 === 0 ? leavesMat1 : leavesMat2;
        const leaves = new THREE.Mesh(new THREE.ConeGeometry(radius, height, 10), mat);
        leaves.position.y = trunkHeight - 1.5 + l * (1.22 * scaleMod);
        leaves.rotation.y = Math.random() * Math.PI;
        tree.add(leaves);
    }

    tree.position.set(x, 0, z);
    tree.userData = { hitboxRadius: isBorder ? 1.4 : 0.85 };
    scene.add(tree);
    trees.push(tree);
}

function createRealisticForestAndGrass() {
    if (!scene) return;
    const canvas = document.createElement('canvas');
    canvas.width = 1024;
    canvas.height = 1024;
    const ctx = canvas.getContext('2d');

    ctx.fillStyle = '#09180e';
    ctx.fillRect(0, 0, 1024, 1024);

    for (let i = 0; i < 62000; i++) {
        ctx.fillStyle = Math.random() > 0.35 ? '#102918' : '#183b22';
        ctx.fillRect(Math.random() * 1024, Math.random() * 1024, 2, 10);
    }

    ctx.strokeStyle = 'rgba(42, 28, 17, 0.55)';
    ctx.lineWidth = 42;
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(512, 565);
    ctx.quadraticCurveTo(560, 480, 584, 450);
    ctx.stroke();

    const leafColors = ['#2e1d0f', '#3d2511', '#1c2b12', '#471712'];
    for (let i = 0; i < 2400; i++) {
        ctx.fillStyle = leafColors[Math.floor(Math.random() * leafColors.length)];
        ctx.beginPath();
        ctx.ellipse(
            Math.random() * 1024,
            Math.random() * 1024,
            4 + Math.random() * 3,
            2,
            Math.random() * Math.PI,
            0,
            Math.PI * 2
        );
        ctx.fill();
    }

    const grassTexture = new THREE.CanvasTexture(canvas);
    grassTexture.wrapS = THREE.RepeatWrapping;
    grassTexture.wrapT = THREE.RepeatWrapping;
    grassTexture.repeat.set(52, 52);

    const groundGeo = new THREE.PlaneGeometry(230, 230);
    const groundMat = new THREE.MeshStandardMaterial({
        map: grassTexture,
        bumpMap: grassTexture,
        bumpScale: 0.15,
        roughness: 0.92
    });
    const ground = new THREE.Mesh(groundGeo, groundMat);
    ground.rotation.x = -Math.PI / 2;
    scene.add(ground);

    const trunkMat = new THREE.MeshStandardMaterial({
        map: sharedWoodTex,
        bumpMap: sharedWoodTex,
        bumpScale: 0.08,
        roughness: 0.95
    });
    const leavesMat1 = new THREE.MeshStandardMaterial({ color: 0x091d0d, roughness: 0.86 });
    const leavesMat2 = new THREE.MeshStandardMaterial({ color: 0x102914, roughness: 0.86 });
    const borderLeavesMat = new THREE.MeshStandardMaterial({ color: 0x051108, roughness: 0.94 });

    for (let i = 0; i < 130; i++) {
        const x = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 12);
        const z = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 12);
        if (Math.abs(x) < 7 && Math.abs(z) < 7) continue;
        if (isInsideCabinArea(x, z, 3.5)) continue;
        if (isInsideShedArea(x, z, 3.2)) continue;
        if (Math.hypot(x - exitDoorPos.x, z - exitDoorPos.z) < 4.0) continue;

        createTreeMesh(x, z, trunkMat, leavesMat1, leavesMat2, false);
    }

    const borderStep = 2.6;
    for (let pos = -MAP_LIMIT - 6; pos <= MAP_LIMIT + 6; pos += borderStep) {
        for (let layer = 0; layer < 2; layer++) {
            const offset = layer * 3.2;
            if (Math.abs(pos - exitDoorPos.x) > 2.4) {
                createTreeMesh(pos + (Math.random() - 0.5), -MAP_LIMIT - 2 - offset, trunkMat, borderLeavesMat, leavesMat1, true);
            }
            createTreeMesh(pos + (Math.random() - 0.5), MAP_LIMIT + 2 + offset, trunkMat, borderLeavesMat, leavesMat1, true);
            createTreeMesh(-MAP_LIMIT - 2 - offset, pos + (Math.random() - 0.5), trunkMat, borderLeavesMat, leavesMat1, true);
            createTreeMesh(MAP_LIMIT + 2 + offset, pos + (Math.random() - 0.5), trunkMat, borderLeavesMat, leavesMat1, true);
        }
    }

    const lampPostMat = new THREE.MeshStandardMaterial({ color: 0x1e2421, metalness: 0.7, roughness: 0.4 });
    const lanternBulbMat = new THREE.MeshBasicMaterial({ color: 0xffb35c });
    const postCoords = [
        [CABIN_POS.x - 4.2, CABIN_POS.z + 5.6],
        [CABIN_POS.x + 4.2, CABIN_POS.z + 5.6],
        [0, 4]
    ];
    for (const coord of postCoords) {
        const lx = coord[0];
        const lz = coord[1];
        const postGroup = new THREE.Group();
        const pole = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.12, 3.6, 8), lampPostMat);
        pole.position.y = 1.8;
        const head = new THREE.Mesh(new THREE.CylinderGeometry(0.24, 0.16, 0.42, 6), lanternBulbMat);
        head.position.y = 3.75;
        postGroup.add(pole, head);
        postGroup.position.set(lx, 0, lz);
        scene.add(postGroup);

        const pLight = new THREE.PointLight(0xff9b3d, 0.9, 12);
        pLight.position.set(lx, 3.6, lz);
        scene.add(pLight);
    }

    const bushMat = new THREE.MeshStandardMaterial({ color: 0x0f2412, roughness: 0.92 });
    for (let i = 0; i < 65; i++) {
        const bx = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 10);
        const bz = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 10);
        if (Math.abs(bx) < 6 && Math.abs(bz) < 6) continue;
        if (isInsideCabinArea(bx, bz, 2.5) || isInsideShedArea(bx, bz, 2.2)) continue;

        const bushGroup = new THREE.Group();
        for (let b = 0; b < 3; b++) {
            const sphere = new THREE.Mesh(new THREE.SphereGeometry(0.7 + Math.random() * 0.5, 8, 8), bushMat);
            sphere.position.set((Math.random() - 0.5) * 0.6, 0.3 + b * 0.25, (Math.random() - 0.5) * 0.6);
            bushGroup.add(sphere);
        }
        bushGroup.position.set(bx, 0, bz);
        scene.add(bushGroup);
        bushes.push(bushGroup);
    }

    const rockMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        bumpMap: sharedStoneTex,
        bumpScale: 0.08,
        roughness: 0.95
    });
    const logMat = new THREE.MeshStandardMaterial({
        map: sharedWoodTex,
        bumpMap: sharedWoodTex,
        bumpScale: 0.07,
        roughness: 0.95
    });

    for (let i = 0; i < 45; i++) {
        const rx = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        const rz = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        if (Math.hypot(rx, rz) < 6 || isInsideCabinArea(rx, rz, 2.0) || isInsideShedArea(rx, rz, 2.0)) continue;

        const rock = new THREE.Mesh(
            new THREE.DodecahedronGeometry(0.35 + Math.random() * 0.65, 1),
            rockMat
        );
        rock.position.set(rx, 0.2, rz);
        rock.rotation.set(Math.random(), Math.random(), Math.random());
        scene.add(rock);
    }

    for (let i = 0; i < 18; i++) {
        const lx = (Math.random() - 0.5) * (MAP_LIMIT * 1.8);
        const lz = (Math.random() - 0.5) * (MAP_LIMIT * 1.8);
        if (Math.hypot(lx, lz) < 8 || isInsideCabinArea(lx, lz, 3.0) || isInsideShedArea(lx, lz, 2.5)) continue;

        const log = new THREE.Mesh(new THREE.CylinderGeometry(0.26, 0.32, 3.2, 8), logMat);
        log.rotation.z = Math.PI / 2;
        log.rotation.y = Math.random() * Math.PI;
        log.position.set(lx, 0.24, lz);
        scene.add(log);
    }
}

function loadWeapons() {
    if (!camera || !scene) return;

    if (loader && typeof loader.load === 'function') {
        loader.load(
            'blaster.glb',
            function(gltf) {
                weaponModel = gltf.scene;
                weaponModel.scale.set(0.12, 0.12, 0.12);
                weaponModel.position.set(0.2, -0.18, -0.35);
                weaponModel.rotation.y = Math.PI;
                camera.add(weaponModel);
                scene.add(camera);
            },
            undefined,
            function() {
                const blasterGroup = new THREE.Group();
                const chassisMat = new THREE.MeshStandardMaterial({ color: 0x232926, metalness: 0.75, roughness: 0.3 });
                const coreMat = new THREE.MeshBasicMaterial({ color: 0x00ff77 });

                const body = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.09, 0.28), chassisMat);
                const barrel = new THREE.Mesh(new THREE.CylinderGeometry(0.022, 0.028, 0.16, 10), chassisMat);
                barrel.rotation.x = Math.PI / 2;
                barrel.position.set(0, 0.015, -0.18);
                const sight = new THREE.Mesh(new THREE.BoxGeometry(0.03, 0.02, 0.12), coreMat);
                sight.position.set(0, 0.055, -0.02);

                blasterGroup.add(body, barrel, sight);
                blasterGroup.position.set(0.2, -0.16, -0.32);
                weaponModel = blasterGroup;
                camera.add(weaponModel);
                scene.add(camera);
            }
        );
    }

    const fistGroup = new THREE.Group();
    const skinMat = new THREE.MeshStandardMaterial({ color: 0xc48b69, roughness: 0.75 });
    const knuckle = new THREE.Mesh(new THREE.BoxGeometry(0.11, 0.11, 0.13), skinMat);
    const forearm = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.055, 0.16, 8), skinMat);
    forearm.rotation.x = Math.PI / 2;
    forearm.position.set(0, -0.01, 0.11);
    fistGroup.add(knuckle, forearm);
    fistGroup.position.set(0.2, -0.24, -0.3);
    fistGroup.visible = false;
    fistModel = fistGroup;
    camera.add(fistModel);

    grenadeHandModel = createGrenadeMesh();
    grenadeHandModel.scale.set(0.85, 0.85, 0.85);
    grenadeHandModel.position.set(0.22, -0.22, -0.35);
    grenadeHandModel.visible = false;
    camera.add(grenadeHandModel);

    bandageHandModel = createBandageMesh();
    bandageHandModel.scale.set(1.1, 1.1, 1.1);
    bandageHandModel.position.set(0.22, -0.22, -0.34);
    bandageHandModel.visible = false;
    camera.add(bandageHandModel);
}

function equipWeapon(type) {
    if (type === 'grenade' && grenadeCount <= 0) return;
    if (type === 'bandage' && bandageCount <= 0) return;
    currentWeapon = type;

    if (weaponModel) weaponModel.visible = type === 'blaster';
    if (fistModel) fistModel.visible = type === 'fists';
    if (grenadeHandModel) grenadeHandModel.visible = type === 'grenade';
    if (bandageHandModel) bandageHandModel.visible = type === 'bandage';

    if (weaponEl) {
        if (type === 'blaster') weaponEl.textContent = 'BLASTER (1)';
        else if (type === 'fists') weaponEl.textContent = 'FISTS (2)';
        else if (type === 'grenade') weaponEl.textContent = 'GRENADE (' + grenadeCount + ') [3]';
        else if (type === 'bandage') weaponEl.textContent = 'BANDAGE (' + bandageCount + ') [4]';
    }
}

function onKeyDown(event) {
    switch (event.code) {
        case 'KeyW':
            moveForward = true;
            break;
        case 'KeyS':
            moveBackward = true;
            break;
        case 'KeyA':
            moveLeft = true;
            break;
        case 'KeyD':
            moveRight = true;
            break;
        case 'KeyE':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) toggleCabinDoorByPlayer();
            break;
        case 'KeyF':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) toggleFlashlight();
            break;
        case 'KeyG':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) tossCurrentItemToPartner();
            break;
        case 'KeyM':
            toggleMusic();
            break;
        case 'Space':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered && isGrounded) {
                verticalVelocity = JUMP_FORCE;
                isGrounded = false;
                if (moveForward) {
                    velocity.z -= JUMP_FORWARD_BOOST;
                }
            }
            break;
        case 'ShiftLeft':
        case 'ShiftRight':
            if (!staminaExhausted) shiftPressed = true;
            break;
        case 'Digit1':
            equipWeapon('blaster');
            break;
        case 'Digit2':
            equipWeapon('fists');
            break;
        case 'Digit3':
            equipWeapon('grenade');
            break;
        case 'Digit4':
            equipWeapon('bandage');
            break;
    }
}

function onKeyUp(event) {
    switch (event.code) {
        case 'KeyW':
            moveForward = false;
            break;
        case 'KeyS':
            moveBackward = false;
            break;
        case 'KeyA':
            moveLeft = false;
            break;
        case 'KeyD':
            moveRight = false;
            break;
        case 'ShiftLeft':
        case 'ShiftRight':
            shiftPressed = false;
            break;
    }
}

function updatePlayerMovement(delta) {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered) return;

    const isMoving = moveForward || moveBackward || moveLeft || moveRight;
    isRunning = isMoving && shiftPressed && !staminaExhausted && moveForward;

    if (isRunning) {
        stamina -= delta * 35;
        if (stamina <= 0) {
            stamina = 0;
            staminaExhausted = true;
        }
    } else {
        stamina += delta * 20;
        if (stamina >= maxStamina) {
            stamina = maxStamina;
            staminaExhausted = false;
        }
    }

    if (staminaBarEl) {
        staminaBarEl.style.width = (stamina / maxStamina) * 100 + '%';
    }

    const speedMultiplier = isRunning ? 2.5 : 1.0;

    velocity.x -= velocity.x * 10.0 * delta;
    velocity.z -= velocity.z * 10.0 * delta;

    direction.z = Number(moveForward) - Number(moveBackward);
    direction.x = Number(moveRight) - Number(moveLeft);
    direction.normalize();

    if (moveForward || moveBackward) velocity.z -= direction.z * 18.0 * speedMultiplier * delta;
    if (moveLeft || moveRight) velocity.x -= direction.x * 18.0 * speedMultiplier * delta;

    controls.moveRight(-velocity.x * delta);
    controls.moveForward(-velocity.z * delta);

    const playerPos = controls.getObject().position;
    const playerRadius = 0.55;

    for (const tree of trees) {
        const dx = playerPos.x - tree.position.x;
        const dz = playerPos.z - tree.position.z;
        const dist = Math.sqrt(dx * dx + dz * dz);
        const minDist = (tree.userData.hitboxRadius || 0.85) + playerRadius;

        if (dist < minDist && dist > 0.0001) {
            const overlap = minDist - dist;
            playerPos.x += (dx / dist) * overlap;
            playerPos.z += (dz / dist) * overlap;
        }
    }

    resolveWallCollisions(playerPos, playerRadius);

    if (playerPos.x < -MAP_LIMIT) playerPos.x = -MAP_LIMIT;
    if (playerPos.x > MAP_LIMIT) playerPos.x = MAP_LIMIT;
    if (playerPos.z < -MAP_LIMIT) playerPos.z = -MAP_LIMIT;
    if (playerPos.z > MAP_LIMIT) playerPos.z = MAP_LIMIT;

    verticalVelocity -= GRAVITY * delta;
    playerPos.y += verticalVelocity * delta;

    if (playerPos.y <= EYE_HEIGHT) {
        playerPos.y = EYE_HEIGHT;
        verticalVelocity = 0;
        isGrounded = true;
    }
}

function createDiggingEffect(x, z) {
    if (!scene) return null;
    const patchGroup = new THREE.Group();
    patchGroup.position.set(x, 0.02, z);

    const holeGeo = new THREE.CircleGeometry(0.95, 14);
    holeGeo.rotateX(-Math.PI / 2);
    const holeMat = new THREE.MeshStandardMaterial({ color: 0x1a0f08, roughness: 1.0 });
    const holeMesh = new THREE.Mesh(holeGeo, holeMat);
    patchGroup.add(holeMesh);

    const clods = [];
    const clodGeo = new THREE.DodecahedronGeometry(0.11, 0);
    const clodMat = new THREE.MeshStandardMaterial({ color: 0x362011, roughness: 0.95 });

    for (let i = 0; i < 14; i++) {
        const clod = new THREE.Mesh(clodGeo, clodMat);
        const ang = Math.random() * Math.PI * 2;
        const r = 0.2 + Math.random() * 0.75;
        clod.position.set(Math.cos(ang) * r, 0.05, Math.sin(ang) * r);
        const vy = 0.06 + Math.random() * 0.1;
        const vx = Math.cos(ang) * (0.02 + Math.random() * 0.04);
        const vz = Math.sin(ang) * (0.02 + Math.random() * 0.04);
        patchGroup.add(clod);
        clods.push({ mesh: clod, vx: vx, vy: vy, vz: vz });
    }

    scene.add(patchGroup);
    const patchObj = { group: patchGroup, clods: clods, age: 0, maxAge: 2.2 };
    dirtPatches.push(patchObj);
    return patchObj;
}

function updateDiggingEffects(delta) {
    if (!scene) return;
    for (let i = dirtPatches.length - 1; i >= 0; i--) {
        const p = dirtPatches[i];
        p.age += delta;

        for (const c of p.clods) {
            if (p.age < 1.35) {
                c.mesh.position.x += c.vx * 0.35;
                c.mesh.position.z += c.vz * 0.35;
                c.mesh.position.y += c.vy;
                c.vy -= 0.006;
                if (c.mesh.position.y < 0.04) {
                    c.mesh.position.y = 0.04;
                    c.vy = 0.04 + Math.random() * 0.05;
                }
                c.mesh.rotation.x += 0.12;
                c.mesh.rotation.z += 0.1;
            } else {
                c.mesh.position.y = THREE.MathUtils.lerp(c.mesh.position.y, 0.02, delta * 4);
            }
        }

        if (p.age >= p.maxAge) {
            scene.remove(p.group);
            dirtPatches.splice(i, 1);
        }
    }
}

function updateEmergingZombies(delta) {
    if (!scene) return;
    for (let i = emergingZombies.length - 1; i >= 0; i--) {
        const ez = emergingZombies[i];
        if (isGameOver || victoryTriggered || playerHealth <= 0) {
            scene.remove(ez.mesh);
            emergingZombies.splice(i, 1);
            continue;
        }

        ez.elapsed += delta;
        const progress = Math.min(ez.elapsed / ez.duration, 1);
        ez.mesh.position.y = THREE.MathUtils.lerp(-1.25, 0, progress);

        if (ez.mesh.userData.mixer) {
            ez.mesh.userData.mixer.update(delta);
        }

        if (progress >= 1) {
            ez.mesh.position.y = 0;
            zombies.push(ez.mesh);
            emergingZombies.splice(i, 1);
        }
    }
}

function spawnZombieWave() {
    if (isGameOver || victoryTriggered || playerHealth <= 0 || !controls || !controls.isLocked) return;
    if (bossSpawned && !bossDefeated) return;

    const phaseCfg = PHASE_CONFIG[currentPhase];
    const count = bossDefeated ? 1 : (phaseCfg && phaseCfg.count) || 1;
    for (let i = 0; i < count; i++) {
        spawnSingleZombie();
    }
}

function spawnSingleZombie() {
    if (isGameOver || victoryTriggered || playerHealth <= 0 || !controls || !controls.isLocked || !scene) return;
    if (bossSpawned && !bossDefeated) return;

    const nearest = findNearestTargetForPoint(0, 0, true);
    const playerPos = nearest ? nearest.target.pos : controls.getObject().position;

    let spawnX = 0;
    let spawnZ = 0;
    let validSpawn = false;

    for (let attempt = 0; attempt < 20; attempt++) {
        const angle = Math.random() * Math.PI * 2;
        const dist = 16 + Math.random() * 20;
        const candidateX = playerPos.x + Math.sin(angle) * dist;
        const candidateZ = playerPos.z + Math.cos(angle) * dist;

        if (
            Math.abs(candidateX) <= MAP_LIMIT - 2 &&
            Math.abs(candidateZ) <= MAP_LIMIT - 2 &&
            !isInsideCabinArea(candidateX, candidateZ, 2.5) &&
            !isInsideShedArea(candidateX, candidateZ, 2.5)
        ) {
            spawnX = candidateX;
            spawnZ = candidateZ;
            validSpawn = true;
            break;
        }
    }

    if (!validSpawn) {
        spawnX = 0;
        spawnZ = 0;
    }

    showTopSpawnAlert(spawnX, spawnZ);
    createDiggingEffect(spawnX, spawnZ);

    const zombieBehavior = {
        hp: 3,
        lastAttackTime: 0,
        mixer: null,
        zigzagPhase: Math.random() * Math.PI * 2,
        zigzagFreq: 2.2 + Math.random() * 2.5,
        zigzagAmp: 0.45 + Math.random() * 0.55,
        dodgeTimer: 1 + Math.random() * 2,
        dodgeDir: Math.random() > 0.5 ? 1 : -1,
        wanderAngle: Math.random() * Math.PI * 2,
        wanderTimer: 0.5 + Math.random() * 1.2
    };

    if (loader && typeof loader.load === 'function') {
        loader.load(
            'zoombie.glb',
            function(gltf) {
                if (isGameOver || victoryTriggered || playerHealth <= 0 || !scene) return;
                const zombie = gltf.scene;
                zombie.scale.set(0.55, 0.55, 0.55);
                zombie.position.set(spawnX, -1.25, spawnZ);

                if (gltf.animations && gltf.animations.length > 0) {
                    zombieBehavior.mixer = new THREE.AnimationMixer(zombie);
                    const action = zombieBehavior.mixer.clipAction(gltf.animations[0]);
                    action.play();
                }

                zombie.userData = zombieBehavior;
                scene.add(zombie);
                emergingZombies.push({ mesh: zombie, elapsed: 0, duration: 1.25 });
            },
            undefined,
            function() {
                if (isGameOver || victoryTriggered || playerHealth <= 0) return;
                createFallbackZombie(spawnX, spawnZ, zombieBehavior);
            }
        );
    } else {
        createFallbackZombie(spawnX, spawnZ, zombieBehavior);
    }
}

function createFallbackZombie(x, z, behaviorData) {
    if (!scene) return;
    const group = new THREE.Group();
    const bodyMat = new THREE.MeshStandardMaterial({ color: 0x26382b, roughness: 0.85 });
    const skinMat = new THREE.MeshStandardMaterial({ color: 0x6f9473, roughness: 0.75 });
    const eyeMat = new THREE.MeshBasicMaterial({ color: 0xff1e42 });

    const torso = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.19, 0.92, 10), bodyMat);
    torso.position.y = 0.62;
    group.add(torso);

    const head = new THREE.Mesh(new THREE.SphereGeometry(0.19, 16, 16), skinMat);
    head.position.y = 1.25;
    group.add(head);

    const eyeL = new THREE.Mesh(new THREE.SphereGeometry(0.03, 6, 6), eyeMat);
    eyeL.position.set(-0.06, 1.28, 0.17);
    const eyeR = new THREE.Mesh(new THREE.SphereGeometry(0.03, 6, 6), eyeMat);
    eyeR.position.set(0.06, 1.28, 0.17);
    group.add(eyeL, eyeR);

    for (const side of[-1, 1]) {
        const arm = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.04, 0.62, 8), skinMat);
        arm.rotation.x = Math.PI / 2.3;
        arm.position.set(side * 0.28, 0.92, 0.24);
        group.add(arm);
    }

    group.position.set(x, -1.25, z);
    group.userData = behaviorData;
    scene.add(group);
    emergingZombies.push({ mesh: group, elapsed: 0, duration: 1.25 });
}

function createBloodSplatter(pos) {
    if (!scene) return;
    const particleCount = 12;
    const pGeo = new THREE.SphereGeometry(0.05, 6, 6);
    const pMat = new THREE.MeshBasicMaterial({ color: 0xcc0000 });

    for (let i = 0; i < particleCount; i++) {
        const p = new THREE.Mesh(pGeo, pMat);
        p.position.copy(pos);
        p.position.y += 1;
        scene.add(p);

        const vel = new THREE.Vector3(
            (Math.random() - 0.5) * 0.3,
            Math.random() * 0.2 + 0.1,
            (Math.random() - 0.5) * 0.3
        );
        bloodParticles.push({ mesh: p, velocity: vel, life: 30 });
    }
}

function performAction() {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered || playerHealth <= 0 || isAnimating || !camera || !scene) {
        return;
    }

    const currentTime = Date.now();

    if (currentWeapon === 'bandage') {
        if (currentTime - lastShootTime < BANDAGE_COOLDOWN) return;
        lastShootTime = currentTime;
        useBandageHeal();
        return;
    }

    if (currentWeapon === 'grenade') {
        throwGrenade();
        return;
    }

    if (currentWeapon === 'blaster') {
        if (currentTime - lastShootTime < BLASTER_COOLDOWN) return;
        lastShootTime = currentTime;
        playSound('laser');

        if (weaponModel) {
            isAnimating = true;
            weaponModel.position.z += 0.05;
            setTimeout(function() {
                if (weaponModel) weaponModel.position.z -= 0.05;
                isAnimating = false;
            }, 100);
        }

        const laserGeo = new THREE.CylinderGeometry(0.03, 0.03, 0.85, 6);
        laserGeo.rotateX(Math.PI / 2);
        const laserMat = new THREE.MeshBasicMaterial({ color: 0x00ff66 });
        const bullet = new THREE.Mesh(laserGeo, laserMat);

        bullet.position.copy(camera.position);
        const dir = new THREE.Vector3();
        camera.getWorldDirection(dir);
        bullet.lookAt(bullet.position.clone().add(dir));

        bullet.userData = { direction: dir, speed: 1.8, life: 60 };
        scene.add(bullet);
        bullets.push(bullet);
    } else if (currentWeapon === 'fists') {
        if (currentTime - lastShootTime < FIST_COOLDOWN) return;
        lastShootTime = currentTime;
        playSound('punch');

        if (fistModel) {
            isAnimating = true;
            fistModel.position.z -= 0.2;
            setTimeout(function() {
                if (fistModel) fistModel.position.z += 0.2;
                isAnimating = false;
            }, 120);
        }

        const playerPos = controls.getObject().position;

        if (bossMesh && !bossState.dying && bossMesh.position.distanceTo(playerPos) < 4.5) {
            playSound('hit');
            damageBoss(1);
        }

        for (let index = zombies.length - 1; index >= 0; index--) {
            const z = zombies[index];
            const dist = z.position.distanceTo(playerPos);
            if (dist < 3.5) {
                z.userData.hp--;
                playSound('hit');
                createBloodSplatter(z.position);
                if (z.userData.hp <= 0) {
                    scene.remove(z);
                    zombies.splice(index, 1);
                    kills++;
                    if (killsEl) killsEl.textContent = kills;
                }
            }
        }
    }
}

function animate() {
    requestAnimationFrame(animate);

    if (!clock || !renderer || !scene || !camera) return;

    const delta = Math.min(clock.getDelta(), 0.1);

    for (const c of clouds) {
        c.mesh.position.x += c.speed * delta;
        if (c.mesh.position.x > 250) c.mesh.position.x = -250;
    }

    updateWindGrass();
    updateFallingLeaves(delta);
    updateWindSound();
    updateCabinDoor(delta);
    updateShedSafeZone(delta);
    updateWorldPickups(delta);
    updateRemotePlayers(delta);

    if (isFlashlightOn && flashlight) {
        flashlight.intensity = 2.35 + Math.sin(gameTime * 19) * 0.14;
    }

    if (controls && controls.isLocked && !isGameOver && !victoryTriggered && playerHealth > 0) {
        gameTime += delta;
        const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
        const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
        if (timerEl) timerEl.textContent = mins + ':' + secs;

        if (!bossSpawned) {
            if (gameTime >= BOSS_SPAWN_TIME) {
                spawnGiantBoss();
            } else {
                const targetPhase = Math.min(Math.floor(gameTime / PHASE_DURATION) + 1, MAX_PHASES);
                if (targetPhase > currentPhase) {
                    triggerPhase(targetPhase);
                }

                if (currentPhase >= 1) {
                    spawnTimer += delta;
                    const currentInterval = PHASE_CONFIG[currentPhase].interval;
                    if (spawnTimer >= currentInterval) {
                        spawnTimer = 0;
                        spawnZombieWave();
                    }
                }
            }
        } else if (bossDefeated) {
            spawnTimer += delta;
            if (spawnTimer >= 3.0) {
                spawnTimer = 0;
                spawnZombieWave();
            }
        }
    }

    updateBossAndEscape(delta);
    updateDiggingEffects(delta);
    updateEmergingZombies(delta);
    updateGrenadePickup(delta);
    updateThrownGrenades(delta);

    if (controls) {
        const currentY = controls.getObject().position.y;
        if (stamina < 50 && !isGameOver && !victoryTriggered && isGrounded) {
            const fatigueFactor = (50 - stamina) / 50;
            camera.position.y = Math.sin(gameTime * (8 + fatigueFactor * 6)) * (0.015 * fatigueFactor);
            if (stamina < 20) {
                document.body.style.backgroundColor = Math.sin(gameTime * 15) > 0 ? '#0a0202' : '#010302';
            } else {
                document.body.style.backgroundColor = '#010302';
            }
        } else {
            camera.position.y = 0;
        }
        controls.getObject().position.y = currentY;
    }

    if (gameTime > 120 && stars[0] && stars[0].mat.opacity < 1) {
        stars[0].mat.opacity += delta * 0.04;
        if (scene.fog) scene.fog.color.lerp(new THREE.Color(0x010403), delta * 0.05);
        if (scene.background) scene.background.lerp(new THREE.Color(0x010403), delta * 0.05);
    }

    for (let i = bloodParticles.length - 1; i >= 0; i--) {
        const bp = bloodParticles[i];
        bp.mesh.position.add(bp.velocity);
        bp.velocity.y -= 0.01;
        bp.life--;
        if (bp.life <= 0) {
            scene.remove(bp.mesh);
            bloodParticles.splice(i, 1);
        }
    }

    if (!isGameOver && !victoryTriggered && playerHealth > 0) {
        updatePlayerMovement(delta);
        updateBullets();
        updateZombies(delta);
    }

    renderer.render(scene, camera);
}

function updateBullets() {
    if (!scene) return;
    for (let i = bullets.length - 1; i >= 0; i--) {
        const b = bullets[i];
        b.position.addScaledVector(b.userData.direction, b.userData.speed);
        b.userData.life--;

        let hitWall = false;
        const allColliders = cabinDoorColliders.length > 0 ? wallColliders.concat(cabinDoorColliders) : wallColliders;
        for (const w of allColliders) {
            if (
                b.position.x > w.minX &&
                b.position.x < w.maxX &&
                b.position.z > w.minZ &&
                b.position.z < w.maxZ &&
                b.position.y < 3.8
            ) {
                hitWall = true;
                break;
            }
        }
        if (hitWall) {
            scene.remove(b);
            bullets.splice(i, 1);
            continue;
        }

        if (bossMesh && !bossState.dying) {
            const bossCenter = bossMesh.position.clone().add(new THREE.Vector3(0, 2.2, 0));
            if (b.position.distanceTo(bossCenter) < 2.2) {
                playSound('hit');
                damageBoss(1);
                scene.remove(b);
                bullets.splice(i, 1);
                continue;
            }
        }

        for (let j = zombies.length - 1; j >= 0; j--) {
            const z = zombies[j];
            const dist = b.position.distanceTo(z.position.clone().add(new THREE.Vector3(0, 1, 0)));

            if (dist < 1.3) {
                z.userData.hp--;
                playSound('hit');
                createBloodSplatter(z.position);
                if (z.userData.hp <= 0) {
                    scene.remove(z);
                    zombies.splice(j, 1);
                    kills++;
                    if (killsEl) killsEl.textContent = kills;
                }
                scene.remove(b);
                bullets.splice(i, 1);
                break;
            }
        }

        if (b.userData.life <= 0 && bullets[i]) {
            scene.remove(b);
            bullets.splice(i, 1);
        }
    }
}

function updateZombies(delta) {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered) return;

    const now = Date.now();
    const localPos = controls.getObject().position;
    const isNight = gameTime > 120;
    let anyZombieBreaching = false;

    zombies.forEach(function(z) {
        if (z.userData.mixer) z.userData.mixer.update(delta);

        const nearestInfo = findNearestTargetForPoint(z.position.x, z.position.z, false);

        if (!nearestInfo) {
            z.userData.wanderTimer -= delta;
            if (z.userData.wanderTimer <= 0) {
                z.userData.wanderTimer = 0.8 + Math.random() * 1.4;
                const awayX = z.position.x - SHED_POS.x;
                const awayZ = z.position.z - SHED_POS.z;
                const baseAwayAngle = Math.atan2(awayX, awayZ);
                z.userData.wanderAngle = baseAwayAngle + (Math.random() - 0.5) * 1.6;
            }

            const wanderDir = new THREE.Vector3(
                Math.sin(z.userData.wanderAngle),
                0,
                Math.cos(z.userData.wanderAngle)
            ).normalize();

            z.position.addScaledVector(wanderDir, 0.032);
            resolveWallCollisions(z.position, 0.52);

            if (isInsideShedArea(z.position.x, z.position.z, 0.5)) {
                const pushOut = new THREE.Vector3(z.position.x - SHED_POS.x, 0, z.position.z - SHED_POS.z);
                if (pushOut.length() < 0.01) pushOut.set(1, 0, 1);
                pushOut.normalize();
                z.position.addScaledVector(pushOut, 0.09);
            }

            if (z.position.x < -MAP_LIMIT) z.position.x = -MAP_LIMIT;
            if (z.position.x > MAP_LIMIT) z.position.x = MAP_LIMIT;
            if (z.position.z < -MAP_LIMIT) z.position.z = -MAP_LIMIT;
            if (z.position.z > MAP_LIMIT) z.position.z = MAP_LIMIT;

            const lookTarget = z.position.clone().add(wanderDir);
            z.lookAt(lookTarget.x, z.position.y, lookTarget.z);
            return;
        }

        const chosenTargetPos = nearestInfo.target.pos;
        const distToChosen = nearestInfo.distance;

        const targetInCabin = isInsideCabinArea(chosenTargetPos.x, chosenTargetPos.z, -0.3);
        const zombieInCabin = isInsideCabinArea(z.position.x, z.position.z, -0.3);
        const doorEntry = { x: cabinDoorPos.x, z: cabinDoorPos.z + 0.9 };

        const doorLocked = !cabinDoorIsOpen && !cabinDoorBroken;
        const distToDoor = Math.hypot(z.position.x - cabinDoorPos.x, z.position.z - cabinDoorPos.z);

        if (doorLocked && targetInCabin && !zombieInCabin && distToDoor < 2.2) {
            anyZombieBreaching = true;
            cabinDoorBreachTimer += delta;
            z.lookAt(cabinDoorPos.x, z.position.y, cabinDoorPos.z);

            if (cabinDoorBreachTimer >= CABIN_DOOR_BREAK_TIME) {
                cabinDoorBroken = true;
                cabinDoorIsOpen = true;
                cabinDoorBreachTimer = 0;
                playSound('explosion');
                showBannerAlert(
                    'ДВЕРІ ВИБИТО!',
                    'ЗОМБІ ПРОРВАЛИСЬ У БУДИНОК!',
                    'Захищайтеся або тікайте!'
                );
            }
            return;
        }

        let targetX = chosenTargetPos.x;
        let targetZ = chosenTargetPos.z;
        if (doorLocked && targetInCabin && !zombieInCabin && z.position.z < doorEntry.z) {
            targetX = doorEntry.x;
            targetZ = doorEntry.z;
        }

        const dx = targetX - z.position.x;
        const dz = targetZ - z.position.z;
        const distToTarget = Math.sqrt(dx * dx + dz * dz);

        let speed = isNight ? 0.055 : 0.032;
        if (distToChosen < 18) {
            speed = isNight ? 0.08 : 0.055;
        }

        const forwardDir = new THREE.Vector3(dx, 0, dz).normalize();
        const sideDir = new THREE.Vector3(-forwardDir.z, 0, forwardDir.x);

        z.userData.dodgeTimer -= delta;
        if (z.userData.dodgeTimer <= 0) {
            z.userData.dodgeTimer = 0.8 + Math.random() * 2.2;
            z.userData.dodgeDir = (Math.random() - 0.5) * 2.2;
        }

        const weaveFactor = distToTarget > 2.5 && !zombieInCabin ? 1.0 : 0.12;
        const wave = Math.sin(gameTime * z.userData.zigzagFreq + z.userData.zigzagPhase) * z.userData.zigzagAmp;
        const lateralOffset = (wave + z.userData.dodgeDir * 0.45) * weaveFactor;

        const moveDir = forwardDir.clone().addScaledVector(sideDir, lateralOffset).normalize();

        z.position.addScaledVector(moveDir, speed);
        resolveWallCollisions(z.position, 0.52);

        if (z.position.x < -MAP_LIMIT) z.position.x = -MAP_LIMIT;
        if (z.position.x > MAP_LIMIT) z.position.x = MAP_LIMIT;
        if (z.position.z < -MAP_LIMIT) z.position.z = -MAP_LIMIT;
        if (z.position.z > MAP_LIMIT) z.position.z = MAP_LIMIT;

        const lookTarget = z.position.clone().add(moveDir);
        z.lookAt(lookTarget.x, z.position.y, lookTarget.z);

        const distToLocal = Math.hypot(localPos.x - z.position.x, localPos.z - z.position.z);
        if (!isPlayerInShedZone() && distToLocal < 1.8) {
            if (now - z.userData.lastAttackTime > 1200) {
                playerHealth--;
                if (healthEl) healthEl.textContent = playerHealth + '/5';

                document.body.style.backgroundColor = '#550000';
                setTimeout(function() {
                    document.body.style.backgroundColor = '#010302';
                }, 100);

                z.userData.lastAttackTime = now;
                if (playerHealth <= 0) gameOver();
            }
        }
    });

    if (!anyZombieBreaching) {
        cabinDoorBreachTimer = Math.max(0, cabinDoorBreachTimer - delta * 0.5);
    }
}

function saveScore() {
    let scores = JSON.parse(localStorage.getItem('forest_survival_scores') || '[]');
    const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
    const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');

    scores.push({ kills: kills, time: mins + ':' + secs, date: new Date().toLocaleDateString() });
    scores.sort(function(a, b) {
        return b.kills - a.kills;
    });
    scores = scores.slice(0, 5);

    localStorage.setItem('forest_survival_scores', JSON.stringify(scores));
}

function updateLeaderboards() {
    const scores = JSON.parse(localStorage.getItem('forest_survival_scores') || '[]');
    let html = '';
    if (scores.length === 0) {
        html = '<li>No games played yet</li>';
    } else {
        scores.forEach(function(s, idx) {
            html += '<li>#' + (idx + 1) + ' — Kills: <b>' + s.kills + '</b> | Time: ' + s.time + ' (' + s.date + ')</li>';
        });
    }
    if (highScoresList) highScoresList.innerHTML = html;
    if (gameOverScores) gameOverScores.innerHTML = html;
}

function gameOver() {
    if (isGameOver) return;
    isGameOver = true;
    spawnTimer = 0;

    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');

    if (phaseBannerEl) {
        phaseBannerEl.classList.add('hidden');
        phaseBannerEl.classList.remove('active');
    }
    if (topSpawnAlertEl) {
        topSpawnAlertEl.classList.remove('active');
    }

    if (controls) controls.unlock();
    saveScore();
    updateLeaderboards();

    if (finalScoreEl) finalScoreEl.textContent = kills;
    const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
    const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
    if (finalTimeEl) finalTimeEl.textContent = mins + ':' + secs;

    if (gameOverEl) {
        gameOverEl.classList.remove('hidden', 'death-anim');
        void gameOverEl.offsetWidth;
        gameOverEl.classList.add('death-anim');
    }

    let countdown = 4;
    if (redirectTimerEl) redirectTimerEl.textContent = countdown;

    if (redirectInterval) clearInterval(redirectInterval);
    redirectInterval = setInterval(function() {
        countdown--;
        if (redirectTimerEl) redirectTimerEl.textContent = countdown;
        if (countdown <= 0) {
            clearInterval(redirectInterval);
            redirectInterval = null;
            returnToMainMenu();
        }
    }, 1000);
}

function resetGameState() {
    if (!scene) return;
    zombies.forEach(function(z) {
        scene.remove(z);
    });
    emergingZombies.forEach(function(ez) {
        scene.remove(ez.mesh);
    });
    dirtPatches.forEach(function(p) {
        scene.remove(p.group);
    });
    bullets.forEach(function(b) {
        scene.remove(b);
    });
    bloodParticles.forEach(function(bp) {
        scene.remove(bp.mesh);
    });
    thrownGrenades.forEach(function(g) {
        scene.remove(g.mesh);
    });
    explosionParticles.forEach(function(ep) {
        scene.remove(ep.mesh);
    });
    thrownRocks.forEach(function(r) {
        scene.remove(r.mesh);
    });
    warningZones.forEach(function(wz) {
        scene.remove(wz.mesh);
    });
    shardParticles.forEach(function(sp) {
        scene.remove(sp.mesh);
    });
    bandagePickups.forEach(function(item) {
        scene.remove(item.mesh);
    });

    if (bossMesh) {
        scene.remove(bossMesh);
        bossMesh = null;
    }
    if (keyPickupMesh) {
        scene.remove(keyPickupMesh);
        keyPickupMesh = null;
    }

    zombies = [];
    emergingZombies = [];
    dirtPatches = [];
    bullets = [];
    bloodParticles = [];
    thrownGrenades = [];
    explosionParticles = [];
    thrownRocks = [];
    warningZones = [];
    shardParticles = [];
    bandagePickups = [];

    cabinDoorIsOpen = false;
    cabinDoorBroken = false;
    cabinDoorBreachTimer = 0;
    cabinDoorTargetAngle = cabinDoorClosedAngle;
    if (cabinDoorGroup) {
        cabinDoorGroup.rotation.y = cabinDoorClosedAngle;
        cabinDoorGroup.rotation.z = 0;
        cabinDoorGroup.position.y = (3.8 - 1.0) / 2 + 0.15;
    }

    shedHealAccumulator = 0;
    wasPlayerInShed = false;

    bossSpawned = false;
    bossDefeated = false;
    hasExitKey = false;
    doorOpeningStarted = false;
    doorOpenTimer = 0;
    doorOpened = false;
    victoryTriggered = false;

    if (exitDoorLeaf) exitDoorLeaf.rotation.y = 0;
    if (exitDoorGroup && exitDoorGroup.userData.lockGlow) {
        exitDoorGroup.userData.lockGlow.material.color.setHex(0xff1e42);
    }
    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');
    if (keyStatusEl) keyStatusEl.textContent = 'NO';

    playerHealth = 5;
    kills = 0;
    gameTime = 0;
    currentPhase = 0;
    spawnTimer = 0;
    stamina = 100;
    staminaExhausted = false;
    verticalVelocity = 0;
    isGrounded = true;
    isGameOver = false;

    isFlashlightOn = false;
    if (flashlight) flashlight.intensity = 0;
    if (flashlightStatusEl) flashlightStatusEl.textContent = 'OFF';

    grenadeCount = 0;
    grenadeRespawnTimer = 0;
    if (grenadeCountEl) grenadeCountEl.textContent = '0';
    if (!grenadePickup) {
        const mesh = createGrenadeMesh();
        mesh.scale.set(1.55, 1.55, 1.55);
        mesh.position.set(CABIN_POS.x, 1.15, CABIN_POS.z - 1.8);
        scene.add(mesh);
        grenadePickup = mesh;
    }

    bandageCount = 1;
    bandageSpawnTimer = 0;
    if (bandageCountEl) bandageCountEl.textContent = '1';
    spawnInitialBandages();
    equipWeapon('blaster');

    if (stars[0]) stars[0].mat.opacity = 0.45;
    if (scene.fog) scene.fog.color.setHex(0x030806);
    if (scene.background) scene.background.setHex(0x030806);

    if (healthEl) healthEl.textContent = '5/5';
    if (phaseIndicatorEl) phaseIndicatorEl.textContent = '1 / ' + MAX_PHASES;
    if (killsEl) killsEl.textContent = '0';
    if (timerEl) timerEl.textContent = '00:00';
    if (staminaBarEl) staminaBarEl.style.width = '100%';

    if (controls) {
        controls.getObject().position.set(0, EYE_HEIGHT, 12);
    }
}

function returnToMainMenu() {
    if (redirectInterval) {
        clearInterval(redirectInterval);
        redirectInterval = null;
    }
    if (winRedirectInterval) {
        clearInterval(winRedirectInterval);
        winRedirectInterval = null;
    }
    if (victoryScreenEl) victoryScreenEl.classList.add('hidden');
    resetGameState();
    if (gameOverEl) gameOverEl.classList.add('hidden');
    openMainMenu();
}

function onWindowResize() {
    if (!camera || !renderer) return;
    camera.aspect = window.innerWidth / window.innerHeight;
    camera.updateProjectionMatrix();
    renderer.setSize(window.innerWidth, window.innerHeight);
}

init();