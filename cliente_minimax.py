"""
Cliente Othello/Reversi mejorado.
Algoritmo: Negamax + poda alfa-beta + tabla de transposición
+ profundización iterativa + ordenamiento de movimientos.

Uso:
    python cliente_othello_mejorado.py IP [PUERTO] [NOMBRE]

Compatible con el protocolo JSON por líneas del cliente original.
"""

import json
import socket
import sys
import time


# ---------------------------------------------------------------------
# CONFIGURACIÓN
# ---------------------------------------------------------------------

IP = sys.argv[1] if len(sys.argv) > 1 else "127.0.0.1"
PUERTO = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
NOMBRE = sys.argv[3] if len(sys.argv) > 3 else "EquipoAngel"

# El servidor permite aproximadamente 30 segundos.
# Se deja margen para que el cliente envíe la jugada.
TIEMPO_LIMITE = 20.0
PROFUNDIDAD_MAX = 64

VACIO, NEGRA, BLANCA = 0, 1, 2
INF = 10**9
MATE = 10**7

DIRECCIONES = (
    (-1, -1), (-1, 0), (-1, 1),
    (0, -1),           (0, 1),
    (1, -1),  (1, 0),  (1, 1),
)

ESQUINAS = ((0, 0), (0, 7), (7, 0), (7, 7))

ADYACENTES_ESQUINA = {
    (0, 0): ((0, 1), (1, 0), (1, 1)),
    (0, 7): ((0, 6), (1, 7), (1, 6)),
    (7, 0): ((7, 1), (6, 0), (6, 1)),
    (7, 7): ((7, 6), (6, 7), (6, 6)),
}

# Valores posicionales. Las esquinas son valiosas y las casillas
# diagonales junto a esquinas vacías son peligrosas.
PESOS = (
    (120, -35, 18, 8, 8, 18, -35, 120),
    (-35, -55, -8, -5, -5, -8, -55, -35),
    (18, -8, 12, 3, 3, 12, -8, 18),
    (8, -5, 3, 2, 2, 3, -5, 8),
    (8, -5, 3, 2, 2, 3, -5, 8),
    (18, -8, 12, 3, 3, 12, -8, 18),
    (-35, -55, -8, -5, -5, -8, -55, -35),
    (120, -35, 18, 8, 8, 18, -35, 120),
)

# Banderas de la tabla de transposición.
EXACTA = 0
COTA_SUPERIOR = 1
COTA_INFERIOR = 2


class TiempoAgotado(Exception):
    """Señala que terminó el tiempo disponible para buscar."""


# ---------------------------------------------------------------------
# REGLAS DEL JUEGO
# ---------------------------------------------------------------------

def rival(color):
    return 3 - color


def contar(tablero, color):
    return sum(fila.count(color) for fila in tablero)


def fichas_a_voltear(tablero, fila, columna, color):
    if not (0 <= fila < 8 and 0 <= columna < 8):
        return []
    if tablero[fila][columna] != VACIO:
        return []

    enemigo = rival(color)
    resultado = []

    for df, dc in DIRECCIONES:
        nf, nc = fila + df, columna + dc
        linea = []

        while (
            0 <= nf < 8
            and 0 <= nc < 8
            and tablero[nf][nc] == enemigo
        ):
            linea.append((nf, nc))
            nf += df
            nc += dc

        if (
            linea
            and 0 <= nf < 8
            and 0 <= nc < 8
            and tablero[nf][nc] == color
        ):
            resultado.extend(linea)

    return resultado


def jugadas_validas(tablero, color):
    jugadas = []
    for fila in range(8):
        for columna in range(8):
            if tablero[fila][columna] == VACIO:
                if fichas_a_voltear(tablero, fila, columna, color):
                    jugadas.append((fila, columna))
    return jugadas


def hacer_jugada(tablero, fila, columna, color):
    volteadas = fichas_a_voltear(tablero, fila, columna, color)
    if not volteadas:
        raise ValueError("Se intentó realizar una jugada no válida.")

    tablero[fila][columna] = color
    for f, c in volteadas:
        tablero[f][c] = color

    return volteadas


def deshacer_jugada(tablero, fila, columna, color, volteadas):
    tablero[fila][columna] = VACIO
    enemigo = rival(color)

    for f, c in volteadas:
        tablero[f][c] = enemigo


def validar_tablero(tablero):
    if not isinstance(tablero, list) or len(tablero) != 8:
        raise ValueError("El tablero recibido no tiene 8 filas.")

    for fila in tablero:
        if not isinstance(fila, list) or len(fila) != 8:
            raise ValueError("Cada fila del tablero debe tener 8 casillas.")
        if any(casilla not in (VACIO, NEGRA, BLANCA) for casilla in fila):
            raise ValueError("El tablero contiene valores desconocidos.")


# ---------------------------------------------------------------------
# MOTOR DE BÚSQUEDA
# ---------------------------------------------------------------------

class Buscador:
    def __init__(self, limite):
        self.limite = limite
        self.nodos = 0
        self.tabla = {}

        self.historial = [[0] * 64 for _ in range(2)]
        self.killers = [[None, None] for _ in range(PROFUNDIDAD_MAX + 2)]

    def revisar_tiempo(self):
        self.nodos += 1

        # Revisar cada 64 nodos reduce el costo de consultar el reloj.
        if (self.nodos & 63) == 0:
            if time.monotonic() >= self.limite:
                raise TiempoAgotado

    @staticmethod
    def clave(tablero, color):
        return (tuple(casilla for fila in tablero for casilla in fila), color)

    # -----------------------------------------------------------------
    # EVALUACIÓN POSICIONAL
    # -----------------------------------------------------------------

    def evaluar(self, tablero, color):
        enemigo = rival(color)

        mis_fichas = contar(tablero, color)
        fichas_rival = contar(tablero, enemigo)
        vacias = 64 - mis_fichas - fichas_rival
        ocupadas = 64 - vacias

        # La evaluación terminal también se comprueba en Negamax.
        if vacias == 0:
            diferencia = mis_fichas - fichas_rival
            return MATE * diferencia

        fase = ocupadas / 64.0

        # 1. Posición de las fichas.
        posicion = 0
        for f in range(8):
            for c in range(8):
                pieza = tablero[f][c]
                if pieza == color:
                    posicion += PESOS[f][c]
                elif pieza == enemigo:
                    posicion -= PESOS[f][c]

        # 2. Evitar casillas peligrosas junto a esquinas vacías.
        peligro = 0
        for esquina, vecinos in ADYACENTES_ESQUINA.items():
            ef, ec = esquina
            if tablero[ef][ec] == VACIO:
                for f, c in vecinos:
                    if tablero[f][c] == color:
                        peligro -= 28
                    elif tablero[f][c] == enemigo:
                        peligro += 28

        # 3. Control de esquinas.
        mis_esquinas = sum(tablero[f][c] == color for f, c in ESQUINAS)
        esquinas_rival = sum(
            tablero[f][c] == enemigo for f, c in ESQUINAS
        )
        control_esquinas = 1000 * (mis_esquinas - esquinas_rival)

        # 4. Movilidad: cantidad de jugadas disponibles.
        mis_movimientos = len(jugadas_validas(tablero, color))
        movimientos_rival = len(jugadas_validas(tablero, enemigo))

        total_movimientos = mis_movimientos + movimientos_rival
        if total_movimientos:
            movilidad = (
                100 * (mis_movimientos - movimientos_rival)
                / total_movimientos
            )
        else:
            movilidad = 0

        # 5. Diferencia de fichas: gana importancia al final.
        diferencia = mis_fichas - fichas_rival
        if vacias > 40:
            peso_fichas = 2
        elif vacias > 20:
            peso_fichas = 8
        elif vacias > 10:
            peso_fichas = 25
        else:
            peso_fichas = 100

        material = peso_fichas * diferencia

        # 6. Aproximación sencilla de estabilidad en bordes.
        estable = 0
        for f, c in ESQUINAS:
            pieza = tablero[f][c]
            if pieza == VACIO:
                continue

            signo = 1 if pieza == color else -1

            for df, dc in ((0, 1), (0, -1), (1, 0), (-1, 0)):
                nf, nc = f + df, c + dc
                while (
                    0 <= nf < 8
                    and 0 <= nc < 8
                    and tablero[nf][nc] == pieza
                ):
                    estable += signo * 12
                    nf += df
                    nc += dc

        # 7. Fichas de frontera: suelen ser más fáciles de atacar.
        frontera = [0, 0]
        for f in range(8):
            for c in range(8):
                pieza = tablero[f][c]
                if pieza == VACIO:
                    continue

                tiene_vacio_alrededor = False
                for df, dc in DIRECCIONES:
                    nf, nc = f + df, c + dc
                    if (
                        0 <= nf < 8
                        and 0 <= nc < 8
                        and tablero[nf][nc] == VACIO
                    ):
                        tiene_vacio_alrededor = True
                        break

                if tiene_vacio_alrededor:
                    frontera[0 if pieza == color else 1] += 1

        diferencia_frontera = frontera[1] - frontera[0]

        # La movilidad pesa más al principio; las fichas, al final.
        peso_movilidad = 1.0 if fase < 0.75 else 0.5
        peso_frontera = 7 if vacias > 15 else 2

        return (
            posicion
            + peso_movilidad * 5 * movilidad
            + control_esquinas
            + peligro
            + material
            + estable
            + peso_frontera * diferencia_frontera
        )

    # -----------------------------------------------------------------
    # ORDENAMIENTO DE MOVIMIENTOS
    # -----------------------------------------------------------------

    def ordenar(self, tablero, color, movimientos, mejor_tt=None, prof=0):
        indice_prof = min(prof, PROFUNDIDAD_MAX + 1)

        def valor(movimiento):
            f, c = movimiento
            puntuacion = PESOS[f][c] * 8

            if movimiento == mejor_tt:
                puntuacion += 2_000_000

            if movimiento == self.killers[indice_prof][0]:
                puntuacion += 500_000
            elif movimiento == self.killers[indice_prof][1]:
                puntuacion += 250_000

            puntuacion += self.historial[color - 1][f * 8 + c]

            if movimiento in ESQUINAS:
                puntuacion += 100_000

            puntuacion += len(
                fichas_a_voltear(tablero, f, c, color)
            )

            return puntuacion

        return sorted(movimientos, key=valor, reverse=True)

    # -----------------------------------------------------------------
    # NEGAMAX + PODA ALFA-BETA + TABLA DE TRANSPOSICIÓN
    # -----------------------------------------------------------------

    def negamax(self, tablero, prof, alfa, beta, color):
        self.revisar_tiempo()

        movimientos = jugadas_validas(tablero, color)

        # Si no hay movimientos, se pasa el turno.
        if not movimientos:
            movimientos_rival = jugadas_validas(tablero, rival(color))

            # Si ninguno puede jugar, terminó la partida.
            if not movimientos_rival:
                diferencia = (
                    contar(tablero, color)
                    - contar(tablero, rival(color))
                )
                return MATE * diferencia

            return -self.negamax(
                tablero, prof, -beta, -alfa, rival(color)
            )

        if prof <= 0:
            return self.evaluar(tablero, color)

        clave = self.clave(tablero, color)
        entrada = self.tabla.get(clave)
        mejor_tt = None

        alfa_original = alfa
        beta_original = beta

        if entrada is not None:
            profundidad_guardada, valor_guardado, bandera, movimiento = entrada
            mejor_tt = movimiento

            if profundidad_guardada >= prof:
                if bandera == EXACTA:
                    return valor_guardado

                # CORRECCIÓN: una cota superior reduce beta.
                if bandera == COTA_SUPERIOR:
                    beta = min(beta, valor_guardado)

                # CORRECCIÓN: una cota inferior aumenta alfa.
                elif bandera == COTA_INFERIOR:
                    alfa = max(alfa, valor_guardado)

                if alfa >= beta:
                    return valor_guardado

        mejor_valor = -INF
        mejor_movimiento = None

        movimientos = self.ordenar(
            tablero, color, movimientos, mejor_tt, prof
        )

        for f, c in movimientos:
            volteadas = hacer_jugada(tablero, f, c, color)

            try:
                valor = -self.negamax(
                    tablero,
                    prof - 1,
                    -beta,
                    -alfa,
                    rival(color),
                )
            finally:
                # El tablero siempre se restaura, incluso si se agota
                # el tiempo durante la búsqueda.
                deshacer_jugada(tablero, f, c, color, volteadas)

            if valor > mejor_valor:
                mejor_valor = valor
                mejor_movimiento = (f, c)

            alfa = max(alfa, valor)

            if alfa >= beta:
                indice_prof = min(prof, PROFUNDIDAD_MAX + 1)

                self.killers[indice_prof][1] = self.killers[indice_prof][0]
                self.killers[indice_prof][0] = (f, c)

                indice = f * 8 + c
                self.historial[color - 1][indice] += prof * prof
                break

        # Guardar el tipo correcto de resultado en la tabla.
        if mejor_valor <= alfa_original:
            bandera = COTA_SUPERIOR
        elif mejor_valor >= beta_original:
            bandera = COTA_INFERIOR
        else:
            bandera = EXACTA

        # No reemplazar una entrada más profunda por otra más superficial.
        anterior = self.tabla.get(clave)
        if anterior is None or prof >= anterior[0]:
            self.tabla[clave] = (
                prof, mejor_valor, bandera, mejor_movimiento
            )

        return mejor_valor


# ---------------------------------------------------------------------
# ELECCIÓN DE LA JUGADA
# ---------------------------------------------------------------------

def elegir_jugada(tablero, jugadas, color):
    validar_tablero(tablero)

    jugadas = [tuple(m) for m in jugadas]

    if color not in (NEGRA, BLANCA):
        raise ValueError("El color recibido no es válido.")

    if not jugadas:
        return (0, 0)

    # Comprobar que las jugadas recibidas por el servidor sean legales.
    legales = set(jugadas_validas(tablero, color))
    jugadas = [m for m in jugadas if m in legales]

    if not jugadas:
        raise ValueError("El servidor no envió jugadas válidas.")

    if len(jugadas) == 1:
        return jugadas[0]

    inicio = time.monotonic()
    buscador = Buscador(inicio + TIEMPO_LIMITE)

    tablero_busqueda = [fila[:] for fila in tablero]

    # Respuesta inicial segura por si no termina la primera búsqueda.
    mejor = max(
        jugadas,
        key=lambda m: (
            m in ESQUINAS,
            PESOS[m[0]][m[1]],
            len(fichas_a_voltear(tablero_busqueda, m[0], m[1], color)),
        ),
    )

    profundidad_completa = 0
    valor_final = None

    # Profundización iterativa: conserva la última búsqueda completa.
    for profundidad in range(1, PROFUNDIDAD_MAX + 1):
        try:
            orden = [mejor] + [m for m in jugadas if m != mejor]

            alfa = -INF
            mejor_iteracion = mejor
            mejor_valor_iteracion = -INF

            for f, c in orden:
                buscador.revisar_tiempo()
                volteadas = hacer_jugada(
                    tablero_busqueda, f, c, color
                )

                try:
                    valor = -buscador.negamax(
                        tablero_busqueda,
                        profundidad - 1,
                        -INF,
                        -alfa,
                        rival(color),
                    )
                finally:
                    deshacer_jugada(
                        tablero_busqueda, f, c, color, volteadas
                    )

                if valor > mejor_valor_iteracion:
                    mejor_valor_iteracion = valor
                    mejor_iteracion = (f, c)

                alfa = max(alfa, valor)

            # Solo actualizar cuando se completó toda la profundidad.
            mejor = mejor_iteracion
            valor_final = mejor_valor_iteracion
            profundidad_completa = profundidad

        except TiempoAgotado:
            break

    duracion = time.monotonic() - inicio
    print(
        f"Jugada {mejor} | profundidad {profundidad_completa} "
        f"| nodos {buscador.nodos} | tiempo {duracion:.2f}s "
        f"| evaluación {valor_final}"
    )

    return mejor


# ---------------------------------------------------------------------
# COMUNICACIÓN CON EL SERVIDOR
# ---------------------------------------------------------------------

def main():
    try:
        with socket.create_connection(
            (IP, PUERTO), timeout=10
        ) as conexion:

            conexion.settimeout(None)
            lector = conexion.makefile("r", encoding="utf-8")

            def enviar(mensaje):
                datos = json.dumps(mensaje) + "\n"
                conexion.sendall(datos.encode("utf-8"))

            enviar({"tipo": "hola", "nombre": NOMBRE})
            print(f"Conectado a {IP}:{PUERTO} como {NOMBRE}")

            ultimo_mensaje = None

            for linea in lector:
                if not linea.strip():
                    continue

                try:
                    mensaje = json.loads(linea)
                except json.JSONDecodeError:
                    print("El servidor envió un mensaje JSON incorrecto.")
                    continue

                tipo = mensaje.get("tipo")

                if tipo == "bienvenida":
                    color = mensaje.get("color")
                    nombre_color = (
                        "negras" if color == NEGRA else "blancas"
                    )
                    print(
                        f"Juegas con {nombre_color} "
                        f"contra {mensaje.get('rival', 'rival')}"
                    )

                elif tipo == "tu_turno":
                    ultimo_mensaje = mensaje

                    try:
                        fila, columna = elegir_jugada(
                            mensaje["tablero"],
                            mensaje["jugadas_validas"],
                            mensaje["color"],
                        )

                        enviar({
                            "tipo": "jugada",
                            "fila": fila,
                            "columna": columna,
                        })

                    except (KeyError, ValueError, TypeError) as error:
                        print("No se pudo calcular la jugada:", error)

                        # Respaldo: elegir una jugada válida del servidor.
                        disponibles = mensaje.get("jugadas_validas", [])
                        if disponibles:
                            fila, columna = disponibles[0]
                            enviar({
                                "tipo": "jugada",
                                "fila": fila,
                                "columna": columna,
                            })

                elif tipo == "error":
                    print(
                        "El servidor rechazó la jugada:",
                        mensaje.get("mensaje", "error"),
                    )

                    disponibles = mensaje.get("jugadas_validas", [])
                    if disponibles:
                        fila, columna = disponibles[0]
                        enviar({
                            "tipo": "jugada",
                            "fila": fila,
                            "columna": columna,
                        })

                elif tipo == "paso":
                    print("Pasas turno: no tienes movimientos válidos.")

                elif tipo == "jugada_rival":
                    pass

                elif tipo == "fin":
                    print(
                        f"Fin: {mensaje.get('motivo')} "
                        f"| ganador={mensaje.get('ganador')} "
                        f"| puntaje={mensaje.get('puntaje')}"
                    )
                    break

    except (OSError, ValueError) as error:
        print("Error de conexión o configuración:", error)


if __name__ == "__main__":
    main()
