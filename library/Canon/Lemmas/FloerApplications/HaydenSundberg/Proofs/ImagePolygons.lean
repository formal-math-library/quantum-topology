/-
Integer polygons along the images of the parallels of the cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.HullCells
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CorePolygons

/-!
# Polygons along the carried cores

Each side moves one bore.  A parallel of a core passes through it at a constant offset, and the
profiles of the move carry that passage to a curve that goes in straight pieces in the plane while
the height over the sheet rises.  So with one vertex at each change of piece there is an integer
polygon in the unit `1/4000000000` along the carried parallel: the parallel off the moved bore and
the vertices of the pieces on it.

## Main definitions

* `FarFloer.HaydenSundberg.passageKnots`, `FarFloer.HaydenSundberg.sheetLevel`.
* `FarFloer.HaydenSundberg.imagePolygon`, `FarFloer.HaydenSundberg.imagePolygons`.
* `FarFloer.HaydenSundberg.imageCells`: corners of cells round the edges.
-/

open Knot.PolygonChain

namespace FarFloer.HaydenSundberg

/-- One unit of the sheet in the unit `1/4000000000`. -/
def fineUnit : ℤ := 4000000000

/-- The height in the plane of the centre of the moving bore, in fine units. -/
def fineCentre : Fin 2 → ℤ :=
  ![3250 * 4000000000, 3550 * 4000000000]

/-- The height of its finger, in fine units. -/
def fineFinger : Fin 2 → ℤ :=
  ![3005 * 4000000000, 805 * 4000000000]

/-- The times, in units of `1/3931200`, at which the profiles begin or end a straight piece. -/
def pieceTimes : List ℤ :=
  [1, 3, 4, 6, 7, 9, 10, 12].map (fun j => -3931200 + 60480 * j) ++
    [15, 255, 285, 333, 381, 429, 477, 525, 555, 795, 825, 905, 985, 1065, 1095, 1335, 1365, 1445,
      1525, 1605, 1635, 1875].map (fun j => -3144960 + 3328 * j) ++
    (List.range 8).flatMap (fun q =>
      ([1, 4, 5, 7, 8, 11] : List ℤ).map fun j => 3144960 + 4095 * (12 * (q : ℤ) + j)) ++
    [1, 3, 4, 6, 7, 9, 10, 12].map fun j => 3538080 + 30240 * j

/-- The stops of the centre of the moving bore relative to its first place, in fine units, in the
order of their times. -/
def pathOffsets (s : Fin 2) : List (ℤ × ℤ) :=
  let f := fineFinger s - fineCentre s
  let U := fineUnit
  [(0, 0), (0, -10 * U), (0, -10 * U), (-1200000, -10 * U), (f + 11 * U / 2, -10 * U),
    (f + 9 * U / 2, -10 * U), (f - 9 * U / 2, -10 * U), (f - 5 * U, -10 * U), (f - 5 * U, -10 * U),
    (f - 5 * U, 4 * U), (f - 5 * U, 4 * U), (f - 9 * U / 2, 4 * U), (f + 9 * U / 2, 4 * U),
    (f + 5 * U, 4 * U), (f + 5 * U, 4 * U), (f + 5 * U, -21 * U / 2), (f + 5 * U, -21 * U / 2),
    (f + 11 * U / 2, -21 * U / 2), (-1200000, -21 * U / 2), (0, -21 * U / 2), (0, -21 * U / 2),
    (0, 0)]

/-- A quarter turn, `n` times. -/
def quarterTurn : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => let q := quarterTurn n p; (-q.2, q.1)

/-- The images of the offset `(a, b)`, in coarse units, at the times `pieceTimes`, in fine units
relative to the centre of the moving bore. -/
def pieceOffsets (s : Fin 2) (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  let scaled := fun v : ℤ => (v * d.1, v * d.2)
  let a := 1000 * d.1
  let b := 1000 * d.2
  [20000, 10000, 10000, 5000, 5000, 2500, 2500, 1000].map scaled ++
    (pathOffsets s).map (fun p => (p.1 + a, p.2 + b)) ++
    (List.range 8).flatMap (fun q =>
      [(a, b), (a - b, b), (a - b, b), (a - b, a), (a - b, a), (-b, a)].map (quarterTurn q)) ++
    [1000, 2500, 2500, 5000, 5000, 10000, 10000, 20000].map scaled

/-- The times, in units of `1/3931200`, with the images. -/
def passageKnots (s : Fin 2) (d : ℤ × ℤ) : List (ℤ × ℤ × ℤ) :=
  List.zip pieceTimes (pieceOffsets s d)

/-- A time in fine units, rounded down. -/
def fineFloor (t : ℤ) : ℤ :=
  t * fineUnit / 3931200

/-- A time in fine units, rounded up. -/
def fineCeil (t : ℤ) : ℤ :=
  -(-(t * fineUnit) / 3931200)

/-- The value of the sheet by the two sides of the finger, where it is constant. -/
def cornerLevel (s : Fin 2) (y : ℤ) : Option ℤ :=
  if |y - fineFinger s + 5 * fineUnit| ≤ 6 * fineUnit / 10 then some (![550, 350] s * fineUnit)
  else if |y - fineFinger s - 5 * fineUnit| ≤ 6 * fineUnit / 10 then
    some (![750, 150] s * fineUnit)
  else none

/-- The sheet at the places where pieces begin or end: constant by the corners of the finger and
affine at the centre, in fine units. -/
def sheetLevel (s : Fin 2) (y : ℤ) : ℤ :=
  (cornerLevel s y).getD (![803, 500] s * fineUnit / 2 + ![137, 600] s * (y - fineCentre s) / 5)

/-- The edges of a core that pass through the bore moved by a side. -/
def movedPassages : Fin 2 → Fin 2 → List ℕ :=
  ![![[60], [79]], ![[36], [67, 89]]]

/-- The vertices of a core moved by `h` times the field, in fine units. -/
def shiftedCore (h : ℤ) (i : Fin 2) : List Point :=
  (pairCorePolygons i).map fun p =>
    (20000 * (p.1 + 13 * h), 20000 * (p.2.1 + 30 * h), 20000 * (p.2.2 + 17 * h))

/-- The offset in coarse units of a point from the centre of the moving bore. -/
def passageOffset (s : Fin 2) (A : Point) : ℤ × ℤ :=
  ((A.2.1 - fineCentre s) / 20000, A.2.2 / 20000)

/-- The vertices on the carried passage from `A` to `B`. -/
def passageVertices (s : Fin 2) (A B : Point) : List Point :=
  let l := (passageKnots s (passageOffset s A)).map fun k =>
    (fineFloor k.1 + sheetLevel s (fineCentre s + k.2.1), fineCentre s + k.2.1, k.2.2)
  if A.1 ≤ B.1 then l else l.reverse

/-- **The polygon along the carried parallel** of the core `i` at `h` times the field. -/
def imagePolygon (s : Fin 2) (h : ℤ) (i : Fin 2) : List Point :=
  let P := shiftedCore h i
  (List.range P.length).flatMap fun e =>
    let A := P.getD e (0, 0, 0)
    A :: if e ∈ movedPassages s i then passageVertices s A (P.getD ((e + 1) % P.length) (0, 0, 0))
      else []

/-- The two polygons of a side. -/
def imagePolygons (s : Fin 2) (h : ℤ) : List (List Point) :=
  [imagePolygon s h 0, imagePolygon s h 1]

/-! ### Cells round the edges -/

/-- Points over a plane point near the centre that hold the sheet between them. -/
def centreStage (s : Fin 2) (t : ℤ) (p : ℤ × ℤ) : List Point :=
  [-2000002, 2000002].map fun e : ℤ =>
    (t + sheetLevel s (fineCentre s + p.1) + e, fineCentre s + p.1, p.2)

/-- The range of the sheet between two heights: one value by a side of the finger, else all. -/
def levelRange (s : Fin 2) (y y' : ℤ) : ℤ × ℤ :=
  let all := (-787 * fineUnit, 1687 * fineUnit)
  if cornerLevel s y = cornerLevel s y' then (cornerLevel s y).elim all fun v => (v, v) else all

/-- Corners of a cell round the piece between two knots. -/
def pieceCell (s : Fin 2) (k l : ℤ × ℤ × ℤ) : List Point :=
  if |k.2.1| ≤ 8000000 ∧ |l.2.1| ≤ 8000000 then
    [fineFloor k.1, fineCeil l.1].flatMap fun t => [k.2, l.2].flatMap (centreStage s t)
  else
    let y := fineCentre s + k.2.1
    let y' := fineCentre s + l.2.1
    let r := levelRange s y y'
    let x := fineFloor k.1 + r.1
    let x' := fineCeil l.1 + r.2
    let z := k.2.2
    let z' := l.2.2
    [(x, y, z), (x, y, z'), (x, y', z), (x, y', z'), (x', y, z), (x', y, z'), (x', y', z),
      (x', y', z')]

/-- Corners of the cells of the pieces of a passage from `A` to `B`. -/
def passageCells (s : Fin 2) (A B : Point) : List (List Point) :=
  let K := passageKnots s (passageOffset s A)
  let f := K.headD (0, 0, 0)
  let g := K.getLastD (0, 0, 0)
  let lo := if A.1 ≤ B.1 then A else B
  let hi := if A.1 ≤ B.1 then B else A
  let l := (lo :: centreStage s (fineCeil f.1) f.2 ++ padCorners 20000 lo) ::
    List.zipWith (pieceCell s) K K.tail ++
    [hi :: centreStage s (fineFloor g.1) g.2 ++ padCorners 20000 hi]
  if A.1 ≤ B.1 then l else l.reverse

/-- Corners of the cube of one coarse unit round the ends of an edge, after the ends. -/
def edgeCell (A B : Point) : List Point :=
  A :: B :: paddedCell 20000 A B

/-- A small shift of the vertex with the number `k` that makes the projection generic. -/
def perturbVertex (c : ℕ) (k : ℕ) (p : Point) : Point :=
  (p.1 + ((k * k * 7 + k * 31 + c) % 199 : ℕ) - 99,
    p.2.1 + ((k * k * 11 + k * 17 + c) % 197 : ℕ) - 98, p.2.2)

/-- The polygon along the carried parallel with its vertices shifted a little. -/
def perturbedPolygon (s : Fin 2) (h : ℤ) (i : Fin 2) : List Point :=
  (imagePolygon s h i).zipIdx.map fun p => perturbVertex (if h < 0 then 0 else 53) p.2 p.1

/-- **Corners of the cells** round the edges of `imagePolygon s h i`: they hold both polygons. -/
def imageCells (s : Fin 2) (h : ℤ) (i : Fin 2) : List (List Point) :=
  let P := shiftedCore h i
  let base := (List.range P.length).flatMap fun e =>
    let A := P.getD e (0, 0, 0)
    let B := P.getD ((e + 1) % P.length) (0, 0, 0)
    if e ∈ movedPassages s i then passageCells s A B else [edgeCell A B]
  List.zipWith (fun C (E : (Point × Point) × (Point × Point)) => C ++ [E.1.1, E.1.2, E.2.1, E.2.2])
    base (List.zip (edgesOf (imagePolygon s h i)) (edgesOf (perturbedPolygon s h i)))

end FarFloer.HaydenSundberg
