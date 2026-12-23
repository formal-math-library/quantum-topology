/-
The shapes of the vectors of a seed after a flip.
-/
import Canon.Lemmas.Cluster.FlipTropicalSeed

/-!
# The shapes of the vertices after a flip

The quadrilateral has the form `Cluster.FlipSeed.quadForm` of two `m`-triangulated triangles
glued along the diagonal `x = 0`, sides included.  After the flip each vertex is either a single
old vertex, or a segment through `0`, or their sum.

* `Cluster.FlipSeed.quadForm`, `Cluster.FlipSeed.turn`: the form, and the quarter turn.
* `Cluster.FlipSeed.Kind`: the five shapes of the vectors after the flip.
* `Cluster.FlipSeed.partsPairing`: the form of two vectors given by their parts.
-/

namespace Cluster

namespace FlipSeed

/-- Two vertices lie on one side of the quadrilateral. -/
def OnOneSide (m : ℤ) (u v : ℤ × ℤ) : Prop :=
  (u.1 = m ∧ v.1 = m) ∨ (u.1 = -m ∧ v.1 = -m) ∨ (2 * u.2 - u.1 = m ∧ 2 * v.2 - v.1 = m) ∨
    (2 * u.2 - u.1 = -m ∧ 2 * v.2 - v.1 = -m)

/-- Lying on one side is decided by integer equations. -/
instance decidableOnOneSide (m : ℤ) (u v : ℤ × ℤ) : Decidable (OnOneSide m u v) :=
  inferInstanceAs (Decidable ((u.1 = m ∧ v.1 = m) ∨ (u.1 = -m ∧ v.1 = -m) ∨
    (2 * u.2 - u.1 = m ∧ 2 * v.2 - v.1 = m) ∨ (2 * u.2 - u.1 = -m ∧ 2 * v.2 - v.1 = -m)))

/-- The doubled form of the quadrilateral: an arrow along a side counts half. -/
def quadForm (m : ℤ) (u v : ℤ × ℤ) : ℤ :=
  if OnOneSide m u v then pairing u v else 2 * pairing u v

/-- The quarter turn of the quadrilateral, `(x, y) ↦ (y', x')` in the coordinates `(x + y, x)`. -/
def turn (p : ℤ × ℤ) : ℤ × ℤ :=
  (2 * p.2 - p.1, p.2 - p.1)

/-- The five shapes of a vector after the flip. -/
inductive Kind
  /-- A single inner old vertex, on the line of the vertex and to the east. -/
  | east
  /-- A single inner old vertex, on the line of the vertex and to the west. -/
  | west
  /-- The negative of a segment: a vertex on the new diagonal. -/
  | diagonal
  /-- An old vertex on the boundary and an inner segment. -/
  | grown
  /-- An unchanged vertex on the boundary. -/
  | fixed
deriving DecidableEq

/-- The shape of the vector of a vertex after the flip. -/
def Kind.of (m : ℤ) (p : ℤ × ℤ) : Kind :=
  if p.1 = m ∨ p.1 = -m ∨ 2 * p.2 - p.1 = m ∨ 2 * p.2 - p.1 = -m then
    if (p.2 < 0 ∧ 0 < p.1 - p.2) ∨ (0 < p.2 ∧ p.1 - p.2 < 0) then .grown else .fixed
  else if 0 < p.1 - p.2 then .east else if p.1 - p.2 < 0 then .west else .diagonal

/-- The coefficient of the single vertex of a shape, that vertex, the coefficient of its segment,
and the start and the length of the segment. -/
def Kind.parts (m : ℤ) (p : ℤ × ℤ) : Kind → ℤ × ℤ × ℤ × ℤ × ℕ
  | .east => (1, (2 * p.2 + m - p.1) / 2, 0, 0, 1)
  | .west => (1, (2 * p.2 - m - p.1) / 2, 0, 0, 1)
  | .diagonal => (0, 0, -1, (p.2 - (m - 1) + 1) / 2, (m - 1).toNat)
  | .grown => (1, p.2, 1, if p.2 < 0 then p.2 + 1 else 0, (max p.2 (-p.2)).toNat)
  | .fixed => (1, p.2, 0, 0, 1)

/-- The form of two vectors given by their parts, evaluated through the old quadrilateral. -/
def partsPairing (m : ℤ) (p r : ℤ × ℤ) (d d' : ℤ × ℤ × ℤ × ℤ × ℕ) : ℤ :=
  d.1 * d'.1 * quadForm m (p.1, d.2.1) (r.1, d'.2.1)
    + 2 * (d.2.2.1 * d'.1 * rowPairing p.1 d.2.2.2.1 d.2.2.2.2 (r.1, d'.2.1))
    - 2 * (d.1 * d'.2.2.1 * rowPairing r.1 d'.2.2.2.1 d'.2.2.2.2 (p.1, d.2.1))
    + 2 * (d.2.2.1 * d'.2.2.1 *
        segmentPairing p.1 d.2.2.2.1 d.2.2.2.2 r.1 d'.2.2.2.1 d'.2.2.2.2)

end FlipSeed

end Cluster
