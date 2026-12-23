/-
Lollipop trees drawn below a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PetalCells
import Canon.Bridge.Proofs.GilmerMasbaum.TreeShape

/-!
# Trees drawn below a row of holes

The two trees of an edge of a lollipop tree are drawn in the planar region below the cut at
`-101 / 100`: each vertex in a box with a window below and two windows above, each edge a strip
rising from a window of its lower vertex to the window below its upper one, within the columns of
the leaves over it, the edge of the roots a strip below both, and each loop a strip that rises
from the two windows of its vertex through the cut and goes round one hole.  The strips are read
upwards, the loops from the left.  Only the windows are prescribed: the boxes, the levels and the
columns are what a picture needs to be cut into tangles one above another and side by side.

## Main definitions

* `Canon.BHMVPlanar.treeColumn`: the column over some neighbouring holes;
* `Canon.BHMVPlanar.DrawnTree`: one of the trees is drawn over the holes from a given one on;
* `Canon.BHMVPlanar.IsTreeDrawing`: the whole graph is drawn.
-/

noncomputable section

open Set

namespace Canon.BHMVPlanar

variable {g nV nE : ℕ}

/-- The vertical column over `n` holes after the first `k`. -/
def treeColumn (k n : ℕ) : Set (ℝ × ℝ) :=
  {q | 3 * (k : ℝ) + 8 / 5 ≤ q.1 ∧ q.1 ≤ 3 * (k : ℝ) + 3 * n + 7 / 5}

/-- The closed square on which a strip is read. -/
def stripSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

variable (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE) (X Y : Fin nV → ℝ) (η τ : ℝ)
  (strip : Fin nE → ℝ × ℝ → ℝ × ℝ)

/-- The strip `e` rises from the window at `x` and the level `y` to the window below the vertex
`w`, in the column over `n` holes after the first `k`. -/
def IsRisingStrip (e : Fin nE) (x y : ℝ) (w : Fin nV) (k n : ℕ) : Prop :=
  y < Y w - η ∧
    (∀ s ∈ Icc (-1 : ℝ) 1,
      strip e (0, s) = (x + s / 20, y) ∧ strip e (1, s) = (X w + s / 20, Y w - η)) ∧
    ∀ p ∈ stripSquare, strip e p ∈ treeColumn k n ∧ (strip e p).2 ∈ Icc y (Y w - η) ∧
      ((strip e p).2 = y → p.1 = 0) ∧ ((strip e p).2 = Y w - η → p.1 = 1)

/-- The loop at the leaf `v` over the hole number `k` goes from the left window up through the cut
at the part `τ`, round the hole and down through the cut at `1 - τ` to the right window. -/
def IsArchStrip (e : Fin nE) (v : Fin nV) (k : ℕ) : Prop :=
  Y v + η < -(101 / 100) ∧
    (∀ s ∈ Icc (-1 : ℝ) 1,
      strip e (0, s) = (X v - 9 / 8 + s / 20, Y v + η) ∧
      strip e (τ, s) = (X v - 9 / 8 + s / 20, -(101 / 100)) ∧
      strip e (1 - τ, s) = (X v + 9 / 8 - s / 20, -(101 / 100)) ∧
      strip e (1, s) = (X v + 9 / 8 - s / 20, Y v + η)) ∧
    (∀ p ∈ stripSquare, p.1 ≤ τ ∨ 1 - τ ≤ p.1 →
      strip e p ∈ treeColumn k 1 ∧ (strip e p).2 ∈ Icc (Y v + η) (-(101 / 100)) ∧
        (p.1 ≤ τ → (strip e p).1 < X v) ∧ (1 - τ ≤ p.1 → X v < (strip e p).1) ∧
        ((strip e p).2 = Y v + η → p.1 = 0 ∨ p.1 = 1) ∧
        ((strip e p).2 = -(101 / 100) → p.1 = τ ∨ p.1 = 1 - τ)) ∧
    ∀ p ∈ stripSquare, p.1 ∈ Icc τ (1 - τ) → strip e p ∈ petalCell (X v) ∧
      ((strip e p).2 = -(101 / 100) → p.1 = τ ∨ p.1 = 1 - τ)

/-- One tree is drawn over the holes after the first `k`: a vertex stands over the gap between
the leaves of its children, and a leaf over its hole. -/
def DrawnTree : EdgeTree nE g → ℕ → Prop
  | .leaf h i, k =>
    X (ends h.1 h.2) = 3 * ((k : ℝ) + 1) ∧ IsArchStrip X Y η τ strip (loop i) (ends h.1 h.2) k
  | .node h l r, k =>
    X (ends h.1 h.2) = 3 * ((k : ℝ) + l.leaves.length) + 3 / 2 ∧
      IsRisingStrip X Y η strip l.label.1 (X (ends h.1 h.2) - 9 / 8) (Y (ends h.1 h.2) + η)
        (ends l.label.1 l.label.2) k l.leaves.length ∧
      IsRisingStrip X Y η strip r.label.1 (X (ends h.1 h.2) + 9 / 8) (Y (ends h.1 h.2) + η)
        (ends r.label.1 r.label.2) (k + l.leaves.length) r.leaves.length ∧
      DrawnTree l k ∧ DrawnTree r (k + l.leaves.length)

/-- The trees `L` and `R` of an edge are drawn side by side, with that edge below them, and the
discs of the vertices lie in their boxes and reach the two levels only in the windows. -/
structure IsTreeDrawing (disc : Fin nV → Set (ℝ × ℝ)) (L R : EdgeTree nE g) : Prop where
  /-- The boxes have height. -/
  height_pos : 0 < η
  /-- The loops cross the cut twice. -/
  part_mem : τ ∈ Ioo (0 : ℝ) (1 / 2)
  /-- A disc lies in the box of its vertex and reaches its two sides only in the windows. -/
  disc_mem : ∀ v, ∀ q ∈ disc v, |q.1 - X v| ≤ 7 / 5 ∧ q.2 ∈ Icc (Y v - η) (Y v + η) ∧
    (q.2 = Y v - η → |q.1 - X v| ≤ 1 / 20) ∧
    (q.2 = Y v + η → |q.1 - (X v - 9 / 8)| ≤ 1 / 20 ∨ |q.1 - (X v + 9 / 8)| ≤ 1 / 20)
  /-- The two roots are on one level. -/
  root_level : Y (ends L.label.1 L.label.2) = Y (ends R.label.1 R.label.2)
  /-- The edge of the roots joins their windows below, from the left. -/
  root_ends : ∀ s ∈ Icc (-1 : ℝ) 1,
    strip L.label.1 (0, s) =
        (X (ends L.label.1 L.label.2) + s / 20, Y (ends L.label.1 L.label.2) - η) ∧
      strip L.label.1 (1, s) =
        (X (ends R.label.1 R.label.2) - s / 20, Y (ends L.label.1 L.label.2) - η)
  /-- The edge of the roots lies below them, above the bottom of the rectangle. -/
  root_mem : ∀ p ∈ stripSquare, strip L.label.1 p ∈ lowBox g ∧
    -(19 / 10) < (strip L.label.1 p).2 ∧ (strip L.label.1 p).2 ≤ Y (ends L.label.1 L.label.2) - η ∧
    ((strip L.label.1 p).2 = Y (ends L.label.1 L.label.2) - η → p.1 = 0 ∨ p.1 = 1)
  /-- The left tree. -/
  left : DrawnTree ends loop X Y η τ strip L 0
  /-- The right tree. -/
  right : DrawnTree ends loop X Y η τ strip R L.leaves.length

end Canon.BHMVPlanar

end
