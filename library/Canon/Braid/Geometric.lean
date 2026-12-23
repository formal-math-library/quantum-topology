import Canon.Braid.Perm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The geometric braid of a word

A word in the Artin generators and their inverses is drawn as a braid in space: `n` strands
that run down from the points `0, …, n - 1` of a horizontal line to the same points in another
order, one crossing for each letter.

The strands are described by the point of the plane `ℂ` that each of them occupies at a given
depth below the top. A letter takes one unit of depth, during which the two points concerned
make half a turn about their midpoint while the others stay where they are.

## Main definitions

* `Braid.geometricBraid w`: the braid of the word `w` as a subset of space. Its strands are
  given by `Braid.strand w k`, the strand that starts at the point `k`, as a map from the depth to
  the plane.

The first properties (smoothness, end points, disjointness of the strands) are in
`Canon.Lemmas.Braid.Geometric`.
-/

namespace Braid

/-- The angle through which the two points of a letter have turned about their midpoint at time
`s` of their half turn: it runs smoothly from `0` at `s = 0` to `-π` at `s = 1` for a generator
(flag `true`) and from `0` to `π` for the inverse of a generator (flag `false`), and it is
constant before `0` and after `1`. -/
noncomputable def turnAngle (b : Bool) (s : ℝ) : ℝ :=
  (bif b then -Real.pi else Real.pi) * Real.smoothTransition s

/-- The point of the plane occupied at time `s` of the half turn of the letter `a = (i, b)` by
the point that starts at `k`: the points that start at `i` and at `i + 1` stay opposite to each
other on the circle of radius `1 / 2` about `i + 1 / 2` and turn through `turnAngle b s`; every
other point stays at `k`. -/
noncomputable def halfTurn {n : ℕ} (a : Fin (n - 1) × Bool) (k : Fin n) (s : ℝ) : ℂ :=
  if k.val = a.1.val then
    (a.1.val : ℂ) + 1 / 2 - 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I)
  else if k.val = a.1.val + 1 then
    (a.1.val : ℂ) + 1 / 2 + 1 / 2 * Complex.exp (turnAngle a.2 s * Complex.I)
  else (k.val : ℂ)

/-- The strand that starts at the point `k` in the geometric braid of the word `w`: `strand w k t`
is the point of the plane `ℂ` (first coordinate across the picture, second coordinate away from
the viewer) that the strand occupies at depth `t` below the top. The strands start at the points
`0, …, n - 1` of the real axis. The first letter of `w` acts between the depths `0` and `1`, the
second between `1` and `2`, and so on; a letter `(i, b)` makes the points that are then at `i` and
`i + 1` exchange their places by half a turn about `i + 1 / 2`, and leaves the other points
where they are. For a generator (`b = true`) the point coming from the right passes on the
viewer's side, for the inverse of a generator (`b = false`) the point coming from the left. Above
the top and below the depth `w.length` the strand is constant. -/
noncomputable def strand {n : ℕ} : List (Fin (n - 1) × Bool) → Fin n → ℝ → ℂ
  | [], k, _ => (k.val : ℂ)
  | a :: w, k, t =>
    if t ≤ 1 then halfTurn a k t else strand w (BraidGroup.adjSwap n a.1 k) (t - 1)

/-- The geometric braid of the word `w` on `n` strands, as a subset of space: the standard
picture of the product of the Artin generators and inverses that `w` lists, each letter being the
simple tangle of one crossing next to vertical strands. It is one representative of the class of
`w`; arbitrary braids are `TangleB.IsBraidSet` and `Braid.IsGeometricBraidOf`. It is the union of
its `n` strands, drawn in the box `[-1/2, n - 1/2] × [-1, 1] × [0, 1]`, which is the box
`[0, n] × [-1, 1] × [0, 1]` moved by `-1/2` along the first axis; moved back, it is a tangle
there, and squeezed to unit width it is a braid in the sense of `TangleB.IsBraidSet`. The third
coordinate is the height. The strands start at the points `(k, 0, 1)` of the open top face and end
at the points `(k, 0, 0)` of the open bottom face, for `k = 0, …, n - 1`; in between they are in
the open box, and each of them meets every horizontal plane exactly once. The
letters of `w` are drawn from the top to the bottom and take equal shares of the height. During a
letter `(i, b)` the two strands that are then over the points `i` and `i + 1` exchange their
places by half a turn about the vertical line over `i + 1 / 2`, and the other strands are
vertical; for a generator (`b = true`) the strand coming from the right passes on the viewer's
side, and for the inverse of a generator the strand coming from the left does. The point of the
strand `k` at height `1 - s` is `(x, y, 1 - s)` with `x + y i = strand w k (w.length * s)`. The
braid of the empty word consists of `n` vertical segments.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.29
See more: cdm-vassiliev-book p.30
Convention: the box is -1/2 ≤ x ≤ n-1/2, -1 ≤ y ≤ 1, 0 ≤ z ≤ 1 (unit width after affine rescaling), strands inside but for their ends 0, …, n-1 on y = 0 at top and bottom; seen from negative y, z up; equal letter heights, first on top; `(i, true)` is σ_{i+1}, positive crossing X₊ (strand from right in front). -/
noncomputable def geometricBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    p = !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s]}

end Braid
