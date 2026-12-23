import Canon.Bridge.Proofs.ShadowStateSum.Pattern.ShiftPicture
import Canon.Bridge.Proofs.ShadowStateSum.RowData

/-!
# The shapes in the row of a triangulation

The row of a triangulated shadow uses six shapes of blocks.  Each has a pattern, the fingers in
use, the first arcs of the pattern in use and the strands of a finger at which these arcs end.

## Main definitions

* `Canon.ShadowRow.RowShape`: the shapes, with `RowShape.pattern`, `RowShape.fingers`,
  `RowShape.arcCount`, `RowShape.strands` and `RowShape.halves`.

## Main results

* `Canon.ShadowRow.RowShape.mem_strands_iff`: the used arcs are those that end at used strands.
-/

noncomputable section

namespace Canon.ShadowRow

open Geometry.SimplicialComplex.ShadowPicture

/-- The three strands of a bundle of three: `1 2 3` for `true`, `0 1 2` for `false`. -/
def threeSlots (a : Bool) : Finset (Fin 4) :=
  cond a {1, 2, 3} {0, 1, 2}

theorem mem_threeSlots_rev (a : Bool) (m : Fin 4) :
    m.rev ∈ threeSlots a ↔ m ∈ threeSlots (!a) := by
  revert a m; decide

/-- The shapes of blocks in the row of a triangulation. -/
inductive RowShape
  | theta (a c : Bool)
  | cross (high a c : Bool)
  | mid
  | circle
  | bar
  | shift

namespace RowShape

/-- The pattern of a shape, before any arc is turned. -/
def pattern : RowShape → BlockPattern
  | theta a c => thetaPattern a c
  | cross high a c => crossPattern high a c
  | mid => thetaMidPattern
  | circle => circlePattern
  | bar => barPattern
  | shift => shiftPattern

/-- The fingers in use. -/
def fingers : RowShape → Finset (Fin 5)
  | theta _ _ | cross _ _ _ | shift => {0, 1}
  | mid | circle | bar => {0, 1, 2}

/-- The number of arcs in use, the first of the pattern. -/
def arcCount : RowShape → ℕ
  | theta _ _ | cross _ _ _ | circle => 3
  | mid | shift => 4
  | bar => 5

/-- The strands in use at a finger. -/
def strands : RowShape → Fin 5 → Finset (Fin 4)
  | theta a c, k | cross _ a c, k => ![threeSlots a, threeSlots c, ∅, ∅, ∅] k
  | mid, k => ![threeSlots true, {1, 2}, threeSlots false, ∅, ∅] k
  | circle, k => ![{1, 2}, {1, 2}, {1, 2}, ∅, ∅] k
  | bar, k => ![threeSlots true, Finset.univ, threeSlots false, ∅, ∅] k
  | shift, k => ![Finset.univ, Finset.univ, ∅, ∅, ∅] k

/-- The half turns that the crossings of a shape give an arc: the two crossed legs of a cross less
one, the third one more, the leg that a shift carries less two. -/
def halves : RowShape → Fin 10 → ℤ
  | cross high _ _, j =>
    cond high ![1, -1, -1, 0, 0, 0, 0, 0, 0, 0] ![-1, -1, 1, 0, 0, 0, 0, 0, 0, 0] j
  | shift, j => ![0, 0, 0, -2, 0, 0, 0, 0, 0, 0] j
  | _, _ => 0

/-- The used arcs are those with an end at a used strand of a used finger, and then both are. -/
theorem mem_strands_iff (s : RowShape) (j : Fin 10) (e : Bool) :
    (s.pattern.endAt j e).1 ∈ s.fingers ∧
        (s.pattern.endAt j e).2 ∈ s.strands (s.pattern.endAt j e).1 ↔ (j : ℕ) < s.arcCount := by
  cases s with
  | theta a c => revert a c j e; decide
  | cross h a c => revert h a c j e; decide
  | mid => revert j e; decide
  | circle => revert j e; decide
  | bar => revert j e; decide
  | shift => revert j e; decide

end RowShape

end Canon.ShadowRow
