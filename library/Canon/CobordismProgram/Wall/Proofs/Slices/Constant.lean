import Canon.CobordismGeneral.Values.Proofs.Classes.RegularBoxes
import Canon.CobordismProgram.Wall.Proofs.Slices.Local

/-!
# Bordisms with walls without critical points are constant in the last direction

## Main results

* `CobordismProgram.Walls.isConstantLast_regularWallSub`
-/

noncomputable section

namespace CobordismProgram.Walls

/-- **The bordisms with walls without critical points of the last time are constant in the last
direction.** -/
theorem isConstantLast_regularWallSub (n : ℕ) :
    CobordismGeneral.Values.IsConstantLast (regularWallSub n).toDiagram :=
  CobordismGeneral.Values.IsConstantLast.of_forgetLast (toRegularWall n) fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRegularWallOn_app d)

end CobordismProgram.Walls
