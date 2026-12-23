import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Canon.Export.Higher.IsRightFibrationOverVertexForget.Statements

/-!
# Proof that the projection from a slice over a vertex is a right fibration
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Export

/-- The projection of the slice over a vertex of a quasicategory is a right fibration.

Route: `SSet.isRightFibration_overVertex_forget`, carried over by the
isomorphism `Export.SliceOverVertexBridge.iso` in `Export.isRightFibration_of_app_star`. -/
theorem isRightFibration_overVertex_forget_proved (X : SSet.{u}) [SSet.Quasicategory X]
    (x : X _⦋0⦌) : InfinityCat.IsRightFibration (sliceOverVertexForget x) := by
  refine isRightFibration_of_app_star x _ fun n η t ↦ ?_
  obtain rfl : t = Limits.Types.terminalIso.inv PUnit.unit :=
    Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  exact Functor.map_id_apply (SliceOverVertexBridge.aug X) (op (WithInitial.of n)) _

end Export
