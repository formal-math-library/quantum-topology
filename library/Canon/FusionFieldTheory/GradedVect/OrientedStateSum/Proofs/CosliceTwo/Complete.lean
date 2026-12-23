import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsObjects

/-!
# The two-level lax coslice is complete

The levels of the two-level lax coslice are cartesian targets with complete lines, Segal cells,
complete objects and an essentially constant first member, so their total spaces form a symmetric
monoidal complete two-fold Segal space.

## Main results

* `FusionFieldTheory.CosliceTwo.isSymmetricMonoidalComplete_levels`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- **The two-level lax coslice is a symmetric monoidal complete two-fold Segal space.** -/
theorem isSymmetricMonoidalComplete_levels :
    IsSymmetricMonoidalComplete (familyObj (levels Z)) :=
  isSymmetricMonoidalComplete_familyObj (levels Z) (fun n ↦ isTarget_levels hZ hZ' n)
    (fun n ↦ isCartesian_levels hZ hZ' n)
    (fun n r i ↦ isCompleteSegalSpace_levels hZ hZ' n r i) (isSegalSpace_cells_levels hZ hZ')
    (fun r ↦ isCompleteSegalSpace_cells_levels hZ hZ' r)
    (fun r ↦ isEssentiallyConstant_levels_zero r)

end FusionFieldTheory.CosliceTwo
