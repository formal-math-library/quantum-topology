import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.HornExtension
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapPullback
import Canon.Lemmas.HigherCat.StrictSegalSpace

/-!
# Rigid braided monoidal (∞,1)-categories and their fixed points form Segal spaces

Strings of functors are determined by the functors in them, and the source of functors is a Kan
fibration.  So the rigid braided monoidal (∞,1)-categories form a Segal space, and so do the
homotopy fixed points of the rotations, the ribbon (∞,1)-categories.

## Main results

* `Supplements.isSegalSpace_braidedSpace`
* `Supplements.isSegalSpace_fixedPointSpace`
-/

open CategoryTheory Simplicial CartesianMonoidalCategory HigherCat HomotopicalAlgebra
open FusionFieldTheory (fibration_mapFixedPoints isPullback_equivariantPostcomp
  kanComplex_equivariantHom_of_free)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- Rigid braided monoidal (∞,1)-categories form a Kan complex. -/
instance kanComplex_braidedSpace : SSet.KanComplex (braidedSpace _⦋0⦌) :=
  have := kanComplex_brd
  isFibrant_of_fibration brdStrings.inv

/-- The source of functors is a Kan fibration. -/
theorem fibration_source_braidedSpace :
    Fibration (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
  have := fibration_ends_braidedSpace
  have := fibration_fst (braidedSpace _⦋0⦌) (braidedSpace _⦋0⦌)
  rw [← lift_fst (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)]
  infer_instance

/-- Strings of functors are pairs of strings that meet. -/
theorem isPullback_braidedSpace (m : ℕ) :
    IsPullback (braidedSpace.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      (braidedSpace.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) :=
  isPullback_of_isStrictSegal (X := braidedSpace) (fun p =>
    (inferInstance : SSet.IsStrictSegal (nerve (CalculusFunctors p.unop)))) m 1

/-- **Rigid braided monoidal (∞,1)-categories form a Segal space.** -/
theorem isSegalSpace_braidedSpace : IsSegalSpace braidedSpace :=
  isSegalSpace_of_isPullback kanComplex_braidedSpace fibration_source_braidedSpace
    isPullback_braidedSpace

/-- **The homotopy fixed points of the rotations form a Segal space.** -/
theorem isSegalSpace_fixedPointSpace : IsSegalSpace fixedPointSpace :=
  have := fibration_source_braidedSpace
  isSegalSpace_of_isPullback
    (kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective _ p)
    (fibration_mapFixedPoints _) fun m => isPullback_equivariantPostcomp (isPullback_braidedSpace m)

end Supplements
