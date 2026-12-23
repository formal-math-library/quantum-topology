import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.TargetValue
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrow

/-!
# The target of a labelled point

## Main results

* `HigherFusion.π₀_mk_targetMap_labelPoint`: the target of a labelled point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram CobordismLow.DualLink TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The target of a labelled point is the object of the target, up to a path. -/
theorem π₀_mk_targetMap_labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌)
      (labelPoint P M)) = SSet.π₀.mk (P.obj E) := by
  have h := endVertex_edgeClassOf P.complete (oneClass P M) 1
  rw [show edgeClassOf P.complete (oneClass P M) = _ from (π₀_mk_labelPoint P M).symm,
    SSet.mapπ₀_mk] at h
  refine Eq.trans ?_ h
  refine congrArg SSet.π₀.mk ?_
  refine (congrArg (fun φ : zeroIndex 3 ⟶ arrowIndex 2 =>
    ((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) (labelPoint P M))
    (?_ : HalfInterval.targetHom 2 = endVertex 1 ≫ columnIndex.hom.app ⦋1⦌)).trans ?_
  · exact hom_three_ext (SimplexCategory.eq_const_of_zero _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  · exact congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P M))
      ((A.obj (1 : ℕ)).map_comp (columnIndex.hom.app ⦋1⦌).op (endVertex 1).op)

end HigherFusion
