/-
Framed field theories have their values in the fully dualizable part.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.HigherFusion.GappedBoundary.NonBoundingValue
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence

/-!
# Framed field theories have their values in the fully dualizable part

* `HigherFusion.FdPart.exists_imageTheory_eq`: every framed theory with values in a symmetric
  monoidal 3-category is the image of one with values in the fully dualizable part.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace HigherFusion

/-- **Framed field theories have their values in the fully dualizable part.** -/
theorem FdPart.exists_imageTheory_eq {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FdPart C)
    (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) : ∃ T, imageTheory E.partι T = F := by
  obtain ⟨D, ι, -, hD, hd, h⟩ := CobordismGeneral.DualPart.exists_framedPart C E.isPart.1
  obtain ⟨κ, rfl⟩ := exists_comp_eq_of_isFullyDualizablePart E.isPart
    ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2 ⟨hD, hd⟩) ι
  have hi (m K) := isComponentInclusion_of_isFullyDualizablePart E.isPart m K
  have : IsIso (symmMonoidalFun.postcomp (PBordFrGamma 3 3) E.partι) := by
    refine CobordismLow.DimensionTwo.DualPart.isIso_postcomp (fun d => hi d.1 d.2) fun Z d x => ?_
    obtain ⟨m, K⟩ := d
    obtain ⟨p, ⟨c⟩⟩ := x
    obtain ⟨f, rfl⟩ := Quot.mk_surjective c
    obtain rfl : f = toZero K.unop := funext fun _ => Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := h Z m K p
    exact ⟨((κ.app m).app K).app _ y, hy⟩
  refine ⟨(inv (symmMonoidalFun.postcomp (PBordFrGamma 3 3) E.partι)).app _ F, ?_⟩
  exact congrArg (fun t => t.app (op ⦋0⦌) F) (IsIso.inv_hom_id (symmMonoidalFun.postcomp _ E.partι))

end HigherFusion
