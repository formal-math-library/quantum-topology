/-
Values of arrows up to invertible classes at the target.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Reduction

/-!
# The value of an arrow does not change along an invertible class at its target

The component of edges of a class of arrows does not change under composition with an invertible
class, so neither does being the image of a bimodule category.

* `HigherFusion.FusEmbedding.isArrowValue_of_comp_isIso`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {Φ Ψ : TensorCat.FinTensorCat.{0, 0, 1} ℂ} {M : TensorCat.FinBimodCat ℂ Φ Ψ}

/-- An arrow that an invertible class at its target carries to the image of a bimodule category is
the image of that bimodule category. -/
theorem isArrowValue_of_comp_isIso {u x z : (C.obj (1 : ℕ)).Obj}
    {f : ((C.obj (1 : ℕ)).homSpace u x).Obj} {c : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    {r : ((C.obj (1 : ℕ)).homSpace u z).Obj} [IsIso (hoCat.homMk c)]
    (e : hoCat.homMk f ≫ hoCat.homMk c = hoCat.homMk r)
    (h : E.IsArrowValue M (objMap (homSpaceArrow _ u z) r)) :
    E.IsArrowValue M (objMap (homSpaceArrow _ u x) f) := by
  have hX := E.isPart.1.2 (1 : ℕ)
  have hA := isCompleteNFoldSegal_firstArrows (n := 2) hX
  obtain ⟨y, hy, hyr⟩ := h
  have hπ : SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) u z) r) =
      SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) u x) f) := by
    have h₁ := FusionFieldTheory.Dualizable.arrowClass_comp_right (n := 2) hX (hoCat.homMk f)
      (hoCat.homMk c)
    rw [e] at h₁
    exact ((FusionFieldTheory.Dualizable.arrowClass_homMk (n := 2) hX r).symm.trans
      (h₁.trans (FusionFieldTheory.Dualizable.arrowClass_homMk (n := 2) hX f)))
  exact ⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal hA hyr
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hA _ _).2 hπ)⟩

end HigherFusion.FusEmbedding

end
