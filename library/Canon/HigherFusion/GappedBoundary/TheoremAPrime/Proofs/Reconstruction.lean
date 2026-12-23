/-
An arrow of the part has the value of an exact factor once idempotents split in the target.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ExactFactor
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.ArrowValue

/-!
# Reconstruction from an exact factor

If an arrow `r : a ⟶ p` of the fully dualizable part is an exact factor of `f : a ⟶ b`, and the
exact idempotents of the arrows into units split in the target, `f` has the values of `r`.

* `HigherFusion.FusEmbedding.isArrowValue_of_isExactFactor`
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Reconstruction from an exact factor**: when exact idempotents of arrows into units split in
the target, an arrow has the values of its exact factors. -/
theorem isArrowValue_of_isExactFactor {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    {a b p b' p' : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj}
    (h : IsExactFactor (n := 0) (E.part_complete.2 (1 : ℕ)) f r)
    (hM : E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)))
    (hp : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk p) (hoCat.mk p'))
    (hb : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk b) (hoCat.mk b'))
    (h₁ : ∀ z d, IsUnitObj E.part d →
      (letI := tensorCategory E.part_complete;
        Nonempty (hoCat.mk z ≅ hoCat.mk p' ⊗ hoCat.mk b)) →
      SplitsIdempotents (homSpaceMap (E.partι.app (1 : ℕ)) z d))
    (h₂ : ∀ z d, IsUnitObj E.part d →
      (letI := tensorCategory E.part_complete;
        Nonempty (hoCat.mk z ≅ hoCat.mk b' ⊗ hoCat.mk p)) →
      SplitsIdempotents (homSpaceMap (E.partι.app (1 : ℕ)) z d)) :
    E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f)) := by
  obtain ⟨c, hc, hfc⟩ := IsExactFactor.exists_isIso_comp (n := 0) (E.isPart.1.2 (1 : ℕ))
    (E.partι.app (1 : ℕ)) h
    (splitsIdempotents_of_transposition E.part_complete E.isPart.1 E.partι hp h₁)
    (splitsIdempotents_of_transposition E.part_complete E.isPart.1 E.partι hb h₂)
  exact E.isArrowValue_of_comp_isIso hfc hM

end HigherFusion.FusEmbedding

end
