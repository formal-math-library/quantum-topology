/-
Splitting over `Fus` from homotopic monads.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.RegularAdjunction
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.SplitsOverFus

/-!
# Splitting over `Fus` from homotopic monads

A homotopy of the monad of an adjunction with that of the adjunction at a regular arrow becomes an
equality after moving the second adjunction along it, as the walking monad includes in the walking
adjunction.

* `HigherFusion.FusEmbedding.splitsOverFus_of_homotopic_monads`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- The walking monad is part of the walking adjunction. -/
theorem mono_monadToAdjunction : Mono monadToAdjunction := by
  have : ∀ K, Mono (monadToAdjunction.app K) := fun K => by
    have : ∀ m, Mono ((monadToAdjunction.app K).app m) := fun m =>
      (mono_iff_injective _).2 fun a b e =>
        have he : a.1.ofMonad a.2 = b.1.ofMonad b.2 := e
        Subtype.ext (MonadModulesCell.ext_of_val (congrArg FreeAdjunctionCell.obj he :)
          (congrArg FreeAdjunctionCell.len he :) fun r s h i j h' x y exy => by
            obtain ⟨v, hv⟩ := a
            obtain ⟨v', hv'⟩ := b
            cases v
            cases v'
            cases he
            cases Fin.ext exy
            rfl)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Idempotents split over `Fus`** in a fusion tensor cocomplete target, if the monad of an
adjunction at every nonzero arrow out of a unit into such an object is homotopic to that of any
adjunction at some arrow with regular value. -/
theorem splitsOverFus_of_homotopic_monads (hco : E.IsFusionTensorCocomplete)
    (hcore : ∀ (z z' d : (E.part.obj (1 : ℕ)).Obj) (e : (E.model.obj (1 : ℕ)).Obj),
      IsUnitObj E.part d →
      ∀ (_ : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z')),
      (letI := tensorCategory E.part_complete;
        Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z')) →
      ∀ f : ((E.part.obj (1 : ℕ)).homSpace d z).Obj,
        ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f))) →
      ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (a p : (E.part.obj (1 : ℕ)).Obj)
        (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj),
        IsFusionCat Ψ ∧ IsUnitObj E.part a ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
        ∀ aP : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
          SSet.π₀.mk ((aP.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
              FreeAdjunctionCell.leftAdjoint) =
            SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
              (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
                (objMap (homSpaceArrow _ a p) r)) →
          ∃ aL : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
            SSet.π₀.mk ((aL.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
                FreeAdjunctionCell.leftAdjoint) =
              SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
                (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
                  (objMap (homSpaceArrow _ d z) f)) ∧
            SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ aL)) =
              SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ aP))) :
    E.SplitsOverFus := by
  refine E.splitsOverFus_of_agreement hco fun z z' d e hd hzz he f hf => ?_
  obtain ⟨Ψ, a, p, r, hΨ, ha, hr, hcore⟩ := hcore z z' d e hd hzz he f hf
  obtain ⟨aP, hP, α, hα, hαP⟩ := E.exists_strictAdjunction_regular hΨ hr
  obtain ⟨aL, hL, h⟩ := hcore aP hP
  replace h := h.symm
  have := mono_monadToAdjunction
  obtain ⟨aP', hμ, hP'⟩ := BarResolution.exists_extension_of_homotopic monadToAdjunction
    (isInjectivelyFibrant_fibrantModel (E.part_complete.2 (1 : ℕ))) aP
    (monadToAdjunction ≫ aL) h
  refine ⟨Ψ, a, p, r, aL, aP', hΨ, ha, hr, hL, ?_, hμ.symm, α, hα, ?_⟩
  · have h' := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := fibrantModel (E.part.obj (1 : ℕ)))
      (op (CobordismProgram.arrowIndex 2)) (FreeAdjunctionCell.leftAdjoint :
        (adjunctionShape.obj (op (CobordismProgram.arrowIndex 2))) _⦋0⦌))) hP'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact ((congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans aP' _ _).symm).trans
      (h'.trans (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans aP _ _)))).trans hP
  · refine Eq.trans ?_ hαP
    have h' := congrArg (SSet.mapπ₀ (coherentNat.postcomp monadShape
      (Canon.InjectiveReplacement.map (E.partι.app (1 : ℕ))))) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
      coherentNat.postcomp_ofNatTrans, Category.assoc, Category.assoc] at h'
    rw [← Category.assoc, hμ, Category.assoc]
    exact h'.symm

end FusEmbedding

end HigherFusion

end
