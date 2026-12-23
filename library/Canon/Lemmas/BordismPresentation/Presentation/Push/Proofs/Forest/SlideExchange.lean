/-
Two factors slide past pants, one after the other.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairLayer
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Assembly

/-!
# Two slides commute with the exchange

Two factors slide past pants at the head one after the other.  In the two layers, the bracketing of
the pair and the multiplication, the two orders differ by the braid relation, so they do in the
slides.

## Main results

* `Push.Forest.pantsSlide_exchange`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (m : tensorObj a a ⟶ a)

/-- The square of the pants at the head in its two layers. -/
theorem pantsHeadNat_layers {c c' : M} (h : c ⟶ c') :
    pantsHeadNat m h =
      BicatSquare.paste (pairExchangeSquare a a h) (elbowExchangeSquare m h) := by
  have e₁ : elbowExchangeSquare m h =
      BicatSquare.changeSides (tensorIso (tensorId a a) (Iso.refl h)) (Iso.refl _)
        (BicatSquare.tensor
          (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
          (BicatSquare.id h)) := by
    simp only [elbowExchangeSquare]
    rw [show BicatSquare.idSides m = BicatSquare.changeSides (tensorId a a) (Iso.refl _)
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm) by ext; simp]
    rw [← BicatSquare.changeSides_refl (BicatSquare.id h), BicatSquare.tensor_changeSides,
      BicatSquare.changeSides_refl (BicatSquare.id h)]
    congr 1
    ext; exact HomFunctor.tensorHom₂_id _ _
  rw [e₁]
  simp only [pantsHeadNat, pairExchangeSquare]
  rw [BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]

/-- The two factors slid past pants commute with their exchange. -/
theorem pantsSlide_exchange :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (pantsHead m X)))
        (f := swapHead a a (tensorObj a (tensorObj a X)))
        (g := swapHead a a (tensorObj a X))
        (swapHeadNat (𝟙 a) (𝟙 a) (pantsHead m X)).symm
        (secondFirst a (pantsSlide m X) (pantsSlide m (tensorObj a X))))
      (BicatSquare.comp
        (secondFirst a (pantsSlide m X) (pantsSlide m (tensorObj a X)))
        (pantsHeadNat m (swapHead a a X)))
      (pairBraid a a a a X).hom (swapHeadBraid a a a X ≪≫ (α_ _ _ _).symm).hom := by
  have H := (isNatural_pairLayer a a a a X).paste (swapElbowSquare_exchange m a a X)
  simp only [secondFirst] at H ⊢
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste,
    BicatSquare.comp_paste] at H
  have L : ∀ (A : BicatSquare (tensorHom (𝟙 a) (associator a a X).inv)
        (associator a a (tensorObj a X)).inv (swapPair a a a X) (swapHead a (tensorObj a a) X))
      (B : BicatSquare (tensorHom (𝟙 a) (tensorHom m (𝟙 X))) (tensorHom m (𝟙 (tensorObj a X)))
        (swapHead a (tensorObj a a) X) (swapHead a a X)),
      BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) A)
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) B))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _) (BicatSquare.paste A B)))
        (compTensorLeftTwice a a _ _) (compTensorLeft a _ _) := fun A B => by
    have h := (isCompatible_compTensorLeft (𝟙 a) A B).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_changeEnds (compTensorLeft a _ _) (Iso.refl _)
          (BicatSquare.paste A B)))
    simpa [compTensorLeftTwice, tensorIso_refl] using h
  have hslide := (L (swapPairSquare a a a X) (swapElbowSquare m a X)).comp
    (BicatSquare.isCompatible_changeEnds (compTensorLeft a _ _) (Iso.refl _)
      (BicatSquare.paste (swapPairSquare a a a (tensorObj a X))
        (swapElbowSquare m a (tensorObj a X))))
  refine BicatSquare.IsNatural.congr (P := compTensorLeftTwice a a _ _) (Q := Iso.refl _) ?_ ?_ H
  · exact (swapHeadNat_symm_paste a a _ _).comp hslide
  · rw [pantsHeadNat_layers]
    exact hslide.comp (BicatSquare.isCompatible_refl _)

end BordismPresentation.Push.Forest
