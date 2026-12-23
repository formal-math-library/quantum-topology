/-
The squares of caps and cups at the head in 2-cells and composites.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural

/-!
# Caps and cups at the head past cells

The squares by which what follows passes a cap or a cup at the head are natural in 2-cells, and
that of the cap at a composite is the composite of the squares.

## Main results

* `Push.Forest.capHeadNat_natural`, `Push.Forest.cupHeadNat_natural`,
  `Push.Forest.capHeadNat_comp`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a c c' c'' : M}
  (i : unit ⟶ a) (e : a ⟶ unit)

/-- The square of the cap at the head is natural in 2-cells. -/
theorem capHeadNat_natural {h h₁ : c ⟶ c'} (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (capHeadNat e h) (capHeadNat e h₁) (tensorHom₂ (𝟙 (𝟙 a)) ζ) ζ :=
  ((BicatSquare.isNatural_refl (BicatSquare.idSides e)).tensor
    (BicatSquare.isNatural_id ζ)).paste
      (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural ζ)

/-- The square of the cup at the head is natural in 2-cells. -/
theorem cupHeadNat_natural {h h₁ : c ⟶ c'} (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (cupHeadNat i h) (cupHeadNat i h₁) ζ (tensorHom₂ (𝟙 (𝟙 a)) ζ) :=
  have hl : BicatSquare.IsNatural (leftUnitorNat h).mate (leftUnitorNat h₁).mate ζ
      (tensorHom₂ (𝟙 (𝟙 unit)) ζ) :=
    BicatSquare.mate_natural _ _ _ _
      (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural ζ)
  hl.paste
    ((BicatSquare.isNatural_refl (BicatSquare.idSides i)).tensor (BicatSquare.isNatural_id ζ))

/-- The square of the cap at a composite. -/
theorem capHeadNat_comp (F : c ⟶ c') (G : c' ⟶ c'') :
    capHeadNat e (F ≫ G) =
      BicatSquare.changeSides (compTensorLeft a F G) (Iso.refl _)
        (BicatSquare.comp (capHeadNat e F) (capHeadNat e G)) := by
  have hi : BicatSquare.idSides e =
      BicatSquare.changeSides (λ_ (𝟙 a)) (λ_ (𝟙 unit))
        (BicatSquare.comp (BicatSquare.idSides e) (BicatSquare.idSides e)) := by
    ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have e₂ : elbowExchangeSquare e (F ≫ G) =
      BicatSquare.changeSides (compTensorLeft a F G) (compTensorLeft unit F G)
        (BicatSquare.comp (elbowExchangeSquare e F) (elbowExchangeSquare e G)) := by
    simp only [elbowExchangeSquare]
    conv_lhs => rw [hi]
    rw [← BicatSquare.id_comp F G,
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id F) (BicatSquare.id G)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [capHeadNat]
  rw [e₂, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp',
    BicatSquare.paste_changeSides, BicatSquare.comp_paste]

end BordismPresentation.Push.Forest
