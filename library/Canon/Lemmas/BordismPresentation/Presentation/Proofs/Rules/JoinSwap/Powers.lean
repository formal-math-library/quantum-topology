/-
Squares of actions pulled along composites of 1-cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ScalarSlide

/-!
# Comparisons along composites in the acting factor

When pulling a square of actions along two 1-cells of the acting factor compares with pasting on
two squares, so does pulling along their composite; along an identity it changes nothing.

## Main definitions

* `BordismPresentation.ScalarSlide.pastNone`, `pastBoth`: the comparison cells.

## Main results

* `BordismPresentation.ScalarSlide.isCompatible_pull_id`, `isCompatible_pull_comp`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.ScalarSlide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
  {a b c X Y Z W : M} {p : tensorObj a X ⟶ Z} {p' : tensorObj a Y ⟶ W} {F : X ⟶ Y} {G : Z ⟶ W}

/-- Nothing in the acting factor before an action is nothing after it. -/
abbrev pastNone (p : tensorObj a X ⟶ Z) : tensorHom (𝟙 a) (𝟙 X) ≫ p ≅ p ≫ 𝟙 Z :=
  whiskerRightIso (tensorId a X) p ≪≫ λ_ p ≪≫ (ρ_ p).symm

/-- Two 1-cells in the acting factor before an action are two after it, one at a time. -/
abbrev pastBoth {t₁ : c ⟶ b} {t₂ : b ⟶ a} {p₁ : tensorObj b X ⟶ Z} {p₀ : tensorObj c X ⟶ Z}
    {k₁ k₂ : Z ⟶ Z} (z₁ : tensorHom t₁ (𝟙 X) ≫ p₁ ≅ p₀ ≫ k₁)
    (z₂ : tensorHom t₂ (𝟙 X) ≫ p ≅ p₁ ≫ k₂) :
    tensorHom (t₁ ≫ t₂) (𝟙 X) ≫ p ≅ p₀ ≫ (k₁ ≫ k₂) :=
  whiskerRightIso (compTensorRight t₁ t₂ X).symm p ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ z₂ ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso z₁ k₂ ≪≫ α_ _ _ _

/-- Pulling along an identity. -/
theorem isCompatible_pull_id (e : BicatSquare p p' (tensorHom (𝟙 a) F) G) :
    IsCompatible (pull (𝟙 a) e) (BicatSquare.paste e (BicatSquare.id G)) (pastNone p)
      (pastNone p') := by
  have hc : IsCompatible (interchange (𝟙 a) F).symm (BicatSquare.id (tensorHom (𝟙 a) F))
      (tensorId a X) (tensorId a Y) := by
    have h : (interchange (𝟙 a) F).symm =
        BicatSquare.tensor (idSides (𝟙 a)) (BicatSquare.id F) := by
      ext
      simp [BicatSquare.tensor]
    rw [h, ← id_id]
    exact isCompatible_tensor_id (𝟙 a) F
  exact (hc.pasteRight e).trans ((isCompatible_id_paste e).trans (isCompatible_paste_id e).symm)

/-- Comparisons along two 1-cells give one along their composite. -/
theorem isCompatible_pull_comp {t₁ : c ⟶ b} {t₂ : b ⟶ a} {p₁ : tensorObj b X ⟶ Z}
    {p₁' : tensorObj b Y ⟶ W} {p₀ : tensorObj c X ⟶ Z} {p₀' : tensorObj c Y ⟶ W}
    {e₀ : BicatSquare p₀ p₀' (tensorHom (𝟙 c) F) G} {e₁ : BicatSquare p₁ p₁' (tensorHom (𝟙 b) F) G}
    {e : BicatSquare p p' (tensorHom (𝟙 a) F) G} {k₁ k₂ : Z ⟶ Z} {k₁' k₂' : W ⟶ W}
    {ι₁ : BicatSquare k₁ k₁' G G} {ι₂ : BicatSquare k₂ k₂' G G}
    {z₁ : tensorHom t₁ (𝟙 X) ≫ p₁ ≅ p₀ ≫ k₁} {z₁' : tensorHom t₁ (𝟙 Y) ≫ p₁' ≅ p₀' ≫ k₁'}
    {z₂ : tensorHom t₂ (𝟙 X) ≫ p ≅ p₁ ≫ k₂} {z₂' : tensorHom t₂ (𝟙 Y) ≫ p' ≅ p₁' ≫ k₂'}
    (h₁ : IsCompatible (pull t₁ e₁) (BicatSquare.paste e₀ ι₁) z₁ z₁')
    (h₂ : IsCompatible (pull t₂ e) (BicatSquare.paste e₁ ι₂) z₂ z₂') :
    IsCompatible (pull (t₁ ≫ t₂) e) (BicatSquare.paste e₀ (BicatSquare.paste ι₁ ι₂))
      (pastBoth z₁ z₂) (pastBoth z₁' z₂') := by
  have h := (isCompatible_pull_pull t₁ t₂ e).symm.trans ((h₂.pasteLeft _).trans
    ((isCompatible_paste_assoc _ _ _).symm.trans
      ((h₁.pasteRight ι₂).trans (isCompatible_paste_assoc _ _ _))))
  simpa [IsCompatible] using h

end BordismPresentation.ScalarSlide
