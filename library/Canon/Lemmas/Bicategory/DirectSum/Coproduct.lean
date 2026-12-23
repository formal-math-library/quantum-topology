/-
Direct sums from coproducts in a locally additive bicategory.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.DirectSum.Whiskering

/-!
# Direct sums from coproducts

In a locally additive bicategory two 1-morphisms into an object along which 1-morphisms descend,
uniquely up to isomorphism, are the inclusions of a direct sum.

* `CategoryTheory.Bicategory.nonempty_binaryDirectSum_of_coproduct`: the criterion.
-/

universe w v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]

/-- **A coproduct of two objects is a direct sum.** -/
theorem nonempty_binaryDirectSum_of_coproduct {X₁ X₂ P : B} (ι₁ : X₁ ⟶ P) (ι₂ : X₂ ⟶ P)
    (hdesc : ∀ {Y : B} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y),
      ∃ g : P ⟶ Y, Nonempty (ι₁ ≫ g ≅ f₁) ∧ Nonempty (ι₂ ≫ g ≅ f₂))
    (hiso : ∀ {Y : B} (g g' : P ⟶ Y), Nonempty (ι₁ ≫ g ≅ ι₁ ≫ g') →
      Nonempty (ι₂ ≫ g ≅ ι₂ ≫ g') → Nonempty (g ≅ g')) :
    Nonempty (BinaryDirectSum X₁ X₂) := by
  have (a b : B) : HasBinaryBiproducts (a ⟶ b) := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨Z₂₁, hZ₂₁⟩ := Limits.HasZeroObject.zero (C := X₂ ⟶ X₁)
  obtain ⟨Z₁₂, hZ₁₂⟩ := Limits.HasZeroObject.zero (C := X₁ ⟶ X₂)
  obtain ⟨π₁, ⟨e₁⟩, ⟨z₂₁⟩⟩ := hdesc (𝟙 X₁) Z₂₁
  obtain ⟨π₂, ⟨z₁₂⟩, ⟨e₂⟩⟩ := hdesc Z₁₂ (𝟙 X₂)
  have h₁₂ : IsZero (ι₁ ≫ π₂) := hZ₁₂.of_iso z₁₂
  have h₂₁ : IsZero (ι₂ ≫ π₁) := hZ₂₁.of_iso z₂₁
  have hl := @IsLocallyAdditive.whiskerLeft_add B _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  let c := BinaryBiproduct.bicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)
  have k₁ : ι₁ ≫ c.pt ≅ ι₁ ≫ 𝟙 P :=
    whiskerLeftBiprodIso hl ι₁ _ _ ≪≫
      (isoBiprodZero ((isZero_comp_left_of_add hr h₁₂ ι₂).of_iso (α_ _ _ _).symm)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso e₁ ι₁ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  have k₂ : ι₂ ≫ c.pt ≅ ι₂ ≫ 𝟙 P :=
    whiskerLeftBiprodIso hl ι₂ _ _ ≪≫ biprod.braiding _ _ ≪≫
      (isoBiprodZero ((isZero_comp_left_of_add hr h₂₁ ι₁).of_iso (α_ _ _ _).symm)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso e₂ ι₂ ≪≫ λ_ _ ≪≫ (ρ_ _).symm
  obtain ⟨e⟩ := hiso c.pt (𝟙 P) ⟨k₁⟩ ⟨k₂⟩
  exact ⟨⟨P, ι₁, ι₂, π₁, π₂, e₁, e₂, h₁₂, h₂₁, c, BinaryBiproduct.isBilimit _ _, e⟩⟩

end CategoryTheory.Bicategory
