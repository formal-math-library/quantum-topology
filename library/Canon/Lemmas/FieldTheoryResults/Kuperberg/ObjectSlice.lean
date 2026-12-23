/-
Slices of the coproduct of a Hopf object by linear forms.
-/
import Canon.Lemmas.Kuperberg.ObjectIntegrals

/-!
# Slices of the coproduct

For a form `f : H ⟶ 𝟙_ C` on a Hopf object `H` of a symmetric monoidal category the slices are
the endomorphisms `x ↦ x₁ f(x₂)` and `x ↦ f(x₁) x₂`. They turn the convolution product of forms
into composition, they commute with each other, and they are morphisms of monoid objects when the
form is one. With them the calculations of Kuperberg's Lemmas 3.8 and 3.11 become calculations in
the monoid of forms.

## Main definitions

* `FieldTheoryResults.Kuperberg.rightSlice`, `FieldTheoryResults.Kuperberg.leftSlice`: the two slices.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace FieldTheoryResults.Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Comonoid

variable {H : C} [ComonObj H]

/-- The right slice `x ↦ x₁ f(x₂)` of the coproduct by a form. -/
def rightSlice (f : H ⟶ 𝟙_ C) : H ⟶ H := Δ ≫ H ◁ f ≫ (ρ_ H).hom

/-- The left slice `x ↦ f(x₁) x₂` of the coproduct by a form. -/
def leftSlice (f : H ⟶ 𝟙_ C) : H ⟶ H := Δ ≫ f ▷ H ≫ (λ_ H).hom

/-- The convolution product `x ↦ f(x₁) g(x₂)` of two forms. -/
def formMul (f g : H ⟶ 𝟙_ C) : H ⟶ 𝟙_ C := Δ ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom

/-- A form as an element of Mathlib's convolution monoid. -/
def toConvForm (f : H ⟶ 𝟙_ C) : Conv H (𝟙_ C) := f

/-- The convolution product of forms is the product of Mathlib's convolution monoid. -/
theorem toConvForm_formMul (f g : H ⟶ 𝟙_ C) :
    toConvForm (formMul f g) = toConvForm f * toConvForm g := by
  have h : formMul f g = Δ ≫ f ▷ H ≫ 𝟙_ C ◁ g ≫ (λ_ (𝟙_ C)).hom := by
    rw [formMul, tensorHom_def, Category.assoc]
  exact h

/-- The right slice by the counit is the identity. -/
@[simp]
theorem rightSlice_counit : rightSlice (ε : H ⟶ 𝟙_ C) = 𝟙 H := by
  simp [rightSlice]

/-- The left slice by the counit is the identity. -/
@[simp]
theorem leftSlice_counit : leftSlice (ε : H ⟶ 𝟙_ C) = 𝟙 H := by
  simp [leftSlice]

/-- A form after a right slice is a convolution product: `g(x₁) f(x₂)`. -/
@[reassoc]
theorem rightSlice_comp_form (f g : H ⟶ 𝟙_ C) :
    rightSlice f ≫ g = formMul g f := by
  simp only [rightSlice, formMul, Category.assoc]
  rw [← rightUnitor_naturality, tensorHom_def', Category.assoc, unitors_equal]

/-- A form after a left slice is a convolution product: `f(x₁) g(x₂)`. -/
@[reassoc]
theorem leftSlice_comp_form (f g : H ⟶ 𝟙_ C) :
    leftSlice f ≫ g = formMul f g := by
  simp only [leftSlice, formMul, Category.assoc]
  rw [← leftUnitor_naturality, tensorHom_def, Category.assoc]

/-- The counit after a right slice is the form of the slice. -/
@[reassoc (attr := simp)]
theorem rightSlice_comp_counit (f : H ⟶ 𝟙_ C) : rightSlice f ≫ ε = f := by
  rw [rightSlice, Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    ComonObj.counit_comul_assoc, ← leftUnitor_inv_naturality_assoc, ← unitors_equal,
    Iso.inv_hom_id, Category.comp_id]

/-- The counit after a left slice is the form of the slice. -/
@[reassoc (attr := simp)]
theorem leftSlice_comp_counit (f : H ⟶ 𝟙_ C) : leftSlice f ≫ ε = f := by
  rw [leftSlice, Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    ComonObj.comul_counit_assoc, ← rightUnitor_inv_naturality_assoc]
  simp [unitors_equal]

/-- The coproduct after a right slice is the slice on its second factor. -/
@[reassoc]
theorem rightSlice_comp_comul (f : H ⟶ 𝟙_ C) :
    rightSlice f ≫ Δ = Δ ≫ H ◁ rightSlice f := by
  simp only [rightSlice, whiskerLeft_comp, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ComonObj.comul_assoc_flip_assoc]
  monoidal

/-- The coproduct after a left slice is the slice on its first factor. -/
@[reassoc]
theorem leftSlice_comp_comul (f : H ⟶ 𝟙_ C) :
    leftSlice f ≫ Δ = Δ ≫ leftSlice f ▷ H := by
  simp only [leftSlice, comp_whiskerRight, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ComonObj.comul_assoc_assoc]
  monoidal

/-- A right slice on the first factor of the coproduct is a left slice on the second. -/
@[reassoc]
theorem comul_rightSlice_whiskerRight (f : H ⟶ 𝟙_ C) :
    Δ ≫ rightSlice f ▷ H = Δ ≫ H ◁ leftSlice f := by
  simp only [rightSlice, leftSlice, comp_whiskerRight, whiskerLeft_comp]
  rw [ComonObj.comul_assoc_flip_assoc]
  monoidal

/-- A composite of right slices is the right slice by the convolution product. -/
@[reassoc]
theorem rightSlice_comp_rightSlice (f g : H ⟶ 𝟙_ C) :
    rightSlice g ≫ rightSlice f = rightSlice (formMul f g) := by
  conv_lhs => rw [rightSlice.eq_1 f, rightSlice_comp_comul_assoc, ← whiskerLeft_comp_assoc,
    rightSlice_comp_form]
  rfl

/-- A composite of left slices is the left slice by the convolution product. -/
@[reassoc]
theorem leftSlice_comp_leftSlice (f g : H ⟶ 𝟙_ C) :
    leftSlice f ≫ leftSlice g = leftSlice (formMul f g) := by
  conv_lhs => rw [leftSlice.eq_1 g, leftSlice_comp_comul_assoc, ← comp_whiskerRight_assoc,
    leftSlice_comp_form]
  rfl

/-- Right and left slices commute. -/
@[reassoc]
theorem rightSlice_comp_leftSlice (f g : H ⟶ 𝟙_ C) :
    rightSlice f ≫ leftSlice g = leftSlice g ≫ rightSlice f := by
  rw [rightSlice.eq_1 f, leftSlice_comp_comul_assoc]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc]

end Comonoid

section Hopf

variable [SymmetricCategory C] {H : C} [HopfObj H]

/-- The coproduct of a bimonoid object respects products and units. -/
theorem isMonHom_comul : IsMonHom (Δ : H ⟶ H ⊗ H) where
  one_hom := BimonObj.one_comul H
  mul_hom := by rw [MonObj.tensorObj.mul_def]; exact BimonObj.mul_comul H

/-- The right slice by a form that respects products and units respects products and units. -/
theorem isMonHom_rightSlice (f : H ⟶ 𝟙_ C) [IsMonHom f] : IsMonHom (rightSlice f) := by
  have := isMonHom_comul (H := H)
  unfold rightSlice
  infer_instance

/-- The left slice by a form that respects products and units respects products and units. -/
theorem isMonHom_leftSlice (f : H ⟶ 𝟙_ C) [IsMonHom f] : IsMonHom (leftSlice f) := by
  have := isMonHom_comul (H := H)
  unfold leftSlice
  infer_instance

/-- The antipode carries left slices to right slices. -/
@[reassoc]
theorem antipode_comp_leftSlice (f : H ⟶ 𝟙_ C) :
    (𝒮 : H ⟶ H) ≫ leftSlice f = rightSlice (𝒮 ≫ f) ≫ 𝒮 := by
  simp only [leftSlice, rightSlice, Category.assoc]
  rw [← Category.assoc 𝒮, HopfObj.antipode_comul, Category.assoc, Category.assoc,
    tensorHom_def_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_right_assoc]
  simp

/-- The antipode carries right slices to left slices. -/
@[reassoc]
theorem antipode_comp_rightSlice (f : H ⟶ 𝟙_ C) :
    (𝒮 : H ⟶ H) ≫ rightSlice f = leftSlice (𝒮 ≫ f) ≫ 𝒮 := by
  simp only [leftSlice, rightSlice, Category.assoc]
  rw [← Category.assoc 𝒮, HopfObj.antipode_comul, Category.assoc, Category.assoc,
    tensorHom_def'_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_left_assoc]
  simp

end Hopf

end FieldTheoryResults.Kuperberg
