import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Monoidal categories are linear over the endomorphisms of the unit

The endomorphisms of the unit of a monoidal category act on every object. If the category is
additive in both factors and braided, a homomorphism from a commutative ring to the endomorphisms of
the unit makes it a linear monoidal category.

## Main definitions

* `ComplementaryLemmas.unitAct a E`: the action of an endomorphism `a` of the unit on the object `E`.
* `ComplementaryLemmas.linearOfUnit φ`: the linear structure given by `φ : k →+* End (𝟙_ C)`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism `a` of the unit on an object `E`, as `a ⊗ 1` on `𝟙 ⊗ E ≅ E`. -/
def unitAct (a : End (𝟙_ C)) (E : C) : E ⟶ E := (λ_ E).inv ≫ a ▷ E ≫ (λ_ E).hom

@[reassoc]
theorem unitAct_natural (a : End (𝟙_ C)) {E F : C} (f : E ⟶ F) :
    f ≫ unitAct a F = unitAct a E ≫ f := by
  simp only [unitAct, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem unitAct_whiskerRight (a : End (𝟙_ C)) (E F : C) :
    unitAct a E ▷ F = unitAct a (E ⊗ F) := by
  simp [unitAct]

theorem whiskerLeft_unitAct [BraidedCategory C] (a : End (𝟙_ C)) (E F : C) :
    E ◁ unitAct a F = unitAct a (E ⊗ F) := by
  rw [← cancel_mono (β_ E F).hom, BraidedCategory.braiding_naturality_right,
    unitAct_whiskerRight, unitAct_natural]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type w} [CommRing k]

/-- A homomorphism from a commutative ring `k` to the endomorphisms of the unit makes a monoidal
category `k`-linear. -/
abbrev linearOfUnit (φ : k →+* End (𝟙_ C)) : Linear k C where
  homModule E F :=
    { smul := fun c f => unitAct (φ c) E ≫ f
      one_smul := fun f => by
        change unitAct (φ 1) E ≫ f = f
        simp [unitAct]
      mul_smul := fun c d f => by
        change unitAct (φ (c * d)) E ≫ f = unitAct (φ c) E ≫ unitAct (φ d) E ≫ f
        rw [mul_comm, map_mul]
        simp [unitAct, End.mul_def]
      smul_zero := fun c => by
        change unitAct (φ c) E ≫ 0 = 0
        simp
      smul_add := fun c f g => by
        change unitAct (φ c) E ≫ (f + g) = unitAct (φ c) E ≫ f + unitAct (φ c) E ≫ g
        simp
      add_smul := fun c d f => by
        change unitAct (φ (c + d)) E ≫ f = unitAct (φ c) E ≫ f + unitAct (φ d) E ≫ f
        rw [map_add]
        have h : (φ c + φ d) ▷ E = φ c ▷ E + φ d ▷ E :=
          MonoidalPreadditive.add_whiskerRight (C := C) _ _
        simp [unitAct, h]
      zero_smul := fun f => by
        change unitAct (φ 0) E ≫ f = 0
        rw [map_zero]
        simp [unitAct] }
  smul_comp _ _ _ _ _ _ := Category.assoc _ _ _
  comp_smul E _ _ f c g := by
    change f ≫ unitAct (φ c) _ ≫ g = unitAct (φ c) E ≫ f ≫ g
    rw [unitAct_natural_assoc]

/-- The linear structure given by `φ : k →+* End (𝟙_ C)` is compatible with the tensor product. -/
theorem monoidalLinear_linearOfUnit [BraidedCategory C] (φ : k →+* End (𝟙_ C)) :
    letI := linearOfUnit φ
    MonoidalLinear k C :=
  letI := linearOfUnit φ
  have smul_def {E F : C} (c : k) (f : E ⟶ F) : c • f = unitAct (φ c) E ≫ f := rfl
  { whiskerLeft_smul := fun X Y Z c f => by
      rw [smul_def, smul_def, MonoidalCategory.whiskerLeft_comp, whiskerLeft_unitAct]
    smul_whiskerRight := fun c Y Z f X => by
      rw [smul_def, smul_def, comp_whiskerRight, unitAct_whiskerRight] }

end ComplementaryLemmas
