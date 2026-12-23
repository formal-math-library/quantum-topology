/-
The opposite of a Frobenius algebra in a braided category.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The opposite Frobenius algebra

Multiplying after a crossing and comultiplying before the inverse crossing gives the opposite
Frobenius algebra.

* `DefectTQFT.Walls.oppositeFrobenius`: the opposite Frobenius algebra.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two ways around three strands that occur in the opposite Frobenius law. -/
theorem opposite_frobenius_crossings (X : C) :
    (β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv ≫ (β_ X (X ⊗ X)).inv =
      (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom := by
  rw [← cancel_mono (β_ X (X ⊗ X)).hom, ← cancel_epi ((β_ X X).hom ▷ X)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight_assoc]
  rw [← cancel_epi (α_ X X X).inv, ← cancel_mono (α_ X X X).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, braiding_tensor_left_hom, braiding_tensor_right_hom]
  exact yang_baxter X X X

/-- The mirror image of these two ways. -/
theorem opposite_frobenius_crossings' (X : C) :
    (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ (β_ (X ⊗ X) X).inv =
      X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X := by
  rw [← cancel_mono (β_ (X ⊗ X) X).hom, ← cancel_epi (X ◁ (β_ X X).hom)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_hom_inv_assoc]
  rw [← cancel_mono (α_ X X X).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, braiding_tensor_left_hom,
    braiding_tensor_right_hom]
  rw [← cancel_mono (α_ X X X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (yang_baxter X X X).symm

/-- The opposite Frobenius algebra. -/
@[instance_reducible]
def oppositeFrobenius (X : C) [FrobeniusObj X] : FrobeniusObj X where
  one := η[X]
  mul := (β_ X X).hom ≫ μ[X]
  one_mul := by simp [braiding_naturality_left_assoc]
  mul_one := by simp [braiding_naturality_right_assoc]
  mul_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      braiding_naturality_left_assoc, braiding_naturality_right_assoc, braiding_tensor_left_hom,
      braiding_tensor_right_hom, MonObj.mul_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [← yang_baxter_assoc]
    simp
  counit := ε[X]
  comul := Δ[X] ≫ (β_ X X).inv
  counit_comul := by
    rw [Category.assoc, ← braiding_inv_naturality_right, ComonObj.comul_counit_assoc,
      braiding_inv_tensorUnit_left, Iso.inv_hom_id_assoc]
  comul_counit := by
    rw [Category.assoc, ← braiding_inv_naturality_left, ComonObj.counit_comul_assoc,
      braiding_inv_tensorUnit_right, Iso.inv_hom_id_assoc]
  comul_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← braiding_inv_naturality_left_assoc, ← braiding_inv_naturality_right_assoc,
      reassoc_of% (ComonObj.comul_assoc X)]
    have h := congrArg Iso.inv (yang_baxter_iso X X X)
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      Category.assoc] at h
    simp only [braiding_tensor_left_inv, braiding_tensor_right_inv, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← h, Iso.hom_inv_id_assoc]
  mul_comul := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (FrobeniusObj.mul_comul' X), ← reassoc_of% (opposite_frobenius_crossings X),
      ← braiding_inv_naturality_left, braiding_naturality_left_assoc]
  mul_comul' := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (FrobeniusObj.mul_comul X), braiding_inv_naturality_right,
      ← braiding_naturality_right_assoc, reassoc_of% (opposite_frobenius_crossings' X)]

end DefectTQFT.Walls
