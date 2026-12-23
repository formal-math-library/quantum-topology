import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The Koszul sign rule for graded objects

In a braided monoidal category with additive tensor product, the isomorphism `x ⊗ y ↦ (-1)^{pq} y ⊗
x` is a second braiding of the `ℤ`-graded objects: it is natural and satisfies the two hexagon
identities, and it is a symmetry if the braiding of the category is one.
-/

open CategoryTheory Limits MonoidalCategory GradedObject GradedObject.Monoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]

section Signs

variable [MonoidalPreadditive C]

/-- Tensoring on the left commutes with signs. -/
lemma whiskerLeft_units_smul (X : C) {Y Z : C} (u : ℤˣ) (f : Y ⟶ Z) :
    X ◁ (u • f) = u • (X ◁ f) := by
  simpa [Units.smul_def] using (tensorLeft X).map_zsmul (f := f) (r := (u : ℤ))

/-- Tensoring on the right commutes with signs. -/
lemma units_smul_whiskerRight {Y Z : C} (u : ℤˣ) (f : Y ⟶ Z) (X : C) :
    (u • f) ▷ X = u • (f ▷ X) := by
  simpa [Units.smul_def] using (tensorRight X).map_zsmul (f := f) (r := (u : ℤ))

end Signs

section Braiding

variable [BraidedCategory C] [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]

/-- The Koszul braiding `x ⊗ y ↦ (-1)^{pq} y ⊗ x` of `ℤ`-graded objects. -/
def gradedBraiding (X Y : GradedObject ℤ C) :
    GradedObject.Monoidal.tensorObj X Y ≅ GradedObject.Monoidal.tensorObj Y X where
  hom n := tensorObjDesc fun p q h => (p * q).negOnePow •
    ((β_ (X p) (Y q)).hom ≫ ιTensorObj Y X q p n (by rw [add_comm]; exact h))
  inv n := tensorObjDesc fun q p h => (p * q).negOnePow •
    ((β_ (X p) (Y q)).inv ≫ ιTensorObj X Y p q n (by rw [add_comm]; exact h))
  hom_inv_id := by
    ext n : 1
    apply tensorObj_ext
    intro p q h
    simp only [categoryOfGradedObjects_comp, ι_tensorObjDesc_assoc, Linear.units_smul_comp,
      Category.assoc, ι_tensorObjDesc, Linear.comp_units_smul, Iso.hom_inv_id_assoc, smul_smul,
      Int.units_mul_self, one_smul, categoryOfGradedObjects_id]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    ext n : 1
    apply tensorObj_ext
    intro q p h
    simp only [categoryOfGradedObjects_comp, ι_tensorObjDesc_assoc, Linear.units_smul_comp,
      Category.assoc, ι_tensorObjDesc, Linear.comp_units_smul, Iso.inv_hom_id_assoc, smul_smul,
      Int.units_mul_self, one_smul, categoryOfGradedObjects_id]
    exact (Category.comp_id _).symm

/-- On the summand `X p ⊗ Y q` the Koszul braiding is the braiding of `C` times `(-1)^{pq}`. -/
@[reassoc]
lemma ι_gradedBraiding_hom (X Y : GradedObject ℤ C) (p q n : ℤ) (h : p + q = n) :
    ιTensorObj X Y p q n h ≫ (gradedBraiding X Y).hom n =
      (p * q).negOnePow •
        ((β_ (X p) (Y q)).hom ≫ ιTensorObj Y X q p n (by rw [add_comm]; exact h)) := by
  simp [gradedBraiding, ι_tensorObjDesc]

variable {X Y Z : GradedObject ℤ C}

/-- The Koszul braiding is natural in the second object. -/
lemma gradedBraiding_naturality_right (X : GradedObject ℤ C) (f : Y ⟶ Z) :
    GradedObject.Monoidal.whiskerLeft X f ≫ (gradedBraiding X Z).hom =
      (gradedBraiding X Y).hom ≫ GradedObject.Monoidal.whiskerRight f X := by
  ext n : 1
  apply tensorObj_ext
  intro p q h
  simp [ι_gradedBraiding_hom, ι_gradedBraiding_hom_assoc]

/-- The Koszul braiding is natural in the first object. -/
lemma gradedBraiding_naturality_left (f : X ⟶ Y) (Z : GradedObject ℤ C) :
    GradedObject.Monoidal.whiskerRight f Z ≫ (gradedBraiding Y Z).hom =
      (gradedBraiding X Z).hom ≫ GradedObject.Monoidal.whiskerLeft Z f := by
  ext n : 1
  apply tensorObj_ext
  intro p q h
  simp [ι_gradedBraiding_hom, ι_gradedBraiding_hom_assoc]

section Hexagon

variable [MonoidalPreadditive C]
  [∀ X Y Z : GradedObject ℤ C, HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, HasGoodTensorTensor₂₃ X Y Z]

/-- The first hexagon identity for the Koszul braiding. -/
lemma gradedBraiding_hexagon_forward (X Y Z : GradedObject ℤ C) :
    (GradedObject.Monoidal.associator X Y Z).hom ≫
      (gradedBraiding X (GradedObject.Monoidal.tensorObj Y Z)).hom ≫
        (GradedObject.Monoidal.associator Y Z X).hom =
      GradedObject.Monoidal.whiskerRight (gradedBraiding X Y).hom Z ≫
        (GradedObject.Monoidal.associator Y X Z).hom ≫
          GradedObject.Monoidal.whiskerLeft Y (gradedBraiding X Z).hom := by
  ext n i₁ i₂ i₃ h
  simp only [categoryOfGradedObjects_comp]
  have h₁ : ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫ (GradedObject.Monoidal.associator X Y Z).hom n ≫
      (gradedBraiding X (GradedObject.Monoidal.tensorObj Y Z)).hom n ≫
        (GradedObject.Monoidal.associator Y Z X).hom n =
      (i₁ * (i₂ + i₃)).negOnePow • ((α_ _ _ _).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom ≫
        ιTensorObj₃ Y Z X i₂ i₃ i₁ n (by rw [← h, add_comm _ i₁, add_assoc])) := by
    rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl,
      Category.assoc, ι_gradedBraiding_hom_assoc]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
    congr 2
    rw [BraidedCategory.braiding_naturality_right_assoc]
    congr 1
    rw [← ιTensorObj₃'_eq_assoc Y Z X i₂ i₃ i₁ n (by rw [← h, add_comm _ i₁, add_assoc]) _ rfl]
    exact ιTensorObj₃'_associator_hom Y Z X i₂ i₃ i₁ n _
  have h₂ : ιTensorObj₃' X Y Z i₁ i₂ i₃ n h ≫
      GradedObject.Monoidal.whiskerRight (gradedBraiding X Y).hom Z n ≫
        (GradedObject.Monoidal.associator Y X Z).hom n ≫
          GradedObject.Monoidal.whiskerLeft Y (gradedBraiding X Z).hom n =
      ((i₁ * i₂).negOnePow * (i₁ * i₃).negOnePow) • (((β_ _ _).hom ▷ Z i₃) ≫ (α_ _ _ _).hom ≫
        (Y i₂ ◁ (β_ _ _).hom) ≫
          ιTensorObj₃ Y Z X i₂ i₃ i₁ n (by rw [← h, add_comm _ i₁, add_assoc])) := by
    rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc, ι_tensorHom_assoc,
      categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.comp_whiskerRight_assoc, ι_gradedBraiding_hom,
      units_smul_whiskerRight, Linear.units_smul_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, ← ιTensorObj₃'_eq_assoc Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]) _
        (add_comm _ _), ιTensorObj₃'_associator_hom_assoc,
      ιTensorObj₃_eq Y X Z i₂ i₁ i₃ n (by rw [add_comm i₂ i₁, h]) _ rfl, Category.assoc,
      ι_tensorHom, categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ι_gradedBraiding_hom, whiskerLeft_units_smul,
      Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul, smul_smul,
      MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← ιTensorObj₃_eq Y Z X i₂ i₃ i₁ n (by rw [← h, add_comm _ i₁, add_assoc]) _ (add_comm _ _)]
  rw [h₁, h₂, mul_add, Int.negOnePow_add, BraidedCategory.hexagon_forward_assoc]

/-- The second hexagon identity for the Koszul braiding. -/
lemma gradedBraiding_hexagon_reverse (X Y Z : GradedObject ℤ C) :
    (GradedObject.Monoidal.associator X Y Z).inv ≫
      (gradedBraiding (GradedObject.Monoidal.tensorObj X Y) Z).hom ≫
        (GradedObject.Monoidal.associator Z X Y).inv =
      GradedObject.Monoidal.whiskerLeft X (gradedBraiding Y Z).hom ≫
        (GradedObject.Monoidal.associator X Z Y).inv ≫
          GradedObject.Monoidal.whiskerRight (gradedBraiding X Z).hom Y := by
  ext n i₁ i₂ i₃ h
  simp only [categoryOfGradedObjects_comp]
  have e : i₃ + i₁ + i₂ = n := by rw [← h, add_assoc, add_comm i₃]
  have h₁ : ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫ (GradedObject.Monoidal.associator X Y Z).inv n ≫
      (gradedBraiding (GradedObject.Monoidal.tensorObj X Y) Z).hom n ≫
        (GradedObject.Monoidal.associator Z X Y).inv n =
      ((i₁ + i₂) * i₃).negOnePow • ((α_ _ _ _).inv ≫ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫
        ιTensorObj₃' Z X Y i₃ i₁ i₂ n e) := by
    rw [ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ n h _ rfl,
      Category.assoc, ι_gradedBraiding_hom_assoc]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
    congr 2
    rw [BraidedCategory.braiding_naturality_left_assoc]
    congr 1
    rw [← ιTensorObj₃_eq_assoc Z X Y i₃ i₁ i₂ n e _ rfl]
    exact ιTensorObj₃_associator_inv Z X Y i₃ i₁ i₂ n _
  have h₂ : ιTensorObj₃ X Y Z i₁ i₂ i₃ n h ≫
      GradedObject.Monoidal.whiskerLeft X (gradedBraiding Y Z).hom n ≫
        (GradedObject.Monoidal.associator X Z Y).inv n ≫
          GradedObject.Monoidal.whiskerRight (gradedBraiding X Z).hom Y n =
      ((i₂ * i₃).negOnePow * (i₁ * i₃).negOnePow) • ((X i₁ ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((β_ _ _).hom ▷ Y i₂) ≫ ιTensorObj₃' Z X Y i₃ i₁ i₂ n e) := by
    have e' : i₁ + i₃ + i₂ = n := by rw [← e, add_comm i₁]
    rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ n h _ rfl, Category.assoc, ι_tensorHom_assoc,
      categoryOfGradedObjects_id, MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ι_gradedBraiding_hom,
      whiskerLeft_units_smul, Linear.units_smul_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← ιTensorObj₃_eq_assoc X Z Y i₁ i₃ i₂ n e' _ (add_comm _ _),
      ιTensorObj₃_associator_inv_assoc,
      ιTensorObj₃'_eq X Z Y i₁ i₃ i₂ n e' _ rfl, Category.assoc,
      ι_tensorHom, categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.comp_whiskerRight_assoc, ι_gradedBraiding_hom, units_smul_whiskerRight,
      Linear.units_smul_comp, Linear.comp_units_smul, Linear.comp_units_smul, smul_smul,
      MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← ιTensorObj₃'_eq Z X Y i₃ i₁ i₂ n e _ (add_comm _ _)]
  rw [h₁, h₂, add_mul, Int.negOnePow_add, BraidedCategory.hexagon_reverse_assoc, mul_comm]

end Hexagon

end Braiding

/-- If the braiding of the category is a symmetry, then so is the Koszul braiding. -/
lemma gradedBraiding_symmetry [SymmetricCategory C]
    [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y] (X Y : GradedObject ℤ C) :
    (gradedBraiding X Y).hom ≫ (gradedBraiding Y X).hom = 𝟙 _ := by
  ext n : 1
  apply tensorObj_ext
  intro p q h
  simp only [categoryOfGradedObjects_comp, ι_gradedBraiding_hom_assoc, Linear.units_smul_comp,
    Category.assoc, ι_gradedBraiding_hom, Linear.comp_units_smul, smul_smul, mul_comm q p,
    Int.units_mul_self, one_smul, SymmetricCategory.symmetry_assoc, categoryOfGradedObjects_id]
  exact (Category.comp_id _).symm

end ComplementaryLemmas.TensorComplexes
