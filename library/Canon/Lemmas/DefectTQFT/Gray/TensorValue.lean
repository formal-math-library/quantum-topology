import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Bilinear operations from a field theory

A monoidal functor `Z` to modules turns a morphism from the unit into a vector and a morphism out
of a tensor product into a bilinear map. Equations between composites of morphisms become
associativity, interchange, unit and naturality laws of these operations.

## Main definitions

* `DefectTQFT.TensorValue.vec`: the vector of a morphism from the unit.
* `DefectTQFT.TensorValue.bilin`: the bilinear map of a morphism out of a tensor product.
-/

universe v u w uk

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct

namespace DefectTQFT.TensorValue

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] {k : Type v} [Field k]
  (Z : C ⥤ ModuleCat.{v} k)

section Monoidal

variable [Z.Monoidal]

/-- The vector of a morphism from the unit: the value on the unit scalar. -/
noncomputable def vec {N : C} (f : 𝟙_ C ⟶ N) : Z.obj N := Z.map f (ε Z (1 : k))

/-- The bilinear map of a morphism out of a tensor product. -/
noncomputable def bilin {A B N : C} (f : A ⊗ B ⟶ N) : Z.obj A →ₗ[k] Z.obj B →ₗ[k] Z.obj N :=
  TensorProduct.curry (μ Z A B ≫ Z.map f).hom

/-- The bilinear map of a morphism is its value on the product of the two vectors. -/
theorem bilin_apply {A B N : C} (f : A ⊗ B ⟶ N) (x : Z.obj A) (y : Z.obj B) :
    bilin Z f x y = Z.map f (μ Z A B (x ⊗ₜ[k] y)) := rfl

variable {A B A' B' N N' : C}

/-- Following a morphism by another maps its vector. -/
theorem vec_comp (f : 𝟙_ C ⟶ N) (h : N ⟶ N') : vec Z (f ≫ h) = Z.map h (vec Z f) := by
  simp [vec]

/-- Following a morphism by another maps its values. -/
theorem bilin_comp (f : A ⊗ B ⟶ N) (h : N ⟶ N') (x : Z.obj A) (y : Z.obj B) :
    bilin Z (f ≫ h) x y = Z.map h (bilin Z f x y) := by
  simp [bilin_apply]

/-- Preceding by a tensor product of morphisms maps the arguments. -/
theorem bilin_tensorHom (g : A ⟶ A') (g' : B ⟶ B') (f : A' ⊗ B' ⟶ N) (x : Z.obj A) (y : Z.obj B) :
    bilin Z ((g ⊗ₘ g') ≫ f) x y = bilin Z f (Z.map g x) (Z.map g' y) := by
  simp only [bilin_apply, Functor.map_comp]
  have h := congrArg (fun q => q (x ⊗ₜ[k] y)) (μ_natural Z g g')
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  simp only [ConcreteCategory.comp_apply]
  rw [← h]

/-- The value of a whiskered morphism on a product of vectors. -/
theorem map_whiskerRight_μ (g : A ⟶ A') (x : Z.obj A) (y : Z.obj B) :
    Z.map (g ▷ B) (μ Z A B (x ⊗ₜ[k] y)) = μ Z A' B (Z.map g x ⊗ₜ[k] y) := by
  have h := congrArg (fun q => q (x ⊗ₜ[k] y)) (μ_natural_left Z g B)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  exact h.symm

/-- The value of a morphism whiskered on the left on a product of vectors. -/
theorem map_whiskerLeft_μ (g : B ⟶ B') (x : Z.obj A) (y : Z.obj B) :
    Z.map (A ◁ g) (μ Z A B (x ⊗ₜ[k] y)) = μ Z A B' (x ⊗ₜ[k] Z.map g y) := by
  have h := congrArg (fun q => q (x ⊗ₜ[k] y)) (μ_natural_right Z A g)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  exact h.symm

/-- The value of an associator on a product of three vectors. -/
theorem map_associator_μ {X Y W : C} (x : Z.obj X) (y : Z.obj Y) (z : Z.obj W) :
    Z.map (α_ X Y W).hom (μ Z (X ⊗ Y) W (μ Z X Y (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      μ Z X (Y ⊗ W) (x ⊗ₜ[k] μ Z Y W (y ⊗ₜ[k] z)) := by
  have h := congrArg (fun q => q ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) (Functor.LaxMonoidal.associativity Z X Y W)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at h
  exact h

/-- The value of an inverse associator on a product of three vectors. -/
theorem map_associator_inv_μ {X Y W : C} (x : Z.obj X) (y : Z.obj Y) (z : Z.obj W) :
    Z.map (α_ X Y W).inv (μ Z X (Y ⊗ W) (x ⊗ₜ[k] μ Z Y W (y ⊗ₜ[k] z))) =
      μ Z (X ⊗ Y) W (μ Z X Y (x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
  rw [← map_associator_μ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.hom_inv_id]
  simp

/-- An equation between two composites gives associativity of their operations. -/
theorem bilin_bilin {X Y W P Q : C} (g : X ⊗ Y ⟶ P) (f : P ⊗ W ⟶ N) (g' : Y ⊗ W ⟶ Q)
    (f' : X ⊗ Q ⟶ N) (h : (g ▷ W) ≫ f = (α_ X Y W).hom ≫ (X ◁ g') ≫ f')
    (x : Z.obj X) (y : Z.obj Y) (z : Z.obj W) :
    bilin Z f (bilin Z g x y) z = bilin Z f' x (bilin Z g' y z) := by
  simp only [bilin_apply]
  rw [← map_whiskerRight_μ, ← map_whiskerLeft_μ, ← map_associator_μ]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc, h]

/-- A unit law: filling the first slot with a vector gives the value of one morphism. -/
theorem bilin_vec_left (u : 𝟙_ C ⟶ A) (f : A ⊗ B ⟶ N) (g : B ⟶ N)
    (h : (u ▷ B) ≫ f = (λ_ B).hom ≫ g) (y : Z.obj B) :
    bilin Z f (vec Z u) y = Z.map g y := by
  rw [bilin_apply, vec, ← map_whiskerRight_μ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h]
  have h' := congrArg (fun q => q ((1 : k) ⊗ₜ[k] y)) (Functor.LaxMonoidal.left_unitality Z B)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at h'
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  rw [← h']

/-- A unit law: filling the second slot with a vector gives the value of one morphism. -/
theorem bilin_vec_right (u : 𝟙_ C ⟶ B) (f : A ⊗ B ⟶ N) (g : A ⟶ N)
    (h : (A ◁ u) ≫ f = (ρ_ A).hom ≫ g) (x : Z.obj A) :
    bilin Z f x (vec Z u) = Z.map g x := by
  rw [bilin_apply, vec, ← map_whiskerLeft_μ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h]
  have h' := congrArg (fun q => q (x ⊗ₜ[k] (1 : k))) (Functor.LaxMonoidal.right_unitality Z A)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h'
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  rw [← h']

end Monoidal

section Braided

variable [BraidedCategory C] [Z.Braided] {A B N : C}

/-- The value of the braiding on a product of two vectors, for a braided functor. -/
theorem map_braiding_μ (x : Z.obj A) (y : Z.obj B) :
    Z.map (β_ A B).hom (μ Z A B (x ⊗ₜ[k] y)) = μ Z B A (y ⊗ₜ[k] x) := by
  have h := congrArg (fun q => q (x ⊗ₜ[k] y)) (Functor.LaxBraided.braided (F := Z) A B)
  simp only [ConcreteCategory.comp_apply] at h
  exact h

/-- The value of the exchange of the middle factors on a product of four vectors. -/
theorem map_tensorμ_μ {X Y V W : C} (x : Z.obj X) (y : Z.obj Y) (v : Z.obj V)
    (w : Z.obj W) :
    Z.map (tensorμ X Y V W)
        (μ Z (X ⊗ Y) (V ⊗ W) (μ Z X Y (x ⊗ₜ[k] y) ⊗ₜ[k] μ Z V W (v ⊗ₜ[k] w))) =
      μ Z (X ⊗ V) (Y ⊗ W) (μ Z X V (x ⊗ₜ[k] v) ⊗ₜ[k] μ Z Y W (y ⊗ₜ[k] w)) := by
  simp only [tensorμ, Functor.map_comp, ConcreteCategory.comp_apply, map_associator_μ,
    map_whiskerLeft_μ, map_associator_inv_μ, map_whiskerRight_μ, map_braiding_μ]

/-- An equation between two composites gives interchange of their operations. -/
theorem bilin_interchange {X Y V W P Q P' Q' : C} (g₁ : X ⊗ Y ⟶ P) (g₂ : V ⊗ W ⟶ Q)
    (f : P ⊗ Q ⟶ N) (g₁' : X ⊗ V ⟶ P') (g₂' : Y ⊗ W ⟶ Q') (f' : P' ⊗ Q' ⟶ N)
    (h : (g₁ ⊗ₘ g₂) ≫ f = tensorμ X Y V W ≫ (g₁' ⊗ₘ g₂') ≫ f') (x : Z.obj X) (y : Z.obj Y)
    (v : Z.obj V) (w : Z.obj W) :
    bilin Z f (bilin Z g₁ x y) (bilin Z g₂ v w) =
      bilin Z f' (bilin Z g₁' x v) (bilin Z g₂' y w) := by
  simp only [bilin_apply]
  rw [← map_whiskerRight_μ, ← map_whiskerLeft_μ, ← map_whiskerRight_μ, ← map_whiskerLeft_μ]
  conv_rhs => rw [← map_tensorμ_μ]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc]
  simp only [← tensorHom_def'_assoc, h]

/-- Exchanging the two inputs of a morphism exchanges the two arguments. -/
theorem bilin_braiding (f : B ⊗ A ⟶ N) (x : Z.obj A) (y : Z.obj B) :
    bilin Z ((β_ A B).hom ≫ f) x y = bilin Z f y x := by
  simp only [bilin_apply, Functor.map_comp, ConcreteCategory.comp_apply, map_braiding_μ]

end Braided

end DefectTQFT.TensorValue
