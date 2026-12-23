import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Evaluations and the product of the coend

The evaluations `ε_V : V* ⊗ V ⟶ 𝟙` of a braided category satisfy the product formula of the coend
`∫^V V* ⊗ V`, with values in the unit object. For finite-dimensional vector spaces, a map out of
`A ⊗ V` is determined by its restrictions to the vectors of `V`.
-/

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The evaluations `ε_V ⊗ ε_W` followed by the product `𝟙 ⊗ 𝟙 ⟶ 𝟙` are the evaluation of
`V ⊗ W` after the braid that carries `V* ⊗ V` across `W*`. -/
theorem rightEvaluation_mul (V W : C) [HasRightDual V] [HasRightDual W] :
    (ε_ V (Vᘁ) ⊗ₘ ε_ W (Wᘁ)) ≫ (λ_ (𝟙_ C)).hom =
      (α_ ((Vᘁ : C) ⊗ V) (Wᘁ : C) W).inv ≫ (β_ ((Vᘁ : C) ⊗ V) (Wᘁ : C)).hom ▷ W ≫
        (α_ (Wᘁ : C) ((Vᘁ : C) ⊗ V) W).hom ≫ (Wᘁ : C) ◁ (α_ (Vᘁ : C) V W).hom ≫
        (α_ (Wᘁ : C) (Vᘁ : C) (V ⊗ W)).inv ≫
        @ExactPairing.evaluation C _ _ (V ⊗ W) _
          (@HasRightDual.exact C _ _ _ hasRightDualTensor) := by
  calc _ = 𝟙 _ ⊗≫ (ε_ V (Vᘁ) ▷ (Wᘁ : C) ≫ (β_ (𝟙_ C) (Wᘁ : C)).hom) ▷ W ⊗≫ ε_ W (Wᘁ) := by
          rw [braiding_tensorUnit_left, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ ((Vᘁ : C) ⊗ V) (Wᘁ : C)).hom ≫ (Wᘁ : C) ◁ ε_ V (Vᘁ)) ▷ W ⊗≫
          ε_ W (Wᘁ) := by
          rw [braiding_naturality_left]
    _ = _ := by
          erw [ExactPairing.tensor_evaluation]; monoidal

end CategoryTheory.BraidedCategory

namespace FGModuleCat

variable {k : Type u} [Field k]

/-- In `FGModuleCat k`, maps out of `A ⊗ V` are determined by their restrictions along the maps
`A ⊗ 𝟙 ⟶ A ⊗ V` given by the vectors of `V`. -/
theorem hom_ext_whiskerLeft {A V M : FGModuleCat.{u} k} (u₁ u₂ : A ⊗ V ⟶ M)
    (h : ∀ f : 𝟙_ (FGModuleCat k) ⟶ V, A ◁ f ≫ u₁ = A ◁ f ≫ u₂) : u₁ = u₂ := by
  ext : 1
  apply TensorProduct.ext'
  intro a v
  have h1 := congrArg (fun φ => φ.hom.hom (a ⊗ₜ (1 : k)))
    (h (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))))
  simp only [ObjectProperty.homMk, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at h1
  exact h1

end FGModuleCat
