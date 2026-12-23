import Canon.CategoryTheory.Monoidal.Comon
import Canon.Models.RibbonTargets

namespace MonoidalComonWidening

open CategoryTheory MonoidalCategory

open scoped MonObj

universe v u

/-- In a symmetric monoidal category the multiplication of the tensor product `A ⊗ B` of two
monoid objects is Lauda–Pfeiffer's (2.10): reassociate `(A ⊗ B) ⊗ (A ⊗ B)` to
`A ⊗ ((B ⊗ A) ⊗ B)`, swap the middle factors by `τ_{B,A}`, reassociate back and apply
`μ_A ⊗ μ_B`; the swap may be read as `(β_ B A).hom` or as `(β_ A B).inv`, which agree here. The
unit is (2.11), `(η_A ⊗ η_B) ∘ λ⁻¹`.
Regime: the source's symmetric category; the library needs only a braiding.
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem tensorObj_monObj_printed {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A B : C) [MonObj A] [MonObj B] :
    μ[A ⊗ B] = (α_ A B (A ⊗ B)).hom ≫ A ◁ (α_ B A B).inv ≫ A ◁ (β_ B A).hom ▷ B ≫
        A ◁ (α_ A B B).hom ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) ∧
      μ[A ⊗ B] = (α_ A B (A ⊗ B)).hom ≫ A ◁ (α_ B A B).inv ≫ A ◁ (β_ A B).inv ▷ B ≫
        A ◁ (α_ A B B).hom ≫ (α_ A A (B ⊗ B)).inv ≫ (μ[A] ⊗ₘ μ[B]) ∧
      η[A ⊗ B] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := by
  have hμ : μ[A ⊗ B] = ((α_ A B (A ⊗ B)).hom ≫ A ◁ (α_ B A B).inv ≫ A ◁ (β_ B A).hom ▷ B ≫
      A ◁ (α_ A B B).hom ≫ (α_ A A (B ⊗ B)).inv) ≫ (μ[A] ⊗ₘ μ[B]) := rfl
  have hβ : (β_ B A).hom = (β_ A B).inv := SymmetricCategory.braiding_swap_eq_inv_braiding A B
  refine ⟨?_, ?_, rfl⟩
  · rw [hμ]
    simp only [Category.assoc]
  · rw [hμ, hβ]
    simp only [Category.assoc]

/-- The monoid object `𝟙 ⊗ 𝟙` of `GrVec3`, obtained from the unit monoid,
built by the library's tensor-product instance in a braided category that is not symmetric. -/
@[instance_reducible]
noncomputable def grVec3UnitTensorMonObj :
    MonObj (𝟙_ RibbonTargets.GrVec3 ⊗ 𝟙_ RibbonTargets.GrVec3) :=
  inferInstance

/-- The widening is inhabited: `GrVec3` is braided and not symmetric (the double braiding is not
always the identity), and its monoid object `𝟙 ⊗ 𝟙` carries the tensor-product multiplication
`tensorμ ≫ (μ ⊗ μ)`.
Catalogue: qt-con-tensor-product-of-algebra-monoid-objects. -/
theorem grVec3_unitTensor_mul :
    (¬ ∀ X Y : RibbonTargets.GrVec3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      (letI := grVec3UnitTensorMonObj
      μ[𝟙_ RibbonTargets.GrVec3 ⊗ 𝟙_ RibbonTargets.GrVec3] =
        tensorμ (𝟙_ RibbonTargets.GrVec3) (𝟙_ RibbonTargets.GrVec3)
          (𝟙_ RibbonTargets.GrVec3) (𝟙_ RibbonTargets.GrVec3) ≫
          (μ[𝟙_ RibbonTargets.GrVec3] ⊗ₘ μ[𝟙_ RibbonTargets.GrVec3])) :=
  ⟨RibbonTargets.not_symmetric, rfl⟩

end MonoidalComonWidening
