/-
Duals of cokernels in an abelian monoidal category: the cokernel of a morphism between objects
with duals has a dual as soon as tensoring on the relevant side is exact.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Duals of cokernels

Let `P` be an abelian monoidal category with additive tensor product, and let `π : X₀ ⟶ X` be a
cokernel of `f : X₁ ⟶ X₀`, where `X₁` and `X₀` have right duals. The mate `fᘁ : X₀ᘁ ⟶ X₁ᘁ` has a
kernel `ι : K ⟶ X₀ᘁ`. If the functors `Y ⊗ -` are exact, then `K ⊗ X` is the cokernel of `K ◁ f`
and `X ⊗ K` is the kernel of `X ◁ fᘁ`, so that

* the morphism `ι ▷ X₀ ≫ ε_ X₀ X₀ᘁ : K ⊗ X₀ ⟶ 𝟙` factors through `K ◁ π`, by a morphism
  `K ⊗ X ⟶ 𝟙`;
* the morphism `η_ X₀ X₀ᘁ ≫ π ▷ X₀ᘁ : 𝟙 ⟶ X ⊗ X₀ᘁ` factors through `X ◁ ι`, by a morphism
  `𝟙 ⟶ X ⊗ K`.

These two morphisms form an exact pairing of `X` and `K`: the triangle identities follow from
those of `X₀` after cancelling the epimorphism `π`, respectively the monomorphism `ι`
(`CategoryTheory.HasRightDual.nonempty_of_cokernel`). The mirror statement, for left duals and
exactness of the functors `- ⊗ Y`, is `CategoryTheory.HasLeftDual.nonempty_of_cokernel`.
-/

namespace CategoryTheory

open Limits MonoidalCategory

universe v u

variable {P : Type u} [Category.{v} P] [Abelian P] [MonoidalCategory P] [MonoidalPreadditive P]

/-- In an abelian monoidal category in which every functor `Y ⊗ -` is exact, the cokernel of a
morphism between two objects with right duals has a right dual. -/
theorem HasRightDual.nonempty_of_cokernel
    (hl : ∀ X : P, PreservesFiniteLimits (tensorLeft X))
    (hl' : ∀ X : P, PreservesFiniteColimits (tensorLeft X))
    {X₁ X₀ X : P} [HasRightDual X₁] [HasRightDual X₀] (f : X₁ ⟶ X₀) (π : X₀ ⟶ X)
    (w : f ≫ π = 0) (h : IsColimit (CokernelCofork.ofπ π w)) : Nonempty (HasRightDual X) := by
  have hπ : Epi π := epi_of_isColimit_cofork h
  let ι : kernel (fᘁ) ⟶ X₀ᘁ := kernel.ι (fᘁ)
  have hι : ι ≫ fᘁ = 0 := kernel.condition _
  have := hl X
  have := hl' (kernel (fᘁ))
  -- the evaluation, out of the cokernel `K ⊗ X` of `K ◁ f`
  obtain ⟨ε, hε⟩ : ∃ ε : kernel (fᘁ) ⊗ X ⟶ 𝟙_ P,
      kernel (fᘁ) ◁ π ≫ ε = ι ▷ X₀ ≫ ε_ X₀ (X₀ᘁ) := by
    have h₀ : (tensorLeft (kernel (fᘁ))).map f ≫ ι ▷ X₀ ≫ ε_ X₀ (X₀ᘁ) = 0 := by
      change kernel (fᘁ) ◁ f ≫ ι ▷ X₀ ≫ ε_ X₀ (X₀ᘁ) = 0
      rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation,
        ← comp_whiskerRight_assoc, hι, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    exact ⟨_, (CokernelCofork.IsColimit.desc'
      ((CokernelCofork.ofπ π w).mapIsColimit h (tensorLeft (kernel (fᘁ)))) _ h₀).2⟩
  -- the coevaluation, into the kernel `X ⊗ K` of `X ◁ fᘁ`
  obtain ⟨η, hη⟩ : ∃ η : 𝟙_ P ⟶ X ⊗ kernel (fᘁ), η ≫ X ◁ ι = η_ X₀ (X₀ᘁ) ≫ π ▷ X₀ᘁ := by
    have h₀ : (η_ X₀ (X₀ᘁ) ≫ π ▷ X₀ᘁ) ≫ (tensorLeft X).map (fᘁ) = 0 := by
      change (η_ X₀ (X₀ᘁ) ≫ π ▷ X₀ᘁ) ≫ X ◁ fᘁ = 0
      rw [Category.assoc, ← whisker_exchange, coevaluation_comp_rightAdjointMate_assoc,
        ← comp_whiskerRight, w, MonoidalPreadditive.zero_whiskerRight, comp_zero]
    exact ⟨_, (KernelFork.IsLimit.lift'
      ((KernelFork.ofι ι hι).mapIsLimit (kernelIsKernel (fᘁ)) (tensorLeft X)) _ h₀).2⟩
  exact ⟨{
    rightDual := kernel (fᘁ)
    exact :=
    { coevaluation' := η
      evaluation' := ε
      coevaluation_evaluation' := by
        have hmono : Mono (𝟙_ P ◁ ι) := by
          have : 𝟙_ P ◁ ι = (λ_ _).hom ≫ ι ≫ (λ_ _).inv := by simp
          rw [this]
          infer_instance
        rw [← cancel_mono (𝟙_ P ◁ ι)]
        calc (kernel (fᘁ) ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ kernel (fᘁ)) ≫ 𝟙_ P ◁ ι
            = kernel (fᘁ) ◁ (η ≫ X ◁ ι) ≫ (α_ _ _ _).inv ≫ ε ▷ X₀ᘁ := by
              rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
                ← whisker_exchange, Category.assoc, associator_inv_naturality_right_assoc]
          _ = kernel (fᘁ) ◁ η_ X₀ (X₀ᘁ) ≫ (α_ _ _ _).inv ≫ (kernel (fᘁ) ◁ π ≫ ε) ▷ X₀ᘁ := by
              rw [hη, MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight,
                associator_inv_naturality_middle_assoc]
          _ = ι ▷ 𝟙_ P ≫ (X₀ᘁ ◁ η_ X₀ (X₀ᘁ) ≫ (α_ _ _ _).inv ≫ ε_ X₀ (X₀ᘁ) ▷ X₀ᘁ) := by
              rw [hε, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
                whisker_exchange_assoc]
          _ = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙_ P ◁ ι := by
              rw [ExactPairing.coevaluation_evaluation]
              simp
      evaluation_coevaluation' := by
        have hepi : Epi (𝟙_ P ◁ π) := by
          have : 𝟙_ P ◁ π = (λ_ _).hom ≫ π ≫ (λ_ _).inv := by simp
          rw [this]
          infer_instance
        rw [← cancel_epi (𝟙_ P ◁ π)]
        calc 𝟙_ P ◁ π ≫ η ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε
            = η ▷ X₀ ≫ (α_ _ _ _).hom ≫ X ◁ (kernel (fᘁ) ◁ π ≫ ε) := by
              rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
                associator_naturality_right_assoc]
          _ = (η ≫ X ◁ ι) ▷ X₀ ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X₀ (X₀ᘁ) := by
              rw [hε, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
                associator_naturality_middle_assoc]
          _ = (η_ X₀ (X₀ᘁ) ▷ X₀ ≫ (α_ _ _ _).hom ≫ X₀ ◁ ε_ X₀ (X₀ᘁ)) ≫ π ▷ 𝟙_ P := by
              rw [hη, comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
                associator_naturality_left_assoc, whisker_exchange]
          _ = 𝟙_ P ◁ π ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
              rw [ExactPairing.evaluation_coevaluation]
              simp } }⟩

/-- In an abelian monoidal category in which every functor `- ⊗ Y` is exact, the cokernel of a
morphism between two objects with left duals has a left dual. -/
theorem HasLeftDual.nonempty_of_cokernel
    (hr : ∀ X : P, PreservesFiniteLimits (tensorRight X))
    (hr' : ∀ X : P, PreservesFiniteColimits (tensorRight X))
    {X₁ X₀ X : P} [HasLeftDual X₁] [HasLeftDual X₀] (f : X₁ ⟶ X₀) (π : X₀ ⟶ X)
    (w : f ≫ π = 0) (h : IsColimit (CokernelCofork.ofπ π w)) : Nonempty (HasLeftDual X) := by
  have hπ : Epi π := epi_of_isColimit_cofork h
  let ι : kernel (ᘁf) ⟶ ᘁX₀ := kernel.ι (ᘁf)
  have hι : ι ≫ (ᘁf) = 0 := kernel.condition _
  have := hr X
  have := hr' (kernel (ᘁf))
  -- the evaluation, out of the cokernel `X ⊗ K` of `f ▷ K`
  obtain ⟨ε, hε⟩ : ∃ ε : X ⊗ kernel (ᘁf) ⟶ 𝟙_ P,
      π ▷ kernel (ᘁf) ≫ ε = X₀ ◁ ι ≫ ε_ (ᘁX₀) X₀ := by
    have h₀ : (tensorRight (kernel (ᘁf))).map f ≫ X₀ ◁ ι ≫ ε_ (ᘁX₀) X₀ = 0 := by
      change f ▷ kernel (ᘁf) ≫ X₀ ◁ ι ≫ ε_ (ᘁX₀) X₀ = 0
      rw [← whisker_exchange_assoc, ← leftAdjointMate_comp_evaluation,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hι, MonoidalPreadditive.whiskerLeft_zero,
        zero_comp]
    exact ⟨_, (CokernelCofork.IsColimit.desc'
      ((CokernelCofork.ofπ π w).mapIsColimit h (tensorRight (kernel (ᘁf)))) _ h₀).2⟩
  -- the coevaluation, into the kernel `K ⊗ X` of `ᘁf ▷ X`
  obtain ⟨η, hη⟩ : ∃ η : 𝟙_ P ⟶ kernel (ᘁf) ⊗ X, η ≫ ι ▷ X = η_ (ᘁX₀) X₀ ≫ (ᘁX₀) ◁ π := by
    have h₀ : (η_ (ᘁX₀) X₀ ≫ (ᘁX₀) ◁ π) ≫ (tensorRight X).map (ᘁf) = 0 := by
      change (η_ (ᘁX₀) X₀ ≫ (ᘁX₀) ◁ π) ≫ (ᘁf) ▷ X = 0
      rw [Category.assoc, whisker_exchange, coevaluation_comp_leftAdjointMate_assoc,
        ← MonoidalCategory.whiskerLeft_comp, w, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    exact ⟨_, (KernelFork.IsLimit.lift'
      ((KernelFork.ofι ι hι).mapIsLimit (kernelIsKernel (ᘁf)) (tensorRight X)) _ h₀).2⟩
  exact ⟨{
    leftDual := kernel (ᘁf)
    exact :=
    { coevaluation' := η
      evaluation' := ε
      coevaluation_evaluation' := by
        have hepi : Epi (π ▷ 𝟙_ P) := by
          have : π ▷ 𝟙_ P = (ρ_ _).hom ≫ π ≫ (ρ_ _).inv := by simp
          rw [this]
          infer_instance
        rw [← cancel_epi (π ▷ 𝟙_ P)]
        calc π ▷ 𝟙_ P ≫ X ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ X
            = X₀ ◁ η ≫ (α_ _ _ _).inv ≫ (π ▷ kernel (ᘁf) ≫ ε) ▷ X := by
              rw [← whisker_exchange_assoc, comp_whiskerRight,
                associator_inv_naturality_left_assoc]
          _ = X₀ ◁ (η ≫ ι ▷ X) ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX₀) X₀ ▷ X := by
              rw [hε, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
                associator_inv_naturality_middle_assoc]
          _ = (X₀ ◁ η_ (ᘁX₀) X₀ ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX₀) X₀ ▷ X₀) ≫ 𝟙_ P ◁ π := by
              rw [hη, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
                Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
          _ = π ▷ 𝟙_ P ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
              rw [ExactPairing.coevaluation_evaluation]
              simp
      evaluation_coevaluation' := by
        have hmono : Mono (ι ▷ 𝟙_ P) := by
          have : ι ▷ 𝟙_ P = (ρ_ _).hom ≫ ι ≫ (ρ_ _).inv := by simp
          rw [this]
          infer_instance
        rw [← cancel_mono (ι ▷ 𝟙_ P)]
        calc (η ▷ kernel (ᘁf) ≫ (α_ _ _ _).hom ≫ kernel (ᘁf) ◁ ε) ≫ ι ▷ 𝟙_ P
            = (η ≫ ι ▷ X) ▷ kernel (ᘁf) ≫ (α_ _ _ _).hom ≫ (ᘁX₀) ◁ ε := by
              rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc,
                whisker_exchange, associator_naturality_left_assoc]
          _ = η_ (ᘁX₀) X₀ ▷ kernel (ᘁf) ≫ (α_ _ _ _).hom ≫ (ᘁX₀) ◁ (π ▷ kernel (ᘁf) ≫ ε) := by
              rw [hη, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
                associator_naturality_middle_assoc]
          _ = 𝟙_ P ◁ ι ≫ (η_ (ᘁX₀) X₀ ▷ (ᘁX₀) ≫ (α_ _ _ _).hom ≫ (ᘁX₀) ◁ ε_ (ᘁX₀) X₀) := by
              rw [hε, MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
                ← whisker_exchange_assoc]
          _ = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ ι ▷ 𝟙_ P := by
              rw [ExactPairing.evaluation_coevaluation]
              simp } }⟩

end CategoryTheory
