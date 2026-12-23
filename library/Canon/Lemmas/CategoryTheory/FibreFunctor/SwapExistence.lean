import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Morphisms that a monoidal functor takes to the symmetry

Let `F : C ⥤ D` be monoidal and additive, `D` symmetric. The pairs `(A, B)` for which some
morphism `A ⊗ B ⟶ B ⊗ A` becomes the symmetry are closed under finite sums and retracts in
either variable (`exists_swap_of_sum_left`, `exists_swap_of_sum_right`), and a morphism that
becomes a unit multiple of the symmetry, as a sign rule gives on objects of pure parity, can be
rescaled to one that becomes the symmetry (`exists_swap_of_unit_smul`).
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D] [Preadditive D]
  [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive]

/-- The symmetry lifts to `(A, B)` if it lifts to every `(Aᵢ, B)`, with `A` a sum of retracts
`Aᵢ`. -/
theorem exists_swap_of_sum_left {I : Type*} [Fintype I] {A B : C} {A' : I → C}
    (ι' : ∀ i, A' i ⟶ A) (π' : ∀ i, A ⟶ A' i) (hsum : ∑ i, π' i ≫ ι' i = 𝟙 A)
    (h : ∀ i, ∃ s : A' i ⊗ B ⟶ B ⊗ A' i,
      μ F (A' i) B ≫ F.map s = (β_ (F.obj (A' i)) (F.obj B)).hom ≫ μ F B (A' i)) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, μ F A B ≫ F.map s = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A := by
  choose s hs using h
  refine ⟨∑ i, π' i ▷ B ≫ s i ≫ B ◁ ι' i, ?_⟩
  have hi : ∀ i, μ F A B ≫ F.map (π' i ▷ B ≫ s i ≫ B ◁ ι' i) =
      (β_ (F.obj A) (F.obj B)).hom ≫ F.obj B ◁ F.map (π' i ≫ ι' i) ≫ μ F B A := by
    intro i
    rw [F.map_comp, F.map_comp, ← μ_natural_left_assoc, reassoc_of% hs i, ← μ_natural_right,
      BraidedCategory.braiding_naturality_left_assoc, F.map_comp, whiskerLeft_comp,
      Category.assoc]
  rw [F.map_sum, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => hi i,
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← whiskerLeft_sum, ← F.map_sum, hsum,
    F.map_id, whiskerLeft_id, Category.id_comp]

/-- The symmetry lifts to `(A, B)` if it lifts to every `(A, Bᵢ)`, with `B` a sum of retracts
`Bᵢ`. -/
theorem exists_swap_of_sum_right {I : Type*} [Fintype I] {A B : C} {B' : I → C}
    (ι' : ∀ i, B' i ⟶ B) (π' : ∀ i, B ⟶ B' i) (hsum : ∑ i, π' i ≫ ι' i = 𝟙 B)
    (h : ∀ i, ∃ s : A ⊗ B' i ⟶ B' i ⊗ A,
      μ F A (B' i) ≫ F.map s = (β_ (F.obj A) (F.obj (B' i))).hom ≫ μ F (B' i) A) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, μ F A B ≫ F.map s = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A := by
  choose s hs using h
  refine ⟨∑ i, A ◁ π' i ≫ s i ≫ ι' i ▷ A, ?_⟩
  have hi : ∀ i, μ F A B ≫ F.map (A ◁ π' i ≫ s i ≫ ι' i ▷ A) =
      (β_ (F.obj A) (F.obj B)).hom ≫ F.map (π' i ≫ ι' i) ▷ F.obj A ≫ μ F B A := by
    intro i
    rw [F.map_comp, F.map_comp, ← μ_natural_right_assoc, reassoc_of% hs i, ← μ_natural_left,
      BraidedCategory.braiding_naturality_right_assoc, F.map_comp, comp_whiskerRight,
      Category.assoc]
  rw [F.map_sum, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => hi i,
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, ← F.map_sum, hsum,
    F.map_id, id_whiskerRight, Category.id_comp]

omit [MonoidalPreadditive D] [F.Additive] in
/-- A morphism that becomes a unit multiple of the symmetry can be rescaled to one that becomes
the symmetry. -/
theorem exists_swap_of_unit_smul {R : Type*} [Ring R] [Linear R C] [Linear R D] [F.Linear R]
    {A B : C} (c : Rˣ) (s : A ⊗ B ⟶ B ⊗ A)
    (h : μ F A B ≫ F.map s = (c : R) • ((β_ (F.obj A) (F.obj B)).hom ≫ μ F B A)) :
    ∃ t : A ⊗ B ⟶ B ⊗ A, μ F A B ≫ F.map t = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A :=
  ⟨((c⁻¹ : Rˣ) : R) • s, by
    rw [F.map_smul, Linear.comp_smul, h, smul_smul, Units.inv_mul, one_smul]⟩

end CategoryTheory.FibreFunctor
