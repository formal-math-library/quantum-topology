/-
Reflection positivity passes to products of objects through joins.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Reversal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Reflection positivity passes to products of objects through joins

A value of the endomorphisms of the unit of a category with a reversal is positive at an object
when the forms it gives on morphisms out of the unit to the object are nonnegative.  Positivity
holds at the unit, is kept by unitary isomorphisms and is pulled back along a morphism which
multiplies all pairings by a positive number, as the join of two components of a surface does.

## Main definitions

* `TensorReconstruction.Reversal.IsPositive`, `TensorReconstruction.Reversal.IsJoin`.

## Main results

* `TensorReconstruction.Reversal.isPositive_unit`,
  `TensorReconstruction.Reversal.IsPositive.of_isUnitary`,
  `TensorReconstruction.Reversal.IsPositive.of_isJoin`,
  `TensorReconstruction.Reversal.isPositive_of_descent`.
-/

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace Reversal

variable (R : Reversal C) (τ : (𝟙_ C ⟶ 𝟙_ C) → ℂ)

/-- The forms that the value gives on morphisms from the unit to `A` are nonnegative. -/
def IsPositive (A : C) : Prop :=
  ∀ (t : ℕ) (x : Fin t → (𝟙_ C ⟶ A)) (z : Fin t → ℂ),
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * τ (x i ≫ R.dag (x j))).re

/-- A morphism that multiplies the pairings of morphisms out of the unit by a positive number. -/
def IsJoin {A F : C} (J : A ⟶ F) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ x y : 𝟙_ C ⟶ A, τ (x ≫ J ≫ R.dag (y ≫ J)) = D * τ (x ≫ R.dag y)

variable {R τ}

/-- A multiplicative value which the reversal conjugates is positive at the unit. -/
theorem isPositive_unit (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g)
    (hdag : ∀ f, τ (R.dag f) = conj (τ f)) : R.IsPositive τ (𝟙_ C) := by
  intro t x z
  have h : ∑ i, ∑ j, z i * conj (z j) * τ (x i ≫ R.dag (x j)) =
      (Complex.normSq (∑ i, z i * τ (x i)) : ℝ) := by
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcomp, hdag, map_mul]
    ring
  rw [h, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Positivity is kept by unitary isomorphisms. -/
theorem IsPositive.of_isUnitary {A B : C} {e : A ≅ B} (he : R.IsUnitary e)
    (h : R.IsPositive τ B) : R.IsPositive τ A := by
  intro t x z
  have key : ∀ i j, (x i ≫ e.hom) ≫ R.dag (x j ≫ e.hom) = x i ≫ R.dag (x j) := fun i j => by
    rw [R.dag_comp, show R.dag e.hom = e.inv from he, Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [key] using h t (fun i => x i ≫ e.hom) z

/-- Positivity is pulled back along a join. -/
theorem IsPositive.of_isJoin {A F : C} {J : A ⟶ F} (hJ : R.IsJoin τ J) (h : R.IsPositive τ F) :
    R.IsPositive τ A := by
  obtain ⟨D, hD, hJ⟩ := hJ
  intro t x z
  have hF := h t (fun i => x i ≫ J) z
  have key : ∑ i, ∑ j, z i * conj (z j) * τ ((x i ≫ J) ≫ R.dag (x j ≫ J)) =
      (D : ℂ) * ∑ i, ∑ j, z i * conj (z j) * τ (x i ≫ R.dag (x j)) := by
    simp only [Finset.mul_sum, Category.assoc, hJ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [key, Complex.re_ofReal_mul] at hF
  exact nonneg_of_mul_nonneg_right hF hD

/-- If joins lead from every object at which positivity is not known to an object of smaller
size, then positivity holds everywhere. -/
theorem isPositive_of_descent (size : C → ℕ)
    (h : ∀ A, R.IsPositive τ A ∨ ∃ (F : C) (J : A ⟶ F), size F < size A ∧ R.IsJoin τ J) (A : C) :
    R.IsPositive τ A := by
  induction hn : size A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    obtain hA | ⟨F, J, hlt, hJ⟩ := h A
    · exact hA
    · exact .of_isJoin hJ (ih _ (hn ▸ hlt) F rfl)

end Reversal

end TensorReconstruction
