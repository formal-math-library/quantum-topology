import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Fin

/-!
# Families of degrees compared through characters

Two weightings, of families of elements of a finite abelian group and of any finite set sent to
such families, that agree against every family of characters agree fibre by fibre.

## Main results

* `Canon.SpinModular.eq_sum_of_forall_char`
-/

namespace Canon.SpinModular

open Finset

variable {G : Type*} [AddCommGroup G] [Finite G] {ι X : Type*} [Fintype ι] [Fintype X]

open scoped Classical in
/-- The characters single out a fibre. -/
theorem sum_char_neg_mul_sum [Fintype G] {Y : Type*} [Fintype Y] (B : Y → ι → G) (U : Y → ℂ)
    (v : ι → G) :
    ∑ χ : ι → AddChar G ℂ, (∏ i, χ i (- v i)) * ∑ y, (∏ i, χ i (B y i)) * U y =
      (∏ _i : ι, (Fintype.card G : ℂ)) * ∑ y ∈ univ.filter (fun y => B y = v), U y := by
  have hdelta : ∀ a : ι → G, ∑ χ : ι → AddChar G ℂ, ∏ i, χ i (a i - v i) =
      if a = v then (∏ _i : ι, (Fintype.card G : ℂ)) else 0 := by
    intro a
    rw [← Fintype.prod_sum fun i (χ : AddChar G ℂ) => χ (a i - v i)]
    simp only [AddChar.sum_apply_eq_ite, sub_eq_zero]
    by_cases ha : a = v
    · simp [ha]
    · rw [if_neg ha]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∀ χ : ι → AddChar G ℂ, (∏ i, χ i (- v i)) * ((∏ i, χ i (B y i)) * U y) =
      (∏ i, χ i (B y i - v i)) * U y := fun χ => by
    rw [← mul_assoc, ← prod_mul_distrib]
    refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
    rw [← AddChar.map_add_eq_mul, neg_add_eq_sub]
  rw [sum_congr rfl fun χ _ => h1 χ, ← sum_mul, hdelta]
  split_ifs <;> simp

open scoped Classical in
/-- **Fourier inversion for families of degrees.** -/
theorem eq_sum_of_forall_char [Fintype (ι → G)] (W : (ι → G) → ℂ) (W' : X → ℂ) (A : X → ι → G)
    (h : ∀ χ : ι → AddChar G ℂ,
      ∑ v, (∏ i, χ i (v i)) * W v = ∑ x, (∏ i, χ i (A x i)) * W' x) (v : ι → G) :
    W v = ∑ x ∈ univ.filter (fun x => A x = v), W' x := by
  cases nonempty_fintype G
  have h2 := sum_char_neg_mul_sum (fun w : ι → G => w) W v
  simp only [h, sum_char_neg_mul_sum A W' v, filter_eq', mem_univ, if_true, sum_singleton] at h2
  exact (mul_left_cancel₀ (prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    h2).symm

end Canon.SpinModular
