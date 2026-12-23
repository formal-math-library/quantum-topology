/-
Taylor parts of functions of multisets along a flow with odd degrees.
-/
import Canon.Lemmas.Combinatorics.SplitProduct
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Taylor parts with odd degrees

A function `f` of multisets is a series in parameters `s p`, with `f c` the derivative at the
multiset `c`.  Setting `s p = w p u ^ (2 p + 1) / (2 p + 1)` gives a series in `u`, and `taylorPart`
is its coefficient of degree `M`: it obeys `(M + 1) T (M + 1) f = ∑ p, w p T (M - 2 p) (f (p ::ₘ ·))`.

## Main definitions

* `SplitProduct.taylorPart`: the coefficient of degree `M`.
* `SplitProduct.oddDegree`: the degree `∑ (2 p + 1)` of a multiset.

## Main results

* `SplitProduct.taylorPart_splitMul`: split products go to products of series.
* `SplitProduct.taylorPart_eq_zero`: only the multisets of degree `M` count.
-/

namespace SplitProduct

open Finset

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The degree of a multiset, an element `p` having degree `2 p + 1`. -/
def oddDegree (c : Multiset ℕ) : ℕ :=
  (c.map fun p => 2 * p + 1).sum

@[simp] theorem oddDegree_cons (p : ℕ) (c : Multiset ℕ) :
    oddDegree (p ::ₘ c) = 2 * p + 1 + oddDegree c := by
  simp [oddDegree]

/-- The coefficient of `u ^ M` of the series of `f` along the weights `w`. -/
def taylorPart (w : ℕ → A) : ℕ → (Multiset ℕ → A) → A
  | 0, f => f 0
  | M + 1, f => algebraMap ℚ A (1 / ((M : ℚ) + 1)) *
      ∑ p : Fin (M / 2 + 1), w p * taylorPart w (M - 2 * p) fun c => f ((p : ℕ) ::ₘ c)
  termination_by M => M
  decreasing_by omega

theorem taylorPart_zero (w : ℕ → A) (f : Multiset ℕ → A) : taylorPart w 0 f = f 0 := by
  rw [taylorPart]

/-- The recursion in the degree. -/
theorem natCast_mul_taylorPart (w : ℕ → A) (M : ℕ) (f : Multiset ℕ → A) :
    (M : A) * taylorPart w M f =
      ∑ p ∈ range ((M + 1) / 2),
        w p * taylorPart w (M - 1 - 2 * p) fun c => f (p ::ₘ c) := by
  cases M with
  | zero => simp
  | succ M =>
    rw [taylorPart, ← mul_assoc, show ((M + 1 : ℕ) : A) = algebraMap ℚ A ((M : ℚ) + 1) by simp,
      ← map_mul, mul_one_div_cancel (Nat.cast_add_one_ne_zero M), map_one, one_mul,
      Fin.sum_univ_eq_sum_range fun p => w p * taylorPart w (M - 2 * p) fun c => f (p ::ₘ c),
      show (M + 1 + 1) / 2 = M / 2 + 1 by omega]
    simp

/-- Multiplying by a positive number is injective. -/
theorem eq_of_natCast_mul_eq {M : ℕ} (hM : M ≠ 0) {x y : A} (h : (M : A) * x = M * y) :
    x = y := by
  have e : algebraMap ℚ A (1 / (M : ℚ)) * (M : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A) M, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.2 hM), map_one]
  linear_combination algebraMap ℚ A (1 / (M : ℚ)) * h - (x - y) * e

/-- Only the multisets of degree `M` count. -/
theorem taylorPart_congr (w : ℕ → A) (M : ℕ) {f g : Multiset ℕ → A}
    (h : ∀ c, oddDegree c = M → f c = g c) : taylorPart w M f = taylorPart w M g := by
  induction M using Nat.strong_induction_on generalizing f g with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · rw [taylorPart_zero, taylorPart_zero, h 0 (by simp [oddDegree])]
    refine eq_of_natCast_mul_eq hM ?_
    rw [natCast_mul_taylorPart, natCast_mul_taylorPart]
    refine sum_congr rfl fun p hp => congrArg _ (ih _ (by omega) fun c hc => h _ ?_)
    have := Finset.mem_range.1 hp
    rw [oddDegree_cons]
    omega

theorem taylorPart_add (w : ℕ → A) (M : ℕ) (f g : Multiset ℕ → A) :
    taylorPart w M (fun c => f c + g c) = taylorPart w M f + taylorPart w M g := by
  induction M using Nat.strong_induction_on generalizing f g with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    rw [mul_add, natCast_mul_taylorPart, natCast_mul_taylorPart, natCast_mul_taylorPart,
      ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [ih _ (by omega), mul_add]

theorem taylorPart_const_mul (w : ℕ → A) (M : ℕ) (a : A) (f : Multiset ℕ → A) :
    taylorPart w M (fun c => a * f c) = a * taylorPart w M f := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    rw [natCast_mul_taylorPart, mul_left_comm, natCast_mul_taylorPart, mul_sum]
    exact sum_congr rfl fun p _ => by rw [ih _ (by omega)]; ring

theorem taylorPart_zero_fun (w : ℕ → A) (M : ℕ) : taylorPart w M (fun _ => 0) = 0 := by
  simpa using taylorPart_const_mul w M 0 fun _ => 0

/-- A function that vanishes in degree `M` has no part of degree `M`. -/
theorem taylorPart_eq_zero (w : ℕ → A) (M : ℕ) {f : Multiset ℕ → A}
    (h : ∀ c, oddDegree c = M → f c = 0) : taylorPart w M f = 0 := by
  rw [taylorPart_congr w M h, taylorPart_zero_fun]

theorem taylorPart_sum {ι : Type*} (w : ℕ → A) (M : ℕ) (s : Finset ι)
    (f : ι → Multiset ℕ → A) :
    taylorPart w M (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, taylorPart w M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorPart_zero_fun w M
  | insert i s hi ih => simp only [Finset.sum_insert hi, taylorPart_add, ih]

theorem taylorPart_multiset_sum {ι : Type*} (w : ℕ → A) (M : ℕ) (s : Multiset ι)
    (f : ι → Multiset ℕ → A) :
    taylorPart w M (fun c => (s.map fun i => f i c).sum) =
      (s.map fun i => taylorPart w M (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using taylorPart_zero_fun w M
  | cons i s ih => simp [taylorPart_add, ih]

omit [Algebra ℚ A] in
/-- The Leibniz rule of two sequences with the recursion in the degree. -/
theorem natCast_mul_sum_mul {w w' : ℕ → A} {x y : ℕ → A} {x' y' : ℕ → ℕ → A}
    (hx : ∀ k : ℕ, (k : A) * x k = ∑ p ∈ range ((k + 1) / 2), w p * x' p (k - 1 - 2 * p))
    (hy : ∀ k : ℕ, (k : A) * y k = ∑ p ∈ range ((k + 1) / 2), w' p * y' p (k - 1 - 2 * p))
    (M : ℕ) :
    (M : A) * ∑ i ∈ range (M + 1), x i * y (M - i) =
      ∑ p ∈ range ((M + 1) / 2),
        (w p * (∑ i ∈ range (M - 1 - 2 * p + 1), x' p i * y (M - 1 - 2 * p - i)) +
          w' p * ∑ i ∈ range (M - 1 - 2 * p + 1), x i * y' p (M - 1 - 2 * p - i)) := by
  have e : ∀ i ∈ range (M + 1), (M : A) * (x i * y (M - i)) =
      (i : A) * x i * y (M - i) + x i * (((M - i : ℕ) : A) * y (M - i)) := fun i hi => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    ring
  rw [mul_sum, sum_congr rfl e, sum_add_distrib, sum_add_distrib]
  simp only [hx, hy, mul_sum, sum_mul, Finset.sum_sigma']
  congr 1
  · refine Finset.sum_bij' (fun q _ => (⟨q.2, q.1 - 1 - 2 * q.2⟩ : (_ : ℕ) × ℕ))
      (fun q _ => (⟨q.2 + 2 * q.1 + 1, q.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp [show q.1 - 1 - 2 * q.2 + 2 * q.2 + 1 = q.1 by omega]
    · intro q hq
      simp
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      rw [show M - 1 - 2 * q.2 - (q.1 - 1 - 2 * q.2) = M - q.1 by omega, mul_assoc]
  · refine Finset.sum_bij' (fun q _ => (⟨q.2, q.1⟩ : (_ : ℕ) × ℕ))
      (fun q _ => (⟨q.2, q.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro q _
      rfl
    · intro q _
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      rw [show M - q.1 - 1 - 2 * q.2 = M - 1 - 2 * q.2 - q.1 by omega]
      ring

/-- **Split products go to products of series.** -/
theorem taylorPart_splitMul (w : ℕ → A) (M : ℕ) (f g : Multiset ℕ → A) :
    taylorPart w M (splitMul f g) =
      ∑ i ∈ range (M + 1), taylorPart w i f * taylorPart w (M - i) g := by
  induction M using Nat.strong_induction_on generalizing f g with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    rw [natCast_mul_sum_mul (w := w) (w' := w) (x := fun i => taylorPart w i f)
        (y := fun i => taylorPart w i g)
        (x' := fun p i => taylorPart w i fun c => f (p ::ₘ c))
        (y' := fun p i => taylorPart w i fun c => g (p ::ₘ c))
        (natCast_mul_taylorPart w · f) (natCast_mul_taylorPart w · g),
      natCast_mul_taylorPart]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    simp only [splitMul_cons, taylorPart_add, mul_add]
    rw [ih _ (by omega), ih _ (by omega), add_comm]

end SplitProduct
