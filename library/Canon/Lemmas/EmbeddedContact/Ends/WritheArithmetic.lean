/-
Sums of floors and ceilings for the writhe of the ends at one orbit.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic of the writhe bound

The ends of a curve at one orbit give a partition of their total multiplicity.  The winding numbers
of their strands are bounded by floors of multiples of the rotation number, and the sum of these
bounds is at most the difference of two sums of Conley–Zehnder indices.

## Main definitions and results

* `EmbeddedContact.Ends.partBound θ a s`: the sum of these bounds for some of the ends.
* `EmbeddedContact.Ends.sum_max_floor_le`: the inequality for all ends.
* `EmbeddedContact.Ends.sum_max_floor_eq`: the sum of the bounds for all pairs of strands.
-/

open Finset

namespace EmbeddedContact.Ends

/-- Sums from one on. -/
theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 n 1, zero_add, Ico_add_one_right_eq_Icc]

/-- The inequality for one end. -/
theorem mul_floor_le_sum (n : ℕ) (θ : ℝ) :
    (n : ℤ) * ⌊(n + 1 : ℕ) * θ⌋ ≤ ∑ k ∈ range n, (⌊(k + 1 : ℕ) * θ⌋ + ⌈(k + 1 : ℕ) * θ⌉) := by
  rw [sum_add_distrib, ← sum_range_reflect (fun k => ⌈(k + 1 : ℕ) * θ⌉), ← sum_add_distrib]
  calc (n : ℤ) * ⌊(n + 1 : ℕ) * θ⌋ = ∑ k ∈ range n, ⌊(n + 1 : ℕ) * θ⌋ := by simp
    _ ≤ _ := sum_le_sum fun k hk => ?_
  have hk' : k < n := mem_range.1 hk
  have h : ((n + 1 : ℕ) : ℝ) * θ = (k + 1 : ℕ) * θ + (n - 1 - k + 1 : ℕ) * θ := by
    rw [← add_mul, ← Nat.cast_add]
    congr 2
    lia
  rw [h, ← Int.floor_add_intCast]
  exact Int.floor_le_floor (by gcongr; exact Int.le_ceil _)

/-- The inequality for an end with the smallest slope that is added to others. -/
theorem add_sum_le_sum {m b : ℕ} (hb : 0 < b) (θ : ℝ) {f : ℤ} (hf : f ≤ ⌊m * θ⌋) :
    ((b : ℤ) - 1) * ⌊b * θ⌋ + (⌊b * θ⌋ + ⌈b * θ⌉) + 2 * b * f ≤
      ∑ k ∈ range b, (⌊(m + k + 1 : ℕ) * θ⌋ + ⌈(m + k + 1 : ℕ) * θ⌉) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have h := mul_floor_le_sum n θ
  have hs : ∑ k ∈ range (n + 1), (⌊(k + 1 : ℕ) * θ⌋ + ⌈(k + 1 : ℕ) * θ⌉ + 2 * f) ≤
      ∑ k ∈ range (n + 1), (⌊(m + k + 1 : ℕ) * θ⌋ + ⌈(m + k + 1 : ℕ) * θ⌉) := by
    refine sum_le_sum fun k _ => ?_
    have e : ((m + k + 1 : ℕ) : ℝ) * θ = m * θ + (k + 1 : ℕ) * θ := by push_cast; ring
    have h1 : ⌊(k + 1 : ℕ) * θ⌋ + f ≤ ⌊(m + k + 1 : ℕ) * θ⌋ := by
      rw [e, ← Int.floor_add_intCast, add_comm]
      exact Int.floor_le_floor (by gcongr; exact Int.le_floor.1 hf)
    have h2 : ⌈(k + 1 : ℕ) * θ⌉ + f ≤ ⌈(m + k + 1 : ℕ) * θ⌉ := by
      rw [e, ← Int.ceil_add_intCast, add_comm]
      exact Int.ceil_le_ceil (by gcongr; exact Int.le_floor.1 hf)
    lia
  rw [sum_add_distrib, sum_range_succ] at hs
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  push_cast at hs h ⊢
  linarith

/-- A sum over pairs, if a member with the smallest slope is added. -/
theorem sum_max_insert {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {q : ι → ℤ} {s : Finset ι} {n : ι}
    (hn : n ∉ s) (h : ∀ i ∈ s, a i * q n ≤ a n * q i) :
    ∑ i ∈ insert n s, ∑ j ∈ (insert n s).erase i, max (a j * q i) (a i * q j) =
      2 * a n * ∑ i ∈ s, q i + ∑ i ∈ s, ∑ j ∈ s.erase i, max (a j * q i) (a i * q j) := by
  have h1 : ∑ j ∈ s, max (a j * q n) (a n * q j) = a n * ∑ i ∈ s, q i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => max_eq_right (h i hi)
  have h2 : ∑ i ∈ s, ∑ j ∈ (insert n s).erase i, max (a j * q i) (a i * q j) =
      a n * ∑ i ∈ s, q i + ∑ i ∈ s, ∑ j ∈ s.erase i, max (a j * q i) (a i * q j) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hn).symm,
      sum_insert fun e => hn (mem_of_mem_erase e), max_eq_left (h i hi)]
  rw [sum_insert hn, erase_insert hn, h1, h2]
  ring

/-- The bound for the winding numbers of the strands of the ends in `s`. -/
noncomputable def partBound {ι : Type*} [DecidableEq ι] (θ : ℝ) (a : ι → ℕ) (s : Finset ι) : ℤ :=
  ∑ i ∈ s, ((a i : ℤ) - 1) * ⌊a i * θ⌋ +
    ∑ i ∈ s, ∑ j ∈ s.erase i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋)

variable {ι : Type*} {a : ι → ℕ} {s : Finset ι} {θ : ℝ}

/-- The sum of the bounds for the strands is at most the bound for their product. -/
theorem sum_floor_le (a : ι → ℕ) (s : Finset ι) :
    ∑ i ∈ s, ⌊a i * θ⌋ ≤ ⌊(∑ i ∈ s, a i : ℕ) * θ⌋ := by
  rw [Int.le_floor]
  push_cast
  rw [sum_mul]
  exact sum_le_sum fun i _ => Int.floor_le _

variable [DecidableEq ι]

/-- A new end with the smallest slope. -/
theorem partBound_insert (ha : ∀ i, 0 < a i) {n : ι} (hn : n ∉ s)
    (h : ∀ i ∈ s, (⌊a n * θ⌋ : ℝ) / a n ≤ ⌊a i * θ⌋ / a i) : partBound θ a (insert n s) =
      partBound θ a s + (a n - 1) * ⌊a n * θ⌋ + 2 * a n * ∑ i ∈ s, ⌊a i * θ⌋ := by
  rw [partBound, partBound, sum_insert hn, sum_max_insert hn fun i hi => ?_]
  · ring
  · have h := h i hi
    rw [div_le_div_iff₀ (mod_cast ha n) (mod_cast ha i)] at h
    have h' : ⌊a n * θ⌋ * a i ≤ ⌊a i * θ⌋ * a n := mod_cast h
    linarith

/-- The bounds for the winding numbers of the strands of some ends at an orbit. -/
theorem partBound_add_le (ha : ∀ i, 0 < a i) (s : Finset ι) :
    partBound θ a s + ∑ i ∈ s, (⌊a i * θ⌋ + ⌈a i * θ⌉) ≤
      ∑ k ∈ range (∑ i ∈ s, a i), (⌊(k + 1 : ℕ) * θ⌋ + ⌈(k + 1 : ℕ) * θ⌉) := by
  refine Finset.induction_on_min_value (fun i => (⌊a i * θ⌋ : ℝ) / a i) s (by simp [partBound])
    fun n s hn hmin ih => ?_
  have h := add_sum_le_sum (ha n) θ (sum_floor_le a s)
  rw [partBound_insert ha hn hmin, sum_insert hn, sum_insert hn, add_comm (a n), sum_range_add]
  linarith

/-- The bounds for the winding numbers of the strands of the ends at an orbit. -/
theorem sum_max_floor_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (θ : ℝ) :
    ∑ i, ((a i : ℤ) - 1) * ⌊a i * θ⌋ +
        ∑ i, ∑ j with j ≠ i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋) ≤
      ∑ k ∈ Finset.Icc 1 (∑ i, a i), (⌊k * θ⌋ + ⌈k * θ⌉) - ∑ i, (⌊a i * θ⌋ + ⌈a i * θ⌉) := by
  have h := partBound_add_le (θ := θ) ha univ
  rw [← sum_Icc_one (fun k => ⌊k * θ⌋ + ⌈k * θ⌉)] at h
  simp only [filter_ne']
  exact le_sub_iff_add_le.2 h

/-- The sum of the bounds for all pairs of strands, over a common period of the ends. -/
theorem sum_max_floor_eq [Fintype ι] {b : ι → ℕ} {N : ℕ} (hb : ∀ i, a i * b i = N) (θ : ℝ) :
    ∑ p : (i : ι) × Fin (a i), ∑ q with q ≠ p,
      max (b p.1 * ⌊a p.1 * θ⌋) (b q.1 * ⌊a q.1 * θ⌋) = N * (∑ i, ((a i : ℤ) - 1) * ⌊a i * θ⌋ +
        ∑ i, ∑ j with j ≠ i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋)) := by
  have hN (i : ι) : (a i : ℤ) * b i = N := by exact_mod_cast hb i
  have h (i j : ι) : (a i : ℤ) * (a j * max (b i * ⌊a i * θ⌋) (b j * ⌊a j * θ⌋)) =
      N * max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋) := by
    rw [← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    · linear_combination a j * ⌊a i * θ⌋ * hN i
    · linear_combination a i * ⌊a j * θ⌋ * hN j
  simp only [filter_ne', sum_erase_eq_sub (mem_univ _), Fintype.sum_sigma, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_add_distrib, mul_sum, mul_sub, mul_add, h, max_self]
  refine sum_congr rfl fun i _ => ?_
  linear_combination -⌊a i * θ⌋ * hN i

end EmbeddedContact.Ends
