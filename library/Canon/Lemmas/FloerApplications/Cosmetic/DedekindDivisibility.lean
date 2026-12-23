/-
The divisibility from a vanishing Dedekind sum.
-/
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Vanishing Dedekind sums

Six times `k` times `s(h, k)` is an integer, so by reciprocity a vanishing `s(q, P)` of coprime
`P` and `q` forces `P ∣ q ^ 2 + 1`.  The sum is odd in its first argument: the same holds when
`s(q, P) = s(-q, P)`, as for the lens spaces of opposite slopes.

## Main results

* `FarFloer.Cosmetic.dvd_sq_add_one_of_dedekindSum_eq_zero`: the divisibility.
* `FarFloer.Cosmetic.dvd_sq_add_one_of_dedekindSum_neg_eq`: for opposite denominators.
-/

namespace FarFloer.Cosmetic

open Finset

/-- Six times `k` times the Dedekind sum `s(h, k)` is an integer. -/
theorem exists_int_six_mul_dedekindSum {M N : ℕ} (hN : 0 < N) (hMN : M.Coprime N) :
    ∃ z : ℤ, 6 * (N : ℚ) * dedekindSum M N = z := by
  set S : ℤ := ∑ j ∈ range N, (j : ℤ) * (M * j % N : ℕ) with hS
  have hsq : ∀ n : ℕ, 6 * ∑ j ∈ range n, (j : ℤ) ^ 2 = n * ((n - 1) * (2 * n - 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have hdvd : (N : ℤ) ∣ 6 * S := by
    have h1 : (N : ℤ) ∣ S - M * ∑ j ∈ range N, (j : ℤ) ^ 2 := by
      rw [hS, mul_sum, ← sum_sub_distrib]
      refine dvd_sum fun j _ => ⟨-(j * (M * j / N : ℕ)), ?_⟩
      have := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div (M * j) N)
      push_cast at this ⊢
      linear_combination (j : ℤ) * this
    have h2 : (N : ℤ) ∣ 6 * (M * ∑ j ∈ range N, (j : ℤ) ^ 2) :=
      ⟨M * ((N - 1) * (2 * N - 1)), by linear_combination (M : ℤ) * hsq N⟩
    have := dvd_add (h1.mul_left 6) h2
    rwa [← mul_add, sub_add_cancel] at this
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨d, hd⟩ := Int.even_mul_succ_self ((N : ℤ) - 1)
  refine ⟨c - 3 * d, ?_⟩
  rw [dedekindSum_eq_residues hN hMN, ← hS]
  have hc' := congrArg (fun x : ℤ => (x : ℚ)) hc
  have hd' := congrArg (fun x : ℤ => (x : ℚ)) hd
  push_cast at hc' hd' ⊢
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp
  linear_combination 4 * hc' - 6 * (N : ℚ) * hd'

/-- **A vanishing Dedekind sum forces `P ∣ q ^ 2 + 1`.** -/
theorem dvd_sq_add_one_of_dedekindSum_eq_zero {P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (hqP : q.Coprime P) (h : dedekindSum q P = 0) : (P : ℤ) ∣ (q : ℤ) ^ 2 + 1 := by
  obtain ⟨z, hz⟩ := exists_int_six_mul_dedekindSum hq hqP.symm
  have hr := dedekindSum_reciprocity hq hP hqP
  rw [h, mul_zero, zero_add] at hr
  refine ⟨2 * z + 3 * q - P, ?_⟩
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have hP' : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  field_simp at hr
  have key : ((q : ℚ) ^ 2 + 1) = P * (2 * z + 3 * q - P) := by
    linear_combination 2 * (P : ℚ) * hz - hr
  exact_mod_cast key

/-- The case of equal Dedekind sums of opposite denominators. -/
theorem dvd_sq_add_one_of_dedekindSum_neg_eq {P q : ℕ} (hP : 0 < P) (hq : 0 < q)
    (hqP : q.Coprime P) (h : dedekindSum q P = dedekindSum (-(q : ℤ)) P) :
    (P : ℤ) ∣ (q : ℤ) ^ 2 + 1 :=
  dvd_sq_add_one_of_dedekindSum_eq_zero hP hq hqP (by rw [dedekindSum_neg] at h; linarith)

end FarFloer.Cosmetic
