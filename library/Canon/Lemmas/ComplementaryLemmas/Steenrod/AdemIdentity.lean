/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# The binomial identity behind the Adem relations

For `a < 2 b` the binomial coefficient `(a + b choose a)` is congruent modulo two to the sum of the
products `(b - 1 - j choose a - 2 j) (a + b choose j)`. The proof compares coefficients of power
series in `x` and in `x + x²`.

## Main results

* `ComplementaryLemmas.Steenrod.sum_choose_mul_choose`: the identity.
-/

open PowerSeries

namespace ComplementaryLemmas.Steenrod

/-- The inverse of `1 + x` modulo two. -/
noncomputable def invOneAdd : (ZMod 2)⟦X⟧ := PowerSeries.mk 1

theorem invOneAdd_mul : invOneAdd * (1 + X) = 1 := by
  have h : (1 + X : (ZMod 2)⟦X⟧) = 1 - X := by
    rw [sub_eq_add_neg]
    congr 1
    ext n
    rw [map_neg, ZMod.neg_eq_self_mod_two]
  rw [h, invOneAdd, mk_one_mul_one_sub_eq_one]

/-- The coefficient of `x ^ n` in `(1 + x) ^ (- n - 1)` is zero modulo two unless `n = 0`. -/
theorem coeff_invOneAdd_pow (n : ℕ) :
    coeff n (invOneAdd ^ (n + 1)) = if n = 0 then 1 else 0 := by
  rw [invOneAdd, mk_one_pow_eq_mk_choose_add, coeff_mk]
  split_ifs with h
  · simp [h]
  · have h₁ := Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero h)
    rw [Nat.centralBinom, two_mul] at h₁
    exact (ZMod.natCast_eq_zero_iff _ _).2 h₁

/-- **The binomial identity behind the Adem relations.** -/
theorem sum_choose_mul_choose {a b : ℕ} (h : a < 2 * b) :
    ∑ j ∈ Finset.range (a / 2 + 1), ((b - 1 - j).choose (a - 2 * j) : ZMod 2) *
      ((a + b).choose j : ZMod 2) = ((a + b).choose a : ZMod 2) := by
  have hw (m n : ℕ) : invOneAdd ^ (m + n) * (1 + X) ^ n = invOneAdd ^ m := by
    rw [pow_add, mul_assoc, ← mul_pow, invOneAdd_mul, one_pow, mul_one]
  have h₁ (m n : ℕ) : coeff n ((1 + X) ^ m : (ZMod 2)⟦X⟧) = (m.choose n : ZMod 2) := by
    have := Polynomial.coeff_coe ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ m) n
    rwa [Polynomial.coeff_one_add_X_pow, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X] at this
  have hF : (1 + X) ^ (b - 1) * (X ^ 2 * invOneAdd + 1) ^ (a + b) =
      invOneAdd ^ (a + 1) * (X * (1 + X) + 1) ^ (a + b) := by
    have e : X ^ 2 * invOneAdd + 1 = invOneAdd * (X * (1 + X) + 1) := by
      linear_combination -invOneAdd_mul
    rw [e, mul_pow, ← mul_assoc, mul_comm (_ ^ (b - 1)), show a + b = a + 1 + (b - 1) by omega, hw]
  have hl (j : ℕ) : coeff a ((1 + X) ^ (b - 1) * (X ^ 2 * invOneAdd) ^ j) =
      if 2 * j ≤ a then ((b - 1 - j).choose (a - 2 * j) : ZMod 2) else 0 := by
    rw [mul_pow, ← pow_mul, mul_left_comm, coeff_X_pow_mul']
    split_ifs with hj
    · have e : b - 1 = b - 1 - j + j := by omega
      rw [← h₁, e, pow_add, mul_assoc, ← mul_pow, mul_comm (1 + X), invOneAdd_mul, one_pow, mul_one,
        Nat.add_sub_cancel]
    · rfl
  have hr (k : ℕ) : coeff a (invOneAdd ^ (a + 1) * (X * (1 + X)) ^ k) = if k = a then 1 else 0 := by
    rw [mul_pow, mul_left_comm, coeff_X_pow_mul']
    by_cases hk : k ≤ a
    · have e : a + 1 = a - k + 1 + k := by omega
      rw [if_pos hk, e, hw, coeff_invOneAdd_pow]
      exact if_congr (by omega) rfl rfl
    · rw [if_neg hk, if_neg (by omega)]
  have hN (u v : (ZMod 2)⟦X⟧) (N : ℕ) : coeff a (u * (v + 1) ^ N) =
      ∑ j ∈ Finset.range (N + 1), coeff a (u * v ^ j) * (N.choose j : ZMod 2) := by
    rw [add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← mul_assoc, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul']
  have hs := congrArg (coeff a) hF
  simp only [hN, hl, hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range] at hs
  rw [if_pos (by omega), ← Finset.sum_filter] at hs
  rw [← hs]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  omega

end ComplementaryLemmas.Steenrod
