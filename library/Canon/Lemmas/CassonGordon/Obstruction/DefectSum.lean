/-
The sum of the defects over the characters of prime order.
-/
import Canon.Lemmas.Knot.CassonGordon.LensDefect

/-!
# The defects summed over the characters of one order

For odd `d` at least five and a divisor `p` of `d`, the characters of `ℤ/d²` killed by `p` are the
multiples of `(d / p) d`.  Their sawtooth sums exceed `p` times that of the trivial character by
more than `(p - 1) d⁴`, so the signature of the free part of the closed model cannot be balanced
by `d²` pieces which contribute at most `p - 1` each.

## Main results

* `Knot.LensDefect.lt_sum_sawtoothSum_sub`: the inequality.
* `Knot.LensDefect.lt_natAbs_defect`: the form used for the closed model.
-/

open Finset

namespace Knot.LensDefect

/-- At the nonzero multiples `a d` of `d` the sawtooth sum exceeds that at `0` by three times
`d ^ 4` at least. -/
theorem three_mul_le_sawtoothSum_sub {d a : ℤ} (hd : Odd d) (hd₅ : 5 ≤ d) (ha₀ : 0 < a)
    (ha : a < d) :
    3 * (d ^ 2) ^ 2 ≤ sawtoothSum (d ^ 2) (a * d) - sawtoothSum (d ^ 2) 0 := by
  have hd₀ : 0 < d := ha₀.trans ha
  have h : 4 ≤ a * (d - a) := by nlinarith
  rw [sawtoothSum_sub_sawtoothSum_zero hd.pow (mul_pos ha₀ hd₀)
    (by rw [sq]; exact mul_lt_mul_of_pos_right ha hd₀)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (d ^ 2))]

/-- **The sum over the characters killed by `p`.** -/
theorem lt_sum_sawtoothSum_sub {d p : ℕ} (hd : Odd d) (hd₅ : 5 ≤ d) (hpd : p ∣ d) (hp : 1 < p) :
    ((p : ℤ) - 1) * ((d : ℤ) ^ 2) ^ 2 <
      ∑ i ∈ range p, sawtoothSum ((d : ℤ) ^ 2) (i * (d / p : ℕ) * d) -
        p * sawtoothSum ((d : ℤ) ^ 2) 0 := by
  obtain ⟨c, rfl⟩ := hpd
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at hd₅
  rw [Nat.mul_div_cancel_left c (by omega)]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hp
  set N : ℤ := ((1 + q + 1) * c : ℕ) ^ 2
  have hN : 0 < N ^ 2 := by positivity
  rw [sum_range_succ']
  have hsum : (3 : ℤ) * (1 + q : ℕ) * N ^ 2 ≤
      ∑ i ∈ range (1 + q), (sawtoothSum N ((i + 1 : ℕ) * (c : ℕ) * ((1 + q + 1) * c : ℕ)) -
        sawtoothSum N 0) := by
    refine le_trans (le_of_eq (by simp; ring)) (card_nsmul_le_sum _ _ (3 * N ^ 2) fun i hi => ?_)
    refine three_mul_le_sawtoothSum_sub (by exact_mod_cast hd) (by exact_mod_cast hd₅)
      (by positivity) ?_
    have h : (i + 1) * c < (1 + q + 1) * c :=
      Nat.mul_lt_mul_of_pos_right (by rw [mem_range] at hi; omega) hc
    exact_mod_cast h
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [zero_mul, zero_mul]
  nlinarith

/-- **No balance.**  A signature which is up to sign the excess of the sums is not bounded by
`d ^ 4` times `p - 1`. -/
theorem lt_natAbs_defect {d p : ℕ} (hd : Odd d) (hd₅ : 5 ≤ d) (hpd : p ∣ d) (hp : 1 < p) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    (p - 1) * (d ^ 2) ^ 2 <
      (ε * (∑ i ∈ range p, sawtoothSum ((d : ℤ) ^ 2) (i * (d / p : ℕ) * d) -
        p * sawtoothSum ((d : ℤ) ^ 2) 0)).natAbs := by
  have h := (lt_sum_sawtoothSum_sub hd hd₅ hpd hp).trans_le Int.le_natAbs
  rw [Int.natAbs_mul, show ε.natAbs = 1 by rcases hε with rfl | rfl <;> rfl, one_mul]
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ p)] at h
  exact_mod_cast h

end Knot.LensDefect
