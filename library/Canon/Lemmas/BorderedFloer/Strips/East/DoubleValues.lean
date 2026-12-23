/-
The modulus of the values on two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCover

/-!
# The modulus of the values on two merging sheets

On two merging sheets the exponential of `doubleLog` is small near the centre, uniformly in `p`,
`q` and the parameter: its modulus is monotone between the radii `p` and `q`, so it is bounded by
those of the two sheets at small radii.

## Main results

* `BorderedFloer.Strips.East.doubleLog_re_le`: the bound.
-/

open Set Filter Metric Complex SectorPuncture
open scoped Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

variable {p q a b c : ℝ} {z : ℂ}

/-- **The modulus is at most those of the two sheets.** -/
theorem doubleLog_re_le (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : c ≤ a + b) (hz : z ≠ 0) (hzp : z ≠ p) (hzq : z ≠ -(q : ℂ)) {T : ℝ} (hpT : p ≤ T)
    (hqT : q ≤ T) (hzT : ‖z‖ ≤ T) (hsT : p * q / ‖z‖ ≤ T) :
    (doubleLog p q a b c z).re ≤ (a + b) * Real.log 2 + max ((a + b - c) * Real.log T)
      ((a - c) * Real.log p + (b - c) * Real.log q + c * Real.log T) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set x := Real.log ‖z‖
  set P := Real.log p
  set Q := Real.log q
  have hfac : ∀ w : ℂ, ∀ r : ℝ, 0 < r → w ≠ 0 → ‖w‖ ≤ ‖z‖ + r →
      Real.log ‖w‖ ≤ Real.log 2 + max x (Real.log r) := fun w r hr hw h => by
    rcases le_total r ‖z‖ with hle | hle
    · refine (Real.log_le_log (norm_pos_iff.2 hw) (h.trans (by linarith : _ ≤ 2 * ‖z‖))).trans ?_
      rw [Real.log_mul two_ne_zero hn.ne']
      gcongr
      exact le_max_left _ _
    · refine (Real.log_le_log (norm_pos_iff.2 hw) (h.trans (by linarith : _ ≤ 2 * r))).trans ?_
      rw [Real.log_mul two_ne_zero hr.ne']
      gcongr
      exact le_max_right _ _
  have h1 := mul_le_mul_of_nonneg_left (hfac (z - p) p hp (sub_ne_zero.2 hzp)
    ((norm_sub_le _ _).trans_eq (by simp [abs_of_pos hp]))) ha
  have h2 := mul_le_mul_of_nonneg_left (hfac (z + q) q hq
    (fun h => hzq (eq_neg_of_add_eq_zero_left h))
    ((norm_add_le _ _).trans_eq (by simp [abs_of_pos hq]))) hb
  have hre : (doubleLog p q a b c z).re =
      a * Real.log ‖z - (p : ℂ)‖ + b * Real.log ‖z + (q : ℂ)‖ - c * x := by
    simp [doubleLog, Complex.mul_re, upperLog_re, x]
  have hPT : P ≤ Real.log T := Real.log_le_log hp hpT
  have hQT : Q ≤ Real.log T := Real.log_le_log hq hqT
  have hxT : x ≤ Real.log T := Real.log_le_log hn hzT
  have hsT' : P + Q - x ≤ Real.log T := by
    have := Real.log_le_log (div_pos (mul_pos hp hq) hn) hsT
    rwa [Real.log_div (mul_pos hp hq).ne' hn.ne', Real.log_mul hp.ne' hq.ne'] at this
  have hκ : 0 ≤ a + b - c := by linarith
  suffices a * max x P + b * max x Q - c * x ≤
      max ((a + b - c) * Real.log T) ((a - c) * P + (b - c) * Q + c * Real.log T) by
    rw [hre]
    linarith
  rcases le_total P x with hP | hP <;> rcases le_total Q x with hQ | hQ <;>
    simp only [max_eq_left, max_eq_right, hP, hQ]
  · exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_left hxT hκ])
  · rcases le_total 0 (a - c) with hac | hac
    · exact le_max_of_le_left (by
        linarith [mul_le_mul_of_nonneg_left hQ hac, mul_le_mul_of_nonneg_left hQT hκ])
    · exact le_max_of_le_right (by
        linarith [mul_le_mul_of_nonpos_left hP hac, mul_le_mul_of_nonneg_left hQT hc])
  · rcases le_total 0 (b - c) with hbc | hbc
    · exact le_max_of_le_left (by
        linarith [mul_le_mul_of_nonneg_left hP hbc, mul_le_mul_of_nonneg_left hPT hκ])
    · exact le_max_of_le_right (by
        linarith [mul_le_mul_of_nonpos_left hQ hbc, mul_le_mul_of_nonneg_left hPT hc])
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_left hsT' hc])

end BorderedFloer.Strips.East
