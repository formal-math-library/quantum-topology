import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Instances.Int

/-!
# Branches of the logarithms on the pieces of the plane

For real punctures `p j`, the Lawrence–Krammer cover is described over a convex piece of the
configuration space by explicit continuous branches of the two logarithms `log ∏ (z - p j)` and
`log (x - y)`.  This file has these branches and how they differ where two of them are defined.

## Main definitions

* `Braid.Leray.logH p z`: the sum of the principal logarithms of `z - p j`, continuous off the
  real axis.
* `Braid.Leray.logS p z`: the branch that is continuous on the vertical strips between the
  punctures; it agrees with `logH` in the upper half plane.
* `Braid.Leray.logV x y`, `Braid.Leray.logR x y`: the branches of `log (x - y)` that are
  continuous where `x - y` is not real, respectively not imaginary.
* `Braid.Leray.turns ζ`: the integer `k` with `ζ = k * 2 π i`, for `ζ` with `exp ζ = 1`.
-/

namespace Braid

namespace Leray

open Complex

/-- The logarithm of the opposite of a number of the upper half plane. -/
theorem log_neg_of_im_pos {w : ℂ} (h : 0 < w.im) : log (-w) = log w - Real.pi * I := by
  apply Complex.ext
  · simp only [log_re, norm_neg, sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, sub_zero]
  · simp only [log_im, arg_neg_eq_arg_sub_pi_of_im_pos h, sub_im, mul_im, ofReal_re, I_im,
      mul_one, ofReal_im, I_re, mul_zero, add_zero]

/-- The logarithm of the opposite of a number of the lower half plane. -/
theorem log_neg_of_im_neg {w : ℂ} (h : w.im < 0) : log (-w) = log w + Real.pi * I := by
  apply Complex.ext
  · simp only [log_re, norm_neg, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
  · simp only [log_im, arg_neg_eq_arg_add_pi_of_im_neg h, add_im, mul_im, ofReal_re, I_im,
      mul_one, ofReal_im, I_re, mul_zero, add_zero]

variable {n : ℕ} (p : Fin n → ℝ)

/-- The sum of the principal logarithms of the differences `z - p j`: a logarithm of
`∏ j, (z - p j)` that is continuous off the real axis. -/
noncomputable def logH (z : ℂ) : ℂ :=
  ∑ j, log (z - p j)

/-- A logarithm of `∏ j, (z - p j)` that is continuous on the vertical strips between the
punctures: for a puncture on the left of `z` the principal logarithm of `z - p j`, for a puncture
on the right the principal logarithm of `p j - z` plus `π i`. -/
noncomputable def logS (z : ℂ) : ℂ :=
  ∑ j, if p j < z.re then log (z - p j) else log (p j - z) + Real.pi * I

/-- A logarithm of `x - y` that is continuous where the imaginary parts of `x` and `y` differ:
the principal logarithm if `x` is above `y`, else the principal logarithm of `y - x` plus
`π i`. -/
noncomputable def logV (x y : ℂ) : ℂ :=
  if 0 < (x - y).im then log (x - y) else log (y - x) + Real.pi * I

/-- A logarithm of `x - y` that is continuous where the real parts of `x` and `y` differ: the
principal logarithm if `x` is on the right of `y`, else the principal logarithm of `y - x` plus
`π i`. -/
noncomputable def logR (x y : ℂ) : ℂ :=
  if 0 < (x - y).re then log (x - y) else log (y - x) + Real.pi * I

/-- The number of turns of a complex number `ζ`: the integer nearest to `Im ζ / 2 π`. For `ζ`
with `exp ζ = 1` it is the integer `k` with `ζ = k * 2 π i`. -/
noncomputable def turns (ζ : ℂ) : ℤ :=
  round (ζ.im / (2 * Real.pi))

/-- The exponential of the principal logarithm of `p - z` plus `π i` is `z - p`. -/
theorem exp_log_sub_add_pi {z w : ℂ} (h : z ≠ w) : exp (log (w - z) + Real.pi * I) = z - w := by
  rw [exp_add, exp_log (sub_ne_zero.2 (Ne.symm h)), exp_pi_mul_I]
  ring

/-- `logH p z` is a logarithm of the product of the differences `z - p j`. -/
theorem exp_logH {z : ℂ} (hz : ∀ j, z ≠ p j) : exp (logH p z) = ∏ j, (z - p j) := by
  rw [logH, exp_sum]
  exact Finset.prod_congr rfl fun j _ => exp_log (sub_ne_zero.2 (hz j))

/-- `logS p z` is a logarithm of the product of the differences `z - p j`. -/
theorem exp_logS {z : ℂ} (hz : ∀ j, z ≠ p j) : exp (logS p z) = ∏ j, (z - p j) := by
  rw [logS, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact exp_log (sub_ne_zero.2 (hz j))
  · exact exp_log_sub_add_pi (hz j)

/-- `logH p` is continuous off the real axis. -/
theorem continuousOn_logH : ContinuousOn (logH p) {z | z.im ≠ 0} := by
  refine continuousOn_finsetSum _ fun j _ => ?_
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hz' : z.im ≠ 0 := hz
  have h : z - (p j : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (by simpa only [sub_im, ofReal_im, sub_zero] using hz'))
  exact (continuousAt_id.sub continuousAt_const).clog h

/-- `logS p` is continuous on the complement of the vertical lines through the punctures. -/
theorem continuousOn_logS : ContinuousOn (logS p) {z | ∀ j, z.re ≠ p j} := by
  refine continuousOn_finsetSum _ fun j _ => ?_
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne (hz j) with h | h
  · have hev : (fun w : ℂ => log ((p j : ℂ) - w) + Real.pi * I) =ᶠ[nhds z]
        fun w : ℂ => if p j < w.re then log (w - p j) else log (p j - w) + Real.pi * I := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with w hw
      rw [if_neg (not_lt.2 (le_of_lt hw))]
    refine ContinuousAt.congr ?_ hev
    have hs : (p j : ℂ) - z ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inl (by simpa only [sub_re, ofReal_re, sub_pos] using h))
    exact ((continuousAt_const.sub continuousAt_id).clog hs).add continuousAt_const
  · have hev : (fun w : ℂ => log (w - (p j : ℂ))) =ᶠ[nhds z]
        fun w : ℂ => if p j < w.re then log (w - p j) else log (p j - w) + Real.pi * I := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with w hw
      rw [if_pos hw]
    refine ContinuousAt.congr ?_ hev
    have hs : z - (p j : ℂ) ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inl (by simpa only [sub_re, ofReal_re, sub_pos] using h))
    exact (continuousAt_id.sub continuousAt_const).clog hs

/-- In the upper half plane the two branches `logS p` and `logH p` agree. -/
theorem logS_of_im_pos {z : ℂ} (hz : 0 < z.im) : logS p z = logH p z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · have h : 0 < (z - (p j : ℂ)).im := by simpa only [sub_im, ofReal_im, sub_zero] using hz
    rw [← neg_sub z (p j : ℂ), log_neg_of_im_pos h]
    ring

/-- In the lower half plane the branch `logS p` exceeds `logH p` by `2 π i` times the number of
punctures that are not on the left of the point. -/
theorem logS_of_im_neg {z : ℂ} (hz : z.im < 0) : logS p z =
    logH p z + ((Finset.univ.filter fun j => ¬ p j < z.re).card : ℂ) * (2 * Real.pi * I) := by
  have h : ∀ j, (if p j < z.re then log (z - p j) else log (p j - z) + Real.pi * I) =
      log (z - p j) + if ¬ p j < z.re then 2 * Real.pi * I else 0 := by
    intro j
    split_ifs with h1
    · rw [add_zero]
    · have h : (z - (p j : ℂ)).im < 0 := by simpa only [sub_im, ofReal_im, sub_zero] using hz
      rw [← neg_sub z (p j : ℂ), log_neg_of_im_neg h]
      ring
  rw [logS, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- `logV x y` is a logarithm of `x - y`. -/
theorem exp_logV {x y : ℂ} (h : x ≠ y) : exp (logV x y) = x - y := by
  rw [logV]
  split_ifs
  · exact exp_log (sub_ne_zero.2 h)
  · exact exp_log_sub_add_pi h

/-- `logR x y` is a logarithm of `x - y`. -/
theorem exp_logR {x y : ℂ} (h : x ≠ y) : exp (logR x y) = x - y := by
  rw [logR]
  split_ifs
  · exact exp_log (sub_ne_zero.2 h)
  · exact exp_log_sub_add_pi h

/-- `logV` is continuous on the pairs of points with distinct imaginary parts. -/
theorem continuousOn_logV :
    ContinuousOn (fun q : ℂ × ℂ => logV q.1 q.2) {q | (q.1 - q.2).im ≠ 0} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  have hc : Continuous fun q : ℂ × ℂ => (q.1 - q.2).im :=
    continuous_im.comp (continuous_fst.sub continuous_snd)
  rcases lt_or_gt_of_ne hq with h | h
  · have hev : (fun w : ℂ × ℂ => log (w.2 - w.1) + Real.pi * I) =ᶠ[nhds q]
        fun w : ℂ × ℂ => logV w.1 w.2 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with w hw
      exact (if_neg (not_lt.2 (le_of_lt hw))).symm
    refine ContinuousAt.congr ?_ hev
    have hs : q.2 - q.1 ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [← neg_sub q.1 q.2, neg_im]
      exact neg_ne_zero.2 hq
    exact ((continuousAt_snd.sub continuousAt_fst).clog hs).add continuousAt_const
  · have hev : (fun w : ℂ × ℂ => log (w.1 - w.2)) =ᶠ[nhds q]
        fun w : ℂ × ℂ => logV w.1 w.2 := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with w hw
      exact (if_pos hw).symm
    refine ContinuousAt.congr ?_ hev
    exact (continuousAt_fst.sub continuousAt_snd).clog (mem_slitPlane_iff.2 (Or.inr hq))

/-- `logR` is continuous on the pairs of points with distinct real parts. -/
theorem continuousOn_logR :
    ContinuousOn (fun q : ℂ × ℂ => logR q.1 q.2) {q | (q.1 - q.2).re ≠ 0} := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  have hc : Continuous fun q : ℂ × ℂ => (q.1 - q.2).re :=
    continuous_re.comp (continuous_fst.sub continuous_snd)
  rcases lt_or_gt_of_ne hq with h | h
  · have hev : (fun w : ℂ × ℂ => log (w.2 - w.1) + Real.pi * I) =ᶠ[nhds q]
        fun w : ℂ × ℂ => logR w.1 w.2 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with w hw
      exact (if_neg (not_lt.2 (le_of_lt hw))).symm
    refine ContinuousAt.congr ?_ hev
    have hs : q.2 - q.1 ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [← neg_sub q.1 q.2, neg_re]
      exact neg_pos.2 h
    exact ((continuousAt_snd.sub continuousAt_fst).clog hs).add continuousAt_const
  · have hev : (fun w : ℂ × ℂ => log (w.1 - w.2)) =ᶠ[nhds q]
        fun w : ℂ × ℂ => logR w.1 w.2 := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with w hw
      exact (if_pos hw).symm
    refine ContinuousAt.congr ?_ hev
    exact (continuousAt_fst.sub continuousAt_snd).clog (mem_slitPlane_iff.2 (Or.inl h))

/-- The branches `logV` and `logR` agree, unless `x` is on the right of `y` and below it. -/
theorem logV_eq_logR {x y : ℂ} (hre : (x - y).re ≠ 0) (him : (x - y).im ≠ 0)
    (h : ¬ (0 < (x - y).re ∧ (x - y).im < 0)) : logV x y = logR x y := by
  rw [logV, logR]
  rcases lt_or_gt_of_ne him with h1 | h1
  · have h2 : (x - y).re < 0 := by
      rcases lt_or_gt_of_ne hre with h2 | h2
      · exact h2
      · exact absurd ⟨h2, h1⟩ h
    rw [if_neg (not_lt.2 (le_of_lt h1)), if_neg (not_lt.2 (le_of_lt h2))]
  · rw [if_pos h1]
    rcases lt_or_gt_of_ne hre with h2 | h2
    · rw [if_neg (not_lt.2 (le_of_lt h2)), ← neg_sub x y, log_neg_of_im_pos h1]
      ring
    · rw [if_pos h2]

/-- Where `x` is on the right of `y` and below it, `logV` exceeds `logR` by `2 π i`. -/
theorem logV_eq_logR_add {x y : ℂ} (hre : 0 < (x - y).re) (him : (x - y).im < 0) :
    logV x y = logR x y + 2 * Real.pi * I := by
  rw [logV, logR, if_neg (not_lt.2 (le_of_lt him)), if_pos hre, ← neg_sub x y,
    log_neg_of_im_neg him]
  ring

/-- Exchanging the two points adds `π i` to `logV` if the first point is above the second. -/
theorem logV_swap_of_pos {x y : ℂ} (h : 0 < (x - y).im) :
    logV y x = logV x y + Real.pi * I := by
  have h' : ¬ 0 < (y - x).im := by
    rw [← neg_sub x y, neg_im]
    exact not_lt.2 (neg_nonpos.2 (le_of_lt h))
  rw [logV, logV, if_neg h', if_pos h]

/-- Exchanging the two points subtracts `π i` from `logV` if the first point is below the
second. -/
theorem logV_swap_of_neg {x y : ℂ} (h : (x - y).im < 0) :
    logV y x = logV x y - Real.pi * I := by
  have h' : 0 < (y - x).im := by
    rw [← neg_sub x y, neg_im]
    exact neg_pos.2 h
  rw [logV, logV, if_pos h', if_neg (not_lt.2 (le_of_lt h))]
  ring

/-- Exchanging the two points adds `π i` to `logR` if the first point is on the right of the
second. -/
theorem logR_swap_of_pos {x y : ℂ} (h : 0 < (x - y).re) :
    logR y x = logR x y + Real.pi * I := by
  have h' : ¬ 0 < (y - x).re := by
    rw [← neg_sub x y, neg_re]
    exact not_lt.2 (neg_nonpos.2 (le_of_lt h))
  rw [logR, logR, if_neg h', if_pos h]

/-- Exchanging the two points subtracts `π i` from `logR` if the first point is on the left of
the second. -/
theorem logR_swap_of_neg {x y : ℂ} (h : (x - y).re < 0) :
    logR y x = logR x y - Real.pi * I := by
  have h' : 0 < (y - x).re := by
    rw [← neg_sub x y, neg_re]
    exact neg_pos.2 h
  rw [logR, logR, if_pos h', if_neg (not_lt.2 (le_of_lt h))]
  ring

/-- The number of turns of `k * 2 π i` is `k`. -/
theorem turns_int_mul (k : ℤ) : turns (k * (2 * Real.pi * I)) = k := by
  have h : ((k : ℂ) * (2 * Real.pi * I)).im / (2 * Real.pi) = (k : ℝ) := by
    have h2 : ((k : ℂ) * (2 * Real.pi * I)).im = k * (2 * Real.pi) := by
      simp only [mul_im, intCast_re, intCast_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
        mul_zero, sub_zero, I_re, I_im, mul_one, zero_mul, add_zero]
    rw [h2]
    field_simp
  rw [turns, h, round_intCast]

/-- Adding `k * 2 π i` adds `k` to the number of turns. -/
theorem turns_add_int_mul (ζ : ℂ) (k : ℤ) :
    turns (ζ + k * (2 * Real.pi * I)) = turns ζ + k := by
  have h : (ζ + (k : ℂ) * (2 * Real.pi * I)).im / (2 * Real.pi) =
      ζ.im / (2 * Real.pi) + (k : ℝ) := by
    have h2 : ((k : ℂ) * (2 * Real.pi * I)).im = k * (2 * Real.pi) := by
      simp only [mul_im, intCast_re, intCast_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
        mul_zero, sub_zero, I_re, I_im, mul_one, zero_mul, add_zero]
    rw [add_im, h2]
    field_simp
  rw [turns, h, round_add_intCast, turns]

/-- A complex number with exponential `1` is `2 π i` times its number of turns. -/
theorem eq_turns_mul {ζ : ℂ} (h : exp ζ = 1) : ζ = turns ζ * (2 * Real.pi * I) := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  rw [hk, turns_int_mul]

/-- The number of turns of a continuous function all of whose values have exponential `1` is
continuous, hence locally constant. -/
theorem continuousOn_turns {T : Type*} [TopologicalSpace T] {f : T → ℂ} {S : Set T}
    (hf : ContinuousOn f S) (h1 : ∀ t ∈ S, exp (f t) = 1) :
    ContinuousOn (fun t => turns (f t)) S := by
  rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
  have hc : ContinuousOn (fun t => (f t).im / (2 * Real.pi)) S :=
    (continuous_im.comp_continuousOn hf).div_const _
  refine hc.congr fun t ht => ?_
  have h2 := eq_turns_mul (h1 t ht)
  have h3 : (f t).im = turns (f t) * (2 * Real.pi) := by
    conv_lhs => rw [h2]
    simp only [mul_im, intCast_re, intCast_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
      mul_zero, sub_zero, I_re, I_im, mul_one, zero_mul, add_zero]
  simp only [Function.comp_apply]
  rw [h3]
  field_simp

end Leray

end Braid
