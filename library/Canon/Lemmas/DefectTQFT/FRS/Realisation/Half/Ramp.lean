/-
A ramp between two verticals around an interval of heights.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ramps

The ramp over the heights `[B, T]` of width `w` is a smooth function of the height with values in
`[L, R]`, which is `R` on `[B, T]` and `L` outside `(B - w, T + w)`.  Below `B` it rises steeply
where its value is well between `L` and `R`.

## Main definitions

* `DefectTQFT.FRS.ramp L R B T w`: the ramp.

## Main results

* `DefectTQFT.FRS.exists_pos_le_deriv_ramp`: the slope.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The smooth transition rises strictly between `0` and `1`. -/
theorem smoothTransition_deriv_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv smoothTransition x := by
  have hd : ∀ y : ℝ, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hflip : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hd (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hS : HasDerivAt smoothTransition _ x :=
    (hd x).div ((hd x).add hflip) (smoothTransition.pos_denom x).ne'
  have hx' := expNegInvGlue.pos_of_pos hx.1
  have hy' := expNegInvGlue.pos_of_pos (sub_pos.2 hx.2)
  rw [hS.deriv]
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  have h1 : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by
    have := inv_pos.2 hx.1
    positivity
  have h2 : 0 ≤ (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  show 0 < _ * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (_ + _)
  nlinarith

/-- The ramp between the values `L` and `R`. -/
def ramp (L R B T w t : ℝ) : ℝ :=
  L + (R - L) * (smoothTransition ((t - (B - w)) / w) * (1 - smoothTransition ((t - T) / w)))

variable {L R B T w : ℝ}

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ (ramp L R B T w) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact contDiff_const.add (contDiff_const.mul
    ((h.comp ((contDiff_id.sub contDiff_const).div_const w)).mul
      (contDiff_const.sub (h.comp ((contDiff_id.sub contDiff_const).div_const w)))))

/-- The values are between the two ends. -/
theorem ramp_mem (hLR : L ≤ R) (t : ℝ) : ramp L R B T w t ∈ Icc L R := by
  set x := smoothTransition ((t - (B - w)) / w)
  set y := smoothTransition ((t - T) / w)
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hy : 1 - y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (smoothTransition.le_one ((t - T) / w)),
      sub_le_self _ (smoothTransition.nonneg ((t - T) / w))⟩
  have hm : x * (1 - y) ≤ 1 := (mul_le_of_le_one_left hy.1 hx.2).trans hy.2
  have h0 : 0 ≤ x * (1 - y) := mul_nonneg hx.1 hy.1
  show L + (R - L) * (x * (1 - y)) ∈ Icc L R
  constructor <;> nlinarith

/-- On the interval it is the upper value. -/
theorem ramp_eq_upper (hw : 0 < w) {t : ℝ} (ht : t ∈ Icc B T) : ramp L R B T w t = R := by
  rw [ramp, smoothTransition.one_of_one_le ((one_le_div hw).2
      (le_sub_comm.1 (sub_le_sub ht.1 le_rfl))),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.2) hw.le)]
  ring

/-- Below the interval, away from it, it is the lower value. -/
theorem ramp_eq_lower (hw : 0 < w) {t : ℝ} (ht : t ≤ B - w ∨ T + w ≤ t) :
    ramp L R B T w t = L := by
  rcases ht with ht | ht
  · rw [ramp, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hw.le)]
    ring
  · rw [ramp, smoothTransition.one_of_one_le (x := (t - T) / w) ((one_le_div hw).2
      (le_sub_iff_add_le'.2 ht))]
    ring

/-- **The slope of the ramp.**  For values in a compact part of `(L, R)` below the interval the
slope times the width is bounded below. -/
theorem exists_pos_le_deriv_ramp (hLR : L < R) (hBT : B < T) {p q : ℝ} (hp : L < p) (hq : q < R) :
    ∃ m > 0, ∀ w > 0, ∀ t ≤ B, ramp L R B T w t ∈ Icc p q → m / w ≤ deriv (ramp L R B T w) t := by
  set K : Set ℝ :=
    {x ∈ Icc (0 : ℝ) 1 | L + (R - L) * smoothTransition x ∈ Icc p q} with hKdef
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Icc.preimage
    (continuous_const.add (continuous_const.mul smoothTransition.continuous)))
  have hKI : ∀ x ∈ K, x ∈ Ioo (0 : ℝ) 1 := by
    rintro x ⟨hx, h1, h2⟩
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
    · rintro rfl
      rw [smoothTransition.zero, mul_zero] at h1
      exact h1.not_gt (add_lt_of_lt_of_nonpos hp (by norm_num))
    · rintro rfl
      rw [smoothTransition.one, mul_one] at h2
      exact hq.not_ge ((sub_le_iff_le_add'.1 le_rfl).trans h2)
  have hc : ContinuousOn (deriv smoothTransition) K :=
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hc (a := 0)
    fun x hx => smoothTransition_deriv_pos (hKI x hx)
  refine ⟨(R - L) * m, mul_pos (sub_pos.2 hLR) hm, fun w hw t ht hmem => ?_⟩
  have hev : ramp L R B T w =ᶠ[𝓝 t] fun t =>
      L + (R - L) * smoothTransition ((t - (B - w)) / w) := by
    filter_upwards [Iio_mem_nhds (ht.trans_lt hBT)] with s hs
    have h0 : smoothTransition ((s - T) / w) = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mem_Iio.1 hs).le) hw.le)
    rw [ramp, h0, sub_zero, mul_one]
  rw [hev.eq_of_nhds] at hmem
  set x := (t - (B - w)) / w with hx
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by rw [hx, div_le_one hw]; exact sub_le_comm.1 (sub_le_sub ht le_rfl)⟩
    by_contra hlt
    rw [smoothTransition.zero_of_nonpos (not_le.1 hlt).le, mul_zero] at hmem
    exact hmem.1.not_gt (add_lt_of_lt_of_nonpos hp (by norm_num))
  have hd : HasDerivAt (fun t => L + (R - L) * smoothTransition ((t - (B - w)) / w))
      ((R - L) * (deriv smoothTransition x * (1 / w))) t :=
    ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const (B - w)).div_const w)).const_mul (R - L)).const_add L
  rw [hev.deriv_eq, hd.deriv, mul_div_assoc, ← mul_one_div m w]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmK x ⟨hxI, hmem⟩) (by positivity))
    (sub_nonneg.2 hLR.le)

end DefectTQFT.FRS

end
