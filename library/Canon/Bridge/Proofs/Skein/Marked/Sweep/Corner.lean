/-
The corner curves of the sweep and the parameter of the slid arc.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Stages
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The corners of the sweep

The right half of the circle is flattened onto the axis by a cutoff of its width near the top and
the bottom; the left one is its mirror image.  The turn of the left curve gives the parameter of
the slid arc, corrected by the distance from the circle.  For a narrow cutoff the parameter
increases, as the flattening then moves the turn faster than the distance.

## Main results

* `Skein.MarkedBridge.exists_isCorner`: corner curves exist for every admissible pair of marks.
-/

noncomputable section

open Set Filter Real Canon Canon.Smoothing
open scoped ContDiff Topology

namespace Skein.MarkedBridge

namespace Corner

/-- The cutoff of the width: it is `1` up to height `1 - 2 ε` and `0` from height `1 - ε` on. -/
def cut (ε y : ℝ) : ℝ :=
  smoothTransition (((1 - ε) ^ 2 - y ^ 2) / ((1 - ε) ^ 2 - (1 - 2 * ε) ^ 2))

/-- The width at the height `y`: that of the circle, cut off. -/
def width (ε y : ℝ) : ℝ :=
  Real.sqrt (1 - y ^ 2) * cut ε y

/-- The point of the right corner curve at the height `y`. -/
def point (ε y : ℝ) : ℂ :=
  ⟨width ε y, y⟩

/-- The parameter at the height `y`, for the parameter `G` of a turn of the left half circle. -/
def param (G : ℝ → ℝ) (κ ε y : ℝ) : ℝ :=
  G (-1 / 2 - turnAngle (point ε y)) + κ * ((if 0 ≤ y then 1 else -1) * (1 - ‖point ε y‖))

variable {ε y : ℝ}

theorem gap_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) : 0 < (1 - ε) ^ 2 - (1 - 2 * ε) ^ 2 := by
  nlinarith

theorem cut_eq_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : |y| ≤ 1 - 2 * ε) : cut ε y = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (gap_pos h0 h1)).2 ?_)
  nlinarith [sq_abs y, abs_nonneg y]

theorem cut_eq_zero (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : 1 - ε ≤ |y|) : cut ε y = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (gap_pos h0 h1).le)
  nlinarith [sq_abs y, abs_nonneg y]

theorem contDiff_cut : ContDiff ℝ ∞ (cut ε) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

/-- The cutoff falls away from the middle, and only beyond the height `1 - 2 ε`. -/
theorem exists_hasDerivAt_cut (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (y : ℝ) :
    ∃ k, 0 ≤ k ∧ (k ≠ 0 → 1 - 2 * ε ≤ |y|) ∧ HasDerivAt (cut ε) (-(y * k)) y := by
  set D := (1 - ε) ^ 2 - (1 - 2 * ε) ^ 2
  set s := ((1 - ε) ^ 2 - y ^ 2) / D with hs
  refine ⟨deriv smoothTransition s * (2 / D), mul_nonneg smoothTransition.monotone.deriv_nonneg
    (div_nonneg (by norm_num) (gap_pos h0 h1).le), fun hk => ?_, ?_⟩
  · by_contra hy
    push Not at hy
    have hs1 : 1 < s := by
      rw [hs, one_lt_div (gap_pos h0 h1)]
      nlinarith [sq_abs y, abs_nonneg y]
    have hd : deriv smoothTransition s = 0 := by
      have hev : smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hs1] with x hx
        exact smoothTransition.one_of_one_le hx.le
      rw [hev.deriv_eq, deriv_const]
    exact hk (by rw [hd, zero_mul])
  · have hst : HasDerivAt smoothTransition (deriv smoothTransition s) s :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
    have hin : HasDerivAt (fun x : ℝ => ((1 - ε) ^ 2 - x ^ 2) / D) (-(2 * y) / D) y := by
      simpa using ((hasDerivAt_const y ((1 - ε) ^ 2)).sub ((hasDerivAt_id y).pow 2)).div_const D
    exact (hst.comp y hin).congr_deriv (by ring)

theorem width_nonneg : 0 ≤ width ε y :=
  mul_nonneg (Real.sqrt_nonneg _) (smoothTransition.nonneg _)

theorem width_eq_zero (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : 1 - ε ≤ |y|) : width ε y = 0 := by
  simp [width, cut_eq_zero h0 h1 hy]

theorem contDiff_width (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) : ContDiff ℝ ∞ (width ε) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases lt_or_ge |y| 1 with hy | hy
  · have hpos : 0 < 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos.ne').mul contDiff_cut.contDiffAt
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds (show 1 - ε < |y| by linarith))] with x hx
    exact width_eq_zero h0 h1 hx.le

theorem width_sq_add_sq_le (hy : |y| ≤ 1) : width ε y ^ 2 + y ^ 2 ≤ 1 := by
  have hpos : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  rw [width, mul_pow, Real.sq_sqrt hpos]
  have hc : cut ε y ^ 2 ≤ 1 :=
    (sq_le_one_iff₀ (smoothTransition.nonneg _)).2 (smoothTransition.le_one _)
  nlinarith [mul_le_mul_of_nonneg_left hc hpos]

theorem norm_point_sq : ‖point ε y‖ ^ 2 = width ε y ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [point, sq]

theorem abs_le_norm_point : |y| ≤ ‖point ε y‖ :=
  Complex.abs_im_le_norm (point ε y)

theorem norm_point_eq_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : |y| ≤ 1 - 2 * ε) :
    ‖point ε y‖ = 1 := by
  have hpos : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have h : ‖point ε y‖ ^ 2 = 1 := by
    rw [norm_point_sq, width, cut_eq_one h0 h1 hy, mul_one, Real.sq_sqrt hpos]
    ring
  exact (sq_eq_one_iff.1 h).resolve_right fun h2 => by linarith [norm_nonneg (point ε y)]

theorem norm_point_of_one_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : 1 ≤ |y|) :
    ‖point ε y‖ = |y| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg y)).1 ?_
  rw [norm_point_sq, width_eq_zero h0 h1 (by linarith), sq_abs]
  ring

theorem norm_point_le_one (hy : |y| ≤ 1) : ‖point ε y‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).1 (norm_point_sq.trans_le (width_sq_add_sq_le hy))

theorem norm_point_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (y : ℝ) : 0 < ‖point ε y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_point_eq_one h0 h1 (by rw [abs_zero]; linarith)]
    exact one_pos
  · exact (abs_pos.2 hy).trans_le abs_le_norm_point

theorem point_ne_zero (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) : point ε y ≠ 0 :=
  norm_pos_iff.1 (norm_point_pos h0 h1 y)

theorem point_mem_slitPlane (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) : point ε y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · exact .inl (by simp [point, width, cut_eq_one h0 h1 (show |(0 : ℝ)| ≤ _ by simp; linarith)])
  · exact .inr hy

theorem turnAngle_point_mem : turnAngle (point ε y) ∈ Icc (-1 / 4) (1 / 4) := by
  have h : |(point ε y).arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 width_nonneg
  rw [abs_le] at h
  rw [turnAngle, mem_Icc, le_div_iff₀ two_pi_pos, div_le_iff₀ two_pi_pos]
  constructor <;> linarith

theorem turnAngle_point_top (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : 1 ≤ y) :
    turnAngle (point ε y) = 1 / 4 := by
  have h : (point ε y).arg = π / 2 := Complex.arg_eq_pi_div_two_iff.2
    ⟨width_eq_zero h0 h1 (by rw [abs_of_pos (by linarith)]; linarith), by simp [point]; linarith⟩
  rw [turnAngle, h]
  field_simp
  norm_num

theorem turnAngle_point_bottom (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : y ≤ -1) :
    turnAngle (point ε y) = -1 / 4 := by
  have h : (point ε y).arg = -(π / 2) := Complex.arg_eq_neg_pi_div_two_iff.2
    ⟨width_eq_zero h0 h1 (by rw [abs_of_neg (by linarith)]; linarith), by simp [point]; linarith⟩
  rw [turnAngle, h]
  field_simp
  norm_num

/-- The turn `-1 / 2 - t` is the mirror image of the turn `t` in the vertical axis. -/
theorem smul_turnPoint_mirror (z : ℂ) :
    ‖z‖ • turnPoint (-1 / 2 - turnAngle z) = ⟨-z.re, z.im⟩ := by
  have h := norm_smul_turnPoint_turnAngle z
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [turnPoint, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  have hc : 2 * π * (-1 / 2 - turnAngle z) = -(2 * π * turnAngle z + π) := by ring
  refine Complex.ext ?_ ?_ <;> simp only [turnPoint, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc,
    Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, neg_neg, mul_neg, hre, him]

/-- Beyond the height `1 - 2 ε` the turn is close to that of the top. -/
theorem le_turnAngle_point (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : 1 - 2 * ε ≤ y) :
    arcsin (1 - 2 * ε) / (2 * π) ≤ turnAngle (point ε y) := by
  rw [turnAngle, Complex.arg_of_re_nonneg width_nonneg]
  refine div_le_div_of_nonneg_right (monotone_arcsin ?_) two_pi_pos.le
  show 1 - 2 * ε ≤ y / _
  rw [le_div_iff₀ (norm_point_pos h0 h1 y)]
  rcases le_total y 1 with h | h
  · have := norm_point_le_one (ε := ε) (y := y) (by rw [abs_le]; constructor <;> linarith)
    nlinarith [norm_nonneg (point ε y)]
  · rw [norm_point_of_one_le h0 h1 (by rw [abs_of_pos (by linarith)]; exact h),
      abs_of_pos (by linarith)]
    nlinarith

theorem point_neg_height : point ε (-y) = (starRingEnd ℂ) (point ε y) := by
  have hw : width ε (-y) = width ε y := by simp [width, cut]
  apply Complex.ext <;> simp [point, hw]

/-- Below the height `-(1 - 2 ε)` the turn is close to that of the bottom. -/
theorem turnAngle_point_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hy : y ≤ -(1 - 2 * ε)) :
    turnAngle (point ε y) ≤ -(arcsin (1 - 2 * ε) / (2 * π)) := by
  have h := le_turnAngle_point h0 h1 (show 1 - 2 * ε ≤ -y by linarith)
  have ha : (point ε (-y)).arg = -(point ε y).arg := by
    rw [point_neg_height, Complex.arg_conj, if_neg]
    exact fun h => (Complex.slitPlane_arg_ne_pi (point_mem_slitPlane h0 h1)) h
  have h' : turnAngle (point ε (-y)) = -turnAngle (point ε y) := by
    simp [turnAngle, ha, neg_div]
  linarith

theorem contDiff_point (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) : ContDiff ℝ ∞ (point ε) :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_width h0 h1).prodMk contDiff_id)

theorem contDiff_turnAngle_point (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) :
    ContDiff ℝ ∞ fun y => turnAngle (point ε y) := by
  have hlog : ContDiff ℝ ∞ fun y => Complex.log (point ε y) := contDiff_iff_contDiffAt.2 fun y =>
    ((Complex.contDiffAt_log (point_mem_slitPlane h0 h1)).restrict_scalars ℝ).comp y
      (contDiff_point h0 h1).contDiffAt
  have he : (fun y => turnAngle (point ε y)) =
      fun y => (Complex.imCLM ∘ fun y => Complex.log (point ε y)) y / (2 * π) := funext fun y => by
    simp [turnAngle, Complex.log_im]
  rw [he]
  exact (Complex.imCLM.contDiff.comp hlog).div_const (2 * π)

theorem hasDerivAt_point {w' : ℝ} (hw : HasDerivAt (width ε) w' y) :
    HasDerivAt (point ε) ⟨w', 1⟩ y :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
    (hw.prodMk (hasDerivAt_id y))).congr_deriv (by simp [Complex.ext_iff])

theorem hasDerivAt_turnAngle_point (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) {w' : ℝ}
    (hw : HasDerivAt (width ε) w' y) :
    HasDerivAt (fun y => turnAngle (point ε y))
      ((width ε y - w' * y) / ‖point ε y‖ ^ 2 / (2 * π)) y := by
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_point hw).clog_real (point_mem_slitPlane h0 h1))).div_const (2 * π)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.div_im, point]
    ring
  · simp [turnAngle, Complex.log_im]

theorem hasDerivAt_norm_point (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) {w' : ℝ}
    (hw : HasDerivAt (width ε) w' y) :
    HasDerivAt (fun y => ‖point ε y‖) ((width ε y * w' + y) / ‖point ε y‖) y := by
  have h := (((hw.pow 2).add ((hasDerivAt_id y).pow 2))).sqrt
    (show width ε y ^ 2 + y ^ 2 ≠ 0 by
      rw [← norm_point_sq]
      exact (pow_pos (norm_point_pos h0 h1 y) 2).ne')
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · have hR : Real.sqrt (width ε y ^ 2 + y ^ 2) = ‖point ε y‖ := by
      rw [← norm_point_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [Pi.add_apply, Pi.pow_apply, id_eq, hR]
    field_simp [(norm_point_pos h0 h1 y).ne']
    ring
  · simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    rw [← norm_point_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Near a height the sign in the parameter is constant, or the correction vanishes. -/
theorem exists_param_eventuallyEq (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (G : ℝ → ℝ) (κ y : ℝ) :
    ∃ σ : ℝ, (y ≠ 0 → σ * y = |y|) ∧ (y = 0 → σ = 0) ∧ param G κ ε =ᶠ[𝓝 y]
      fun z => G (-1 / 2 - turnAngle (point ε z)) + κ * (σ * (1 - ‖point ε z‖)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine ⟨-1, fun _ => by rw [abs_of_neg hy]; ring, fun h => absurd h hy.ne, ?_⟩
    filter_upwards [gt_mem_nhds hy] with z hz
    rw [param, if_neg (not_le.2 hz)]
  · refine ⟨0, fun h => absurd rfl h, fun _ => rfl, ?_⟩
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 - 2 * ε by rw [abs_zero]; linarith))] with z hz
    simp [param, norm_point_eq_one h0 h1 hz.le]
  · refine ⟨1, fun _ => by rw [abs_of_pos hy]; ring, fun h => absurd h hy.ne', ?_⟩
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [param, if_pos hz.le]

theorem contDiff_param {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (κ : ℝ) :
    ContDiff ℝ ∞ (param G κ ε) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  obtain ⟨σ, -, -, hev⟩ := exists_param_eventuallyEq h0 h1 G κ y
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine (hG.contDiffAt.comp y
    (contDiff_const.sub (contDiff_turnAngle_point h0 h1)).contDiffAt).add
    (contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.sub ?_)))
  exact (contDiff_point h0 h1).contDiffAt.norm ℝ (point_ne_zero h0 h1)

/-- For a narrow cutoff the parameter falls with the height. -/
theorem deriv_param_neg {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {m : ℝ} (hm : 0 < m)
    (hG' : ∀ t ∈ Icc (-3 / 4 : ℝ) (-1 / 4), m ≤ deriv G t) {κ : ℝ} (hκ : 0 < κ)
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 6) (hε : κ * Real.sqrt (4 * ε) < m / (3 * π)) (y : ℝ) :
    deriv (param G κ ε) y < 0 := by
  obtain ⟨σ, hσ, hσ0, hev⟩ := exists_param_eventuallyEq h0 h1 G κ y
  rw [hev.deriv_eq]
  have ht : -1 / 2 - turnAngle (point ε y) ∈ Icc (-3 / 4 : ℝ) (-1 / 4) := by
    have := turnAngle_point_mem (ε := ε) (y := y)
    rw [mem_Icc] at this ⊢
    constructor <;> linarith
  have hg := hG' _ ht
  set g := deriv G (-1 / 2 - turnAngle (point ε y))
  have hgen : ∀ w', HasDerivAt (width ε) w' y →
      deriv (fun z => G (-1 / 2 - turnAngle (point ε z)) + κ * (σ * (1 - ‖point ε z‖))) y =
        g * -((width ε y - w' * y) / ‖point ε y‖ ^ 2 / (2 * π)) +
          κ * (σ * -((width ε y * w' + y) / ‖point ε y‖)) := fun w' hw =>
    (((hG.differentiable (by simp) _).hasDerivAt.comp y
      ((hasDerivAt_turnAngle_point h0 h1 hw).const_sub _)).add
      ((((hasDerivAt_norm_point h0 h1 hw).const_sub 1).const_mul σ).const_mul κ)).deriv
  set R := ‖point ε y‖ with hR
  have hR0 : 0 < R := norm_point_pos h0 h1 y
  rcases lt_or_ge (1 - ε) |y| with hy | hy
  · have hw : HasDerivAt (width ε) 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hy)] with z hz
      exact width_eq_zero h0 h1 hz.le)
    rw [hgen 0 hw, width_eq_zero h0 h1 hy.le]
    have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; linarith
    have : 0 < κ * (|y| / R) := mul_pos hκ (div_pos (abs_pos.2 hy0) hR0)
    calc _ = -(κ * (|y| / R)) := by rw [← hσ hy0]; ring
      _ < 0 := by linarith
  · obtain ⟨k, hk0, hk1, hk⟩ := exists_hasDerivAt_cut h0 h1 y
    have hq2 : 0 < 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    set q := Real.sqrt (1 - y ^ 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hq2
    have hqq : q ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hq2.le
    set c := cut ε y with hc
    have hc0 : 0 ≤ c := smoothTransition.nonneg _
    have hc1 : c ≤ 1 := smoothTransition.le_one _
    have hw : HasDerivAt (width ε) (-(y * c) / q + q * -(y * k)) y := by
      have hs := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).sqrt
        (by simpa using hq2.ne')
      refine (hs.mul hk).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq, ← hq, ← hc]
      field_simp
      ring
    rw [hgen _ hw]
    have hR1 : R ≤ 1 := norm_point_le_one (by linarith)
    have hσy : σ * y = |y| := by
      rcases eq_or_ne y 0 with h | h
      · simp [h, hσ0 h]
      · exact hσ h
    have hexp : g * -((width ε y - (-(y * c) / q + q * -(y * k)) * y) / R ^ 2 / (2 * π)) +
        κ * (σ * -((width ε y * (-(y * c) / q + q * -(y * k)) + y) / R)) =
        -(g / (2 * π * R ^ 2) * (c / q) + κ * ((σ * y) * (1 - c ^ 2)) / R +
          k * q * (g * y ^ 2 / (2 * π * R ^ 2) - κ * q * c * (σ * y) / R)) := by
      rw [width, ← hq, ← hc]
      field_simp
      rw [hqq]
      ring
    rw [hexp, hσy, neg_lt_zero]
    have hc2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hA : 0 < g / (2 * π * R ^ 2) := div_pos (by linarith) (by positivity)
    have hbr : 0 ≤ k * q * (g * y ^ 2 / (2 * π * R ^ 2) - κ * q * c * |y| / R) := by
      rcases eq_or_ne k 0 with rfl | hk'
      · simp
      refine mul_nonneg (mul_nonneg hk0 hq0.le) (sub_nonneg.2 ?_)
      have hy1 := hk1 hk'
      have hqb : q ≤ Real.sqrt (4 * ε) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_abs y, abs_nonneg y])
      have hkey : κ * q * c * R ≤ g * |y| / (2 * π) := by
        have h2 : κ * q * c * R ≤ κ * Real.sqrt (4 * ε) := by
          calc κ * q * c * R ≤ κ * q * 1 * 1 := by gcongr
            _ ≤ κ * Real.sqrt (4 * ε) := by rw [mul_one, mul_one]; gcongr
        have h3 : m / (3 * π) ≤ g * |y| / (2 * π) := by
          calc m / (3 * π) = m * (2 / 3) / (2 * π) := by field_simp
            _ ≤ g * |y| / (2 * π) := by
              gcongr
              · linarith
              · linarith
        linarith
      calc κ * q * c * |y| / R = κ * q * c * R * (|y| / R ^ 2) := by field_simp
        _ ≤ g * |y| / (2 * π) * (|y| / R ^ 2) :=
            mul_le_mul_of_nonneg_right hkey (div_nonneg (abs_nonneg _) (sq_nonneg _))
        _ = g * y ^ 2 / (2 * π * R ^ 2) := by rw [← sq_abs y]; field_simp
    rcases hc0.eq_or_lt with hc' | hc'
    · have hy0 : 0 < |y| := by
        rw [abs_pos]
        intro h
        rw [hc, h, cut_eq_one h0 h1 (by rw [abs_zero]; linarith)] at hc'
        exact zero_ne_one hc'
      rw [← hc'] at hbr hc2 ⊢
      have : 0 < κ * (|y| * (1 - (0 : ℝ) ^ 2)) / R := by norm_num; positivity
      linarith [show g / (2 * π * R ^ 2) * ((0 : ℝ) / q) = 0 by simp]
    · have h2 : 0 ≤ κ * (|y| * (1 - c ^ 2)) / R :=
        div_nonneg (mul_nonneg hκ.le (mul_nonneg (abs_nonneg _) hc2)) hR0.le
      linarith [mul_pos hA (div_pos hc' hq0)]

/-- The parameter along the left half circle, as a function of the value of the wall curve: the
depth after the second mark, the value itself in between, and one minus the depth before the
first. -/
theorem exists_profile {ρ : ℝ → ℝ} {δ a b sA sB : ℝ} (hδ4 : δ < 1 / 4)
    (ha : 1 - δ / 2 < a) (hA : a < sA) (hAB : sA < sB) (hB : sB < b) (hb : b < 1)
    (hρ : ContDiff ℝ ∞ ρ) (hρa : ∀ u ≤ a, ρ u = 1 - u)
    (hρb : ∀ u, b ≤ u → ρ u = u - (1 - δ / 2))
    (hρm : ∀ u ∈ Icc (1 - δ / 2) 1, ρ u ∈ Ioc 0 (δ / 2))
    (hdes : ∀ u ≤ sA, deriv ρ u < 0) (hasc : ∀ u, sB ≤ u → 0 < deriv ρ u) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h (sB - (1 - δ / 2)) = ρ sB ∧ h sA = 1 - ρ sA ∧
      ∀ v ∈ Icc (sB - (1 - δ / 2)) sA, 0 < deriv h v ∧
        (h v < 1 - δ / 2 → h v = ρ (v + (1 - δ / 2)) ∧
          (δ / 2 < h v → b ≤ v + (1 - δ / 2) ∧ h v = v)) ∧
        (δ / 2 < h v → h v = 1 - ρ v ∧ (h v < 1 - δ / 2 → v ≤ a)) := by
  set P := 1 - δ / 2 with hP
  set h : ℝ → ℝ := fun v => if v ≤ 1 / 2 then ρ (v + P) else 1 - ρ v with hh
  have hlow : ∀ v < a, h v = ρ (v + P) := fun v hv => by
    simp only [hh]
    by_cases hv' : v ≤ 1 / 2
    · rw [if_pos hv']
    · rw [if_neg hv', hρa v hv.le, hρb (v + P) (by linarith)]
      ring
  have hhigh : ∀ v, b - P < v → h v = 1 - ρ v := fun v hv => by
    simp only [hh]
    by_cases hv' : v ≤ 1 / 2
    · rw [if_pos hv', hρa v (by linarith), hρb (v + P) (by linarith)]
      ring
    · rw [if_neg hv']
  refine ⟨h, contDiff_iff_contDiffAt.2 fun v => ?_, by rw [hlow _ (by linarith), sub_add_cancel],
    hhigh _ (by linarith), fun v hv => ⟨?_, fun hv1 => ?_, fun hv2 => ?_⟩⟩
  · rcases lt_or_ge v a with hv | hv
    · exact (hρ.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hv) hlow)
    · exact (contDiff_const.sub hρ).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (show b - P < v by linarith)) hhigh)
  · rcases lt_or_ge v a with hv' | hv'
    · have he : h =ᶠ[𝓝 v] fun u => ρ (u + P) := eventually_of_mem (Iio_mem_nhds hv') hlow
      rw [he.deriv_eq, deriv_comp_add_const]
      exact hasc _ (by linarith [hv.1])
    · have he : h =ᶠ[𝓝 v] fun u => 1 - ρ u :=
        eventually_of_mem (Ioi_mem_nhds (show b - P < v by linarith)) hhigh
      rw [he.deriv_eq, deriv_const_sub]
      exact neg_pos.2 (hdes v hv.2)
  · have hva : v < a := by
      by_contra hva
      rw [hhigh v (by linarith)] at hv1
      linarith [(hρm v ⟨by linarith, by linarith [hv.2]⟩).2]
    refine ⟨hlow v hva, fun hv2 => ?_⟩
    have hvb : b ≤ v + P := by
      by_contra hvb
      rw [hlow v hva] at hv2
      linarith [(hρm (v + P) ⟨by linarith [hv.1], by linarith⟩).2]
    exact ⟨hvb, by rw [hlow v hva, hρb _ hvb]; ring⟩
  · have hvb : b - P < v ∨ v = b - P := by
      rcases lt_trichotomy v (b - P) with h1 | h1 | h1
      · rw [hlow v (by linarith)] at hv2
        linarith [(hρm (v + P) ⟨by linarith [hv.1], by linarith⟩).2]
      · exact .inr h1
      · exact .inl h1
    refine ⟨?_, fun hv1 => ?_⟩
    · rcases hvb with h1 | h1
      · exact hhigh v h1
      · rw [hlow v (by linarith), hρa v (by linarith), hρb _ (by linarith)]
        ring
    · by_contra hva
      rw [hhigh v (by linarith)] at hv1
      linarith [(hρm v ⟨by linarith, by linarith [hv.2]⟩).2]

/-- A cutoff so narrow that beyond it the turns are near the marks and the parameters near the
ends, and that the parameter falls with the height. -/
theorem exists_narrow {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ t ∈ Icc (-3 / 4 : ℝ) (-1 / 4), 0 < deriv G t) {δ κ d : ℝ} (hδ : 0 < δ)
    (htop : G (-3 / 4) ≤ δ / 2) (hbot : 1 - δ / 2 ≤ G (-1 / 4)) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 6 ∧ (∀ y, deriv (param G κ ε) y < 0) ∧
      (∀ y, 1 - 2 * ε ≤ y → |turnAngle (point ε y) - 1 / 4| < d ∧
        G (-1 / 2 - turnAngle (point ε y)) < 5 * δ / 8 ∧ κ * (1 - ‖point ε y‖) < δ / 8) ∧
      ∀ y, y ≤ -(1 - 2 * ε) → |turnAngle (point ε y) + 1 / 4| < d ∧
        1 - 5 * δ / 8 < G (-1 / 2 - turnAngle (point ε y)) ∧ κ * (1 - ‖point ε y‖) < δ / 8 := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show (-3 / 4 : ℝ) ≤ -1 / 4 by norm_num))
    (hG.continuous_deriv (by simp)).continuousOn
  have hm : 0 < deriv G t₀ := hG' t₀ ht₀
  have hGmono : MonotoneOn G (Icc (-3 / 4) (-1 / 4)) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hG.continuous.continuousOn fun t ht =>
      hG' t (interior_subset ht)).monotoneOn
  set θ : ℝ → ℝ := fun ε => arcsin (1 - 2 * ε) / (2 * π) with hθ
  have hθc : Continuous θ := (continuous_arcsin.comp (by fun_prop)).div_const _
  have hθ0 : θ 0 = 1 / 4 := by
    simp only [hθ, mul_zero, sub_zero, arcsin_one]
    field_simp
    norm_num
  obtain ⟨ε, ⟨hε1, hεm, hεκ, hεd, hεtop, hεbot⟩, hε0⟩ :
      ∃ ε, (ε < 1 / 6 ∧ κ * Real.sqrt (4 * ε) < deriv G t₀ / (3 * π) ∧ 2 * κ * ε < δ / 8 ∧
        1 / 4 - θ ε < d ∧ G (-1 / 2 - θ ε) < 5 * δ / 8 ∧ 1 - 5 * δ / 8 < G (-1 / 2 + θ ε)) ∧
        0 < ε := by
    refine (((eventually_lt_nhds (by norm_num)).and <| Eventually.and ?_ <| Eventually.and ?_ <|
      Eventually.and ?_ <| Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists (f := 𝓝[>] (0 : ℝ))
    · refine (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))
        |>.continuousAt.eventually_lt continuousAt_const ?_
      simp
      positivity
    · refine (by fun_prop : Continuous fun ε : ℝ => 2 * κ * ε).continuousAt.eventually_lt
        continuousAt_const ?_
      simp
      linarith
    · refine (continuous_const.sub hθc).continuousAt.eventually_lt continuousAt_const ?_
      simp [hθ0, hd]
    · refine (hG.continuous.comp (continuous_const.sub hθc)).continuousAt.eventually_lt
        continuousAt_const ?_
      show G (-1 / 2 - θ 0) < _
      rw [hθ0, show (-1 / 2 : ℝ) - 1 / 4 = -3 / 4 by norm_num]
      linarith
    · refine continuousAt_const.eventually_lt
        (hG.continuous.comp (continuous_const.add hθc)).continuousAt ?_
      show _ < G (-1 / 2 + θ 0)
      rw [hθ0, show (-1 / 2 : ℝ) + 1 / 4 = -1 / 4 by norm_num]
      linarith
  have hmem : ∀ y, -1 / 2 - turnAngle (point ε y) ∈ Icc (-3 / 4 : ℝ) (-1 / 4) := fun y => by
    have := turnAngle_point_mem (ε := ε) (y := y)
    rw [mem_Icc] at this ⊢
    constructor <;> linarith
  have hθpos : 0 ≤ θ ε := div_nonneg (arcsin_nonneg.2 (by linarith)) two_pi_pos.le
  have hsmall : ∀ y, 1 - 2 * ε ≤ |y| → κ * (1 - ‖point ε y‖) < δ / 8 := fun y hy =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show 1 - ‖point ε y‖ ≤ 2 * ε by linarith [abs_le_norm_point (ε := ε) (y := y)]) hκ.le)
      (by linarith)
  refine ⟨ε, hε0, hε1.le, fun y => deriv_param_neg hG hm (fun t ht => hmin ht) hκ hε0 hε1.le hεm y,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h1 := le_turnAngle_point hε0 hε1.le hy
    have h2 := (turnAngle_point_mem (ε := ε) (y := y)).2
    refine ⟨?_, lt_of_le_of_lt (hGmono (hmem y) ⟨?_, ?_⟩ ?_) hεtop,
      hsmall y (hy.trans (le_abs_self y))⟩ <;> simp only [hθ, abs_lt] at hεd hθpos ⊢ <;>
      first | constructor <;> linarith | linarith
  · have h1 := turnAngle_point_le hε0 hε1.le hy
    have h2 := (turnAngle_point_mem (ε := ε) (y := y)).1
    refine ⟨?_, lt_of_lt_of_le hεbot (hGmono ⟨?_, ?_⟩ (hmem y) ?_),
      hsmall y (by linarith [neg_le_abs y])⟩ <;> simp only [hθ, abs_lt] at hεd hθpos ⊢ <;>
      first | constructor <;> linarith | linarith

end Corner

open Corner

/-- **Corner curves exist.** -/
theorem exists_isCorner {δ a b : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) {χ ρ : ℝ → ℝ} {sA sB κ d : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, 0 < deriv χ t) (hχp : ∀ t, χ (t + 1) = χ t + (1 - δ / 2))
    (hχA : χ (-1 / 4) = sA) (hχB : χ (1 / 4) = sB)
    (ha : 1 - δ / 2 < a) (hA : a < sA) (hB : sB < b) (hb : b < 1)
    (hρ : ContDiff ℝ ∞ ρ) (hρa : ∀ u ≤ a, ρ u = 1 - u)
    (hρb : ∀ u, b ≤ u → ρ u = u - (1 - δ / 2))
    (hρm : ∀ u ∈ Icc (1 - δ / 2) 1, ρ u ∈ Ioc 0 (δ / 2))
    (hdes : ∀ u ≤ sA, deriv ρ u < 0) (hasc : ∀ u, sB ≤ u → 0 < deriv ρ u)
    (hκ : 0 < κ) (hd : 0 < d) :
    ∃ y w R tL tR ψ : ℝ → ℝ, IsCorner δ χ ρ a b sA sB κ d y w R tL tR ψ := by
  have hmono : StrictMono χ := strictMono_of_deriv_pos hχ'
  have hAB : sA < sB := hχA ▸ hχB ▸ hmono (by norm_num)
  have hB' : χ (-3 / 4) = sB - (1 - δ / 2) := by
    rw [← hχB, show (1 / 4 : ℝ) = -3 / 4 + 1 by norm_num, hχp]
    ring
  obtain ⟨h, hh, hhB, hhA, hprof⟩ :=
    exists_profile hδ4 ha hA hAB hB hb hρ hρa hρb hρm hdes hasc
  have hG : ContDiff ℝ ∞ (h ∘ χ) := hh.comp hχ
  have hrange : ∀ t ∈ Icc (-3 / 4 : ℝ) (-1 / 4), χ t ∈ Icc (sB - (1 - δ / 2)) sA := fun t ht =>
    ⟨hB' ▸ hmono.monotone ht.1, hχA ▸ hmono.monotone ht.2⟩
  have hG' : ∀ t ∈ Icc (-3 / 4 : ℝ) (-1 / 4), 0 < deriv (h ∘ χ) t := fun t ht => by
    rw [deriv_comp t (hh.differentiable (by simp) _) (hχ.differentiable (by simp) _)]
    exact mul_pos (hprof _ (hrange t ht)).1 (hχ' t)
  have hρA := hρm sA ⟨by linarith, by linarith⟩
  have hρB := hρm sB ⟨by linarith, by linarith⟩
  have hGtop : (h ∘ χ) (-3 / 4) = ρ sB := by rw [Function.comp_apply, hB', hhB]
  have hGbot : (h ∘ χ) (-1 / 4) = 1 - ρ sA := by rw [Function.comp_apply, hχA, hhA]
  obtain ⟨ε, hε0, hε6, hneg, htop, hbot⟩ := exists_narrow hG hG' hδ (d := d)
    (hGtop.trans_le hρB.2) (by rw [hGbot]; linarith [hρA.2]) hκ hd
  set ψ := param (h ∘ χ) κ ε with hψ
  set tL : ℝ → ℝ := fun z => -1 / 2 - turnAngle (point ε z) with htL
  have htLmem : ∀ z, tL z ∈ Icc (-3 / 4 : ℝ) (-1 / 4) := fun z => by
    have := turnAngle_point_mem (ε := ε) (y := z)
    simp only [htL, mem_Icc] at this ⊢
    constructor <;> linarith
  -- Three zones of heights.
  have hzone : ∀ z,
      (1 - 2 * ε < z ∧ ψ z < δ ∧ h (χ (tL z)) < 5 * δ / 8 ∧
        ψ z = h (χ (tL z)) + κ * (1 - ‖point ε z‖) ∧ κ * (1 - ‖point ε z‖) < δ / 8) ∨
      (z < -(1 - 2 * ε) ∧ 1 - δ < ψ z ∧ 1 - 5 * δ / 8 < h (χ (tL z)) ∧
        ψ z = h (χ (tL z)) - κ * (1 - ‖point ε z‖) ∧ κ * (1 - ‖point ε z‖) < δ / 8) ∨
      (‖point ε z‖ = 1 ∧ ψ z = h (χ (tL z))) := fun z => by
    rcases lt_or_ge (1 - 2 * ε) z with hz | hz
    · obtain ⟨-, h2, h3⟩ := htop z hz.le
      have he : ψ z = h (χ (tL z)) + κ * (1 - ‖point ε z‖) := by
        simp only [hψ, param, if_pos (show (0 : ℝ) ≤ z by linarith), one_mul, Function.comp_apply,
          htL]
      replace h2 : h (χ (tL z)) < 5 * δ / 8 := h2
      exact .inl ⟨hz, by linarith, h2, he, h3⟩
    rcases lt_or_ge z (-(1 - 2 * ε)) with hz' | hz'
    · obtain ⟨-, h2, h3⟩ := hbot z hz'.le
      have he : ψ z = h (χ (tL z)) - κ * (1 - ‖point ε z‖) := by
        simp only [hψ, param, if_neg (show ¬(0 : ℝ) ≤ z by linarith), Function.comp_apply, htL]
        ring
      replace h2 : 1 - 5 * δ / 8 < h (χ (tL z)) := h2
      exact .inr (.inl ⟨hz', by linarith, h2, he, h3⟩)
    have hn := norm_point_eq_one hε0 hε6 (abs_le.2 ⟨hz', hz⟩)
    exact .inr (.inr ⟨hn, by simp [hψ, param, hn, htL]⟩)
  set ht : ℝ → ℝ := fun τ => 1 + ρ sB / κ - (2 + (ρ sA + ρ sB) / κ) * τ with hht
  have hhtc : ContDiff ℝ ∞ ht := contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hht0 : ht 0 = 1 + ρ sB / κ := by simp [hht]
  have hht1 : ht 1 = -1 - ρ sA / κ := by simp only [hht]; ring
  have hqA : 0 < ρ sA / κ := div_pos hρA.1 hκ
  have hqB : 0 < ρ sB / κ := div_pos hρB.1 hκ
  refine ⟨ht, fun τ => width ε (ht τ), fun τ => ‖point ε (ht τ)‖, fun τ => tL (ht τ),
    fun τ => turnAngle (point ε (ht τ)), fun τ => ψ (ht τ), ?_⟩
  constructor
  case height_eq => exact fun τ => rfl
  case contDiff_width => exact (contDiff_width hε0 hε6).comp hhtc
  case width_nonneg => exact fun τ => width_nonneg
  case width_le => exact fun τ hτ => width_sq_add_sq_le hτ
  case width_eq_zero => exact fun τ hτ => width_eq_zero hε0 hε6 (by linarith)
  case contDiff_left =>
    exact (contDiff_const.sub (contDiff_turnAngle_point hε0 hε6)).comp hhtc
  case polar_left => exact fun τ => smul_turnPoint_mirror _
  case polar_right => exact fun τ => norm_smul_turnPoint_turnAngle _
  case left_mem => exact fun τ => htLmem _
  case right_mem => exact fun τ => turnAngle_point_mem
  case top =>
    intro τ hτ
    have h1 := turnAngle_point_top hε0 hε6 hτ
    exact ⟨h1, by simp only [htL, h1]; norm_num⟩
  case bottom =>
    intro τ hτ
    have h1 := turnAngle_point_bottom hε0 hε6 hτ
    exact ⟨h1, by simp only [htL, h1]; norm_num⟩
  case mark =>
    intro τ _ hne
    have habs := abs_le_norm_point (ε := ε) (y := ht τ)
    rcases hzone (ht τ) with ⟨hz, h4, -⟩ | ⟨hz, h4, -⟩ | ⟨hn, -⟩
    · obtain ⟨h1, -⟩ := htop _ hz.le
      refine ⟨by linarith [le_abs_self (ht τ)], .inl ⟨h1, ?_, h4⟩⟩
      rw [abs_lt] at h1 ⊢
      simp only [htL]
      constructor <;> linarith
    · obtain ⟨h1, -⟩ := hbot _ hz.le
      refine ⟨by linarith [neg_le_abs (ht τ)], .inr ⟨h1, ?_, h4⟩⟩
      rw [abs_lt] at h1 ⊢
      simp only [htL]
      constructor <;> linarith
    · exact absurd hn hne
  case contDiff_param => exact (contDiff_param hG hε0 hε6 κ).comp hhtc
  case param_zero =>
    have h1 := turnAngle_point_top hε0 hε6 (show 1 ≤ ht 0 by linarith)
    simp only [hψ, param, if_pos (show (0 : ℝ) ≤ ht 0 by linarith), h1,
      norm_point_of_one_le hε0 hε6 (show 1 ≤ |ht 0| by linarith [le_abs_self (ht 0)]),
      abs_of_nonneg (show (0 : ℝ) ≤ ht 0 by linarith),
      show (-1 / 2 : ℝ) - 1 / 4 = -3 / 4 by norm_num, hGtop]
    rw [hht0]
    field_simp
    ring
  case param_one =>
    have h1 := turnAngle_point_bottom hε0 hε6 (show ht 1 ≤ -1 by linarith)
    simp only [hψ, param, if_neg (show ¬(0 : ℝ) ≤ ht 1 by linarith), h1,
      norm_point_of_one_le hε0 hε6 (show 1 ≤ |ht 1| by linarith [neg_le_abs (ht 1)]),
      abs_of_nonpos (show ht 1 ≤ 0 by linarith),
      show (-1 / 2 : ℝ) - -1 / 4 = -1 / 4 by norm_num, hGbot]
    rw [hht1]
    field_simp
    ring
  case deriv_param =>
    intro τ _
    have hd1 : HasDerivAt ht (-(2 + (ρ sA + ρ sB) / κ)) τ := by
      simpa [hht] using ((hasDerivAt_id τ).const_mul (2 + (ρ sA + ρ sB) / κ)).const_sub
        (1 + ρ sB / κ)
    have hd2 := (((contDiff_param hG hε0 hε6 κ).differentiable (by simp)) (ht τ)).hasDerivAt
    have hd3 : HasDerivAt (fun τ => ψ (ht τ)) _ τ := hd2.comp τ hd1
    rw [hd3.deriv]
    refine mul_pos_of_neg_of_neg (hneg _) (neg_lt_zero.2 ?_)
    linarith [div_pos (add_pos hρA.1 hρB.1) hκ]
  case first =>
    intro τ _ hlt
    have hle := hrange _ (htLmem (ht τ))
    refine ⟨by linarith [hle.1], ?_⟩
    rcases hzone (ht τ) with ⟨-, -, h2, he, h3⟩ | ⟨-, h4, -⟩ | ⟨hn, he⟩
    · obtain ⟨hlo, hmid⟩ := (hprof _ hle).2.1 (by linarith)
      exact ⟨by rw [he, hlo], fun h34 => (hmid (by linarith)).1⟩
    · linarith
    · obtain ⟨hlo, hmid⟩ := (hprof _ hle).2.1 (by linarith)
      exact ⟨by rw [he, hlo, hn]; ring, fun h34 => (hmid (by linarith)).1⟩
  case last =>
    intro τ _ hlt
    have hle := hrange _ (htLmem (ht τ))
    refine ⟨hle.2, ?_⟩
    rcases hzone (ht τ) with ⟨-, h4, -⟩ | ⟨-, -, h2, he, h3⟩ | ⟨hn, he⟩
    · linarith
    · obtain ⟨hhi, hmid⟩ := (hprof _ hle).2.2 (by linarith)
      exact ⟨by rw [he, hhi]; ring, fun h34 => hmid (by linarith)⟩
    · obtain ⟨hhi, hmid⟩ := (hprof _ hle).2.2 (by linarith)
      exact ⟨by rw [he, hhi, hn]; ring, fun h34 => hmid (by linarith)⟩
  case middle =>
    intro τ _ hmem
    have hle := hrange _ (htLmem (ht τ))
    rcases hzone (ht τ) with ⟨-, h4, -⟩ | ⟨-, h4, -⟩ | ⟨hn, he⟩
    · linarith [hmem.1]
    · linarith [hmem.2]
    exact ⟨hn, he.trans (((hprof _ hle).2.1 (by linarith [hmem.2])).2 (by linarith [hmem.1])).2⟩

end Skein.MarkedBridge

end
