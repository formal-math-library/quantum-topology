/-
A homeomorphism of the plane that rounds the concave corner of the union of two half-planes.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Rounding a concave corner

In coordinates `u`, `w` the union of the half-planes `w ≥ u` and `w ≥ -u` is `w + |u| ≥ 0`, a
region with a concave corner at the origin.  The map `(u, w) ↦ (u, w + κ (u, w))`, where `κ` is
`√2 u² / √(u² + w²)` cut off near the origin, is a homeomorphism of the plane: on each vertical
line it increases strictly, and it is the identity outside a small box.  It is smooth with
nonzero Jacobian away from the origin and carries the region onto the region `w + G u ≥ 0`,
where `G` is `|u|` cut off near `0`, a smooth function.

## Main definitions

* `CornerRounding.shift`: the function `κ`.
* `CornerRounding.profile`: the function `G`.
* `CornerRounding.lift`: the vertical coordinate `w + κ (u, w)`.

## Main results

* `CornerRounding.strictMono_lift`, `CornerRounding.surjective_lift`,
  `CornerRounding.exists_hasDerivAt_lift_pos`: the behaviour on a vertical line.
* `CornerRounding.zero_le_lift_add_profile_iff`: the image of the region.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace CornerRounding

/-- A smooth bump on the line: `1` for `t² ≤ 1` and `0` for `2 ≤ t²`. -/
def window (t : ℝ) : ℝ := smoothTransition (2 - t ^ 2)

/-- The window is smooth. -/
theorem contDiff_window : ContDiff ℝ ∞ window :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- The window is one on `[-1, 1]`. -/
theorem window_eq_one {t : ℝ} (ht : |t| ≤ 1) : window t = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs t, abs_nonneg t])

/-- The window vanishes beyond `3/2`. -/
theorem window_eq_zero {t : ℝ} (ht : 3 / 2 ≤ |t|) : window t = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

/-- The window is non-negative. -/
theorem window_nonneg (t : ℝ) : 0 ≤ window t := smoothTransition.nonneg _

/-- The window is at most one. -/
theorem window_le_one (t : ℝ) : window t ≤ 1 := smoothTransition.le_one _

/-- The derivative of the window. -/
theorem hasDerivAt_window (t : ℝ) :
    HasDerivAt window (deriv smoothTransition (2 - t ^ 2) * -(2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 - s ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 2)
  exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t h1

/-- The derivative of the window is bounded by six. -/
theorem abs_deriv_window_le (t : ℝ) : |deriv window t| ≤ 6 := by
  rw [(hasDerivAt_window t).deriv]
  rcases le_or_gt (3 / 2) |t| with h | h
  · rw [deriv_smoothTransition_of_nonpos (by nlinarith [sq_abs t]), zero_mul, abs_zero]
    norm_num
  · have h0 : 0 ≤ deriv smoothTransition (2 - t ^ 2) := smoothTransition.monotone.deriv_nonneg
    rw [abs_mul, abs_of_nonneg h0, abs_neg, abs_mul, abs_two]
    nlinarith [deriv_smoothTransition_le_two (2 - t ^ 2), abs_nonneg t]

/-- The bump in the horizontal coordinate. -/
def horWindow (u : ℝ) : ℝ := window (1000 * u)

/-- The homogeneous function `√2 u² / √(u² + w²)`, zero at the origin. -/
def cone (u w : ℝ) : ℝ := √2 * u ^ 2 / √(u ^ 2 + w ^ 2)

/-- The vertical displacement. -/
def shift (u w : ℝ) : ℝ := horWindow u * (window (10 * w) * cone u w)

/-- The rounded profile: `|u|`, cut off near `0`. -/
def profile (u : ℝ) : ℝ := (1 - horWindow u) * |u|

/-- The vertical coordinate of the rounded point. -/
def lift (u w : ℝ) : ℝ := w + shift u w

/-- The cone term is non-negative. -/
theorem cone_nonneg (u w : ℝ) : 0 ≤ cone u w := by
  unfold cone; positivity

/-- The cone term is at most twice `|u|`. -/
theorem cone_le (u w : ℝ) : cone u w ≤ 2 * |u| := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [cone]
  · have hr : |u| ≤ √(u ^ 2 + w ^ 2) := abs_le_sqrt (by nlinarith [sq_nonneg w])
    have h0 : 0 < √(u ^ 2 + w ^ 2) := lt_of_lt_of_le (abs_pos.2 hu) hr
    rw [cone, div_le_iff₀ h0]
    nlinarith [sqrt_two_lt_three_halves, sq_abs u,
      mul_le_mul_of_nonneg_left hr (abs_nonneg u), sqrt_nonneg (2 : ℝ), sq_nonneg u]

/-- The cone term is smooth off the origin. -/
theorem contDiffAt_cone {u w : ℝ} (h : u ≠ 0 ∨ w ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cone p.1 p.2) (u, w) := by
  have hpos : (u ^ 2 + w ^ 2 : ℝ) ≠ 0 := by
    rcases h with h | h <;> positivity
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (u, w) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  exact (contDiffAt_const.mul (contDiffAt_fst.pow 2)).div (hs.sqrt hpos)
    (sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) hpos.symm))

/-- The horizontal window is smooth. -/
theorem contDiff_horWindow : ContDiff ℝ ∞ horWindow :=
  contDiff_window.comp (contDiff_const.mul contDiff_id)

/-- The shift is smooth off the origin. -/
theorem contDiffAt_shift {u w : ℝ} (h : u ≠ 0 ∨ w ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => shift p.1 p.2) (u, w) :=
  (contDiff_horWindow.comp contDiff_fst).contDiffAt.mul
    ((contDiff_window.comp (contDiff_const.mul contDiff_snd)).contDiffAt.mul (contDiffAt_cone h))

/-- The shift vanishes far out horizontally. -/
theorem shift_eq_zero_of_horizontal {u : ℝ} (hu : 3 / 2000 ≤ |u|) (w : ℝ) : shift u w = 0 := by
  rw [shift, horWindow, window_eq_zero (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
    zero_mul]

/-- The shift vanishes far out vertically. -/
theorem shift_eq_zero_of_vertical {w : ℝ} (hw : 3 / 20 ≤ |w|) (u : ℝ) : shift u w = 0 := by
  rw [shift, window_eq_zero (t := 10 * w) (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
    zero_mul, mul_zero]

/-- The shift is non-negative. -/
theorem shift_nonneg (u w : ℝ) : 0 ≤ shift u w :=
  mul_nonneg (window_nonneg _) (mul_nonneg (window_nonneg _) (cone_nonneg _ _))

/-- The shift is at most twice `|u|`. -/
theorem shift_le (u w : ℝ) : shift u w ≤ 2 * |u| := by
  refine le_trans ?_ (cone_le u w)
  calc shift u w ≤ 1 * (1 * cone u w) :=
        mul_le_mul (window_le_one _) (mul_le_mul_of_nonneg_right (window_le_one _) (cone_nonneg _ _))
          (mul_nonneg (window_nonneg _) (cone_nonneg _ _)) zero_le_one
    _ = cone u w := by ring

/-- The shift is bounded by a small constant. -/
theorem shift_le_const (u w : ℝ) : shift u w ≤ 3 / 1000 := by
  rcases le_or_gt (3 / 2000) |u| with h | h
  · rw [shift_eq_zero_of_horizontal h]; norm_num
  · exact (shift_le u w).trans (by linarith)

/-- The shift is continuous. -/
theorem continuous_shift : Continuous fun p : ℝ × ℝ => shift p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, w⟩
  by_cases h : u ≠ 0 ∨ w ≠ 0
  · exact (contDiffAt_shift h).continuousAt
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    have h0 : shift 0 0 = 0 := by simp [shift, cone]
    show Tendsto _ _ (𝓝 (shift 0 0))
    rw [h0]
    refine squeeze_zero (fun p => shift_nonneg p.1 p.2) (fun p => shift_le p.1 p.2) ?_
    have hc : Continuous fun p : ℝ × ℝ => 2 * |p.1| := by fun_prop
    simpa using hc.tendsto (0, 0)

/-- The lifted height is continuous. -/
theorem continuous_lift : Continuous fun p : ℝ × ℝ => lift p.1 p.2 :=
  continuous_snd.add continuous_shift

/-- On every vertical line the rounded coordinate has a positive derivative away from the
origin. -/
theorem exists_hasDerivAt_lift_pos {u w : ℝ} (h : u ≠ 0 ∨ w ≠ 0) :
    ∃ d, 0 < d ∧ HasDerivAt (lift u) d w := by
  have hpos : (0 : ℝ) < u ^ 2 + w ^ 2 := by
    rcases h with h | h <;> positivity
  set r := √(u ^ 2 + w ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 hpos
  have hsq : r ^ 2 = u ^ 2 + w ^ 2 := sq_sqrt hpos.le
  have hs : HasDerivAt (fun x : ℝ => √(u ^ 2 + x ^ 2)) (w / r) w := by
    have h1 : HasDerivAt (fun x : ℝ => u ^ 2 + x ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).const_add (u ^ 2)
    refine (h1.sqrt hpos.ne').congr_deriv ?_
    rw [← hr]
    field_simp
  have hc : HasDerivAt (cone u) (√2 * u ^ 2 * (-(w / r) / r ^ 2)) w := by
    have := (hs.inv hr0.ne').const_mul (√2 * u ^ 2)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [cone, div_eq_mul_inv])
  have hw : HasDerivAt (fun x : ℝ => window (10 * x)) (deriv window (10 * w) * 10) w := by
    have h1 : HasDerivAt (fun x : ℝ => 10 * x) 10 w := by
      simpa using (hasDerivAt_id w).const_mul (10 : ℝ)
    exact (hasDerivAt_window (10 * w)).differentiableAt.hasDerivAt.comp w h1
  refine ⟨_, ?_, (hasDerivAt_id w).add ((hw.mul hc).const_mul (horWindow u))⟩
  set dc := √2 * u ^ 2 * (-(w / r) / r ^ 2) with hdc
  -- the homogeneous part decreases with slope less than `3/4`
  have hdcb : |dc| ≤ 3 / 4 := by
    have hu : |u| ≤ r := abs_le_sqrt (by nlinarith [sq_nonneg w])
    have h2 : 2 * (|u| * |w|) ≤ r ^ 2 := by
      nlinarith [sq_abs u, sq_abs w, sq_nonneg (|u| - |w|)]
    have h3 : 2 * (u ^ 2 * |w|) ≤ r ^ 3 := by
      calc 2 * (u ^ 2 * |w|) = |u| * (2 * (|u| * |w|)) := by rw [← sq_abs u]; ring
        _ ≤ r * r ^ 2 := mul_le_mul hu h2 (by positivity) hr0.le
        _ = r ^ 3 := by ring
    have he : |dc| = √2 * (u ^ 2 * |w| / r ^ 3) := by
      rw [hdc, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg 2), abs_of_nonneg (sq_nonneg u),
        abs_div, abs_neg, abs_div, abs_of_pos hr0, abs_of_pos (pow_pos hr0 2)]
      field_simp
    rw [he]
    have h4 : u ^ 2 * |w| / r ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos hr0 3)]; linarith
    nlinarith [sqrt_two_lt_three_halves, sqrt_nonneg (2 : ℝ),
      show (0 : ℝ) ≤ u ^ 2 * |w| / r ^ 3 by positivity]
  rcases le_or_gt (3 / 2000) |u| with hu | hu
  · have : horWindow u = 0 := by
      rw [horWindow, window_eq_zero (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)]
    rw [this, zero_mul, add_zero]
    exact one_pos
  · have h1 : |deriv window (10 * w) * 10 * cone u w| ≤ 60 * (3 / 1000) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (cone_nonneg u w), abs_of_pos (by norm_num : (0:ℝ) < 10)]
      exact mul_le_mul (by linarith [abs_deriv_window_le (10 * w)])
        ((cone_le u w).trans (by linarith)) (cone_nonneg _ _) (by norm_num)
    have h2 : |window (10 * w) * dc| ≤ 3 / 4 := by
      rw [abs_mul, abs_of_nonneg (window_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (window_le_one _)).trans hdcb
    have h4 : -(93 / 100) ≤ deriv window (10 * w) * 10 * cone u w + window (10 * w) * dc := by
      linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
    have h5 : horWindow u ≤ 1 := window_le_one _
    have h6 : 0 ≤ horWindow u := window_nonneg _
    nlinarith

/-- The rounded coordinate increases strictly on every vertical line. -/
theorem strictMono_lift (u : ℝ) : StrictMono (lift u) := by
  have hc : Continuous (lift u) := continuous_lift.comp (continuous_const.prodMk continuous_id)
  have hd : ∀ x : ℝ, x ≠ 0 → 0 < deriv (lift u) x := fun x hx => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_lift_pos (u := u) (Or.inr hx)
    rwa [hd'.deriv]
  have h1 : StrictMonoOn (lift u) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn fun x hx =>
      hd x (by rw [interior_Iic] at hx; exact hx.ne)
  have h2 : StrictMonoOn (lift u) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun x hx =>
      hd x (by rw [interior_Ici] at hx; exact hx.ne')
  exact h1.Iic_union_Ici h2

/-- The lift changes nothing far out vertically. -/
theorem lift_eq_self_of_vertical {w : ℝ} (hw : 3 / 20 ≤ |w|) (u : ℝ) : lift u w = w := by
  rw [lift, shift_eq_zero_of_vertical hw, add_zero]

/-- The lift changes nothing far out horizontally. -/
theorem lift_eq_self_of_horizontal {u : ℝ} (hu : 3 / 2000 ≤ |u|) (w : ℝ) : lift u w = w := by
  rw [lift, shift_eq_zero_of_horizontal hu, add_zero]

/-- Every value is taken on every vertical line. -/
theorem surjective_lift (u : ℝ) : Function.Surjective (lift u) := by
  have hc : Continuous (lift u) := continuous_lift.comp (continuous_const.prodMk continuous_id)
  intro y
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := -(|y| + 1)) (b := |y| + 1)
    (by linarith [abs_nonneg y]) hc.continuousOn
    (show y ∈ Icc (lift u (-(|y| + 1))) (lift u (|y| + 1)) by
      rw [lift_eq_self_of_vertical (by rw [abs_neg, abs_of_pos (by positivity)]
                                       linarith [abs_nonneg y]),
        lift_eq_self_of_vertical (by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg y])]
      exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨x, hx⟩

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 1000) (by norm_num)] with v hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    rw [profile, horWindow, window_eq_one (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
      sub_self, zero_mul]
  · exact ((contDiffAt_const.sub contDiff_horWindow.contDiffAt)).mul (contDiffAt_abs hu)

/-- The profile is the absolute value away from zero. -/
theorem profile_eq_abs {u : ℝ} (hu : 3 / 2000 ≤ |u|) : profile u = |u| := by
  rw [profile, horWindow, window_eq_zero (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
    sub_zero, one_mul]

/-- The profile is at most the absolute value. -/
theorem profile_le_abs (u : ℝ) : profile u ≤ |u| :=
  mul_le_of_le_one_left (abs_nonneg u) (sub_le_self 1 (window_nonneg _))

/-- The edge of the region goes to the rounded edge. -/
theorem lift_neg_abs (u : ℝ) : lift u (-|u|) = -profile u := by
  rcases le_or_gt (3 / 2000) |u| with hu | hu
  · rw [lift_eq_self_of_horizontal hu, profile_eq_abs hu]
  · have hw : window (10 * -|u|) = 1 :=
      window_eq_one (by rw [mul_neg, abs_neg, abs_of_nonneg (by positivity)]; linarith)
    have hcone : cone u (-|u|) = |u| := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [cone]
      · rw [cone, neg_sq, sq_abs, show u ^ 2 + u ^ 2 = 2 * u ^ 2 by ring, sqrt_mul (by norm_num),
          sqrt_sq_eq_abs, ← sq_abs u]
        field_simp
    rw [lift, shift, hw, hcone, profile]
    ring

/-- The region `w + |u| ≥ 0` goes onto the region `w + G u ≥ 0`. -/
theorem zero_le_lift_add_profile_iff (u w : ℝ) : 0 ≤ lift u w + profile u ↔ 0 ≤ w + |u| := by
  rw [← neg_le_iff_add_nonneg, ← neg_le_iff_add_nonneg, ← lift_neg_abs u,
    (strictMono_lift u).le_iff_le]

end CornerRounding

end
