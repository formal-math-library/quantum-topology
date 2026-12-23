/-
The shape of the loops of the swept surface and the turns of its normal along them.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Linking
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The shape of a core loop

A core loop is a plane curve that is met once by every ray from the middle between its saddles,
because the profile rises from the saddles to that middle.  Along it the normal of the surface
makes as many half turns about the loop as the band has, on the ascending side.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.eq_one_of_ray`: the rays meet the loop once, also while it
  is being deformed into a circle.
* `Knot.SliceRibbon.Lisca.Chessboard.loopPhase`: the number of half turns made, as a smooth
  function of the time divided by their number.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

/-! ### The profile rises -/

theorem step_eq_of_nonneg {v : ℝ} (hv : 0 ≤ v) : step v = 1 - stepCutoff v * (1 - 4 * v) := by
  rcases hv.eq_or_lt with rfl | h
  · simp [step, stepCutoff_of_abs_le]
  · rw [step, stepSlope, abs_of_pos h, mul_add, mul_div_cancel₀ _ h.ne']
    ring

theorem stepCutoff_antitone {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) : stepCutoff w ≤ stepCutoff v :=
  smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))

theorem monotone_step : Monotone step := by
  refine monotone_of_odd_of_monotoneOn_nonneg step_neg fun v hv w _ hvw => ?_
  rcases le_or_gt (1 / 4) w with hw | hw
  · rw [step_of_ge hw]
    exact (abs_le.1 (abs_step_le_one v)).2
  · rw [step_eq_of_nonneg hv, step_eq_of_nonneg (le_trans hv hvw)]
    nlinarith [mul_le_mul (stepCutoff_antitone hv hvw) (show 1 - 4 * w ≤ 1 - 4 * v by linarith)
      (by linarith) (stepCutoff_nonneg v)]

theorem slabValue_one_sub (v : ℝ) : slabValue (1 - v) = slabValue v := by
  rw [slabValue, slabValue, sub_sub_cancel, mul_comm]

theorem slabValue_eq_step {v : ℝ} (hv : v ≤ 3 / 4) : slabValue v = step v := by
  rw [slabValue, step_of_ge (v := 1 - v) (by linarith), mul_one]

theorem slabValue_loopPlace (t : ℝ) : slabValue (loopPlace t) = step ((1 - |cos t|) / 2) := by
  rcases le_total 0 (cos t) with h | h
  · rw [loopPlace, abs_of_nonneg h, slabValue_eq_step (by linarith)]
  · rw [loopPlace, abs_of_nonpos h, ← slabValue_one_sub,
      show 1 - (1 - cos t) / 2 = (1 - -cos t) / 2 by ring,
      slabValue_eq_step (by linarith [neg_one_le_cos t])]

theorem abs_loopX_le {s t : ℝ} (h : |cos t| ≤ |cos s|) : |loopX s| ≤ |loopX t| := by
  have hD : slabValue (loopPlace s) ≤ slabValue (loopPlace t) := by
    rw [slabValue_loopPlace, slabValue_loopPlace]
    exact monotone_step (by linarith)
  rw [← sq_le_sq]
  have h0 := (slabValue_mem (loopPlace_mem s)).1
  have hs := loopX_sq s
  have ht := loopX_sq t
  by_contra hlt
  push Not at hlt
  have h2 : loopX t ^ 2 ≤ 2 := by nlinarith [sq_nonneg (loopX t)]
  nlinarith [mul_le_mul_of_nonneg_right hD (sub_nonneg.2 h2),
    mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 1 + slabValue (loopPlace s) by linarith)]

/-- The sign of the slope of the profile. -/
theorem deriv_slabValue_nonneg {v : ℝ} (hv : v ≤ 1 / 2) : 0 ≤ deriv slabValue v := by
  have h : slabValue =ᶠ[𝓝 v] step := by
    filter_upwards [Iio_mem_nhds (show v < 3 / 4 by linarith)] with w hw
    exact slabValue_eq_step hw.le
  rw [h.deriv_eq]
  exact monotone_step.deriv_nonneg

theorem deriv_slabValue_mul_nonneg (v : ℝ) : 0 ≤ deriv slabValue v * (1 - 2 * v) := by
  rcases le_total v (1 / 2) with hv | hv
  · exact mul_nonneg (deriv_slabValue_nonneg hv) (by linarith)
  · refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)
    rw [← funext slabValue_one_sub, deriv_comp_const_sub]
    linarith [deriv_slabValue_nonneg (show 1 - v ≤ 1 / 2 by linarith)]

theorem hasDerivAt_loopX (t : ℝ) : HasDerivAt loopX (deriv loopX t) t :=
  (contDiff_loopX.differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_loopPlace (t : ℝ) : HasDerivAt loopPlace (sin t / 2) t := by
  have h := ((hasDerivAt_cos t).const_sub 1).div_const 2
  rwa [neg_neg] at h

theorem deriv_loopX_of_sin {t : ℝ} (h : sin t = 0) :
    deriv loopX t = cos t * loopWidth (cos t) := by
  have hW : HasDerivAt (fun t => loopWidth (cos t)) (deriv (fun t => loopWidth (cos t)) t) t :=
    ((((contDiffAt_loopWidth ⟨neg_one_le_cos t, cos_le_one t⟩).comp t
      contDiff_cos.contDiffAt)).differentiableAt (by simp)).hasDerivAt
  have h' := ((hasDerivAt_sin t).mul hW).deriv
  rw [h, zero_mul, add_zero] at h'
  exact h'

/-- The loop moves outwards where it moves upwards. -/
theorem deriv_loopX_mul_cos_nonneg (t : ℝ) : 0 ≤ deriv loopX t * cos t := by
  have hW := loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩
  by_cases hs : sin t = 0
  · rw [deriv_loopX_of_sin hs]
    nlinarith [sq_nonneg (cos t)]
  have hD := ((contDiff_slabValue.differentiable (by simp) (loopPlace t)).hasDerivAt).comp t
    (hasDerivAt_loopPlace t)
  have h1 := ((hD.const_add 1).mul ((hasDerivAt_loopX t).pow 2)).unique
    ((hD.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall loopX_sq))
  simp only [Function.comp_apply, Pi.pow_apply] at h1
  set D := slabValue (loopPlace t)
  set D' := deriv slabValue (loopPlace t)
  have hD0 : 0 ≤ D := (slabValue_mem (loopPlace_mem t)).1
  have hX2 : loopX t ^ 2 ≤ 2 := by
    have := loopX_sq t
    nlinarith [sq_nonneg (loopX t)]
  have h2 : sin t * (4 * loopWidth (cos t) * (1 + D) * deriv loopX t) =
      sin t * (D' * (2 - loopX t ^ 2)) := by
    rw [show loopX t = sin t * loopWidth (cos t) from rfl] at h1 ⊢
    push_cast at h1
    linear_combination 2 * h1
  have h3 := mul_left_cancel₀ hs h2
  have h4 : 0 ≤ D' * cos t := by
    have := deriv_slabValue_mul_nonneg (loopPlace t)
    rwa [show 1 - 2 * loopPlace t = cos t by rw [loopPlace]; ring] at this
  have h5 : 0 ≤ 4 * loopWidth (cos t) * (1 + D) * (deriv loopX t * cos t) := by
    rw [show 4 * loopWidth (cos t) * (1 + D) * (deriv loopX t * cos t) =
      D' * cos t * (2 - loopX t ^ 2) by linear_combination cos t * h3]
    exact mul_nonneg h4 (by linarith)
  exact nonneg_of_mul_nonneg_right h5 (by positivity)

/-- The rays from the middle are transverse to the loop. -/
theorem radial_pos (t : ℝ) : 0 < loopX t * (sin t / 2) + cos t / 2 * deriv loopX t := by
  have hW := loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩
  rcases eq_or_ne (sin t) 0 with h | h
  · have : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    rw [deriv_loopX_of_sin h, loopX, h, zero_mul, zero_mul, zero_add]
    nlinarith
  · have := deriv_loopX_mul_cos_nonneg t
    rw [loopX]
    nlinarith [mul_pos (sq_pos_of_ne_zero h) hW]

/-- The velocity of the loop does not vanish. -/
theorem velocity_ne_zero (t : ℝ) : 0 < (sin t / 2) ^ 2 + deriv loopX t ^ 2 := by
  by_contra h
  have h1 : sin t / 2 = 0 := by nlinarith [sq_nonneg (deriv loopX t)]
  have h2 : deriv loopX t = 0 := by nlinarith [sq_nonneg (sin t)]
  have := radial_pos t
  rw [h1, h2] at this
  linarith

/-- The first coordinate of the loop deformed towards that of a circle. -/
def roundedX (w t : ℝ) : ℝ := (1 - w) * loopX t + w * (sin t / 2)

theorem roundedX_eq (w t : ℝ) :
    roundedX w t = sin t * ((1 - w) * loopWidth (cos t) + w / 2) := by
  rw [roundedX, loopX]
  ring

theorem rounded_factor_pos {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (1 - w) * loopWidth (cos t) + w / 2 := by
  have hW := loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩
  rcases hw.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_nonneg (sub_nonneg.2 hw.2) hW.le; linarith

theorem abs_roundedX {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    |roundedX w t| = (1 - w) * |loopX t| + w / 2 * |sin t| := by
  rw [roundedX_eq, abs_mul, abs_of_pos (rounded_factor_pos hw t), loopX, abs_mul,
    abs_of_pos (loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩)]
  ring

theorem abs_roundedX_le {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {s t : ℝ} (h : |cos t| ≤ |cos s|) :
    |roundedX w s| ≤ |roundedX w t| := by
  rw [abs_roundedX hw, abs_roundedX hw]
  have hsin : |sin s| ≤ |sin t| := by
    rw [← sq_le_sq, sin_sq, sin_sq]
    nlinarith [sq_le_sq.2 h]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_loopX_le h) (sub_nonneg.2 hw.2))
    (mul_le_mul_of_nonneg_left hsin (by linarith [hw.1]))

/-- **A ray from the middle meets the loop once.** -/
theorem eq_one_of_ray {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) {l s t : ℝ} (hl : 0 < l)
    (hx : roundedX w s = l * roundedX w t) (hc : cos s = l * cos t) : l = 1 := by
  have key : ∀ {l s t : ℝ}, 1 < l → roundedX w s = l * roundedX w t → cos s = l * cos t →
      False := by
    intro l s t hl hx hc
    have habs : |cos s| = l * |cos t| := by rw [hc, abs_mul, abs_of_pos (by linarith : 0 < l)]
    have h1 := abs_roundedX_le hw (t := t) (s := s)
      (by rw [habs]; exact le_mul_of_one_le_left (abs_nonneg _) hl.le)
    rw [hx, abs_mul, abs_of_pos (by linarith : 0 < l)] at h1
    have h0 : roundedX w t = 0 := abs_eq_zero.1 (by nlinarith [abs_nonneg (roundedX w t)])
    rw [roundedX_eq, mul_eq_zero, or_iff_left (rounded_factor_pos hw t).ne'] at h0
    have hct : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    have : cos s ^ 2 = l ^ 2 := by rw [hc, mul_pow, hct, mul_one]
    nlinarith [cos_sq_le_one s]
  rcases lt_trichotomy l 1 with h | h | h
  · refine (key (l := l⁻¹) (s := t) (t := s) ((one_lt_inv₀ hl).2 h) ?_ ?_).elim
    · rw [hx, inv_mul_cancel_left₀ hl.ne']
    · rw [hc, inv_mul_cancel_left₀ hl.ne']
  · exact h
  · exact (key h hx hc).elim

theorem loopPoint_eq_iff {n i : ℕ} {s t : ℝ} :
    loopPoint n i s = loopPoint n i t ↔ ∃ k : ℤ, s - t = k * (2 * π) := by
  constructor
  · intro e
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp [loopPoint, loopPlace] at e2
    have e01 : bandCoord (bandSide n i) (loopX s, 0) = bandCoord (bandSide n i) (loopX t, 0) := by
      rw [← sidePoint_coords, ← sidePoint_coords]
      exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) e
    have hX : loopX s = loopX t := by
      cases hb : bandSide n i <;> simpa [bandCoord, hb] using e01
    rw [loopX, loopX, e2] at hX
    have hsin := mul_right_cancel₀ (loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩).ne' hX
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e2 hsin)
    exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨k, hk⟩
    rw [show s = t + k • (2 * π) by rw [zsmul_eq_mul]; linarith]
    exact (periodic_loopPoint n i).int_mul k t ▸ by rw [zsmul_eq_mul]

/-! ### The turns along the loop -/

/-- The turns made along the loop, divided by their number. -/
def loopPhase (t : ℝ) : ℝ :=
  ⌊t / (2 * π)⌋ + if t - 2 * π * ⌊t / (2 * π)⌋ ≤ π then phase (loopPlace t) else 1

theorem loopPhase_eq {m : ℤ} {t : ℝ} (ht : t ∈ Set.Ico (2 * π * m) (2 * π * m + 2 * π)) :
    loopPhase t = m + if t - 2 * π * m ≤ π then phase (loopPlace t) else 1 := by
  have hf : ⌊t / (2 * π)⌋ = m := by
    rw [Int.floor_eq_iff, le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos]
    constructor <;> nlinarith [ht.1, ht.2]
  rw [loopPhase, hf]

theorem loopPlace_sub (t : ℝ) (m : ℤ) : loopPlace (t - 2 * π * m) = loopPlace t := by
  rw [loopPlace, loopPlace, mul_comm, cos_sub_int_mul_two_pi]

theorem phase_loopPlace_of_le {t : ℝ} (h : 1 / 2 ≤ cos t) : phase (loopPlace t) = 0 :=
  phase_of_le (by rw [loopPlace]; linarith)

theorem loopPhase_of_near {m : ℤ} {t : ℝ} (ht : |t - 2 * π * m| ≤ π / 3) : loopPhase t = m := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases le_or_gt (2 * π * m) t with h | h
  · rw [loopPhase_eq ⟨h, by linarith [pi_pos]⟩, if_pos (by linarith [pi_pos]),
      phase_loopPlace_of_le ?_, add_zero]
    rw [← cos_pi_div_three, ← cos_sub_int_mul_two_pi t m, mul_comm (m : ℝ)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) h2
  · have h3 := loopPhase_eq (m := m - 1) (t := t) (by
      push_cast
      constructor <;> linarith [pi_pos])
    push_cast at h3
    rw [h3, if_neg (by linarith [pi_pos])]
    ring

theorem loopPhase_of_late {m : ℤ} {t : ℝ}
    (ht : t ∈ Set.Ico (2 * π * m + 2 * π / 3) (2 * π * m + 2 * π)) : loopPhase t = m + 1 := by
  rw [loopPhase_eq ⟨by linarith [ht.1, pi_pos], ht.2⟩]
  split_ifs with h
  · rw [phase_of_ge]
    rw [← loopPlace_sub t m, loopPlace]
    have hcos : cos (t - 2 * π * m) ≤ cos (2 * π / 3) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) h (by linarith [ht.1])
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at hcos
    linarith
  · rfl

theorem loopPhase_add_two_pi (t : ℝ) : loopPhase (t + 2 * π) = loopPhase t + 1 := by
  have hf : ⌊(t + 2 * π) / (2 * π)⌋ = ⌊t / (2 * π)⌋ + 1 := by
    rw [add_div, div_self two_pi_pos.ne', Int.floor_add_one]
  rw [loopPhase, loopPhase, hf, loopPlace, loopPlace, cos_add_two_pi]
  push_cast
  rw [show t + 2 * π - 2 * π * (↑⌊t / (2 * π)⌋ + 1) = t - 2 * π * ⌊t / (2 * π)⌋ by ring]
  ring

theorem contDiff_loopPhase : ContDiff ℝ ∞ loopPhase := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  set m := ⌊t / (2 * π)⌋
  have h1 : 2 * π * m ≤ t := by
    have := (le_div_iff₀ two_pi_pos).1 (Int.floor_le (t / (2 * π)))
    linarith
  have h2 : t < 2 * π * m + 2 * π := by
    have := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one (t / (2 * π)))
    linarith
  rcases lt_or_ge (t - 2 * π * m) (π / 3) with h | h
  · refine (contDiffAt_const (c := (m : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 2 * π * m - π / 3 < t by linarith [pi_pos])
      (show t < 2 * π * m + π / 3 by linarith)] with s hs
    exact loopPhase_of_near (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rcases lt_or_ge (t - 2 * π * m) π with h' | h'
  · have hs : ContDiffAt ℝ ∞ (fun s => (m : ℝ) + phase (loopPlace s)) t :=
      (contDiff_const.add
        (contDiff_phase.comp (f := loopPlace) (by unfold loopPlace; fun_prop))).contDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 2 * π * m < t by linarith [pi_pos])
      (show t < 2 * π * m + π by linarith)] with s hs
    rw [loopPhase_eq ⟨hs.1.le, by linarith [hs.2, pi_pos]⟩, if_pos (by linarith [hs.2])]
  · refine (contDiffAt_const (c := (m : ℝ) + 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 2 * π * m + 2 * π / 3 < t by linarith [pi_pos])
      h2] with s hs
    exact loopPhase_of_late ⟨hs.1.le, hs.2⟩

/-- On the ascending side of the middle the turns follow the phase. -/
theorem loopPhase_ascending {t : ℝ} (h : 0 < sin t) :
    ∃ m : ℤ, loopPhase t = m + phase (loopPlace t) := by
  refine ⟨⌊t / (2 * π)⌋, ?_⟩
  rw [loopPhase, if_pos]
  by_contra hlt
  push Not at hlt
  have h2 := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one (t / (2 * π)))
  have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * (⌊t / (2 * π)⌋ + 1) - t)
    (by linarith) (by linarith)
  rw [show 2 * π * (⌊t / (2 * π)⌋ + 1) - t = ((⌊t / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) - t by
    push_cast; ring, sin_int_mul_two_pi_sub] at this
  linarith

/-- Elsewhere they are whole. -/
theorem loopPhase_int {t : ℝ} (h : loopPlace t ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∨ sin t ≤ 0) :
    ∃ m : ℤ, loopPhase t = m := by
  set m := ⌊t / (2 * π)⌋ with hm
  by_cases hle : t - 2 * π * m ≤ π
  · have hph : phase (loopPlace t) = 0 ∨ phase (loopPlace t) = 1 := by
      rcases h with h | h
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
        exact h.imp (fun h => phase_of_le (by linarith)) fun h => phase_of_ge (by linarith)
      · have h1 := (le_div_iff₀ two_pi_pos).1 (Int.floor_le (t / (2 * π)))
        have hs : sin (t - 2 * π * m) = sin t := by
          rw [mul_comm, sin_sub_int_mul_two_pi]
        have hs0 : sin t = 0 := le_antisymm h
          (hs ▸ sin_nonneg_of_nonneg_of_le_pi (by linarith) hle)
        exact (loopPlace_of_sin hs0).imp (fun h => phase_of_le (by linarith))
          fun h => phase_of_ge (by linarith)
    rcases hph with e | e
    · exact ⟨m, by rw [loopPhase, ← hm, if_pos hle, e, add_zero]⟩
    · exact ⟨m + 1, by rw [loopPhase, ← hm, if_pos hle, e]; push_cast; ring⟩
  · exact ⟨m + 1, by rw [loopPhase, ← hm, if_neg hle]; push_cast; ring⟩

end Knot.SliceRibbon.Lisca.Chessboard
