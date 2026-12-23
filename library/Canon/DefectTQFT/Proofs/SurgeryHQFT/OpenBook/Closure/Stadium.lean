/-
The closed belt along which the closure of a diagram in the cube runs.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The belt of a closure

A diagram of the cube is closed by bending it along a closed belt in the plane of the centres: up
on the left for the parameters `0` to `1`, over the top from `1` to `2`, down on the right from
`2` to `3` and back under the bottom from `3` to `4`.  The direction of the belt makes half a turn
in each bend, and on the straight sides the map is the one that puts a diagram beside the mirror
of another into the middle layer of a stack.

The angles of the round circle and of the belt may be mixed, and the centre moved out in
proportion: the maps of the half plane times the circle obtained in this way stay injective, so
that the round closure is carried to the bent one.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.halfTurns`: the half turns made by the belt.
* `DefectTQFT.SurgeryHQFT.OpenBook.centreShift`: how far the centre of the bends has moved.
* `DefectTQFT.SurgeryHQFT.OpenBook.mixedAngle`, `swept`: the round circle mixed with the belt.
* `DefectTQFT.SurgeryHQFT.OpenBook.stadium`: the bent closure.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.eq_of_swept_eq`: injectivity of the mixed maps.
* `DefectTQFT.SurgeryHQFT.OpenBook.stadium_left`, `stadium_right`: the straight sides.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The number of half turns that the belt has made at the parameter `u`. -/
def halfTurns (u : ℝ) : ℝ :=
  ⌊u / 2⌋ + smoothTransition (2 * (u - 2 * ⌊u / 2⌋ - 5 / 4))

theorem halfTurns_eq (j : ℤ) {u : ℝ} (h : u ∈ Icc (2 * (j : ℝ) - 1 / 4) (2 * j + 9 / 4)) :
    halfTurns u = j + smoothTransition (2 * (u - 2 * j - 5 / 4)) := by
  obtain ⟨h₁, h₂⟩ := h
  unfold halfTurns
  rcases lt_or_ge u (2 * j) with hl | hl
  · have e : ⌊u / 2⌋ = j - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [e, smoothTransition.one_of_one_le (by push_cast; linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    push_cast
    ring
  rcases lt_or_ge u (2 * j + 2) with hr | hr
  · have e : ⌊u / 2⌋ = j := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [e]
  · have e : ⌊u / 2⌋ = j + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [e, smoothTransition.zero_of_nonpos (by push_cast; linarith),
      smoothTransition.one_of_one_le (by linarith)]
    push_cast
    ring

theorem halfTurns_eventuallyEq (u : ℝ) :
    halfTurns =ᶠ[𝓝 u] fun v => ⌊u / 2⌋ + smoothTransition (2 * (v - 2 * ⌊u / 2⌋ - 5 / 4)) := by
  have h₁ := Int.floor_le (u / 2)
  have h₂ := Int.lt_floor_add_one (u / 2)
  filter_upwards [Ioo_mem_nhds (show 2 * (⌊u / 2⌋ : ℝ) - 1 / 4 < u by linarith)
    (show u < 2 * (⌊u / 2⌋ : ℝ) + 9 / 4 by linarith)] with v hv
    using halfTurns_eq _ ⟨hv.1.le, hv.2.le⟩

theorem contDiff_halfTurns : ContDiff ℝ ∞ halfTurns :=
  contDiff_iff_contDiffAt.2 fun u =>
    ((contDiff_const.add (smoothTransition.contDiff.comp
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)))).contDiffAt
      ).congr_of_eventuallyEq (halfTurns_eventuallyEq u)

theorem differentiable_halfTurns : Differentiable ℝ halfTurns :=
  contDiff_halfTurns.differentiable (by simp)

theorem monotone_halfTurns : Monotone halfTurns :=
  monotone_of_deriv_nonneg differentiable_halfTurns fun u => by
    rw [(halfTurns_eventuallyEq u).deriv_eq]
    refine Monotone.deriv_nonneg fun a b hab => ?_
    exact add_le_add le_rfl (smoothTransition.monotone (by linarith))

theorem halfTurns_add_two (u : ℝ) : halfTurns (u + 2) = halfTurns u + 1 := by
  have e : ⌊(u + 2) / 2⌋ = ⌊u / 2⌋ + 1 := by
    rw [show (u + 2) / 2 = u / 2 + 1 by ring, Int.floor_add_one]
  unfold halfTurns
  rw [e]
  push_cast
  ring_nf

theorem halfTurns_left {u : ℝ} (h : u ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) : halfTurns u = 0 := by
  rw [halfTurns_eq 0 (by norm_num; constructor <;> linarith [h.1, h.2]),
    smoothTransition.zero_of_nonpos (by norm_num; linarith [h.2])]
  norm_num

theorem halfTurns_right {u : ℝ} (h : u ∈ Icc (7 / 4 : ℝ) (13 / 4)) : halfTurns u = 1 := by
  rw [halfTurns_eq 1 (by norm_num; constructor <;> linarith [h.1, h.2]),
    smoothTransition.zero_of_nonpos (by norm_num; linarith [h.2])]
  norm_num

theorem halfTurns_top {u : ℝ} (h : u ∈ Icc (1 : ℝ) 2) :
    halfTurns u = smoothTransition (2 * (u - 5 / 4)) := by
  rw [halfTurns_eq 0 (by norm_num; constructor <;> linarith [h.1, h.2])]
  norm_num

theorem halfTurns_symm {u : ℝ} (h : u ∈ Icc (1 : ℝ) 2) :
    halfTurns (3 - u) = 1 - halfTurns u := by
  rw [halfTurns_top h, halfTurns_top ⟨by linarith [h.2], by linarith [h.1]⟩,
    ← RibbonGraphB.smoothTransition_one_sub]
  ring_nf

theorem halfTurns_three_halves : halfTurns (3 / 2) = 1 / 2 := by
  have h := halfTurns_symm (u := 3 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h
  linarith

theorem exists_pos_hasDerivAt_halfTurns {u : ℝ} (h : u ∈ Ioo (5 / 4 : ℝ) (7 / 4)) :
    ∃ d > 0, HasDerivAt halfTurns d u := by
  have hd := deriv_smoothTransition_pos (t := 2 * (u - 5 / 4)) (by linarith [h.1])
    (by linarith [h.2])
  have hd' := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 * (u - 5 / 4))).hasDerivAt
  refine ⟨deriv smoothTransition (2 * (u - 5 / 4)) * 2, by positivity, ?_⟩
  have hi : HasDerivAt (fun v : ℝ => 2 * (v - 5 / 4)) 2 u := by
    simpa using ((hasDerivAt_id u).sub_const (5 / 4)).const_mul 2
  refine (hd'.comp u hi).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (1 : ℝ) < u by linarith [h.1])
    (show u < (2 : ℝ) by linarith [h.2])] with v hv using halfTurns_top ⟨hv.1.le, hv.2.le⟩

theorem strictMonoOn_halfTurns : StrictMonoOn halfTurns (Icc (5 / 4) (7 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_halfTurns.continuous.continuousOn
    fun u hu => by
      rw [interior_Icc] at hu
      obtain ⟨d, hd, h⟩ := exists_pos_hasDerivAt_halfTurns hu
      rwa [h.deriv]

theorem halfTurns_lt_half {u : ℝ} (h : u < 3 / 2) : halfTurns u < 1 / 2 := by
  refine (monotone_halfTurns (le_max_left u (5 / 4))).trans_lt ?_
  rw [← halfTurns_three_halves]
  exact strictMonoOn_halfTurns ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
    ⟨by norm_num, by norm_num⟩ (max_lt h (by norm_num))

theorem half_lt_halfTurns {u : ℝ} (h : 3 / 2 < u) : 1 / 2 < halfTurns u := by
  refine lt_of_lt_of_le ?_ (monotone_halfTurns (min_le_left u (7 / 4)))
  rw [← halfTurns_three_halves]
  exact strictMonoOn_halfTurns ⟨by norm_num, by norm_num⟩
    ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩ (lt_min h (by norm_num))

theorem halfTurns_mem_middle {u : ℝ} (h : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    halfTurns u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  refine ⟨?_, halfTurns_lt_half h.2⟩
  have := half_lt_halfTurns (u := u + 2) (by linarith [h.1])
  rw [halfTurns_add_two] at this
  linarith

/-- The angle of the normal of the belt. -/
def bend (u : ℝ) : ℝ :=
  -(π * halfTurns u)

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_const.mul contDiff_halfTurns).neg

theorem bend_add_two (u : ℝ) : bend (u + 2) = bend u - π := by
  simp only [bend, halfTurns_add_two]
  ring

theorem bend_left {u : ℝ} (h : u ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) : bend u = 0 := by
  simp [bend, halfTurns_left h]

theorem bend_right {u : ℝ} (h : u ∈ Icc (7 / 4 : ℝ) (13 / 4)) : bend u = -π := by
  simp [bend, halfTurns_right h]

theorem deriv_bend_nonpos (u : ℝ) : deriv bend u ≤ 0 := by
  refine Antitone.deriv_nonpos fun a b hab => ?_
  simp only [bend]
  nlinarith [monotone_halfTurns hab, pi_pos]

theorem deriv_bend_three_halves : deriv bend (3 / 2) < 0 := by
  obtain ⟨d, hd, h⟩ :=
    exists_pos_hasDerivAt_halfTurns (u := 3 / 2) ⟨by norm_num, by norm_num⟩
  rw [(show HasDerivAt bend (-(π * d)) (3 / 2) from (h.const_mul π).neg).deriv]
  nlinarith [pi_pos]

theorem deriv_bend_add_two (u : ℝ) : deriv bend (u + 2) = deriv bend u := by
  rw [← deriv_comp_add_const]
  simp only [bend_add_two, deriv_sub_const]

/-! ### The shift of the centre -/

/-- How far the centre of the bends has moved along the axis. -/
def centreShift (u : ℝ) : ℝ :=
  -∫ x in (0 : ℝ)..u, cos (bend x)

theorem hasDerivAt_centreShift (u : ℝ) : HasDerivAt centreShift (-cos (bend u)) u :=
  (intervalIntegral.integral_hasDerivAt_right
    ((continuous_cos.comp contDiff_bend.continuous).intervalIntegrable 0 u)
    ((continuous_cos.comp contDiff_bend.continuous).stronglyMeasurableAtFilter _ _)
    (continuous_cos.comp contDiff_bend.continuous).continuousAt).neg

theorem differentiable_centreShift : Differentiable ℝ centreShift :=
  fun u => (hasDerivAt_centreShift u).differentiableAt

theorem deriv_centreShift : deriv centreShift = fun u => -cos (bend u) :=
  funext fun u => (hasDerivAt_centreShift u).deriv

theorem contDiff_centreShift : ContDiff ℝ ∞ centreShift :=
  contDiff_infty_iff_deriv.2 ⟨differentiable_centreShift, by
    rw [deriv_centreShift]; exact contDiff_bend.cos.neg⟩

theorem centreShift_left {u : ℝ} (h : u ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) : centreShift u = -u := by
  have e : ∫ x in (0 : ℝ)..u, cos (bend x) = ∫ _ in (0 : ℝ)..u, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' : x ∈ Icc (-(1 / 4) : ℝ) (5 / 4) :=
      uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ h hx
    simp [bend_left hx']
  simp [centreShift, e]

theorem integral_cos_bend_top : ∫ x in (1 : ℝ)..2, cos (bend x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (1 : ℝ)) (b := 2)
    (fun x => cos (bend x)) 3
  norm_num at h
  have e : ∫ x in (1 : ℝ)..2, cos (bend (3 - x)) = ∫ x in (1 : ℝ)..2, -cos (bend x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    simp only [bend, cos_neg, halfTurns_symm hx, mul_sub, mul_one, cos_pi_sub]
  rw [e, intervalIntegral.integral_neg] at h
  linarith

theorem centreShift_two : centreShift 2 = -1 := by
  have hc : Continuous fun x => cos (bend x) := continuous_cos.comp contDiff_bend.continuous
  have h₁ := centreShift_left (u := 1) ⟨by norm_num, by norm_num⟩
  simp only [centreShift] at h₁ ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 2), integral_cos_bend_top]
  linarith

theorem centreShift_add_two (u : ℝ) : centreShift (u + 2) = -centreShift u - 1 := by
  have hd : ∀ x, HasDerivAt (fun v => centreShift (v + 2) + centreShift v) 0 x := fun x => by
    have := ((hasDerivAt_centreShift (x + 2)).comp x ((hasDerivAt_id x).add_const 2)).add
      (hasDerivAt_centreShift x)
    exact this.congr_deriv (by simp [bend_add_two, cos_sub_pi])
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) u 0
  simp only [zero_add, centreShift_two] at h
  simp [centreShift] at h ⊢
  linarith

theorem centreShift_right {u : ℝ} (h : u ∈ Icc (7 / 4 : ℝ) (13 / 4)) : centreShift u = u - 3 := by
  have := centreShift_add_two (u - 2)
  rw [sub_add_cancel, centreShift_left (u := u - 2) ⟨by linarith [h.1], by linarith [h.2]⟩] at this
  linarith

theorem centreShift_add_four (u : ℝ) : centreShift (u + 4) = centreShift u := by
  rw [show u + 4 = u + 2 + 2 by ring, centreShift_add_two, centreShift_add_two]
  ring

theorem abs_centreShift_sub_le {a b : ℝ} (h : a ≤ b) :
    |centreShift b - centreShift a| ≤ b - a := by
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (f := centreShift) (C := 1) (a := a)
    (b := b) (fun x _ => (hasDerivAt_centreShift x).hasDerivWithinAt)
    (fun x _ => by simpa using abs_cos_le_one (bend x)) b (right_mem_Icc.2 h)
  simpa using h'

theorem strictAntiOn_centreShift : StrictAntiOn centreShift (Icc (-(1 / 2) : ℝ) (3 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) differentiable_centreShift.continuous.continuousOn
    fun u hu => by
      rw [interior_Icc] at hu
      rw [deriv_centreShift]
      have hT := halfTurns_mem_middle hu
      have : 0 < cos (bend u) := cos_pos_of_mem_Ioo
        ⟨by simp only [bend]; nlinarith [hT.2, pi_pos], by simp only [bend]; nlinarith [hT.1, pi_pos]⟩
      linarith

/-! ### Mixing with the round circle -/

/-- The angle of the round circle mixed with that of the belt in the proportion `c`. -/
def mixedAngle (c u : ℝ) : ℝ :=
  (1 - c) * (-(π / 2) * (u - 1 / 2)) + c * bend u

/-- The image of the point at the distance `r` along the normal at the parameter `u`, the centre
moved out in the proportion `c`. -/
def swept (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * cos (mixedAngle c x.2), x.1 * sin (mixedAngle c x.2) + 4 * c * centreShift x.2)

theorem mixedAngle_one (u : ℝ) : mixedAngle 1 u = bend u := by
  simp [mixedAngle]

theorem mixedAngle_add_two (c u : ℝ) : mixedAngle c (u + 2) = mixedAngle c u - π := by
  simp only [mixedAngle, bend_add_two]
  ring

theorem mixedAngle_three_halves (c : ℝ) : mixedAngle c (3 / 2) = -(π / 2) := by
  simp only [mixedAngle, bend, halfTurns_three_halves]
  ring

theorem mixedAngle_neg_half (c : ℝ) : mixedAngle c (-(1 / 2)) = π / 2 := by
  have := mixedAngle_add_two c (-(1 / 2))
  norm_num [mixedAngle_three_halves] at this
  linarith

theorem antitone_mixedAngle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : Antitone (mixedAngle c) :=
  fun a b h => by
    simp only [mixedAngle, bend]
    nlinarith [monotone_halfTurns h, pi_pos, mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg hc.1 pi_pos.le) (sub_nonneg.2 (monotone_halfTurns h)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 h)) pi_pos.le]

theorem mixedAngle_mem_middle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (h : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) : mixedAngle c u ∈ Ioo (-(π / 2)) (π / 2) := by
  have hT := halfTurns_mem_middle h
  have hp := pi_pos
  simp only [mixedAngle, bend]
  constructor
  · rcases hc.1.lt_or_eq with hc0 | rfl
    · nlinarith [mul_pos (mul_pos hc0 hp) (sub_pos.2 hT.2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc.2) hp.le) (sub_nonneg.2 h.2.le)]
    · nlinarith [h.2]
  · rcases hc.1.lt_or_eq with hc0 | rfl
    · nlinarith [mul_pos (mul_pos hc0 hp) (sub_pos.2 hT.1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc.2) hp.le) (sub_nonneg.2 h.1.le)]
    · nlinarith [h.1]

theorem cos_mixedAngle_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (h : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) : 0 < cos (mixedAngle c u) :=
  cos_pos_of_mem_Ioo (mixedAngle_mem_middle hc h)

theorem cos_bend_mul_cos_mixedAngle_nonneg {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (h : u ∈ Icc (-(1 / 2) : ℝ) (7 / 2)) : 0 ≤ cos (bend u) * cos (mixedAngle c u) := by
  rw [← mixedAngle_one]
  rcases lt_trichotomy u (3 / 2) with h' | rfl | h'
  · rcases h.1.lt_or_eq with h0 | rfl
    · exact (mul_pos (cos_mixedAngle_pos ⟨zero_le_one, le_rfl⟩ ⟨h0, h'⟩)
        (cos_mixedAngle_pos hc ⟨h0, h'⟩)).le
    · rw [mixedAngle_neg_half, mixedAngle_neg_half, cos_pi_div_two, mul_zero]
  · simp [mixedAngle_three_halves]
  · rcases h.2.lt_or_eq with h0 | rfl
    · have hu : u - 2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
      rw [← sub_add_cancel u 2, mixedAngle_add_two, mixedAngle_add_two, cos_sub_pi, cos_sub_pi,
        neg_mul_neg]
      exact (mul_pos (cos_mixedAngle_pos ⟨zero_le_one, le_rfl⟩ hu)
        (cos_mixedAngle_pos hc hu)).le
    · rw [show (7 / 2 : ℝ) = 3 / 2 + 2 by norm_num, mixedAngle_add_two]
      simp [mixedAngle_three_halves, cos_sub_pi]

theorem eq_of_swept_eq_middle {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {r r' u u' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hu : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hu' : u' ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) (h : swept c (r, u) = swept c (r', u')) :
    r = r' ∧ u = u' := by
  wlog hle : u ≤ u' generalizing r r' u u'
  · obtain ⟨e, e'⟩ := this hr' hr hu' hu h.symm (le_of_not_ge hle)
    exact ⟨e.symm, e'.symm⟩
  have e₁ : r * cos (mixedAngle c u) = r' * cos (mixedAngle c u') := congrArg Prod.fst h
  have e₂ : r * sin (mixedAngle c u) + 4 * c * centreShift u =
      r' * sin (mixedAngle c u') + 4 * c * centreShift u' := congrArg Prod.snd h
  rcases hle.lt_or_eq with hlt | rfl
  · exfalso
    have hp := cos_mixedAngle_pos hc hu
    have hp' := cos_mixedAngle_pos hc hu'
    have ht : tan (mixedAngle c u') ≤ tan (mixedAngle c u) :=
      strictMonoOn_tan.monotoneOn (mixedAngle_mem_middle hc hu') (mixedAngle_mem_middle hc hu)
        (antitone_mixedAngle hc hle)
    have hs : ∀ a : ℝ, 0 < cos a → sin a = tan a * cos a := fun a ha => by
      rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ ha.ne']
    rw [hs _ hp, hs _ hp'] at e₂
    have key : r * cos (mixedAngle c u) * (tan (mixedAngle c u) - tan (mixedAngle c u')) +
        4 * c * (centreShift u - centreShift u') = 0 := by
      have : r' * (tan (mixedAngle c u') * cos (mixedAngle c u')) =
          r * cos (mixedAngle c u) * tan (mixedAngle c u') := by rw [e₁]; ring
      rw [this] at e₂
      linear_combination e₂
    have hX : 0 < r * cos (mixedAngle c u) := mul_pos hr hp
    have hd : 0 < centreShift u - centreShift u' :=
      sub_pos.2 (strictAntiOn_centreShift ⟨hu.1.le, hu.2.le⟩ ⟨hu'.1.le, hu'.2.le⟩ hlt)
    rcases hc.1.lt_or_eq with hc0 | rfl
    · nlinarith [mul_nonneg hX.le (sub_nonneg.2 ht), mul_pos hc0 hd]
    · have : tan (mixedAngle 0 u') < tan (mixedAngle 0 u) :=
        strictMonoOn_tan (mixedAngle_mem_middle ⟨le_rfl, zero_le_one⟩ hu')
          (mixedAngle_mem_middle ⟨le_rfl, zero_le_one⟩ hu)
          (by simp only [mixedAngle]; nlinarith [pi_pos])
      nlinarith [mul_pos hX (sub_pos.2 this)]
  · exact ⟨mul_right_cancel₀ (cos_mixedAngle_pos hc hu).ne' e₁, rfl⟩

theorem swept_add_two (c r u : ℝ) :
    swept c (r, u + 2) = (-(swept c (r, u)).1, -(swept c (r, u)).2 - 4 * c) := by
  simp only [swept, mixedAngle_add_two, cos_sub_pi, sin_sub_pi, centreShift_add_two]
  ext <;> ring

theorem centreShift_neg_half_nonneg : 0 ≤ centreShift (-(1 / 2)) := by
  have := strictAntiOn_centreShift ⟨le_rfl, by norm_num⟩ (show (0 : ℝ) ∈ Icc _ _ from
    ⟨by norm_num, by norm_num⟩) (by norm_num : (-(1 / 2) : ℝ) < 0)
  simp [centreShift] at this ⊢
  linarith

/-- **The mixed maps are injective** on a full turn. -/
theorem eq_of_swept_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {r r' u u' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hu : u ∈ Ico (-(1 / 2) : ℝ) (7 / 2)) (hu' : u' ∈ Ico (-(1 / 2) : ℝ) (7 / 2))
    (h : swept c (r, u) = swept c (r', u')) : r = r' ∧ u = u' := by
  -- the sign of the first coordinate decides the part of the turn
  have key : ∀ r u : ℝ, 0 < r → u ∈ Ico (-(1 / 2) : ℝ) (7 / 2) →
      (u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧ 0 < (swept c (r, u)).1) ∨
      (u - 2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧ (swept c (r, u)).1 < 0) ∨
      (u = -(1 / 2) ∧ (swept c (r, u)).1 = 0 ∧
        (swept c (r, u)).2 = r + 4 * c * centreShift (-(1 / 2))) ∨
      (u = 3 / 2 ∧ (swept c (r, u)).1 = 0 ∧
        (swept c (r, u)).2 = -r + 4 * c * (-centreShift (-(1 / 2)) - 1)) := by
    intro r u hr hu
    rcases lt_trichotomy u (3 / 2) with h' | rfl | h'
    · rcases hu.1.lt_or_eq with h0 | rfl
      · exact Or.inl ⟨⟨h0, h'⟩, mul_pos hr (cos_mixedAngle_pos hc ⟨h0, h'⟩)⟩
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)) <;>
          simp only [swept, mixedAngle_neg_half, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one]
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))
      · simp [swept, mixedAngle_three_halves]
      · have := centreShift_add_two (-(1 / 2))
        norm_num at this
        simp [swept, mixedAngle_three_halves, this]
    · have hu' : u - 2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := ⟨by linarith, by linarith [hu.2]⟩
      refine Or.inr (Or.inl ⟨hu', ?_⟩)
      have e := swept_add_two c r (u - 2)
      rw [sub_add_cancel] at e
      rw [e]
      exact neg_lt_zero.2 (mul_pos hr (cos_mixedAngle_pos hc hu'))
  have hA := centreShift_neg_half_nonneg
  have e₁ := congrArg Prod.fst h
  have e₂ := congrArg Prod.snd h
  rcases key r u hr hu with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs, hs'⟩ | ⟨ha, hs, hs'⟩ <;>
    rcases key r' u' hr' hu' with ⟨hb, ht⟩ | ⟨hb, ht⟩ | ⟨hb, ht, ht'⟩ | ⟨hb, ht, ht'⟩
  case inl.inl => exact eq_of_swept_eq_middle hc hr hr' ha hb h
  case inr.inl.inr.inl =>
    have e := swept_add_two c r (u - 2)
    have e' := swept_add_two c r' (u' - 2)
    rw [sub_add_cancel] at e e'
    rw [e, e'] at h
    obtain ⟨f, f'⟩ := eq_of_swept_eq_middle hc hr hr' ha hb
      (Prod.ext (neg_injective (congrArg Prod.fst h))
        (by simpa using congrArg Prod.snd h))
    exact ⟨f, by linarith⟩
  all_goals first
    | linarith
    | (subst ha hb; exact ⟨by linarith, rfl⟩)
    | (exfalso; nlinarith [hc.1])

theorem periodic_swept (c r : ℝ) : Function.Periodic (fun u => swept c (r, u)) 4 := fun u => by
  show swept c (r, u + 4) = swept c (r, u)
  rw [show u + 4 = u + 2 + 2 by ring, swept_add_two, swept_add_two]
  ext <;> ring

/-- The mixed maps separate the parameters up to whole turns. -/
theorem exists_of_swept_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {r r' u u' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : swept c (r, u) = swept c (r', u')) :
    r = r' ∧ ∃ k : ℤ, u' = u + k * 4 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hm : ∀ v : ℝ, toIcoMod h4 (-(1 / 2)) v ∈ Ico (-(1 / 2) : ℝ) (7 / 2) := fun v =>
    ⟨(toIcoMod_mem_Ico h4 _ v).1, (toIcoMod_mem_Ico h4 _ v).2.trans_eq (by norm_num)⟩
  have e : ∀ r v : ℝ, swept c (r, toIcoMod h4 (-(1 / 2)) v) = swept c (r, v) := fun r v => by
    rw [toIcoMod, zsmul_eq_mul]
    exact (periodic_swept c r).sub_int_mul_eq _
  obtain ⟨e₁, e₂⟩ := eq_of_swept_eq hc hr hr' (hm u) (hm u') (by rw [e, e, h])
  refine ⟨e₁, toIcoDiv h4 (-(1 / 2)) u' - toIcoDiv h4 (-(1 / 2)) u, ?_⟩
  rw [toIcoMod, toIcoMod, zsmul_eq_mul, zsmul_eq_mul] at e₂
  push_cast
  linarith

/-! ### The height on the bends -/

/-- The second coordinate of the belt at the distance `r`. -/
def beltHeight (r u : ℝ) : ℝ :=
  (swept 1 (r, u)).2

theorem hasDerivAt_beltHeight (r u : ℝ) :
    HasDerivAt (beltHeight r) (cos (bend u) * (r * deriv bend u - 4)) u := by
  have h := ((contDiff_bend.differentiable (by simp) u).hasDerivAt.sin.const_mul r).add
    ((hasDerivAt_centreShift u).const_mul (4 * 1))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  exact Eventually.of_forall fun v => by simp [beltHeight, swept, mixedAngle_one]

theorem cos_bend_pos {u : ℝ} (h : u ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) : 0 < cos (bend u) :=
  mixedAngle_one u ▸ cos_mixedAngle_pos ⟨zero_le_one, le_rfl⟩ h

theorem cos_bend_neg {u : ℝ} (h : u ∈ Ioo (3 / 2 : ℝ) (7 / 2)) : cos (bend u) < 0 := by
  rw [← sub_add_cancel u 2, bend_add_two, cos_sub_pi, neg_lt_zero]
  exact cos_bend_pos ⟨by linarith [h.1], by linarith [h.2]⟩

theorem mul_deriv_bend_sub_neg {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : r * deriv bend u - 4 < 0 := by
  nlinarith [deriv_bend_nonpos u]

theorem beltHeight_add_two (r u : ℝ) : beltHeight r (u + 2) = -beltHeight r u - 4 := by
  simp [beltHeight, swept_add_two]

theorem beltHeight_one (r : ℝ) : beltHeight r 1 = -4 := by
  simp [beltHeight, swept, mixedAngle_one, bend_left (u := 1) ⟨by norm_num, by norm_num⟩,
    centreShift_left (u := 1) ⟨by norm_num, by norm_num⟩]

theorem beltHeight_two (r : ℝ) : beltHeight r 2 = -4 := by
  simp [beltHeight, swept, mixedAngle_one, bend_right (u := 2) ⟨by norm_num, by norm_num⟩,
    centreShift_two]

/-- On the upper bend the belt is beyond its ends and no further than `8`. -/
theorem beltHeight_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {u : ℝ} (h : u ∈ Ioo (1 : ℝ) 2) :
    beltHeight r u ∈ Ioo (-8 : ℝ) (-4) := by
  have hc : Continuous (beltHeight r) :=
    continuous_iff_continuousAt.2 fun v => (hasDerivAt_beltHeight r v).continuousAt
  constructor
  · have h₁ := abs_le.1 (abs_sin_le_one (bend u))
    have h₂ := abs_le.1 (abs_centreShift_sub_le (a := 1) h.1.le)
    have h₃ := abs_le.1 (abs_centreShift_sub_le (b := 2) h.2.le)
    rw [centreShift_left (u := 1) ⟨by norm_num, by norm_num⟩] at h₂
    rw [centreShift_two] at h₃
    simp only [beltHeight, swept, mixedAngle_one]
    nlinarith [mul_nonneg hr.1 (by linarith [h₁.1] : 0 ≤ sin (bend u) + 1), hr.2]
  rcases le_or_gt u (3 / 2) with hu | hu
  · rw [← beltHeight_one r]
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 (3 / 2)) hc.continuousOn (fun v hv => ?_)
      ⟨le_rfl, by norm_num⟩ ⟨h.1.le, hu⟩ h.1
    rw [interior_Icc] at hv
    rw [(hasDerivAt_beltHeight r v).deriv]
    exact mul_neg_of_pos_of_neg (cos_bend_pos ⟨by linarith [hv.1], hv.2⟩)
      (mul_deriv_bend_sub_neg hr.1 v)
  · rw [← beltHeight_two r]
    refine strictMonoOn_of_deriv_pos (convex_Icc (3 / 2) 2) hc.continuousOn (fun v hv => ?_)
      ⟨hu.le, h.2.le⟩ ⟨by norm_num, le_rfl⟩ h.2
    rw [interior_Icc] at hv
    rw [(hasDerivAt_beltHeight r v).deriv]
    exact mul_pos_of_neg_of_neg (cos_bend_neg ⟨hv.1, by linarith [hv.2]⟩)
      (mul_deriv_bend_sub_neg hr.1 v)

theorem cos_bend_eq_zero_iff {u : ℝ} (h : u ∈ Icc (1 : ℝ) 2) :
    cos (bend u) = 0 ↔ u = 3 / 2 := by
  refine ⟨fun e => ?_, fun e => by rw [e, ← mixedAngle_one, mixedAngle_three_halves]; simp⟩
  rcases lt_trichotomy u (3 / 2) with h' | h' | h'
  · exact absurd e (cos_bend_pos ⟨by linarith [h.1], h'⟩).ne'
  · exact h'
  · exact absurd e (cos_bend_neg ⟨h', by linarith [h.2]⟩).ne

/-- The top of the upper bend is a nondegenerate minimum of the second coordinate. -/
theorem iteratedDeriv_two_beltHeight {r : ℝ} (hr : 0 ≤ r) :
    0 < iteratedDeriv 2 (beltHeight r) (3 / 2) := by
  have hd : deriv (beltHeight r) = fun v => cos (bend v) * (r * deriv bend v - 4) :=
    funext fun v => (hasDerivAt_beltHeight r v).deriv
  have hb : Differentiable ℝ (deriv bend) :=
    (contDiff_infty_iff_deriv.1 contDiff_bend).2.differentiable (by simp)
  have h : HasDerivAt (fun v => cos (bend v) * (r * deriv bend v - 4))
      (-sin (bend (3 / 2)) * deriv bend (3 / 2) * (r * deriv bend (3 / 2) - 4) +
        cos (bend (3 / 2)) * (r * deriv (deriv bend) (3 / 2))) (3 / 2) :=
    (contDiff_bend.differentiable (by simp) _).hasDerivAt.cos.mul
      (((hb _).hasDerivAt.const_mul r).sub_const 4)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, h.deriv]
  rw [← mixedAngle_one, mixedAngle_three_halves, cos_neg, sin_neg, cos_pi_div_two,
    sin_pi_div_two]
  simp only [neg_neg, one_mul, zero_mul, add_zero]
  exact mul_pos_of_neg_of_neg deriv_bend_three_halves (mul_deriv_bend_sub_neg hr _)

/-! ### The bent closure -/

/-- **The bent closure**: the point `(x, y)` of the square carried along the belt. -/
def stadium (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 1 / 2 - (swept 1 (1 - p.2.1, p.2.2)).1 / 2,
    1 / 2 - (swept 1 (1 - p.2.1, p.2.2)).2 / 16)

theorem stadium_left (x y : ℝ) {u : ℝ} (h : u ∈ Icc (-(1 / 4) : ℝ) (5 / 4)) :
    stadium (x, y, u) = (x, y / 2, 1 / 2 + u / 4) := by
  simp only [stadium, swept, mixedAngle_one, bend_left h, centreShift_left h, cos_zero, sin_zero,
    Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

theorem stadium_right (x y : ℝ) {u : ℝ} (h : u ∈ Icc (7 / 4 : ℝ) (13 / 4)) :
    stadium (x, y, u) = (x, 1 - y / 2, 3 / 4 - (u - 2) / 4) := by
  simp only [stadium, swept, mixedAngle_one, bend_right h, centreShift_right h, cos_neg, sin_neg,
    cos_pi, sin_pi, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

theorem bend_add_four (u : ℝ) : bend (u + 4) = bend u - 2 * π := by
  rw [show u + 4 = u + 2 + 2 by ring, bend_add_two, bend_add_two]
  ring

theorem stadium_add_four (x y u : ℝ) : stadium (x, y, u + 4) = stadium (x, y, u) := by
  simp only [stadium, swept, mixedAngle_one, bend_add_four, centreShift_add_four, cos_sub_two_pi,
    sin_sub_two_pi]

theorem contDiff_stadium : ContDiff ℝ ∞ stadium := by
  have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bend p.2.2 :=
    contDiff_bend.comp (contDiff_snd.comp contDiff_snd)
  have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => centreShift p.2.2 :=
    contDiff_centreShift.comp (contDiff_snd.comp contDiff_snd)
  have h₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 1 - p.2.1 :=
    contDiff_const.sub (contDiff_fst.comp contDiff_snd)
  unfold stadium swept
  simp only [mixedAngle_one]
  exact contDiff_fst.prodMk (((contDiff_const.sub ((h₃.mul h₁.cos).div_const 2))).prodMk
    (contDiff_const.sub (((h₃.mul h₁.sin).add (contDiff_const.mul h₂)).div_const 16)))

theorem stadium_apply (x y u : ℝ) :
    stadium (x, y, u) =
      (x, 1 / 2 - (1 - y) * cos (bend u) / 2, 1 / 2 - beltHeight (1 - y) u / 16) := by
  simp only [stadium, beltHeight, swept, mixedAngle_one]

theorem differentiable_stadium : Differentiable ℝ stadium :=
  contDiff_stadium.differentiable (by simp)

/-- The closure does not move the direction of the viewer. -/
theorem fderiv_stadium_front (p : ℝ × ℝ × ℝ) : fderiv ℝ stadium p (1, 0, 0) = (1, 0, 0) := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2.1, p.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have h := (differentiable_stadium (p.1, p.2.1, p.2.2)).hasFDerivAt.comp_hasDerivAt p.1 hl
  have h' : HasDerivAt (fun t : ℝ => stadium (t, p.2.1, p.2.2))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) p.1 := by
    simp only [stadium_apply]
    exact (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  exact h.unique h'

/-- The velocity of a point of the square carried along the belt. -/
theorem hasDerivAt_stadium (x y u : ℝ) :
    HasDerivAt (fun v => stadium (x, y, v)) (fderiv ℝ stadium (x, y, u) (0, 0, 1)) u :=
  have hl : HasDerivAt (fun v : ℝ => (x, y, v)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) u :=
    (hasDerivAt_const u x).prodMk ((hasDerivAt_const u y).prodMk (hasDerivAt_id u))
  have h := (differentiable_stadium (x, y, u)).hasFDerivAt
  h.comp_hasDerivAt_of_eq u hl rfl

end DefectTQFT.SurgeryHQFT.OpenBook
