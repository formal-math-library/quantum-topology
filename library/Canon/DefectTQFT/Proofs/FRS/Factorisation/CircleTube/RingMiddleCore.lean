/-
The middle leg of the drawing of the ring against the core.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMiddle
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArc
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArcHeight
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledCore
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.TargetPlaces

/-!
# The middle leg against the core

In the drawing the middle leg is the bent arc at a reparametrised abscissa and the line of `V'` is
the core at a reparametrised angle.  Before the middle turn the arc is under the core at the same
angle and the height of the core grows with the angle, so the middle leg starts below the core;
where the two are at one height they differ in place or in depth, in the order of the sketch.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.ringMiddle_below_core`: where the middle leg is below the core.
* `DefectTQFT.FRS.Horseshoe.ringMiddle_apart_core`: the two where their heights agree.
-/

open Set RibbonGraphB
open Real hiding smoothStep smoothStep_of_le smoothStep_of_ge monotone_smoothStep
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open CapPiece (apexHeight)

variable {ε R l : ℝ}

/-! ### The parameters -/

private theorem radius_le (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) :
    R ≤ ε / 256 ∧ 0 < ε ∧ 0 < l := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem coreTime_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coreTime ε s = -(25 * ε) + 5 / 2 * s + (π + 37 * ε - 5 / 2) * s ^ 2 := by
  rw [coreTime, stepClamp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩]

private theorem coreTime_le (hε : 0 < ε) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : s ≤ t) : coreTime ε s ≤ coreTime ε t :=
  (strictMonoOn_coreTime hε).monotoneOn hs ht h

/-- The angle of the core at some times. -/
private theorem coreTime_bounds (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (19 / 100 ≤ s → 47 / 100 ≤ coreTime ε s) ∧ (s ≤ 1 / 2 → coreTime ε s < π / 2) ∧
      (1 / 2 ≤ s → π / 3 ≤ coreTime ε s) ∧ (4 / 5 ≤ s → 239 / 100 ≤ coreTime ε s) ∧
      (s ≤ 4 / 5 → coreTime ε s ≤ π - 7 / 10) ∧ (s ≤ 5 / 6 → coreTime ε s ≤ π - 3 / 5) := by
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine le_trans ?_ (coreTime_le hε (s := 19 / 100) ⟨by norm_num, by norm_num⟩ hs h)
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith
  · refine (coreTime_le hε hs (t := 1 / 2) ⟨by norm_num, by norm_num⟩ h).trans_lt ?_
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith
  · refine le_trans ?_ (coreTime_le hε (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hs h)
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith
  · refine le_trans ?_ (coreTime_le hε (s := 4 / 5) ⟨by norm_num, by norm_num⟩ hs h)
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith
  · refine (coreTime_le hε hs (t := 4 / 5) ⟨by norm_num, by norm_num⟩ h).trans ?_
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith
  · refine (coreTime_le hε hs (t := 5 / 6) ⟨by norm_num, by norm_num⟩ h).trans ?_
    rw [coreTime_eq ⟨by norm_num, by norm_num⟩]
    linarith

private theorem smoothTransition_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    smoothTransition x = 1 / (1 + exp (x⁻¹ - (1 - x)⁻¹)) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [smoothTransition, expNegInvGlue, if_neg (by linarith [hx.1]), expNegInvGlue,
    if_neg (by linarith), show x⁻¹ - (1 - x)⁻¹ = -(1 - x)⁻¹ + x⁻¹ by ring, exp_add, exp_neg x⁻¹]
  field_simp

/-- Late in the middle leg the abscissa is beyond `-59 R / 100`. -/
private theorem middleTime_le_of_gt (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) {t : ℝ}
    (h : 61 / 95 < t) : middleTime ε R l t ≤ -(59 / 100 * R) := by
  have hs : (37 / 100 : ℝ) ≤ smoothStep (12 / 19) (131 / 200) t := by
    refine le_trans ?_ (monotone_smoothStep (by norm_num) h.le)
    rw [smoothStep, show ((61 / 95 : ℝ) - 12 / 19) / (131 / 200 - 12 / 19) = 40 / 89 by norm_num,
      smoothTransition_eq ⟨by norm_num, by norm_num⟩, le_div_iff₀ (by positivity)]
    have h0 := add_one_le_exp (-((40 / 89 : ℝ)⁻¹ - (1 - 40 / 89)⁻¹))
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at h0
    norm_num at h0 ⊢
    linarith
  have h1 : middleProfile 1 = -(1769 / 1000) := by
    rw [middleProfile_of_ge (by norm_num)]
    norm_num
  have hneg : (-(25 * ε) - R * middleProfile 1) * smoothStep (7 / 10) 1 t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by rw [h1]; linarith) (smoothStep_nonneg _ _ _)
  have hp : middleProfile t ≤ -(59 / 100) := by
    rw [middleProfile]
    linarith
  rw [middleTime, smoothStep_of_ge (show (0 : ℝ) < 17 / 100 by norm_num) (by linarith), sub_self,
    mul_zero, add_zero]
  linarith [mul_le_mul_of_nonneg_left hp hR.le]

/-- Early in the middle leg the abscissa is over its profile; everywhere it is at most `2 l`. -/
private theorem middleTime_bounds (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    middleTime ε R l t ≤ 2 * l ∧
      (t ≤ 12 / 19 → R * (4 / 5 - 29 / 10 * (t - 19 / 100)) ≤ middleTime ε R l t) := by
  have ha : apexHeight 0 = 148 / 625 := rfl
  refine ⟨((strictAnti_middleTime hR hRl hlε (ε := ε)).antitone ht.1).trans ?_, fun h => ?_⟩
  · rw [(middleTime_ends (ε := ε) (R := R) (l := l)).1, ha]
    nlinarith
  · have hnn : 0 ≤ (l * (2 - apexHeight 0) - R * middleProfile 0) *
        (1 - smoothStep 0 (17 / 100) t) := by
      refine mul_nonneg ?_ (sub_nonneg.2 (smoothStep_le_one _ _ _))
      rw [middleProfile_of_le (by norm_num), ha]
      nlinarith
    rw [middleTime, smoothStep_of_le (show (7 / 10 : ℝ) < 1 by norm_num) (by linarith), mul_zero,
      add_zero, middleProfile_of_le h]
    linarith

/-! ### The arc and the core -/

private theorem strictMonoOn_coreLevel (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) :
    StrictMonoOn (fun u => (corePulled ε R u).2.2) (Icc (-(25 * ε)) (π - 7 / 10)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu => ?_) fun u hu =>
    (corePulled_height hε hε1 hR hRε).1 u (interior_subset hu)
  exact (contDiffAt_corePulled hε hε1
    ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.snd.snd.continuousWithinAt

private theorem corePlace_lt (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u v : ℝ} (huv : u < v)
    (hu : u ∈ Ico (-(25 * ε)) (π - 7 / 20)) (hv : v ∈ Ioc (7 / 20) (π + 25 * ε)) :
    (corePulled ε R v).2.1 < (corePulled ε R u).2.1 := by
  have hπ := pi_gt_three
  obtain ⟨-, -, hanti, hneg⟩ := corePulled_place (R := R) hε hε1
  have hs : StrictAntiOn (fun u => (corePulled ε R u).2.1) (Icc (7 / 20) (π - 7 / 20)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => ?_)
      (by rwa [interior_Icc])
    exact (contDiffAt_corePulled hε hε1
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.snd.fst.continuousWithinAt
  have hlt : max u (7 / 20) < min v (π - 7 / 20) :=
    lt_min (max_lt huv hv.1) (max_lt hu.2 (by linarith))
  have hu' : max u (7 / 20) ∈ Icc (-(25 * ε)) (π + 25 * ε) :=
    ⟨hu.1.trans (le_max_left _ _), max_le (by linarith [hu.2]) (by linarith)⟩
  have hv' : min v (π - 7 / 20) ∈ Icc (-(25 * ε)) (π + 25 * ε) :=
    ⟨le_min (by linarith [hv.1]) (by linarith), (min_le_left _ _).trans hv.2⟩
  calc (corePulled ε R v).2.1 ≤ (corePulled ε R (min v (π - 7 / 20))).2.1 :=
        hanti hv' ⟨by linarith [hv.1], hv.2⟩ (min_le_left _ _)
    _ < (corePulled ε R (max u (7 / 20))).2.1 :=
        hs ⟨le_max_right _ _, max_le hu.2.le (by linarith)⟩
          ⟨le_min hv.1.le (by linarith), min_le_right _ _⟩ hlt
    _ ≤ (corePulled ε R u).2.1 :=
        hanti ⟨hu.1, by linarith [hu.2]⟩ hu' (le_max_left _ _)

/-- The depth of the core about the lower pole. -/
private theorem coreDepth_low (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (7 / 20)) :
    (corePulled ε R u).1 = 5 / 12 * u + 1 / 2 := by
  have hπ := pi_gt_three
  obtain ⟨-, hp⟩ := coreRise_of_nonneg hε hR hRε hu.1 (u := u)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    cubeDepth_of_nonneg (div_nonneg hp.le hε.le), mul_zero, add_zero, columnUndo_mk,
    (pole_cases.1 (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)).2]

private theorem arcPulled_level (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : |x| ≤ ε / 32) :
    (arcPulled ε R x).2.2 = columnLevel ε ((arcPlace R x).2.1 *
      cos (tubeTurn (π - (arcPlace R x).1)) + ε / 4 + archShift R (arcPlace R x).1) := by
  rw [arcPulled_formula hε hε1 hR hRε hx]
  rfl

private theorem coreLevel_eq (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (π - 7 / 10)) :
    (corePulled ε R u).2.2 = columnLevel ε (ε / 4 + riseShift R u) := by
  rw [(corePulled_height hε hε1 hR hRε).2.2.1 u ⟨hu.1, by linarith [hu.2]⟩, peakShift,
    smoothTransition.zero_of_nonpos (x := (u - (π - 7 / 10)) * (20 / 3)) (by linarith [hu.2]),
    mul_zero, mul_zero, sub_zero]

private theorem columnLevel_lt (hε : 0 < ε) {y z : ℝ} :
    columnLevel ε y < columnLevel ε z ↔ y < z := by
  simp only [columnLevel, add_lt_add_iff_right]
  exact div_lt_div_iff_of_pos_right (by positivity)

/-- Before the middle turn the arc is below the core at the same angle. -/
private theorem arc_lt_core (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : |x| ≤ ε / 32) (hu : (arcPlace R x).1 ≤ π - 6 / 5) :
    (arcPulled ε R x).2.2 < (corePulled ε R (arcPlace R x).1).2.2 := by
  rw [arcPulled_level hε hε1 hR hRε hx, coreLevel_eq hε hε1 hR hRε
    ⟨(arcPlace_fst_mem hR x).1, by linarith⟩, columnLevel_lt hε, tubeTurn_of_ge (by linarith),
    cos_zero, mul_one]
  linarith [neg_arcPlace_snd_pos hR x, (archShift_mem hR (arcPlace R x).1).2]

/-- In the first half of the middle turn it is not above it. -/
private theorem arc_le_core (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : |x| ≤ ε / 32) (hu : (arcPlace R x).1 ≤ π - 1) :
    (arcPulled ε R x).2.2 ≤ (corePulled ε R (arcPlace R x).1).2.2 := by
  rw [arcPulled_level hε hε1 hR hRε hx, coreLevel_eq hε hε1 hR hRε
    ⟨(arcPlace_fst_mem hR x).1, by linarith⟩, ← not_lt, columnLevel_lt hε, not_lt]
  have ht : tubeTurn (π - (arcPlace R x).1) ≤ π / 2 := by
    rw [tubeTurn, div_eq_mul_one_div π 2]
    exact mul_le_mul_of_nonneg_left ((smoothTransition.monotone (by linarith)).trans
      Real.smoothTransition_half.le) pi_pos.le
  have hc : 0 ≤ cos (tubeTurn (π - (arcPlace R x).1)) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [(tubeTurn_mem (π - (arcPlace R x).1)).1, pi_pos], ht⟩
  nlinarith [neg_arcPlace_snd_pos hR x, (archShift_mem hR (arcPlace R x).1).2]

/-- The angle where the middle leg turns right. -/
private theorem arcAngle_le (hR : 0 < R) {x : ℝ} (hx : 361 / 500 * R ≤ x) :
    (arcPlace R x).1 ≤ 9 / 20 := by
  refine (antitone_arcPlace_fst hR hx).trans ?_
  set y := 361 / 500 * R with hy
  have hy0 : 0 < y := by positivity
  have hlt : |Complex.arg ⟨y, bendHeight R y⟩| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy0)
  have hu := le_tan (arcPlace_fst_mem hR y).1 ((le_abs_self _).trans_lt hlt)
  refine hu.trans ?_
  rw [arcPlace, Complex.tan_arg, div_le_iff₀ hy0]
  show bendHeight R y ≤ _
  set T := FRS.bendCutoff (y / R) with hT
  obtain ⟨T0, -⟩ := FRS.bendCutoff_mem (y / R)
  have hT1 : T ≤ 356 / 1000 := by
    have e : y / R = 361 / 500 := by rw [hy]; field_simp
    rw [hT, FRS.bendCutoff, e, smoothTransition_eq ⟨by norm_num, by norm_num⟩,
      div_le_iff₀ (by positivity)]
    have h2 := quadratic_le_exp_of_nonneg
      (x := (((16 / 25 : ℝ) - (361 / 500) ^ 2) * (25 / 7))⁻¹ -
        (1 - ((16 / 25 : ℝ) - (361 / 500) ^ 2) * (25 / 7))⁻¹) (by norm_num)
    norm_num at h2 ⊢
    linarith
  rw [bendHeight, ← hT]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, sq_sqrt (sub_sq_mul_bendCutoff_pos hR y).le]
  have hm : T ^ 2 * (1 - 521284 / 1000000 * T) ≤
      (356 / 1000) ^ 2 * (1 - 521284 / 1000000 * (356 / 1000)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hT1) T0, mul_nonneg (sub_nonneg.2 hT1) (mul_nonneg T0 T0)]
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg R)]

private theorem arcAngle_lt (hR : 0 < R) {x : ℝ} (hx : -(59 / 100 * R) ≤ x) :
    (arcPlace R x).1 < π - 9 / 10 := by
  refine (antitone_arcPlace_fst hR hx).trans_lt ?_
  show (arcPlace R (-(59 / 100 * R))).1 < _
  rw [(arcPlace_middle hR (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)).1]
  dsimp only
  rw [show -(59 / 100 * R) / R = -(59 / 100) by field_simp, arccos_neg]
  refine sub_lt_sub_left ?_ π
  have h := one_sub_sq_div_two_le_cos (x := (9 / 10 : ℝ))
  rw [← arccos_cos (by norm_num : (0 : ℝ) ≤ 9 / 10) (by linarith [pi_gt_three])]
  exact arccos_lt_arccos (by norm_num) (by linarith) (cos_le_one _)

/-- The middle leg and the core on the common domain. -/
private theorem middleTime_domain (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : -(3 / 5 * R) ≤ middleTime ε R l t) : |middleTime ε R l t| ≤ ε / 32 :=
  abs_le.2 ⟨by linarith, by linarith [(middleTime_bounds hR hRl hlε ht).1]⟩

private theorem arc_le_of_le (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x₀ x u : ℝ} (h0 : -(3 / 5 * R) ≤ x₀) (h1 : x₀ ≤ ε / 32) (hx : x₀ ≤ x)
    (ha : (arcPlace R x₀).1 ≤ π - 1) (hu : (arcPlace R x₀).1 < u) (hu' : u ≤ π - 7 / 10) :
    (arcPulled ε R x).2.2 < (corePulled ε R u).2.2 := by
  have hm : StrictAntiOn (fun x => (arcPulled ε R x).2.2) (Ici (-(3 / 5 * R))) :=
    strictAntiOn_of_deriv_neg (convex_Ici _)
      (contDiff_arcPulled hε hR).continuous.snd.snd.continuousOn fun y hy =>
        (arcPulled_height hε hε1 hR hRε).1 y (mem_Ici.1 (interior_subset hy))
  refine (hm.antitoneOn h0 (h0.trans hx) hx).trans_lt ?_
  refine (arc_le_core hε hε1 hR hRε (abs_le.2 ⟨by linarith, h1⟩) ha).trans_lt ?_
  have := (arcPlace_fst_mem hR x₀).1
  exact strictMonoOn_coreLevel hε hε1 hR hRε ⟨by linarith, by linarith⟩
    ⟨by linarith, hu'⟩ hu

/-- **The middle leg starts below the core.** -/
theorem ringMiddle_below_core (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) :
    (∀ s ∈ Icc (1 / 5 : ℝ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1, ringColumnHeight 3 t < 147 / 25 →
      (ringPulled ε R l 3 t).2.2 < (ringPulled ε R l 1 s).2.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ringColumnHeight 3 t ≤ 14 →
      (ringPulled ε R l 3 t).2.2 < (ringPulled ε R l 1 (4 / 5)).2.2) ∧
    ∀ s ∈ Icc (1 / 2 : ℝ) (4 / 5), ∀ t ∈ Icc (0 : ℝ) 1, ringColumnHeight 3 t ≤ 33 / 5 →
      (ringPulled ε R l 3 t).2.2 < (ringPulled ε R l 1 s).2.2 := by
  obtain ⟨hRε, hε, -⟩ := radius_le hR hRl hlε
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hmid : ∀ c : ℝ, |c| ≤ 3 / 5 → (arcPlace R (c * R)).1 = arccos c := fun c hc => by
    rw [(arcPlace_middle hR (by rw [abs_mul, abs_of_pos hR]; nlinarith)).1]
    simp [hR.ne']
  have harc : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith)]
  refine ⟨fun s hs t ht h => ?_, fun t ht h => ?_, fun s hs t ht h => ?_⟩ <;>
    rw [(ringColumnHeight_values t).2.2.1] at h <;>
    have hlow := (middleTime_bounds hR hRl hlε ht).2 (by linarith) <;>
    show (arcPulled ε R (middleTime ε R l t)).2.2 < (corePulled ε R _).2.2
  · have ha := arcAngle_le hR (le_refl (361 / 500 * R))
    refine arc_le_of_le hε hε1 hR hRε (u := coreTime ε s) (x₀ := 361 / 500 * R) (by linarith)
      (by linarith) ?_ (by linarith) ?_ ?_
    · nlinarith
    · linarith [(coreTime_bounds hε hε1 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
        (by linarith [hs.1])]
    · exact (coreTime_bounds hε hε1 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2.2.1
        (by linarith [hs.2])
  · obtain ⟨-, -, -, h4, h5, -⟩ :=
      coreTime_bounds hε hε1 (s := 4 / 5) ⟨by norm_num, by norm_num⟩
    have ha : (arcPlace R (-(1 / 2) * R)).1 = π - π / 3 := by
      rw [hmid _ (by norm_num), arccos_neg, harc]
    refine arc_le_of_le hε hε1 hR hRε (x₀ := -(1 / 2) * R) (by linarith) (by linarith) ?_
      (by linarith) (by linarith [h4 le_rfl]) (h5 le_rfl)
    nlinarith
  · obtain ⟨-, -, h3, -, h5, -⟩ :=
      coreTime_bounds hε hε1 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ha : (arcPlace R (3 / 5 * R)).1 < π / 3 := by
      rw [hmid _ (by norm_num), ← harc]
      exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    refine arc_le_of_le hε hε1 hR hRε (x₀ := 3 / 5 * R) (by linarith) (by linarith) ?_
      (by linarith) (ha.trans_le (h3 hs.1)) (h5 hs.2)
    nlinarith

/-- The middle leg where the core has one height with it: its angle and its place. -/
private theorem middle_meet (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : (corePulled ε R (coreTime ε s)).2.2 = (arcPulled ε R (middleTime ε R l t)).2.2) :
    -(59 / 100 * R) < middleTime ε R l t ∧ |middleTime ε R l t| ≤ ε / 32 ∧
      (arcPlace R (middleTime ε R l t)).1 ∈ Ico 0 (π - 9 / 10) := by
  set x := middleTime ε R l t
  obtain ⟨hRε, hε, -⟩ := radius_le hR hRl hlε
  have hx : -(59 / 100 * R) < x := not_le.1 fun h =>
    ((arcPulled_side hε hε1 hR hRε).2.2.1 _ h _ ⟨(coreTime_mem hε hs).1, by linarith [(coreTime_mem hε hs).2]⟩).ne he
  have hxd := middleTime_domain hR hRl hlε ht (show -(3 / 5 * R) ≤ x by linarith)
  exact ⟨hx, hxd, (arcPlace_fst_mem hR x).1, arcAngle_lt hR hx.le⟩

/-- Below the lower pole the middle leg is in front of the core or to the left of it. -/
private theorem apart_below (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x u : ℝ} (hx : |x| ≤ ε / 32) (ha : (arcPlace R x).1 < π - 9 / 10)
    (hu : u ∈ Icc (-(25 * ε)) 0) (he : (corePulled ε R u).2.2 = (arcPulled ε R x).2.2) :
    (arcPulled ε R x).2.1 < (corePulled ε R u).2.1 ∨
      (corePulled ε R u).1 ≠ (arcPulled ε R x).1 := by
  have hπ := pi_gt_three
  obtain ⟨c1, -, -, -, c5, -⟩ := corePulled_depth hε hε1 hR hRε
  have ha0 := (arcPlace_fst_mem hR x).1
  rcases lt_or_ge (7 / 20) (arcPlace R x).1 with h7 | h7
  · refine Or.inl ?_
    rw [arcPulled_place hε hε1 hR hRε hx]
    exact corePlace_lt hε hε1 (by linarith [hu.2]) ⟨hu.1, by linarith [hu.2]⟩ ⟨h7, by linarith⟩
  refine Or.inr ?_
  have hd : (arcPulled ε R x).1 = 5 / 12 * (arcPlace R x).1 + 1 / 2 := by
    rw [(arcPulled_depth hε hε1 hR hRε hx).1 fun h => by linarith [h.1],
      coreDepth_low hε hε1 hR hRε ⟨ha0, h7⟩]
  rcases hu.2.eq_or_lt with h | h
  · rw [h, c5, hd]
    intro hh
    have hlt := arc_lt_core hε hε1 hR hRε hx (by linarith)
    rw [show (arcPlace R x).1 = 0 by linarith, ← h, ← he] at hlt
    exact lt_irrefl _ hlt
  · refine ne_of_lt (lt_of_lt_of_le (c1 u ⟨hu.1, h⟩ ?_) (by rw [hd]; linarith))
    rw [he, arcPulled_level hε hε1 hR hRε hx, columnLevel]
    obtain ⟨b1, b2⟩ := arcPlace_snd_mem hR hRε hx
    have hneg : (arcPlace R x).2.1 ≤ 0 := by linarith
    have hpos := zero_lt_level hR hRε ha0 (z := (arcPlace R x).2.1 *
        cos (tubeTurn (π - (arcPlace R x).1))) (by
      rw [abs_mul, abs_of_nonpos hneg]
      exact (mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)).trans (by linarith))
    linarith [div_pos hpos (show 0 < 50 * ε by positivity)]

/-- Between the poles the core is on one height with the arc to its right, or, where it is beyond
its angle, behind it in the middle turn. -/
private theorem apart_middle (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x u : ℝ} (hx : |x| ≤ ε / 32) (ha : (arcPlace R x).1 < π - 9 / 10)
    (hu : u ∈ Ioc 0 (π - 7 / 10)) (he : (corePulled ε R u).2.2 = (arcPulled ε R x).2.2) :
    (u < (arcPlace R x).1 ∧ (7 / 20 < (arcPlace R x).1 ∧
        (arcPulled ε R x).2.1 < (corePulled ε R u).2.1 ∨
      u < 7 / 20 ∧ (corePulled ε R u).1 ≠ (arcPulled ε R x).1)) ∨
    (π - 6 / 5 < u ∧ (corePulled ε R u).1 < (arcPulled ε R x).1) := by
  have hπ := pi_gt_three
  obtain ⟨-, -, c3, -, -, -⟩ := corePulled_depth hε hε1 hR hRε
  have ha0 := (arcPlace_fst_mem hR x).1
  rcases lt_or_ge u (arcPlace R x).1 with hlt | hge
  · refine Or.inl ⟨hlt, ?_⟩
    rcases lt_or_ge (7 / 20) (arcPlace R x).1 with h7 | h7
    · refine Or.inl ⟨h7, ?_⟩
      rw [arcPulled_place hε hε1 hR hRε hx]
      exact corePlace_lt hε hε1 hlt ⟨by linarith [hu.1], by linarith⟩ ⟨h7, by linarith⟩
    refine Or.inr ⟨by linarith, ?_⟩
    rw [(arcPulled_depth hε hε1 hR hRε hx).1 fun h => by linarith [h.1],
      coreDepth_low hε hε1 hR hRε ⟨hu.1.le, by linarith⟩,
      coreDepth_low hε hε1 hR hRε ⟨ha0, h7⟩]
    intro h
    linarith
  · have hT : (arcPlace R x).1 ∈ Ioo (π - 6 / 5) (π - 4 / 5) := by
      refine ⟨not_le.1 fun h => ?_, by linarith⟩
      refine ((arc_lt_core hε hε1 hR hRε hx h).trans_le ?_).ne he.symm
      exact (strictMonoOn_coreLevel hε hε1 hR hRε).monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hu.1], hu.2⟩ hge
    refine Or.inr ⟨by linarith [hT.1], ?_⟩
    rw [c3 u ⟨by linarith [hT.1], by linarith [hu.2]⟩]
    exact (arcPulled_depth hε hε1 hR hRε hx).2 hT

/-- Where the core turns over, the arc at its height is in front of it. -/
private theorem apart_top (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x u : ℝ} (hx : |x| ≤ ε / 32) (ha : (arcPlace R x).1 < π - 9 / 10)
    (hu : u ∈ Icc (239 / 100) (π - 3 / 5))
    (he : (corePulled ε R u).2.2 = (arcPulled ε R x).2.2) :
    (corePulled ε R u).1 < (arcPulled ε R x).1 := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  obtain ⟨-, -, c3, -, -, -⟩ := corePulled_depth hε hε1 hR hRε
  have ha0 := (arcPlace_fst_mem hR x).1
  have hT : (arcPlace R x).1 ∈ Ioo (π - 6 / 5) (π - 4 / 5) := by
    refine ⟨not_le.1 fun h => ?_, by linarith⟩
    have h1 := (arc_lt_core hε hε1 hR hRε hx h).trans_le
      ((strictMonoOn_coreLevel hε hε1 hR hRε).monotoneOn (b := π - 6 / 5)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h)
    refine (h1.trans ?_).ne he.symm
    rw [coreLevel_eq hε hε1 hR hRε ⟨by linarith, by linarith⟩,
      (corePulled_height hε hε1 hR hRε).2.2.1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      columnLevel_lt hε, peakShift]
    have hv0 : (u - (π - 7 / 10)) * smoothTransition ((u - (π - 7 / 10)) * (20 / 3)) ≤
        1 / 10 := by
      rcases le_or_gt (u - (π - 7 / 10)) 0 with h | h
      · linarith [mul_nonpos_of_nonpos_of_nonneg h
          (smoothTransition.nonneg ((u - (π - 7 / 10)) * (20 / 3)))]
      · exact (mul_le_of_le_one_right h.le (smoothTransition.le_one _)).trans (by linarith [hu.2])
    have hm : Monotone fun v => riseShift R v - R / 100 * v :=
      monotone_of_hasDerivAt_nonneg (f' := fun v => 8 * R * (2 / cosh (2 * v) ^ 2))
        (fun v => ((hasDerivAt_riseShift R v).sub ((hasDerivAt_id v).const_mul (R / 100)))
          |>.congr_deriv (by ring)) fun v => by positivity
    have h3 := hm (show π - 6 / 5 ≤ u by linarith [hu.1])
    nlinarith [mul_le_mul_of_nonneg_left hv0 hR.le, mul_pos hR
      (show 0 < u - (π - 6 / 5) - 1 / 5 by linarith [hu.1])]
  rw [c3 u ⟨by linarith [hu.1], hu.2⟩]
  exact (arcPulled_depth hε hε1 hR hRε hx).2 hT

/-- **The middle leg and the core at one height.** -/
theorem ringMiddle_apart_core (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : (ringPulled ε R l 1 s).2.2 = (ringPulled ε R l 3 t).2.2) :
    ((ringPulled ε R l 3 t).2.1 < (ringPulled ε R l 1 s).2.1 ∧ s ≤ 4 / 5 ∧
      (ringColumnHeight 1 s ≤ 37 / 5 ∨ 153 / 25 ≤ ringColumnHeight 3 t)) ∨
    ((ringPulled ε R l 1 s).1 ≠ (ringPulled ε R l 3 t).1 ∧
      (ringColumnHeight 1 s ≤ 37 / 5 ∨ (ringPulled ε R l 1 s).1 < (ringPulled ε R l 3 t).1 ∧
        43 / 5 ≤ ringColumnHeight 1 s)) ∨
    ((ringPulled ε R l 1 s).2.1 < (ringPulled ε R l 3 t).2.1 ∧ 5 / 6 ≤ s ∧
      ringColumnHeight 3 t ≤ 71 / 5) := by
  obtain ⟨hRε, hε, -⟩ := radius_le hR hRl hlε
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  obtain ⟨t1, t2, -, t4, t5, t6⟩ := coreTime_bounds hε hε1 hs
  have hu : coreTime ε s ∈ Icc (-(25 * ε)) (π + 25 * ε) :=
    ⟨(coreTime_mem hε hs).1, by linarith [(coreTime_mem hε hs).2]⟩
  rw [ringColumnHeight_one s, (ringColumnHeight_values t).2.2.1]
  change (corePulled ε R (coreTime ε s)).2.2 = (arcPulled ε R (middleTime ε R l t)).2.2 at he
  obtain ⟨hx59, hxd, ha⟩ := middle_meet hε1 hR hRl hlε hs ht he
  rw [show ringPulled ε R l 1 s = corePulled ε R (coreTime ε s) from rfl,
    show ringPulled ε R l 3 t = arcPulled ε R (middleTime ε R l t) from rfl]
  have hlowY : coreTime ε s < 47 / 100 → 19 - 125 / 4 * (s - 4 / 5) ^ 2 ≤ 37 / 5 := fun h => by
    have : s < 19 / 100 := not_le.1 fun h' => absurd (t1 h') (not_le.2 h)
    nlinarith [hs.1]
  rcases le_or_gt s (4 / 5) with h45 | h45
  · rcases le_or_gt (coreTime ε s) 0 with hu0 | hu0
    · have hY := hlowY (by linarith)
      rcases apart_below hε hε1 hR hRε hxd ha.2 ⟨hu.1, hu0⟩ he with h | h
      exacts [Or.inl ⟨h, h45, Or.inl hY⟩, Or.inr (Or.inl ⟨h, Or.inl hY⟩)]
    rcases apart_middle hε hε1 hR hRε hxd ha.2 ⟨hu0, t5 h45⟩ he with
      ⟨hlt, ⟨h7, h⟩ | ⟨h7, h⟩⟩ | ⟨h7, h⟩
    · refine Or.inl ⟨h, h45, or_iff_not_imp_right.2 fun h3 => hlowY ?_⟩
      have hlow := (middleTime_bounds hR hRl hlε ht).2 (by linarith)
      have hx : 361 / 500 * R ≤ middleTime ε R l t := le_trans (by nlinarith) hlow
      linarith [arcAngle_le hR hx]
    · exact Or.inr (Or.inl ⟨h, Or.inl (hlowY (by linarith))⟩)
    · refine Or.inr (Or.inl ⟨h.ne, Or.inr ⟨h, ?_⟩⟩)
      have h12 : 1 / 2 < s := not_le.1 fun hh => by linarith [t2 hh]
      nlinarith
  · have hu4 := t4 h45.le
    rcases le_or_gt (5 / 6) s with h56 | h56
    · refine Or.inr (Or.inr ⟨?_, h56, not_lt.1 fun h => hx59.not_ge ?_⟩)
      · rw [arcPulled_place hε hε1 hR hRε hxd]
        exact corePlace_lt hε hε1 (by linarith [ha.2]) ⟨by linarith [ha.1], by linarith [ha.2]⟩
          ⟨by linarith, hu.2⟩
      · exact middleTime_le_of_gt hR hRl hlε (by linarith)
    have h := apart_top hε hε1 hR hRε hxd ha.2 ⟨hu4, t6 h56.le⟩ he
    refine Or.inr (Or.inl ⟨h.ne, Or.inr ⟨h, ?_⟩⟩)
    nlinarith

end DefectTQFT.FRS.Horseshoe

end
