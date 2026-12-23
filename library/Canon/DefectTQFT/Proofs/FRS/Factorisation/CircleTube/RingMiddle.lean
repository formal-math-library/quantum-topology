/-
The middle leg of the drawing of the ring.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCurves
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArcFraming
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target

/-!
# The middle leg of the drawing

The middle leg runs from the lower vertex along the bent arc to the top at the left.  Its abscissa
falls, so its place never moves to the right; its height turns between the middle turn of the arc
and the angle at which the place comes to the left top.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.ringMiddle_curve`, `DefectTQFT.FRS.Horseshoe.ringMiddle_ends`,
  `DefectTQFT.FRS.Horseshoe.ringMiddle_mem`, `DefectTQFT.FRS.Horseshoe.ringMiddle_zone`,
  `DefectTQFT.FRS.Horseshoe.ringMiddle_turn`: the middle leg is that of a picture of the ring.
-/

open Set RibbonGraphB Filter
open Real hiding smoothStep contDiff_smoothStep smoothStep_of_le smoothStep_of_ge
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open CapPiece (apexHeight)

variable {ε R l : ℝ}

theorem contDiff_middleTime : ContDiff ℝ ∞ (middleTime ε R l) := by
  have hp : ContDiff ℝ ∞ middleProfile :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      (contDiff_const.mul (contDiff_smoothStep _ _))
  exact ((contDiff_const.mul hp).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)))).add
      (contDiff_const.mul (contDiff_smoothStep _ _))

/-- The ends of the abscissa. -/
theorem middleTime_ends :
    middleTime ε R l 0 = l * (2 - apexHeight 0) ∧ middleTime ε R l 1 = -(25 * ε) := by
  simp only [middleTime]
  rw [smoothStep_of_le (show (0 : ℝ) < 17 / 100 by norm_num) (le_refl _),
    smoothStep_of_le (show (7 / 10 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 7 / 10 by norm_num),
    smoothStep_of_ge (show (0 : ℝ) < 17 / 100 by norm_num) (show (17 / 100 : ℝ) ≤ 1 by norm_num),
    smoothStep_of_ge (show (7 / 10 : ℝ) < 1 by norm_num) (le_refl _)]
  constructor <;> ring

/-- In between the abscissa is the profile times the radius. -/
theorem middleTime_middle {s : ℝ} (hs : s ∈ Icc (17 / 100) (7 / 10)) :
    middleTime ε R l s = R * middleProfile s := by
  simp only [middleTime]
  rw [smoothStep_of_ge (show (0 : ℝ) < 17 / 100 by norm_num) hs.1,
    smoothStep_of_le (show (7 / 10 : ℝ) < 1 by norm_num) hs.2]
  ring

/-- The profile after its step and before it. -/
theorem middleProfile_of_le {s : ℝ} (hs : s ≤ 12 / 19) :
    middleProfile s = 4 / 5 - 29 / 10 * (s - 19 / 100) := by
  rw [middleProfile, smoothStep_of_le (show (12 / 19 : ℝ) < 131 / 200 by norm_num) hs]
  ring

theorem middleProfile_of_ge {s : ℝ} (hs : 131 / 200 ≤ s) :
    middleProfile s = 29 / 50 - 29 / 10 * (s - 19 / 100) := by
  rw [middleProfile, smoothStep_of_ge (show (12 / 19 : ℝ) < 131 / 200 by norm_num) hs]
  ring

section
variable (hε : 0 < ε) (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64)
include hε hR hRl hlε

omit hε hR hRl in
/-- The abscissa starts inside the tube of radius `ε / 32`. -/
theorem middleTime_zero_lt (hl : 0 < l) : middleTime ε R l 0 < ε / 32 := by
  rw [(middleTime_ends (ε := ε) (R := R) (l := l)).1]
  have : (2 : ℝ) - apexHeight 0 < 2 := by norm_num [apexHeight]
  nlinarith

omit hε in
/-- The abscissa falls. -/
theorem exists_hasDerivAt_middleTime (s : ℝ) :
    ∃ d ≤ -(29 / 10 * R), HasDerivAt (middleTime ε R l) d s := by
  have hS : ∀ a b : ℝ, HasDerivAt (smoothStep a b) (deriv (smoothStep a b) s) s := fun a b =>
    ((contDiff_smoothStep a b).differentiable (by simp) s).hasDerivAt
  have hp : HasDerivAt middleProfile
      (-(29 / 10) - 11 / 50 * deriv (smoothStep (12 / 19) (131 / 200)) s) s :=
    (((((hasDerivAt_id s).sub_const (19 / 100)).const_mul (29 / 10)).const_sub (4 / 5)).sub
      ((hS (12 / 19) (131 / 200)).const_mul (11 / 50))).congr_deriv (by ring)
  refine ⟨_, ?_, ((hp.const_mul R).add (((hS 0 (17 / 100)).const_sub 1).const_mul
    (l * (2 - apexHeight 0) - R * middleProfile 0))).add
      ((hS (7 / 10) 1).const_mul (-(25 * ε) - R * middleProfile 1))⟩
  have d1 := deriv_smoothStep_nonneg (show (12 / 19 : ℝ) < 131 / 200 by norm_num) s
  have d2 := deriv_smoothStep_nonneg (show (0 : ℝ) < 17 / 100 by norm_num) s
  have d3 := deriv_smoothStep_nonneg (show (7 / 10 : ℝ) < 1 by norm_num) s
  have c1 : 0 ≤ l * (2 - apexHeight 0) - R * middleProfile 0 := by
    rw [middleProfile_of_le (by norm_num)]
    norm_num [apexHeight]
    linarith
  have c2 : -(25 * ε) - R * middleProfile 1 ≤ 0 := by
    rw [middleProfile_of_ge (by norm_num)]
    linarith
  nlinarith [mul_nonneg c1 d2, mul_nonpos_of_nonpos_of_nonneg c2 d3, mul_nonneg hR.le d1]

omit hε in
theorem strictAnti_middleTime : StrictAnti (middleTime ε R l) := strictAnti_of_deriv_neg fun s => by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_middleTime hR hRl hlε s
  rw [h.deriv]
  linarith

/-- The velocity of the middle leg is a negative multiple of that of the arc. -/
theorem deriv_middle (s : ℝ) : ∃ d < 0, deriv (ringPulled ε R l 3) s = d • deriv (arcPulled ε R)
    (middleTime ε R l s) ∧
    (∀ p : ℝ, HasDerivAt (fun x => (arcPulled ε R x).2.1) p (middleTime ε R l s) →
      deriv (fun t => (ringPulled ε R l 3 t).2.1) s = d * p) ∧
    deriv (fun t => (ringPulled ε R l 3 t).2.2) s = d * deriv (fun x => (arcPulled ε R x).2.2)
        (middleTime ε R l s) := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_middleTime hR hRl hlε s
  have hA := ((contDiff_arcPulled (R := R) hε hR).differentiable (by simp)
      (middleTime ε R l s)).hasDerivAt
  set A := deriv (arcPulled ε R) (middleTime ε R l s)
  have hcomp : HasDerivAt (ringPulled ε R l 3) (d • A) s := hA.scomp s h
  have hz : HasDerivAt (fun x => (arcPulled ε R x).2.2) A.2.2 (middleTime ε R l s) := hA.snd.snd
  have hy : HasDerivAt (fun x => (arcPulled ε R x).2.1) A.2.1 (middleTime ε R l s) := hA.snd.fst
  refine ⟨d, by linarith, hcomp.deriv, fun p hp => ?_, ?_⟩
  · rw [hp.unique hy]
    exact HasDerivAt.deriv (hcomp.snd.fst : HasDerivAt (fun t => (ringPulled ε R l 3 t).2.1)
        (d • A).2.1 s)
  · rw [hz.deriv]
    exact HasDerivAt.deriv (hcomp.snd.snd : HasDerivAt (fun t => (ringPulled ε R l 3 t).2.2)
        (d • A).2.2 s)

/-- The height grows where that of the arc falls. -/
theorem deriv_middle_height_pos {s : ℝ}
    (h : deriv (fun x => (arcPulled ε R x).2.2) (middleTime ε R l s) < 0) :
    0 < deriv (fun t => (ringPulled ε R l 3 t).2.2) s := by
  obtain ⟨d, hd, -, -, e⟩ := deriv_middle hε hR hRl hlε s
  rw [e]
  exact mul_pos_of_neg_of_neg hd h

end

/-! ### The place and the depth of the arc -/

variable (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64)
include hε hε1 hR hRl hlε

omit hε hε1 hR in
private theorem radius_le (hl : 0 < l) : R ≤ ε / 256 := by linarith

omit hRl hlε in
/-- The place of the arc is that of the core at the same angle, up to the start of the arc. -/
theorem arcPulled_place' (hRε : R ≤ ε / 256) {x : ℝ} (hx : x ≤ ε / 32) :
    (arcPulled ε R x).2.1 = (corePulled ε R (arcPlace R x).1).2.1 := by
  rcases le_or_gt (-(ε / 32)) x with h | h
  · exact arcPulled_place hε hε1 hR hRε (abs_le.2 ⟨h, hx⟩)
  · have hx' : x ≤ -(4 / 5 * R) := by linarith
    rw [(arcPulled_line hε hε1 hR hRε).2 x hx', (arcPlace_of_ge hR hx').1,
      (corePulled_place hε hε1).2.1 π ⟨by linarith, by linarith⟩]

omit hRl hlε hε hε1 in
/-- Off the axis strictly between the two lines. -/
theorem arcPlace_fst_pos {x : ℝ} (hx : |x| < 4 / 5 * R) : (arcPlace R x).1 ∈ Ioo 0 π := by
  have hT : FRS.bendCutoff (x / R) ≠ 0 := by
    refine (smoothTransition.pos_of_pos (mul_pos (sub_pos.2 ?_) (by norm_num))).ne'
    have h : |x / R| < 4 / 5 := by rwa [abs_div, abs_of_pos hR, div_lt_iff₀ hR]
    nlinarith [sq_abs (x / R), abs_nonneg (x / R)]
  have hb : bendHeight R x ≠ 0 :=
    mul_ne_zero hT (sqrt_ne_zero'.2 (sub_sq_mul_bendCutoff_pos hR x))
  rw [← (arcPlace_coords R x).2] at hb
  have hs := right_ne_zero_of_mul hb
  have hu := arcPlace_fst_mem hR x
  exact ⟨hu.1.lt_of_ne fun h => hs (by rw [← h, sin_zero]),
    hu.2.lt_of_ne fun h => hs (by rw [h, sin_pi])⟩

omit hRl hlε hε hε1 in
/-- Beside the lower line the angle is small. -/
theorem arcPlace_fst_lt {x : ℝ} (hx : 37 / 50 * R ≤ x) : (arcPlace R x).1 < 3 / 5 := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 37 / 50 * R).trans_le hx
  rcases le_or_gt (4 / 5 * R) x with h | h
  · rw [(arcPlace_of_le hR h).1]
    norm_num
  have hT : FRS.bendCutoff (x / R) ≤ 7 / 20 := by
    refine (smoothTransition.monotone (b := 1 / 3) ?_).trans ?_
    · have : 37 / 50 ≤ x / R := (le_div_iff₀ hR).2 (by linarith)
      nlinarith
    · have he : (2 : ℝ) * exp (-(1 / 3 : ℝ)⁻¹) ≤ exp (-(1 - 1 / 3 : ℝ)⁻¹) := by
        rw [show -(1 - 1 / 3 : ℝ)⁻¹ = -(1 / 3 : ℝ)⁻¹ + 3 / 2 by norm_num, exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (3 / 2 : ℝ)]) (exp_pos _).le
      rw [smoothTransition, expNegInvGlue, if_neg (by norm_num), expNegInvGlue,
        if_neg (by norm_num), div_le_iff₀ (by positivity)]
      linarith [exp_pos (-(1 / 3 : ℝ)⁻¹)]
  have hu := arcPlace_fst_mem hR x
  obtain ⟨hc, hs⟩ := arcPlace_coords R x
  by_contra hcon
  have h1 : sin (3 / 5) ≤ sin (arcPlace R x).1 := by
    have hu2 : (arcPlace R x).1 ≤ π / 2 := (le_abs_self _).trans
      (Complex.abs_arg_le_pi_div_two_iff.2 (show (0 : ℝ) ≤ x from hx0.le))
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu2 (not_lt.1 hcon)
  have h2 := (abs_le.1 (sin_bound (x := (3 / 5 : ℝ)) (by norm_num))).1
  norm_num at h2
  have h3 : bendHeight R x ≤ 7 / 20 * R := by
    have hq : √(R ^ 2 - x ^ 2 * FRS.bendCutoff (x / R)) ≤ R := by
      rw [sqrt_le_left hR.le]
      nlinarith [mul_nonneg (sq_nonneg x) (FRS.bendCutoff_mem (x / R)).1]
    exact mul_le_mul hT hq (sqrt_nonneg _) (by norm_num)
  have h4 : x ≤ -(arcPlace R x).2.1 := by
    nlinarith [cos_le_one (arcPlace R x).1, neg_arcPlace_snd_pos hR x]
  nlinarith

omit hR hRl hlε in
theorem core_place_le {u : ℝ} (hu : u ∈ Icc 0 π) :
    (corePulled ε R u).2.1 ∈ Icc (1 / 4) (3 / 4) := by
  obtain ⟨h1, h2, h3, -⟩ := corePulled_place (R := R) hε hε1
  have hm : ∀ v ∈ Icc (0 : ℝ) π, v ∈ Icc (-(25 * ε)) (π + 25 * ε) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨?_, ?_⟩
  · rw [← h2 π ⟨by linarith, by linarith⟩]
    exact h3 (hm u hu) (hm π ⟨pi_pos.le, le_rfl⟩) hu.2
  · rw [← h1 0 ⟨by linarith, by norm_num⟩]
    exact h3 (hm 0 ⟨le_rfl, pi_pos.le⟩) (hm u hu) hu.1

/-! ### The middle leg -/

/-- It stays in the column and above its start. -/
theorem ringMiddle_mem : ∀ s ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 3 s).2.1 ≤ 3 / 4 ∧
    ringBoxLevel ε l 0 1 ≤ (ringPulled ε R l 3 s).2.2 ∧ (0 < s → ringBoxLevel ε l 0 1 <
        (ringPulled ε R l 3 s).2.2) ∧
      (columnLevel ε (ε / 4 + 12 * R) ≤ (ringPulled ε R l 3 s).2.2 →
        (ringPulled ε R l 3 s).2.1 = 1 / 4 ∧ 23 / 2 ≤ ringColumnHeight 3 s) := by
  have hl : 0 < l := by linarith
  have hRε := radius_le hRl hlε hl
  have hπ := pi_gt_three
  have hX := strictAnti_middleTime hR hRl hlε
  have h0 := middleTime_zero_lt (R := R) hlε hl
  obtain ⟨e0, -⟩ := middleTime_ends (ε := ε) (R := R) (l := l)
  have hx0 : 4 / 5 * R ≤ middleTime ε R l 0 := by
    rw [e0]
    norm_num [apexHeight]
    linarith
  have hZ : (arcPulled ε R (middleTime ε R l 0)).2.2 = ringBoxLevel ε l 0 1 := by
    rw [(arcPulled_line hε hε1 hR hRε).1 (middleTime ε R l 0) ⟨hx0, by linarith⟩, e0]
    simp [ringBoxLevel, windowBoxLevel, apexCorner, CapPiece.place, apexHeight]
    ring_nf
  intro s hs
  have hxs : middleTime ε R l s ≤ middleTime ε R l 0 := hX.antitone hs.1
  have e : ringPulled ε R l 3 s = arcPulled ε R (middleTime ε R l s) := rfl
  have hplace : (ringPulled ε R l 3 s).2.1 ≤ 3 / 4 := by
    rw [e, arcPulled_place' hε hε1 hR hRε (by linarith)]
    exact (core_place_le hε hε1 (arcPlace_fst_mem hR _)).2
  have hlow : 0 < s → ringBoxLevel ε l 0 1 < (ringPulled ε R l 3 s).2.2 := fun hs0 => by
    rw [← hZ, e]
    rcases le_or_gt (-(3 / 5 * R)) (middleTime ε R l s) with h | h
    · refine strictAntiOn_of_deriv_neg (f := fun x => (arcPulled ε R x).2.2) (convex_Icc _ _) ?_
        (fun x hx => ?_)
        (a := middleTime ε R l s) ⟨h, hxs⟩ (b := middleTime ε R l 0) ⟨by linarith, le_rfl⟩ (hX hs0)
      · exact ((contDiff_arcPulled hε hR).snd.snd).continuous.continuousOn
      · rw [interior_Icc] at hx
        exact (arcPulled_height hε hε1 hR hRε).1 x hx.1.le
    · refine lt_of_le_of_lt ?_ ((arcPulled_side hε hε1 hR hRε).2.2.1 (middleTime ε R l s)
          (by linarith) (π / 2)
        ⟨by linarith, by linarith⟩)
      rw [(arcPulled_line hε hε1 hR hRε).1 (middleTime ε R l 0) ⟨hx0, by linarith⟩,
        corePulled_axis hε hε1 hR hRε ⟨by linarith, by linarith⟩]
      simp only [columnUndo_mk, columnLevel]
      gcongr ?_ / _ + _
      have h1 := (abs_le.1 (abs_peakShift_sub_le hR (u := π / 2) (by linarith))).1
      have h2 := riseShift_nonneg hR (u := π / 2) (by linarith)
      linarith
  refine ⟨hplace, ?_, hlow, fun hM => ?_⟩
  · rcases hs.1.eq_or_lt with h | h
    · rw [← hZ, e, ← h]
    · exact (hlow h).le
  · have hlt : middleTime ε R l s < -(4 / 5 * R) := by
      refine ((arcPulled_side hε hε1 hR hRε).2.2.2 (middleTime ε R l s) (by linarith)).resolve_right
          fun hle => ?_
      rw [e] at hM
      have h2 := hM.trans hle
      simp only [columnLevel, add_le_add_iff_right] at h2
      rw [div_le_div_iff_of_pos_right (by positivity)] at h2
      linarith
    refine ⟨by rw [e, (arcPulled_line hε hε1 hR hRε).2 _ hlt.le], ?_⟩
    have h5 : 1 / 2 ≤ s := le_of_not_gt fun h => by
      have h1 := hX.antitone h.le
      rw [middleTime_middle ⟨by norm_num, by norm_num⟩, middleProfile_of_le (by norm_num)] at h1
      linarith
    rw [ringColumnHeight, if_neg (by decide)]
    norm_num [ringStart, ringIndex, RingRibbon.levels]
    linarith

/-- It is straight up to the turn of the arc, then in front or at the left. -/
theorem ringMiddle_zone : ∀ s ∈ Icc (0 : ℝ) 1,
    ((ringPulled ε R l 3 s).2.1 = 3 / 4 ∧ ringColumnHeight 3 s ≤ 147 / 25) ∨ 1 / 2 <
        (ringPulled ε R l 3 s).1 ∨
      ((ringPulled ε R l 3 s).2.1 < columnAcross (π - 1 / 10) ∧ 6 ≤ ringColumnHeight 3 s) := by
  have hl : 0 < l := by linarith
  have hRε := radius_le hRl hlε hl
  have hπ := pi_gt_three
  have hX := strictAnti_middleTime hR hRl hlε
  have h0 := middleTime_zero_lt (R := R) hlε hl
  intro s hs
  have hxs : middleTime ε R l s ≤ middleTime ε R l 0 := hX.antitone hs.1
  have e : ringPulled ε R l 3 s = arcPulled ε R (middleTime ε R l s) := rfl
  have hH : ringColumnHeight 3 s = 2 + 19 * s := by
    rw [ringColumnHeight, if_neg (by decide)]
    norm_num [ringStart, ringIndex, RingRibbon.levels]
  have hu := arcPlace_fst_mem hR (middleTime ε R l s)
  have hfront : (arcPlace R (middleTime ε R l s)).1 ∈ Ioo 0 (3 / 5) → 1 / 2 <
      (ringPulled ε R l 3 s).1 := fun h => by
    have habs : |middleTime ε R l s| ≤ ε / 32 := by
      refine abs_le.2 ⟨le_of_not_gt fun hlt => ?_, by linarith⟩
      rw [(arcPlace_of_ge hR (show middleTime ε R l s ≤ -(4 / 5 * R) by linarith)).1] at h
      linarith [h.2]
    rw [e, (arcPulled_depth hε hε1 hR hRε habs).1 fun hm => by linarith [hm.1, h.2]]
    exact (corePulled_depth hε hε1 hR hRε).2.1 _ h
  rcases lt_or_ge s (4 / 19) with h | h
  · have hx : 37 / 50 * R ≤ middleTime ε R l s := by
      refine le_trans ?_ (hX.antitone h.le)
      rw [middleTime_middle ⟨by norm_num, by norm_num⟩, middleProfile_of_le (by norm_num)]
      linarith
    rcases lt_or_ge (middleTime ε R l s) (4 / 5 * R) with h1 | h1
    · exact .inr (.inl (hfront ⟨(arcPlace_fst_pos hR (abs_lt.2 ⟨by linarith, h1⟩)).1,
        arcPlace_fst_lt hR hx⟩))
    · refine .inl ⟨by rw [e, (arcPulled_line hε hε1 hR hRε).1 _ ⟨h1, by linarith⟩], ?_⟩
      rw [hH]
      by_contra hcon
      have h2 := hX.antitone (show (51 / 250 : ℝ) ≤ s by linarith)
      rw [middleTime_middle (s := 51 / 250) ⟨by norm_num, by norm_num⟩,
        middleProfile_of_le (by norm_num)] at h2
      linarith
  · rcases lt_or_ge (arcPlace R (middleTime ε R l s)).1 (3 / 5) with h1 | h1
    · refine .inr (.inl (hfront ⟨(arcPlace_fst_pos hR (abs_lt.2 ⟨?_, ?_⟩)).1, h1⟩))
      · by_contra hn
        rw [(arcPlace_of_ge hR (not_lt.1 hn)).1] at h1
        linarith
      · refine lt_of_le_of_lt (hX.antitone h) ?_
        rw [middleTime_middle ⟨by norm_num, by norm_num⟩, middleProfile_of_le (by norm_num)]
        linarith
    · refine .inr (.inr ⟨?_, by linarith [hH]⟩)
      rw [e, arcPulled_place' hε hε1 hR hRε (by linarith)]
      obtain ⟨-, -, hanti, -⟩ := corePulled_place (R := R) hε hε1
      refine (hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ h1
        ).trans_lt ?_
      dsimp only
      rw [(corePulled_across hε hε1).1 ⟨by norm_num, by linarith⟩,
        (pole_cases.2 (le_abs_self _)).1]
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (f := columnAcross) (fun y hy => ?_)
        (fun y hy => ?_) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      · obtain ⟨d, -, hd⟩ :=
          exists_hasDerivAt_columnAcross (x := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact hd.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hy
        obtain ⟨d, hd0, hd⟩ :=
          exists_hasDerivAt_columnAcross (x := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rwa [hd.deriv]

/-- It never moves to the right and has one turn, where it moves to the left. -/
theorem ringMiddle_turn : AntitoneOn (fun t => (ringPulled ε R l 3 t).2.1) (Icc 0 1) ∧
    ∃ a e : ℝ, 12 / 19 < a ∧ a < e ∧ e < 13 / 19 ∧
      (∀ s ∈ Icc 0 a, 0 < deriv (fun t => (ringPulled ε R l 3 t).2.2) s) ∧
      (∀ s ∈ Icc a e, deriv (fun t => (ringPulled ε R l 3 t).2.1) s < 0 ∨
        0 < deriv (fun t => (ringPulled ε R l 3 t).2.2) s) ∧
      StrictAntiOn (fun t => (ringPulled ε R l 3 t).2.1) (Icc a e) ∧
      ∀ s ∈ Icc e 1, 0 < deriv (fun t => (ringPulled ε R l 3 t).2.2) s := by
  have hl : 0 < l := by linarith
  have hRε := radius_le hRl hlε hl
  have hπ := pi_gt_three
  have hX := strictAnti_middleTime hR hRl hlε
  have h0 := middleTime_zero_lt (R := R) hlε hl
  obtain ⟨hz1, hz2⟩ := arcPulled_height hε hε1 hR hRε
  have hXc : Continuous (middleTime ε R l) := contDiff_middleTime.continuous
  have hU : Continuous fun s => (arcPlace R (middleTime ε R l s)).1 :=
    (contDiff_arcPlace hR).continuous.fst.comp hXc
  have hUm : Monotone fun s => (arcPlace R (middleTime ε R l s)).1 :=
    (antitone_arcPlace_fst hR).comp hX.antitone
  have hle : ∀ s, 0 ≤ s → middleTime ε R l s ≤ ε / 32 := fun s hs => (hX.antitone hs).trans h0.le
  obtain ⟨a, ha, hXa⟩ := intermediate_value_Ioo' (show (12 / 19 : ℝ) ≤ 131 / 200 by norm_num)
    hXc.continuousOn (show -(3 / 5 * R) ∈ Ioo (middleTime ε R l (131 / 200))
        (middleTime ε R l (12 / 19)) by
      rw [middleTime_middle ⟨by norm_num, by norm_num⟩,
        middleTime_middle ⟨by norm_num, by norm_num⟩, middleProfile_of_ge le_rfl,
        middleProfile_of_le le_rfl]
      constructor <;> linarith)
  have hUa : (arcPlace R (middleTime ε R l a)).1 < π - 7 / 20 := by
    rw [hXa]
    linarith [seven_tenths_lt hR (x := -(3 / 5 * R)) le_rfl]
  have hUb : (arcPlace R (middleTime ε R l (13 / 19))).1 = π := by
    rw [(arcPlace_of_ge hR (x := middleTime ε R l (13 / 19)) ?_).1]
    rw [middleTime_middle ⟨by norm_num, by norm_num⟩, middleProfile_of_ge (by norm_num)]
    linarith
  obtain ⟨e, he, hUe⟩ := intermediate_value_Ioo (show a ≤ 13 / 19 by linarith [ha.2])
    hU.continuousOn (show π - 7 / 20 ∈ Ioo (arcPlace R (middleTime ε R l a)).1
        (arcPlace R (middleTime ε R l (13 / 19))).1 by
      rw [hUb]
      exact ⟨hUa, by linarith⟩)
  dsimp only at hUe
  -- the sign of the rate of the place strictly before the left top
  have hneg : ∀ s, a ≤ s → (arcPlace R (middleTime ε R l s)).1 < π - 7 / 20 →
      deriv (fun t => (ringPulled ε R l 3 t).2.1) s < 0 := fun s hs hlt => by
    have hlo : 7 / 20 < (arcPlace R (middleTime ε R l s)).1 := by
      have h1 : (arcPlace R (middleTime ε R l a)).1 ≤ (arcPlace R (middleTime ε R l s)).1 := hUm hs
      rw [hXa] at h1
      have h2 : (arcPlace R (3 / 5 * R)).1 ≤ (arcPlace R (-(3 / 5 * R))).1 :=
        (antitone_arcPlace_fst hR) (show -(3 / 5 * R) ≤ 3 / 5 * R by linarith)
      have h3 : 7 / 20 < (arcPlace R (3 / 5 * R)).1 := by
        rw [(arcPlace_middle hR (abs_of_pos (show (0 : ℝ) < 3 / 5 * R by positivity)).le).1]
        dsimp only
        rw [mul_div_cancel_right₀ _ hR.ne']
        by_contra hcon
        have h4 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith) (not_lt.1 hcon)
        rw [cos_arccos (by norm_num) (by norm_num)] at h4
        linarith [one_sub_sq_div_two_le_cos (x := (7 / 20 : ℝ))]
      linarith
    obtain ⟨u', a', hA, -, hu'', -⟩ := exists_arcRates hR (middleTime ε R l s)
    have hcore : DifferentiableAt ℝ (fun u => (corePulled ε R u).2.1)
        (arcPlace R (middleTime ε R l s)).1 :=
      ((contDiffAt_corePulled hε hε1 ⟨by linarith, by linarith⟩).differentiableAt
        (by simp)).snd.fst
    have hx4 : -(4 / 5 * R) < middleTime ε R l s := lt_of_not_ge fun hge => by
      rw [(arcPlace_of_ge hR hge).1] at hlt
      linarith
    have habs : |middleTime ε R l s| < 4 / 5 * R := by
      refine abs_lt.2 ⟨hx4, lt_of_le_of_lt (hX.antitone hs) ?_⟩
      rw [hXa]
      linarith
    have hp : HasDerivAt (fun x => (arcPulled ε R x).2.1)
        (deriv (fun u => (corePulled ε R u).2.1) (arcPlace R (middleTime ε R l s)).1 * u')
            (middleTime ε R l s) := by
      refine (hcore.hasDerivAt.comp (middleTime ε R l s)
          (hA.fst : HasDerivAt (fun x => (arcPlace R x).1) u' _)
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds habs] with y hy
      exact arcPulled_place' hε hε1 hR hRε (by linarith [(abs_lt.1
          (show |y| < 4 / 5 * R from hy)).2])
    obtain ⟨d, hd, -, hpy, -⟩ := deriv_middle hε hR hRl hlε s
    rw [hpy _ hp]
    refine mul_neg_of_neg_of_pos hd (mul_pos_of_neg_of_neg
      ((corePulled_place hε hε1).2.2.2 _ ⟨hlo, hlt⟩) (hu'' ?_))
    exact fun hT => by
      have hb : bendHeight R (middleTime ε R l s) = 0 := by simp [bendHeight, hT]
      exact bendHeight_ne_zero hR (arcPlace_fst_pos hR habs) hb
  have hpos : ∀ s, 0 ≤ s → e ≤ s → 0 < deriv (fun t => (ringPulled ε R l 3 t).2.2) s := fun s hs hes
      =>
    deriv_middle_height_pos hε hR hRl hlε (hz2 (middleTime ε R l s) (by
      refine (hX.antitone (show a ≤ s by linarith [he.1])).trans ?_
      rw [hXa]
      linarith) (hUe ▸ hUm hes))
  refine ⟨fun s hs t ht hst => ?_, a, e, ha.1, he.1, he.2, fun s hs => ?_, fun s hs => ?_, ?_,
    fun s hs => hpos s (by linarith [hs.1, he.1, ha.1]) hs.1⟩
  · show (arcPulled ε R (middleTime ε R l t)).2.1 ≤ (arcPulled ε R (middleTime ε R l s)).2.1
    rw [arcPulled_place' hε hε1 hR hRε (hle t ht.1), arcPulled_place' hε hε1 hR hRε (hle s hs.1)]
    obtain ⟨h1, h2⟩ := arcPlace_fst_mem hR (middleTime ε R l s)
    obtain ⟨h3, h4⟩ := arcPlace_fst_mem hR (middleTime ε R l t)
    exact (corePulled_place hε hε1).2.2.1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (hUm hst)
  · exact deriv_middle_height_pos hε hR hRl hlε (hz1 (middleTime ε R l s) (hXa ▸ hX.antitone hs.2))
  · rcases lt_or_ge (arcPlace R (middleTime ε R l s)).1 (π - 7 / 20) with h | h
    · exact .inl (hneg s hs.1 h)
    · refine .inr (deriv_middle_height_pos hε hR hRl hlε (hz2 (middleTime ε R l s) ?_ h))
      refine (hX.antitone hs.1).trans ?_
      rw [hXa]
      linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc a e) ?_ fun s hs => ?_
    · exact (((contDiff_arcPulled (R := R) hε hR).comp contDiff_middleTime).snd.fst
        ).continuous.continuousOn
    · rw [interior_Icc] at hs
      refine hneg s hs.1.le (lt_of_le_of_ne (hUe ▸ hUm hs.2.le) fun heq => ?_)
      have hxe := hX hs.2
      have hh : -(4 / 5 * R) < middleTime ε R l e := lt_of_not_ge fun hge => by
        rw [(arcPlace_of_ge hR hge).1] at hUe
        linarith
      have hxs : middleTime ε R l s < 4 / 5 * R := lt_of_le_of_lt (hX.antitone hs.1.le)
          (by rw [hXa]; linarith)
      have hsa : StrictAntiOn (fun x => (arcPlace R x).1)
          (Icc (middleTime ε R l e) (middleTime ε R l s)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (contDiff_arcPlace hR).continuous.fst.continuousOn fun y hy => by
            rw [interior_Icc] at hy
            refine deriv_arcPlace_fst_neg hR fun hT => ?_
            have hb : bendHeight R y = 0 := by simp [bendHeight, hT]
            exact bendHeight_ne_zero hR
              (arcPlace_fst_pos hR (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)) hb
      have h4 := hsa ⟨le_rfl, hxe.le⟩ ⟨hxe.le, le_rfl⟩ hxe
      simp only [hUe, heq] at h4
      exact lt_irrefl _ h4

/-- It starts at the lower vertex and ends at the left top, straight. -/
theorem ringMiddle_ends : ringPulled ε R l 3 0 = (1 / 2, 3 / 4, ringBoxLevel ε l 0 1) ∧
    ringPulled ε R l 3 1 = (1 / 2, 1 / 4, 1) ∧ 0 < (ringPulledFraming ε R l 3 0).1 ∧
        (∃ d > 0, deriv (ringPulled ε R l 3) 0 = (0, 0, d)) ∧
    ringPulledFraming ε R l 3 1 = (1, 0, 0) ∧
    ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), (ringPulled ε R l 3 s).1 = 1 / 2 ∧ (ringPulled ε R l 3 s).2.1 = 1 /
        4 ∧ ringPulledFraming ε R l 3 s = (1, 0, 0) := by
  have hl : 0 < l := by linarith
  have hRε := radius_le hRl hlε hl
  have hπ := pi_gt_three
  have hX := strictAnti_middleTime hR hRl hlε
  have h0 := middleTime_zero_lt (R := R) hlε hl
  obtain ⟨e0, e1⟩ := middleTime_ends (ε := ε) (R := R) (l := l)
  have hline := arcPulled_line hε hε1 hR hRε
  have hx0 : 4 / 5 * R < middleTime ε R l 0 := by
    rw [e0]
    norm_num [apexHeight]
    linarith
  have hν : ∀ s, 19 / 20 ≤ s → ringPulledFraming ε R l 3 s = (1, 0, 0) := fun s hs => by
    show (1 - smoothStep (9 / 10) (19 / 20) s) • _ + smoothStep (9 / 10) (19 / 20) s • _ = _
    rw [smoothStep_of_ge (by norm_num) hs, sub_self, zero_smul, zero_add, one_smul]
  refine ⟨?_, ?_, ?_, ?_, hν 1 (by norm_num), ?_⟩
  · show arcPulled ε R (middleTime ε R l 0) = _
    rw [hline.1 _ ⟨hx0.le, by linarith⟩, e0]
    simp [ringBoxLevel, windowBoxLevel, apexCorner, CapPiece.place, apexHeight]
    ring_nf
  · show arcPulled ε R (middleTime ε R l 1) = _
    rw [hline.2 _ (by rw [e1]; linarith), e1, neg_neg,
      shearWeight_eq_zero hε (p := (0, 0, 25 * ε))
        (.inr (.inr (by rw [abs_of_pos (by positivity)]; linarith))), add_zero, columnLevel]
    field_simp
    norm_num
  · have e : ringPulledFraming ε R l 3 0 = fderiv ℝ (risingPull ε R)
        (arcPlace R (middleTime ε R l 0)) (arcFraming R (middleTime ε R l 0)) := by
      show (1 - smoothStep (9 / 10) (19 / 20) 0) • _ + smoothStep (9 / 10) (19 / 20) 0 • _ = _
      rw [smoothStep_of_le (by norm_num) (show (0 : ℝ) ≤ 9 / 10 by norm_num), sub_zero, one_smul,
        zero_smul, add_zero]
      rfl
    have hpl := arcPlace_of_le hR hx0.le
    have hx : 0 < middleTime ε R l 0 := lt_trans (by positivity) hx0
    obtain ⟨g, hg, -, -⟩ := exists_hasDerivAt_archShift hR 0
    obtain ⟨P, H, hP, hH, -, -, hid⟩ := exists_hasDerivAt_pole (t := (0 : ℝ)) le_rfl
    rw [spiralTurn_of_le (by norm_num), cos_pi_div_two, sin_pi_div_two, zero_mul, zero_add,
      one_mul] at hid
    obtain ⟨d, -, hd⟩ := exists_hasDerivAt_columnAcross (x := π - polePlace 0)
      ⟨by norm_num [polePlace]; linarith, by norm_num [polePlace]⟩
    have hW := hasDerivAt_risingPull_lower hε hε1 hR hRε (u := 0) (a := -middleTime ε R l 0)
      (hasDerivAt_framingCurve R (middleTime ε R l 0)) (by rw [hpl.1]; simp) ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩ hg hP hH hd
    have hc : HasDerivAt (fun s : ℝ => arcPlace R (middleTime ε R l 0) + s • arcFraming R
        (middleTime ε R l 0))
        (arcFraming R (middleTime ε R l 0)) 0 := hasDerivAt_framingCurve R (middleTime ε R l 0)
    have hF := (((contDiffAt_risingPull_arc hε hR (middleTime ε R l 0)).differentiableAt
        (by simp)).hasFDerivAt
      ).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    rw [e, hF.unique hW, hpl.2, hid]
    dsimp only
    rw [mul_zero, add_zero, one_mul]
    positivity
  · obtain ⟨d, hd, e, -, -⟩ := deriv_middle hε hR hRl hlε 0
    refine ⟨d * (-1 / (50 * ε)), mul_pos_of_neg_of_neg hd
      (div_neg_of_neg_of_pos (by norm_num) (by positivity)), ?_⟩
    have hA : HasDerivAt (arcPulled ε R) ((0 : ℝ), (0 : ℝ), -1 / (50 * ε)) (middleTime ε R l 0) :=
        by
      refine ((hasDerivAt_const (middleTime ε R l 0) (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const (middleTime ε R l 0) (3 / 4 : ℝ)).prodMk
        ((((hasDerivAt_id (middleTime ε R l 0)).const_sub (ε / 4)).div_const (50 * ε)).add_const
            (1 / 2)))
          ).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 (show middleTime ε R l 0 < ε / 4 by linarith)] with y hy
      exact hline.1 y ⟨hy.1.le, hy.2.le⟩
    rw [e, hA.deriv]
    simp
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (19 / 20 : ℝ) < 1 by norm_num))]
      with s hs
    have hxs : middleTime ε R l s ≤ -(4 / 5 * R) := by
      refine (hX.antitone (show (7 / 10 : ℝ) ≤ s by linarith [mem_Ioi.1 hs])).trans ?_
      rw [middleTime_middle ⟨by norm_num, le_rfl⟩, middleProfile_of_ge (by norm_num)]
      linarith
    exact ⟨by show (arcPulled ε R (middleTime ε R l s)).1 = _; rw [hline.2 _ hxs],
      by show (arcPulled ε R (middleTime ε R l s)).2.1 = _; rw [hline.2 _ hxs], hν s (le_of_lt hs)⟩

/-- It is smooth, framed, in the cube, and its framing omits a ray across it. -/
theorem ringMiddle_curve : ContDiff ℝ ∞ (ringPulled ε R l 3) ∧ ContDiff ℝ ∞
    (ringPulledFraming ε R l 3) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (ringPulled ε R l 3) s, ringPulledFraming ε R
        l 3 s] ∧
      (s = 1 ∨ ringPulled ε R l 3 s ∈ openCube)) ∧
    ∃ k : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).im = k *
          (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).re →
        0 < (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).re := by
  have hl : 0 < l := by linarith
  have hRε := radius_le hRl hlε hl
  have hπ := pi_gt_three
  have hX := strictAnti_middleTime hR hRl hlε
  have h0 := middleTime_zero_lt (R := R) hlε hl
  have hγ : ContDiff ℝ ∞ (ringPulled ε R l 3) := (contDiff_arcPulled (R := R) hε hR).comp
      contDiff_middleTime
  have hn : ContDiff ℝ ∞ fun x : ℝ => ‖(⟨x, bendHeight R x⟩ : ℂ)‖ :=
    (contDiff_bendLine hR).norm ℝ (bendLine_ne_zero hR)
  have hne : ∀ x : ℝ, ‖(⟨x, bendHeight R x⟩ : ℂ)‖ ≠ 0 := fun x =>
    norm_ne_zero_iff.2 (bendLine_ne_zero hR x)
  have hT : ContDiff ℝ ∞ fun x : ℝ => FRS.bendCutoff (x / R) :=
    FRS.contDiff_bendCutoff.comp (contDiff_id.div_const R)
  have hF : ContDiff ℝ ∞ (arcFraming R) :=
    (((contDiff_const.sub (hT.pow 2)).mul contDiff_id).div (hn.pow 2)
      fun x => pow_ne_zero 2 (hne x)).prodMk
      (((((contDiff_const.sub (hT.pow 2)).mul (contDiff_bendHeight hR)).div hn hne).neg).prodMk
        (((hn.mul hT).div_const R).neg))
  have hW : ContDiff ℝ ∞ fun x => fderiv ℝ (risingPull ε R) (arcPlace R x) (arcFraming R x) :=
    (contDiff_iff_contDiffAt.2 fun x => ((contDiffAt_risingPull_arc hε hR x).fderiv_right
      (m := ∞) (by simp)).comp x (contDiff_arcPlace hR).contDiffAt).clm_apply hF
  set p := fun s : ℝ => smoothStep (9 / 10) (19 / 20) s with hp
  have hν : ringPulledFraming ε R l 3 = fun s => (1 - p s) • fderiv ℝ (risingPull ε R)
      (arcPlace R (middleTime ε R l s))
      (arcFraming R (middleTime ε R l s)) + p s • ((1, 0, 0) : ℝ × ℝ × ℝ) := rfl
  have hps : ContDiff ℝ ∞ p := contDiff_smoothStep _ _
  have hν' : ContDiff ℝ ∞ (ringPulledFraming ε R l 3) := by
    rw [hν]
    exact ((contDiff_const.sub hps).smul (hW.comp contDiff_middleTime)).add
      (hps.smul contDiff_const)
  obtain ⟨hA1, hA2⟩ := depthCoord_arcPulled hε hε1 hR hRε
  -- the place of the framing across the leg from that across the arc
  have key : ∀ s, ∃ c q : ℝ, 0 < c ∧ 0 ≤ q ∧
      (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).re =
        c ^ 2 * (1 - p s) * (arcDepthCoord ε R (middleTime ε R l s)).re + p s * q ∧
      (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).im = c * (1 - p s) *
          (arcDepthCoord ε R (middleTime ε R l s)).im ∧
      (0 < p s → 0 < q) := fun s => by
    obtain ⟨d, hd, e, -, -⟩ := deriv_middle hε hR hRl hlε s
    set A := deriv (arcPulled ε R) (middleTime ε R l s) with hA
    refine ⟨-d, d ^ 2 * (A.2.1 ^ 2 + A.2.2 ^ 2), neg_pos.2 hd, by positivity, ?_, ?_, fun hp0 => ?_⟩
    · rw [re_depthCoord, arcDepthCoord, re_depthCoord, e, hν, ← hA]
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul]
      ring
    · rw [im_depthCoord, arcDepthCoord, im_depthCoord, e, hν, ← hA]
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul]
      ring
    · have hs9 : 9 / 10 < s := lt_of_not_ge fun h => hp0.ne'
        (smoothStep_of_le (by norm_num) h)
      have hxs : middleTime ε R l s < -(4 / 5 * R) := by
        refine (hX.antitone (show (7 / 10 : ℝ) ≤ s by linarith)).trans_lt ?_
        rw [middleTime_middle ⟨by norm_num, le_rfl⟩, middleProfile_of_ge (by norm_num)]
        linarith
      have hz := deriv_arcPulled_line_neg hε hε1 hR hRε
        (show 4 / 5 * R < |middleTime ε R l s| by
          rw [abs_of_neg (hxs.trans (by linarith))]
          linarith)
      have hz' : HasDerivAt (fun x => (arcPulled ε R x).2.2) A.2.2 (middleTime ε R l s) :=
        ((contDiff_arcPulled hε hR).differentiable (by simp)
            (middleTime ε R l s)).hasDerivAt.snd.snd
      rw [hz'.deriv] at hz
      exact mul_pos (pow_two_pos_of_ne_zero hd.ne)
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero hz.ne))
  obtain ⟨σ, hσ, hXσ⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 from zero_le_one)
    contDiff_middleTime.continuous.continuousOn
    (show -(3 / 5 * R) ∈ Icc (middleTime ε R l 1) (middleTime ε R l 0) by
      obtain ⟨e0, e1⟩ := middleTime_ends (ε := ε) (R := R) (l := l)
      rw [e0, e1]
      norm_num [apexHeight]
      constructor <;> linarith)
  have hsσ : σ ≤ 7 / 10 := le_of_not_gt fun h => by
    have h1 := hX.antitone h.le
    rw [hXσ, middleTime_middle ⟨by norm_num, le_rfl⟩, middleProfile_of_ge (by norm_num)] at h1
    linarith
  have hlow : ∀ s ∈ Icc (0 : ℝ) σ, (depthCoord (deriv (ringPulled ε R l 3) s)
      (ringPulledFraming ε R l 3 s)).im ≤ 0 ∧
      depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s) ≠ 0 := fun s hs => by
    obtain ⟨c, q, hc, -, hre, him, -⟩ := key s
    have hp0 : p s = 0 := smoothStep_of_le (by norm_num) (by linarith [hs.2])
    rw [hp0, sub_zero, _root_.mul_one, zero_mul, add_zero] at hre
    rw [hp0, sub_zero, _root_.mul_one] at him
    obtain ⟨h1, h2⟩ := hA1 (middleTime ε R l s)
      ⟨hXσ ▸ hX.antitone hs.2, (hX.antitone hs.1).trans_lt h0⟩
    refine ⟨him ▸ mul_nonpos_of_nonneg_of_nonpos hc.le h1, fun hz => h2 (Complex.ext ?_ ?_)⟩
    · rw [hz, Complex.zero_re, eq_comm] at hre
      exact (mul_eq_zero.1 hre).resolve_left (pow_ne_zero 2 hc.ne')
    · rw [hz, Complex.zero_im, eq_comm] at him
      exact (mul_eq_zero.1 him).resolve_left hc.ne'
  have hhigh : ∀ s ∈ Icc σ (1 : ℝ), (depthCoord (deriv (ringPulled ε R l 3) s)
      (ringPulledFraming ε R l 3 s)).im = 0 →
      0 < (depthCoord (deriv (ringPulled ε R l 3) s) (ringPulledFraming ε R l 3 s)).re := fun s hs h
          => by
    obtain ⟨c, q, hc, hq, hre, him, hpq⟩ := key s
    have hp1 : p s ≤ 1 := smoothStep_le_one _ _ _
    rw [hre]
    rcases (smoothStep_nonneg (9 / 10) (19 / 20) s : 0 ≤ p s).eq_or_lt with hp0 | hp0
    · rw [show p s = 0 from hp0.symm] at him ⊢
      rw [him, sub_zero, _root_.mul_one, mul_eq_zero] at h
      have := hA2 (middleTime ε R l s) (hXσ ▸ hX.antitone hs.1) (h.resolve_left hc.ne')
      simp only [sub_zero, _root_.mul_one, zero_mul, add_zero]
      positivity
    · rcases hp1.eq_or_lt with hp1' | hp1'
      · rw [hp1', sub_self, mul_zero, zero_mul, zero_add, _root_.one_mul]
        exact hpq hp0
      · rw [him, mul_eq_zero] at h
        have := hA2 (middleTime ε R l s) (hXσ ▸ hX.antitone hs.1)
          (h.resolve_left (mul_pos hc (sub_pos.2 hp1')).ne')
        have := mul_pos (mul_pos (pow_pos hc 2) (sub_pos.2 hp1')) this
        nlinarith [mul_pos hp0 (hpq hp0)]
  have hne0 : ∀ s ∈ Icc (0 : ℝ) 1, depthCoord (deriv (ringPulled ε R l 3) s)
      (ringPulledFraming ε R l 3 s) ≠ 0 := fun s hs hz => by
    rcases le_or_gt s σ with h | h
    · exact (hlow s ⟨hs.1, h⟩).2 hz
    · exact (hhigh s ⟨h.le, hs.2⟩ (by rw [hz, Complex.zero_im])).ne' (by rw [hz, Complex.zero_re])
  obtain ⟨k, -, hk⟩ := exists_negativeRay
    (contDiff_depthCoord (contDiff_infty_iff_deriv.1 hγ).2 hν').continuous hne0
    (fun s hs => (hlow s hs).1) hhigh
  refine ⟨hγ, hν', fun s hs => ⟨linearIndependent_of_depthCoord_ne_zero (hne0 s hs), ?_⟩, k, hk⟩
  refine or_iff_not_imp_left.2 fun hs1 => ?_
  have hs1' : s < 1 := hs.2.lt_of_ne hs1
  have hxs := (hX.antitone hs.1).trans_lt h0
  have e : ringPulled ε R l 3 s = arcPulled ε R (middleTime ε R l s) := rfl
  obtain ⟨-, hge, -, -⟩ := ringMiddle_mem hε hε1 hR hRl hlε s hs
  have hy : (ringPulled ε R l 3 s).2.1 ∈ Icc (1 / 4) (3 / 4) := by
    rw [e, arcPulled_place' hε hε1 hR hRε hxs.le]
    exact core_place_le hε hε1 (arcPlace_fst_mem hR _)
  have hz0 : 0 < ringBoxLevel ε l 0 1 := by
    simp [ringBoxLevel, windowBoxLevel, apexCorner, CapPiece.place, apexHeight, columnLevel]
    rw [← sub_pos]
    field_simp
    linarith
  have hxz : (ringPulled ε R l 3 s).1 ∈ Ioo 0 1 ∧ (ringPulled ε R l 3 s).2.2 < 1 := by
    rw [e]
    rcases le_or_gt (middleTime ε R l s) (-(4 / 5 * R)) with hx | hx
    · rw [(arcPulled_line hε hε1 hR hRε).2 _ hx]
      refine ⟨by norm_num, ?_⟩
      have h1 : -(25 * ε) < middleTime ε R l s := (middleTime_ends (ε := ε) (R := R) (l := l)).2 ▸
          hX hs1'
      have hm : -middleTime ε R l s + shearWeight ε R (0, 0, -middleTime ε R l s) < 25 * ε := by
        have h2 := strictMono_add_shearWeight hε hR (show R ≤ ε / 32 by linarith) 0 0
          (show -middleTime ε R l s < 25 * ε by linarith)
        have h3 : shearWeight ε R (0, 0, 25 * ε) = 0 := shearWeight_eq_zero hε
          (.inr (.inr (by rw [abs_of_pos (by positivity)]; linarith)))
        simp only [h3, add_zero] at h2
        exact h2
      simp only [columnLevel]
      rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
      linarith
    · have habs : |middleTime ε R l s| ≤ ε / 32 := abs_le.2 ⟨by linarith, hxs.le⟩
      have hu := arcPlace_fst_mem hR (middleTime ε R l s)
      obtain ⟨hh, -⟩ := axis_mem hu (show (arcPlace R (middleTime ε R l s)).2.1 ∈ Icc (-(3 / 5)) 0
          from
        ⟨by linarith [(arcPlace_snd_mem hR hRε habs).1],
          by linarith [(arcPlace_snd_mem hR hRε habs).2]⟩)
      rw [axis_eq] at hh
      refine ⟨?_, ?_⟩
      · rw [arcPulled_formula hε hε1 hR hRε habs, columnUndo_mk]
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      · refine lt_of_le_of_lt (((arcPulled_side hε hε1 hR hRε).2.2.2 (middleTime ε R l s)
            (by linarith)
          ).resolve_left hx.le.not_gt) ?_
        simp only [columnLevel]
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
        linarith
  exact ⟨⟨hxz.1, by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hge], hxz.2⟩

end DefectTQFT.FRS.Horseshoe

end
