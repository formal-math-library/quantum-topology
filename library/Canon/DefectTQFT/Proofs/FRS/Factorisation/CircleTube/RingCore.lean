/-
The two pieces of the core in the drawing of the ring.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCurves
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledCore
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullImmersion
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target

/-!
# The core in the drawing of the ring

The line of `V` is the vertical below the upper pole and the line of `V'` is the core at the angle
`coreTime`, from below the lower pole to the coupon below the upper one.  So the line of `V'` rises
at the right until it is over the lower pole, is in front of the middle leg or left of it, falls to
the coupon at the left, and its framing omits a ray across it.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.ring_core`: what the comparison needs of the two lines.
-/

open Set Filter RibbonGraphB
open Real hiding smoothStep smoothStep_of_le smoothStep_of_ge monotone_smoothStep
  contDiff_smoothStep
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open CapPiece (apexHeight)

variable {ε R l w : ℝ}

/-! ### The angles along the lines -/

theorem hasDerivAt_coreTime {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (coreTime ε) (5 / 2 + (π + 37 * ε - 5 / 2) * (2 * s)) s := by
  have h : HasDerivAt (fun t => -(25 * ε) + 5 / 2 * t + (π + 37 * ε - 5 / 2) * t ^ 2)
      (5 / 2 + (π + 37 * ε - 5 / 2) * (2 * s)) s :=
    ((((hasDerivAt_id s).const_mul (5 / 2 : ℝ)).const_add (-(25 * ε))).add
      ((hasDerivAt_pow 2 s).const_mul _)).congr_deriv (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show -(1 / 100) < s by linarith [hs.1])
    (show s < 101 / 100 by linarith [hs.2])] with t ht
  rw [coreTime, stepClamp_of_mem ht]

theorem deriv_coreTime_pos (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < deriv (coreTime ε) s := by
  rw [(hasDerivAt_coreTime hs).deriv]
  have : 0 ≤ (π + 37 * ε - 5 / 2) * (2 * s) :=
    mul_nonneg (by linarith [pi_gt_three]) (by linarith [hs.1])
  linarith

theorem strictMonoOn_coreTime (hε : 0 < ε) : StrictMonoOn (coreTime ε) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hs => (hasDerivAt_coreTime hs).continuousAt.continuousWithinAt)
    fun _ hs => deriv_coreTime_pos hε (interior_subset hs)

/-- The angle at the two ends and at the parameters that part the cases. -/
theorem coreTime_values :
    coreTime ε 0 = -(25 * ε) ∧ coreTime ε 1 = π + 12 * ε ∧
      coreTime ε (4 / 5) = 2 - 25 * ε + (π + 37 * ε - 5 / 2) * (16 / 25) ∧
      coreTime ε (7 / 8) = 35 / 16 - 25 * ε + (π + 37 * ε - 5 / 2) * (49 / 64) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [coreTime, stepClamp_of_mem ⟨by norm_num, by norm_num⟩] <;> ring

theorem coreTime_mem (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    coreTime ε s ∈ Icc (-(25 * ε)) (π + 12 * ε) := by
  obtain ⟨e0, e1, -⟩ := coreTime_values (ε := ε)
  exact ⟨e0 ▸ (strictMonoOn_coreTime hε).monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
    e1 ▸ (strictMonoOn_coreTime hε).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩

/-- The clamped angle stays near the arc. -/
theorem coreTime_mem_Ioo (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (s : ℝ) :
    coreTime ε s ∈ Ioo (-(7 / 20)) (π + 7 / 20) := by
  obtain ⟨h0, h1⟩ := stepClamp_mem s
  have hπ := pi_gt_three
  have hk : 0 ≤ π + 37 * ε - 5 / 2 := by linarith
  have hq : stepClamp s ^ 2 ≤ (21 / 20) ^ 2 := sq_le_sq' (by linarith) h1
  simp only [coreTime]
  constructor
  · nlinarith [mul_nonneg hk (sq_nonneg (stepClamp s))]
  · nlinarith [mul_le_mul_of_nonneg_left hq hk, pi_lt_d2]

/-- The clamped angle along the line of `V` stays below the upper pole. -/
theorem lineTime_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (s : ℝ) :
    lineTime ε s ∈ Icc (π + ε / 4) (π + 7 / 20) ∧ lineTime ε s ∈ Ioo (-(7 / 20)) (π + 7 / 20) := by
  obtain ⟨h0, h1⟩ := stepClamp_mem s
  have hπ := pi_gt_three
  simp only [lineTime]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! ### The core over the slab -/

/-- The core lies over the slab. -/
theorem core_mem_slab (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Ioo (-(7 / 20)) (π + 7 / 20)) :
    (polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0)))).2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8) := by
  have hπ := pi_gt_three
  rcases le_or_gt u (π - 3 / 5) with h | h
  · rw [(polesUndo_core hε hε1).1 ⟨hu.1.le, h⟩]
    obtain ⟨-, h1, h2⟩ := polePlace_mem (t := u) ⟨hu.1.le, h⟩
    exact ⟨by linarith, by linarith⟩
  · rw [(polesUndo_core hε hε1).2 ⟨by linarith, hu.2.le⟩]
    obtain ⟨-, h1, h2⟩ := polePlace_mem (t := π - u) ⟨by linarith [hu.2], by linarith⟩
    exact ⟨by linarith, by linarith⟩

/-- The velocity of the core is the pulled direction of the axis. -/
theorem fderiv_risingPull_axisVector (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Ioo (-(7 / 20)) (π + 7 / 20)) :
    fderiv ℝ (risingPull ε R) (u, 0, 0) (1, 0, 0) = deriv (corePulled ε R) u := by
  have hd : DifferentiableAt ℝ (risingPull ε R) ((fun y : ℝ => (y, (0 : ℝ), (0 : ℝ))) u) :=
    (contDiffAt_risingPull (core_mem_slab hε hε1 hu)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (y, (0 : ℝ), (0 : ℝ))) u
    ((hasDerivAt_id u).prodMk
      ((hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_const u (0 : ℝ))))).deriv.symm

/-- Below the arc at the lower vertical the pull is straight. -/
theorem risingPull_lowerBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : u + b ∈ Icc (-(1 / 5)) (-(ε / 4))) (hb : |b| ≤ ε / 16)
    (hr : a ^ 2 + b ^ 2 ≤ ε ^ 2) :
    risingPull ε R (u, a, b) = columnUndo ε (-b, π - a, u + b) := by
  have hπ := pi_gt_three
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := a) (b := ε)
    (by nlinarith [sq_nonneg b]) hε.le)
  have hh : lowerWeight (u / ε) = 1 :=
    (cubeWeights_of_low ((div_le_iff₀ hε).2 (by linarith [hu.2]))).2
  have hsh : shearWeight ε R (u, π - a, b) = 0 := by simp [shearWeight, hh]
  have hc : bendCutoff (π - a) = 1 :=
    bendCutoff_of_near (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩))
  have hcd : cubeDepth ((u + b) / ε) = -((u + b) / ε) :=
    cubeDepth_of_le ((div_le_iff₀ hε).2 (by linarith [hu.2]))
  simp only [risingPull, Function.comp_apply]
  rw [polesUndo_lowerBottom hε hε1 hu hb hr]
  simp only [risingShear, hsh, add_zero, bendUndo, hh, hc, mul_one]
  rw [add_comm b u, hcd, mul_neg, mul_div_cancel₀ _ hε.ne', show u + -(u + b) = -b by ring]

/-- And at the upper vertical. -/
theorem risingPull_upperBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : π - u + b ∈ Icc (-(1 / 5)) (-(ε / 4))) (hb : |b| ≤ ε / 16)
    (hr : a ^ 2 + b ^ 2 ≤ ε ^ 2) :
    risingPull ε R (u, a, b) = columnUndo ε (-b, a, π - u + b) := by
  have hπ := pi_gt_three
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := a) (b := ε)
    (by nlinarith [sq_nonneg b]) hε.le)
  have hh : lowerWeight ((π - u) / ε) = 1 :=
    (cubeWeights_of_low ((div_le_iff₀ hε).2 (by linarith [hu.2]))).2
  have hsh : shearWeight ε R (π - u, a, b) = 0 := by simp [shearWeight, hh]
  have hc : bendCutoff a = 1 := bendCutoff_of_near (Or.inl (abs_le.2 ⟨by linarith, by linarith⟩))
  have hcd : cubeDepth ((π - u + b) / ε) = -((π - u + b) / ε) :=
    cubeDepth_of_le ((div_le_iff₀ hε).2 (by linarith [hu.2]))
  simp only [risingPull, Function.comp_apply]
  rw [polesUndo_upperBottom hε hε1 hu hb hr]
  simp only [risingShear, hsh, add_zero, bendUndo, hh, hc, mul_one]
  rw [add_comm b (π - u), hcd, mul_neg, mul_div_cancel₀ _ hε.ne',
    show π - u + -(π - u + b) = -b by ring]

/-- Below the poles the pulled framing is `5 / 12` in depth and has no part along the places. -/
theorem fderiv_risingPull_coreBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Icc (-(19 / 100)) (-ε) ∨ u ∈ Icc (π + ε) (π + 19 / 100)) :
    (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1)).1 = 5 / 12 ∧
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1)).2.1 = 0 := by
  have hπ := pi_gt_three
  have hu' : u ∈ Ioo (-(7 / 20)) (π + 7 / 20) := by
    rcases hu with h | h <;> constructor <;> linarith [h.1, h.2]
  obtain ⟨-, hνx, hνy, -⟩ :=
    corePulled_jets (R := R) hε hε1 hu' (T := deriv (corePulled ε R) u) rfl rfl
  have key : ∃ h x : ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), risingPull ε R (u, 0, -s) =
      columnUndo ε (s, x, -s + h)) := by
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ε / 16 :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually
        (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))
    rcases hu with h | h
    · refine ⟨u, π, hnear.mono fun s hs => ?_⟩
      obtain ⟨s1, s2⟩ := abs_lt.1 hs
      rw [risingPull_lowerBottom hε hε1 ⟨by linarith [h.1], by linarith [h.2]⟩
        (by rw [abs_neg]; exact hs.le) (by nlinarith), neg_neg, sub_zero, add_comm]
    · refine ⟨π - u, 0, hnear.mono fun s hs => ?_⟩
      obtain ⟨s1, s2⟩ := abs_lt.1 hs
      rw [risingPull_upperBottom hε hε1 ⟨by linarith [h.2], by linarith [h.1]⟩
        (by rw [abs_neg]; exact hs.le) (by nlinarith), neg_neg, add_comm]
  obtain ⟨h, x, hev⟩ := key
  refine ⟨hνx.unique ((((hasDerivAt_id (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const
      (1 / 2 : ℝ)).congr_deriv (by simp) |>.congr_of_eventuallyEq
        (hev.mono fun s e => by simp only [e]; rfl)),
    hνy.unique ((hasDerivAt_const (0 : ℝ) (columnAcross x)).congr_of_eventuallyEq
      (hev.mono fun s e => by simp only [e]; rfl))⟩

/-- A rescaled velocity and a framing blended with the direction of depth. -/
theorem depthCoord_blend (c a b : ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (c • T) (a • ν + b • ((1, 0, 0) : ℝ × ℝ × ℝ))).re =
        c ^ 2 * (a * (depthCoord T ν).re + b * (T.2.1 ^ 2 + T.2.2 ^ 2)) ∧
      (depthCoord (c • T) (a • ν + b • ((1, 0, 0) : ℝ × ℝ × ℝ))).im =
        c * a * (depthCoord T ν).im := by
  simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  constructor <;> ring

/-- A vertical velocity and a framing with a depth and no part along the places are independent. -/
theorem linearIndependent_vertical {t : ℝ} {ν : ℝ × ℝ × ℝ} (ht : t ≠ 0) (hν : ν.1 ≠ 0) :
    LinearIndependent ℝ ![((0, 0, t) : ℝ × ℝ × ℝ), ν] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  have e1 : b * ν.1 = 0 := by simpa using congrArg Prod.fst e
  have hb : b = 0 := (mul_eq_zero.1 e1).resolve_right hν
  exact ⟨(mul_eq_zero.1 (by simpa [hb] using congrArg (fun p => p.2.2) e)).resolve_right ht, hb⟩

/-! ### The line of `V` -/

/-- The line of `V` in the drawing. -/
theorem ringLine_eq (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Icc (-(1 / 100)) (101 / 100)) :
    ringPulled ε R l 0 s = (1 / 2, 1 / 4, 9 / 50 * s) := by
  show corePulled ε R (lineTime ε s) = _
  rw [(corePulled_bottom hε hε1 hR).2 _ (lineTime_mem hε hε1 s).1, lineTime,
    stepClamp_of_mem hs, columnLevel]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  field_simp
  ring

theorem hasDerivAt_ringLine (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (ringPulled ε R l 0) (0, 0, 9 / 50) s := by
  refine ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 4 : ℝ)).prodMk
    (((hasDerivAt_id s).const_mul (9 / 50 : ℝ)).congr_deriv (mul_one _)))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show -(1 / 100) < s by linarith [hs.1])
    (show s < 101 / 100 by linarith [hs.2])] with t ht
  exact ringLine_eq hε hε1 hR ht

theorem ringLine_framing (s : ℝ) : ringPulledFraming ε R l 0 s = (1, 0, 0) := by
  simp [ringPulledFraming, ringBlend]

/-! ### The line of `V'` -/

/-- Both lines are smooth, with their framings. -/
theorem contDiff_ringCore (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∀ r ∈ ([0, 1] : List (Fin 8)),
      ContDiff ℝ ∞ (ringPulled ε R l r) ∧ ContDiff ℝ ∞ (ringPulledFraming ε R l r) := by
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ s, g s ∈ Ioo (-(7 / 20)) (π + 7 / 20)) →
      ContDiff ℝ ∞ (fun s => risingPull ε R (g s, 0, 0)) ∧
        ContDiff ℝ ∞ (fun s => fderiv ℝ (risingPull ε R) (g s, 0, 0) (0, 0, -1)) := by
    intro g hg hmem
    have hline : ContDiff ℝ ∞ fun s => ((g s, 0, 0) : ℝ × ℝ × ℝ) := hg.prodMk contDiff_const
    refine ⟨contDiff_iff_contDiffAt.2 fun s => ?_, contDiff_iff_contDiffAt.2 fun s => ?_⟩
    · exact ContDiffAt.comp (g := risingPull ε R) (f := fun s => ((g s, 0, 0) : ℝ × ℝ × ℝ)) s
        (contDiffAt_risingPull (core_mem_slab hε hε1 (hmem s))) hline.contDiffAt
    · exact (((contDiffAt_risingPull (core_mem_slab hε hε1 (hmem s))).fderiv_right
        (m := ∞) (by simp)).comp s hline.contDiffAt).clm_apply contDiffAt_const
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hg : ContDiff ℝ ∞ (lineTime ε) :=
      contDiff_const.sub (contDiff_const.mul contDiff_stepClamp)
    refine ⟨(key _ hg fun s => (lineTime_mem hε hε1 s).2).1, ?_⟩
    rw [show ringPulledFraming ε R l 0 = fun _ => ((1, 0, 0) : ℝ × ℝ × ℝ) from
      funext ringLine_framing]
    exact contDiff_const
  · have hg : ContDiff ℝ ∞ (coreTime ε) :=
      (contDiff_const.add (contDiff_const.mul contDiff_stepClamp)).add
        (contDiff_const.mul (contDiff_stepClamp.pow 2))
    obtain ⟨h1, h2⟩ := key _ hg (coreTime_mem_Ioo hε hε1)
    have hb : ContDiff ℝ ∞ fun s => 1 - smoothStep (ε / 2) ε s :=
      contDiff_const.sub (contDiff_smoothStep _ _)
    exact ⟨h1, ((contDiff_const.sub hb).smul h2).add (hb.smul contDiff_const)⟩

/-- The velocity of the line of `V'`. -/
theorem hasDerivAt_ringPulled_core (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (ringPulled ε R l 1)
      (deriv (coreTime ε) s • deriv (corePulled ε R) (coreTime ε s)) s :=
  ((contDiffAt_corePulled hε hε1 (coreTime_mem_Ioo hε hε1 s)).differentiableAt
    (by simp)).hasDerivAt.scomp s (hasDerivAt_coreTime hs).differentiableAt.hasDerivAt

/-- The core below a pole, as a velocity. -/
theorem deriv_corePulled_bottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {u : ℝ} :
    (u ∈ Ioo (-(7 / 20)) (-(ε / 4)) → deriv (corePulled ε R) u = (0, 0, 1 / (50 * ε))) ∧
      (u ∈ Ioo (π + ε / 4) (π + 7 / 20) →
        deriv (corePulled ε R) u = (0, 0, -1 / (50 * ε))) := by
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · refine (((hasDerivAt_const u (1 / 2 : ℝ)).prodMk ((hasDerivAt_const u (3 / 4 : ℝ)).prodMk
      (((hasDerivAt_id u).div_const (50 * ε)).add_const (1 / 2 : ℝ)))).congr_of_eventuallyEq
        ?_).deriv
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
    exact (corePulled_bottom hε hε1 hR).1 y ⟨hy.1.le, hy.2.le⟩
  · refine (((hasDerivAt_const u (1 / 2 : ℝ)).prodMk ((hasDerivAt_const u (1 / 4 : ℝ)).prodMk
      ((((hasDerivAt_id u).const_sub π).div_const (50 * ε)).add_const
        (1 / 2 : ℝ)))).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with y hy
    exact (corePulled_bottom hε hε1 hR).2 y ⟨hy.1.le, hy.2.le⟩

/-- Below `ε` the line of `V'` is on the vertical below the lower pole. -/
theorem coreTime_le_of_le (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {s : ℝ} (hs : s ∈ Icc 0 ε) :
    coreTime ε s ≤ -(22 * ε) := by
  have hk : π + 37 * ε - 5 / 2 ≤ 1 := by linarith [pi_lt_d2]
  have hk0 : 0 ≤ π + 37 * ε - 5 / 2 := by linarith [pi_gt_three]
  rw [coreTime, stepClamp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg s), pow_le_pow_left₀ hs.1 hs.2 2,
    mul_le_mul_of_nonneg_left hε1 hε.le, hs.2]

/-- **The framing of the line of `V'`**: independent of the velocity, and omitting a ray. -/
theorem ringCore_framing (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (ringPulled ε R l 1) s, ringPulledFraming ε R l 1 s] ∧
      (0 ≤ (depthCoord (deriv (ringPulled ε R l 1) s) (ringPulledFraming ε R l 1 s)).re ∨
        (depthCoord (deriv (ringPulled ε R l 1) s) (ringPulledFraming ε R l 1 s)).im ≤ 0) := by
  set u := coreTime ε s with hu
  have hum : u ∈ Icc (-(25 * ε)) (π + 25 * ε) :=
    ⟨(coreTime_mem hε hs).1, by linarith [(coreTime_mem hε hs).2]⟩
  set T := deriv (corePulled ε R) u with hT
  set ν := fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) with hν
  set b := 1 - smoothStep (ε / 2) ε s with hb
  have hb0 : 0 ≤ b := sub_nonneg.2 (smoothStep_le_one _ _ _)
  have hb1 : b ≤ 1 := by linarith [smoothStep_nonneg (ε / 2) ε s]
  have hc := deriv_coreTime_pos hε hs
  rw [(hasDerivAt_ringPulled_core hε hε1 hs).deriv, ← hu, ← hT,
    show ringPulledFraming ε R l 1 s = (1 - b) • ν + b • ((1, 0, 0) : ℝ × ℝ × ℝ) from rfl]
  obtain ⟨ere, eim⟩ := depthCoord_blend (deriv (coreTime ε) s) (1 - b) b T ν
  constructor
  · rcases le_or_gt s ε with h | h
    · have hlow := coreTime_le_of_le hε hε1 ⟨hs.1, h⟩
      rw [hT, (deriv_corePulled_bottom hε hε1 hR).1 ⟨by linarith [hum.1], by linarith⟩,
        show deriv (coreTime ε) s • ((0, 0, 1 / (50 * ε)) : ℝ × ℝ × ℝ) =
          (0, 0, deriv (coreTime ε) s * (1 / (50 * ε))) by simp]
      refine linearIndependent_vertical (by positivity) ?_
      have e1 : ν.1 = 5 / 12 := (fderiv_risingPull_coreBottom hε hε1
        (Or.inl ⟨by linarith [hum.1], by linarith⟩)).1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, e1]
      nlinarith
    · have hb' : b = 0 := by rw [hb, smoothStep_of_ge (by linarith) h.le, sub_self]
      have hmem := coreTime_mem_Ioo hε hε1 s
      rw [hb', sub_zero, one_smul, zero_smul, add_zero, hT, hu,
        ← fderiv_risingPull_axisVector hε hε1 hmem, ← map_smul]
      refine linearIndependent_risingPull hε hR (by linarith) (core_mem_slab hε hε1 hmem) ?_
      rw [LinearIndependent.pair_iff]
      intro a c e
      have e1 : a * deriv (coreTime ε) s = 0 := by simpa using congrArg Prod.fst e
      exact ⟨(mul_eq_zero.1 e1).resolve_right hc.ne',
        by simpa using congrArg (fun p => p.2.2) e⟩
  · rw [ere, eim]
    rcases depthCoord_corePulled hε hε1 hR hRε hum with h | h
    · exact Or.inl (mul_nonneg (sq_nonneg _)
        (add_nonneg (mul_nonneg (sub_nonneg.2 hb1) h) (mul_nonneg hb0 (by positivity))))
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hc.le (sub_nonneg.2 hb1)) h)

/-- The height of the core is over the slice between the poles and one-sided monotone beside. -/
theorem corePulled_level (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    StrictMonoOn (fun u => (corePulled ε R u).2.2) (Icc (-(25 * ε)) (π - 7 / 10)) ∧
      StrictAntiOn (fun u => (corePulled ε R u).2.2) (Icc (π - 11 / 20) (π + 25 * ε)) ∧
      (∀ u ∈ Icc 0 π, 1 / 2 < (corePulled ε R u).2.2) ∧
      (corePulled ε R 0).2.2 = columnLevel ε (ε / 4) := by
  have hπ := pi_gt_three
  obtain ⟨hup, hdown, hval, -⟩ := corePulled_height hε hε1 hR hRε
  have hcont : ∀ u ∈ Icc (-(25 * ε)) (π + 25 * ε),
      ContinuousAt (fun u => (corePulled ε R u).2.2) u := fun u hu =>
    (contDiffAt_corePulled hε hε1 ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.snd.snd
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u hu => (hcont u
      ⟨hu.1, by linarith [hu.2]⟩).continuousWithinAt) fun u hu => hup u (interior_subset hu),
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu => (hcont u
      ⟨by linarith [hu.1], hu.2⟩).continuousWithinAt) fun u hu => hdown u (interior_subset hu),
    fun u hu => ?_, ?_⟩
  · rw [hval u hu, columnLevel]
    have := (abs_le.1 (abs_peakShift_le hR (u := u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)).1
    have : 0 < (ε / 4 + peakShift R u) / (50 * ε) := div_pos (by linarith) (by positivity)
    linarith
  · rw [hval 0 ⟨le_rfl, pi_pos.le⟩]
    rw [peakShift, smoothTransition.zero_of_nonpos
      (show (0 - (π - 7 / 10)) * (20 / 3) ≤ 0 by linarith)]
    simp [riseShift]

/-- The core keeps inside the cube in depth. -/
theorem corePulled_fst_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u : ℝ} (hu : u ∈ Icc (-(25 * ε)) (π + 25 * ε)) :
    (corePulled ε R u).1 ∈ Ioo (0 : ℝ) 1 := by
  have hπ := pi_gt_three
  have key : ∀ v : ℝ, v ∈ Icc (-(25 * ε)) (π - 3 / 5) →
      5 / 12 * (poleDepth v + ε * cubeDepth (coreRise ε R v u / ε)) + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    intro v hv
    have hP := abs_le.1 (abs_peakShift_le hR (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    obtain ⟨⟨hd0, hd1⟩, -⟩ := polePlace_mem (t := v) ⟨by linarith [hv.1], hv.2⟩
    have hd0' : -(25 * ε) ≤ poleDepth v := le_trans (le_min hv.1 (by linarith)) hd0
    obtain ⟨c0, c1⟩ := cubeDepth_mem (coreRise ε R v u / ε)
    have hc : ε * cubeDepth (coreRise ε R v u / ε) ≤ 26 * ε := by
      rcases le_or_gt 0 v with h | h
      · rw [cubeDepth_of_nonneg (div_nonneg (coreRise_of_nonneg hε hR hRε h
          ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.le hε.le), mul_zero]
        positivity
      · refine (mul_le_mul_of_nonneg_left c1 hε.le).trans ?_
        rw [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne', coreRise, abs_le]
        have l0 : 0 ≤ lowerWeight (v / ε) := smoothTransition.nonneg _
        have l1 : lowerWeight (v / ε) ≤ 1 := smoothTransition.le_one _
        constructor <;> nlinarith [hv.1]
    have := mul_nonneg hε.le c0
    constructor <;> linarith
  rcases le_or_gt u (π - 3 / 5) with h | h
  · rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], h⟩]
    exact key u ⟨hu.1, h⟩
  · rw [corePulled_upper hε hε1 hR ⟨by linarith, by linarith [hu.2]⟩]
    exact key (π - u) ⟨by linarith [hu.2], by linarith⟩

/-- **The line of `V'` inside the cube and above its end.** -/
theorem ringCore_height (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s = 0 ∨ ringPulled ε R l 1 s ∈ openCube) ∧
      (ringPulled ε R l 1 1).2.2 = ringBoxLevel ε l 4 1 ∧
      (s ∈ Ico (4 / 5) 1 → ringBoxLevel ε l 4 1 < (ringPulled ε R l 1 s).2.2) ∧
      (ringPulled ε R l 1 s).2.2 < columnLevel ε (ε / 4 + 12 * R) := by
  have hπ := pi_gt_three
  have hπ' := pi_gt_d2
  obtain ⟨e0, e1, e45, -⟩ := coreTime_values (ε := ε)
  obtain ⟨hmono, hanti, hmid, -⟩ := corePulled_level hε hε1 hR hRε
  obtain ⟨-, -, -, hmax⟩ := corePulled_height hε hε1 hR hRε
  obtain ⟨hlo, hhi, hAnti, -⟩ := corePulled_place (R := R) hε hε1
  have hum := coreTime_mem hε hs
  have hum' : coreTime ε s ∈ Icc (-(25 * ε)) (π + 25 * ε) := ⟨hum.1, by linarith [hum.2]⟩
  have hend : (corePulled ε R (π + 12 * ε)).2.2 = ringBoxLevel ε l 4 1 := by
    rw [(corePulled_bottom hε hε1 hR).2 _ ⟨by linarith, by linarith⟩]
    show columnLevel ε (π - (π + 12 * ε)) = columnLevel ε (-(16 * ε) + 4 * ε * 1)
    congr 1
    ring
  have hZ41 : ringBoxLevel ε l 4 1 = 13 / 50 := by
    show columnLevel ε (-(16 * ε) + 4 * ε * 1) = _
    rw [columnLevel]
    field_simp
    ring
  have habove : π ≤ coreTime ε s → s < 1 →
      ringBoxLevel ε l 4 1 < (corePulled ε R (coreTime ε s)).2.2 := fun h h1 => by
    rw [← hend]
    refine hanti ⟨by linarith, hum'.2⟩ ⟨by linarith, by linarith⟩ ?_
    exact e1 ▸ strictMonoOn_coreTime hε hs (right_mem_Icc.2 zero_le_one) h1
  refine ⟨?_, ?_, fun h => ?_, ?_⟩
  · rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    right
    have hlt : -(25 * ε) < coreTime ε s :=
      e0 ▸ strictMonoOn_coreTime hε (left_mem_Icc.2 zero_le_one) hs h
    have hY : (corePulled ε R (coreTime ε s)).2.1 ∈ Icc (1 / 4) (3 / 4) :=
      ⟨(hhi _ ⟨by linarith, le_rfl⟩).symm.trans_le
          (hAnti hum' ⟨by linarith, le_rfl⟩ hum'.2),
        (hAnti ⟨le_rfl, by linarith⟩ hum' hum.1).trans_eq (hlo _ ⟨le_rfl, by linarith⟩)⟩
    have hY' : (ringPulled ε R l 1 s).2.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) hY.1, hY.2.trans_lt (by norm_num)⟩
    refine ⟨⟨corePulled_fst_mem hε hε1 hR hRε hum', hY'⟩, ?_, ?_⟩
    · rcases le_or_gt (coreTime ε s) (π - 7 / 10) with h' | h'
      · refine lt_of_le_of_lt (le_of_eq ?_)
          (hmono ⟨le_rfl, by linarith⟩ ⟨hum.1, h'⟩ hlt)
        dsimp only
        rw [(corePulled_bottom hε hε1 hR).1 _ ⟨by linarith, by linarith⟩, columnLevel]
        field_simp
        ring
      rcases le_or_gt (coreTime ε s) π with h'' | h''
      · linarith [hmid _ ⟨by linarith, h''⟩,
          show (ringPulled ε R l 1 s).2.2 = (corePulled ε R (coreTime ε s)).2.2 from rfl]
      · rcases hs.2.eq_or_lt with rfl | h1
        · show 0 < (corePulled ε R (coreTime ε 1)).2.2
          rw [e1, hend, hZ41]
          norm_num
        · show 0 < (corePulled ε R (coreTime ε s)).2.2
          linarith [habove h''.le h1]
    · refine (hmax _ hum').trans_lt ?_
      rw [columnLevel]
      have : (ε / 4 + 9 * R) / (50 * ε) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
  · show (corePulled ε R (coreTime ε 1)).2.2 = _
    rw [e1, hend]
  · show _ < (corePulled ε R (coreTime ε s)).2.2
    rcases le_or_gt π (coreTime ε s) with h' | h'
    · exact habove h' h.2
    · have : coreTime ε (4 / 5) ≤ coreTime ε s :=
        (strictMonoOn_coreTime hε).monotoneOn ⟨by norm_num, by norm_num⟩ hs h.1
      rw [hZ41]
      linarith [hmid _ ⟨by linarith, h'.le⟩]
  · refine (hmax _ hum').trans_lt ?_
    simp only [columnLevel]
    gcongr
    linarith

/-- **Where the line of `V'` is**: at the right below the middle height, else in front or at the
left. -/
theorem ringCore_sides (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    (hlε : l ≤ ε / 64) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (ringColumnHeight 1 s ≤ 37 / 5 ∧ (ringPulled ε R l 1 s).2.1 = 3 / 4 ∧
        (ringPulled ε R l 1 s).2.2 ≤ columnLevel ε (ε / 4) ∧
        (ringBoxLevel ε l 0 0 ≤ (ringPulled ε R l 1 s).2.2 →
          (ringPulled ε R l 1 s).2.2 < columnLevel ε (ε / 4) →
          (ringPulled ε R l 1 s).1 < 1 / 2)) ∨
      ((s ≤ 4 / 5 → columnLevel ε (ε / 4) < (ringPulled ε R l 1 s).2.2) ∧
        (1 / 2 < (ringPulled ε R l 1 s).1 ∨
          ((ringPulled ε R l 1 s).2.1 < columnAcross (π - 1 / 10) ∧ 9 / 40 ≤ s))) := by
  have hπ := pi_gt_three
  have hπ' := pi_gt_d2
  have hπ'' := pi_lt_d2
  obtain ⟨e0, -, e45, -⟩ := coreTime_values (ε := ε)
  obtain ⟨hmono, -, hmid, hzero⟩ := corePulled_level hε hε1 hR hRε
  obtain ⟨hneg, hlow, hflat, hupp, -, -⟩ := corePulled_depth hε hε1 hR hRε
  obtain ⟨hlo, -, hAnti, -⟩ := corePulled_place (R := R) hε hε1
  have hum := coreTime_mem hε hs
  have hm := (strictMonoOn_coreTime hε).monotoneOn
  show (_ ∧ (corePulled ε R (coreTime ε s)).2.1 = 3 / 4 ∧ _) ∨ _
  set u := coreTime ε s with hu
  rcases le_or_gt u 0 with hu0 | hu0
  · left
    have hs10 : s ≤ 1 / 20 := by
      by_contra hn
      have := hm (show (1 / 20 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) hs
        (not_le.1 hn).le
      have e : coreTime ε (1 / 20) =
          1 / 8 - 25 * ε + (π + 37 * ε - 5 / 2) * (1 / 400) := by
        rw [coreTime, stepClamp_of_mem ⟨by norm_num, by norm_num⟩]
        ring
      linarith
    refine ⟨?_, hlo u ⟨hum.1, by linarith⟩, ?_, fun hz hz' => ?_⟩
    · rw [ringColumnHeight, if_pos rfl]
      nlinarith
    · rw [← hzero]
      exact hmono.monotoneOn ⟨hum.1, by linarith⟩ ⟨by linarith, by linarith⟩ hu0
    · have hne : u ≠ 0 := fun e => hz'.ne (by rw [← hzero, ← e]; rfl)
      refine hneg u ⟨hum.1, lt_of_le_of_ne hu0 hne⟩ (lt_of_lt_of_le ?_ hz)
      show 1 / 2 < columnLevel ε (ε / 4 + l * (apexCorner 0 1 + 2 * apexHeight 0 * 0 - 3))
      rw [columnLevel, lt_add_iff_pos_left]
      refine div_pos ?_ (by positivity)
      simp [apexCorner, CapPiece.place, apexHeight]
      linarith
  · right
    refine ⟨fun h => ?_, ?_⟩
    · show _ < (corePulled ε R u).2.2
      rw [← hzero]
      have : u ≤ coreTime ε (4 / 5) := hm hs ⟨by norm_num, by norm_num⟩ h
      exact hmono ⟨by linarith, by linarith⟩ ⟨hum.1, by linarith⟩ hu0
    · show 1 / 2 < (corePulled ε R u).1 ∨ _
      rcases lt_or_ge u (3 / 5) with h1 | h1
      · exact Or.inl (hlow u ⟨hu0, h1⟩)
      rcases lt_or_ge u π with h2 | h2
      · rcases lt_or_ge (π - 3 / 5) u with h3 | h3
        · exact Or.inl (hupp u ⟨h3, h2⟩)
        exact Or.inr (sides_left hε hε1 hs ⟨h1, by linarith [hum.2]⟩)
      · exact Or.inr (sides_left hε hε1 hs ⟨h1, by linarith [hum.2]⟩)
where
  sides_left {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
      (hu : coreTime ε s ∈ Icc (3 / 5) (π + 25 * ε)) :
      (corePulled ε R (coreTime ε s)).2.1 < columnAcross (π - 1 / 10) ∧ 9 / 40 ≤ s := by
    have hπ := pi_gt_three
    obtain ⟨-, -, hAnti, -⟩ := corePulled_place (R := R) hε hε1
    have hu3 : (3 / 5 : ℝ) ∈ Icc (-(7 / 20)) (π - 3 / 5) := ⟨by norm_num, by linarith⟩
    refine ⟨lt_of_le_of_lt
      (hAnti ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1) ?_, ?_⟩
    · dsimp only
      rw [(corePulled_across hε hε1).1 hu3,
        (pole_cases.2 (le_abs.2 (Or.inl le_rfl))).1]
      exact strictMonoOn_columnAcross ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    · by_contra hn
      have := (strictMonoOn_coreTime hε).monotoneOn hs
        (show (9 / 40 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) (not_le.1 hn).le
      have e : coreTime ε (9 / 40) =
          9 / 16 - 25 * ε + (π + 37 * ε - 5 / 2) * (81 / 1600) := by
        rw [coreTime, stepClamp_of_mem ⟨by norm_num, by norm_num⟩]
        ring
      linarith [hu.1, pi_lt_d2]

/-- **The turns of the line of `V'`.** -/
theorem ringCore_rates (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (AntitoneOn (fun t => (ringPulled ε R l 1 t).2.1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 1 s).2.1 ≤ 3 / 4) ∧
    (∀ s ∈ Icc (0 : ℝ) (4 / 5), 0 < deriv (fun t => (ringPulled ε R l 1 t).2.2) s) ∧
    (∀ s ∈ Icc (4 / 5 : ℝ) (7 / 8), deriv (fun t => (ringPulled ε R l 1 t).2.1) s < 0) ∧
    ∀ s ∈ Icc (7 / 8 : ℝ) 1, deriv (fun t => (ringPulled ε R l 1 t).2.2) s < 0 := by
  have hπ := pi_gt_three
  have hπ' := pi_gt_d2
  have hπ'' := pi_lt_d2
  obtain ⟨e0, -, e45, e78⟩ := coreTime_values (ε := ε)
  obtain ⟨hup, hdown, -, -⟩ := corePulled_height hε hε1 hR hRε
  obtain ⟨hlo, -, hAnti, hfall⟩ := corePulled_place (R := R) hε hε1
  have hm := (strictMonoOn_coreTime hε).monotoneOn
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, coreTime ε s ∈ Icc (-(25 * ε)) (π + 25 * ε) := fun s hs =>
    ⟨(coreTime_mem hε hs).1, by linarith [(coreTime_mem hε hs).2]⟩
  have hchain : ∀ (f : ℝ → ℝ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → deriv f (coreTime ε s) ≠ 0 →
      deriv (fun t => f (coreTime ε t)) s = deriv f (coreTime ε s) * deriv (coreTime ε) s :=
    fun f s hs hne => ((differentiableAt_of_deriv_ne_zero hne).hasDerivAt.comp s
      (hasDerivAt_coreTime hs).differentiableAt.hasDerivAt).deriv
  refine ⟨⟨fun a ha b hb hab => hAnti (hmem a ha) (hmem b hb) (hm ha hb hab), fun s hs => ?_⟩,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · refine (hAnti ⟨le_rfl, by linarith⟩ (hmem s hs) (hmem s hs).1).trans_eq ?_
    exact hlo _ ⟨le_rfl, by linarith⟩
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have := hm hs' ⟨by norm_num, by norm_num⟩ hs.2
    have h := hup (coreTime ε s) ⟨(hmem s hs').1, by linarith⟩
    exact (hchain _ s hs' h.ne').symm ▸ mul_pos h (deriv_coreTime_pos hε hs')
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hm ⟨by norm_num, by norm_num⟩ hs' hs.1
    have h2 := hm hs' ⟨by norm_num, by norm_num⟩ hs.2
    have h := hfall (coreTime ε s) ⟨by linarith, by linarith⟩
    exact (hchain _ s hs' h.ne).symm ▸ mul_neg_of_neg_of_pos h (deriv_coreTime_pos hε hs')
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have h1 := hm ⟨by norm_num, by norm_num⟩ hs' hs.1
    have h := hdown (coreTime ε s) ⟨by linarith, (hmem s hs').2⟩
    exact (hchain _ s hs' h.ne).symm ▸ mul_neg_of_neg_of_pos h (deriv_coreTime_pos hε hs')

/-- The two feet. -/
theorem ringCore_feet (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) :
    ringPulled ε R l 0 0 = (1 / 2, 1 / 4, 0) ∧ ringPulled ε R l 1 0 = (1 / 2, 3 / 4, 0) ∧
      (ringPulled ε R l 0 1).2.2 = ringBoxLevel ε l 4 0 ∧
      (∀ s, ringPulledFraming ε R l 0 s = (1, 0, 0)) ∧
      ringPulledFraming ε R l 1 0 = (1, 0, 0) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (ringPulled ε R l 1 s).1 = 1 / 2 ∧
        (ringPulled ε R l 1 s).2.1 = 3 / 4 ∧ ringPulledFraming ε R l 1 s = (1, 0, 0) := by
  have hblend : ∀ s ≤ ε / 2, ringPulledFraming ε R l 1 s = (1, 0, 0) := fun s hs => by
    simp [ringPulledFraming, ringBlend, smoothStep_of_le (show ε / 2 < ε by linarith) hs]
  refine ⟨?_, ?_, ?_, ringLine_framing, hblend 0 (by linarith), ?_⟩
  · rw [ringLine_eq hε hε1 hR ⟨by norm_num, by norm_num⟩, mul_zero]
  · show corePulled ε R (coreTime ε 0) = _
    rw [coreTime_values.1,
      (corePulled_bottom hε hε1 hR).1 _ ⟨by linarith, by linarith⟩, columnLevel]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
    ring
  · rw [ringLine_eq hε hε1 hR ⟨by norm_num, by norm_num⟩]
    show 9 / 50 * (1 : ℝ) = columnLevel ε (-(16 * ε) + 4 * ε * 0)
    rw [columnLevel]
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with s hs hs'
    have h := coreTime_le_of_le hε hε1 (s := s) ⟨hs.1, by linarith [show s ≤ ε / 2 from hs']⟩
    have e := (corePulled_bottom hε hε1 hR).1 (coreTime ε s)
      ⟨by linarith [(coreTime_mem hε hs).1], by linarith⟩
    exact ⟨congrArg Prod.fst e, congrArg (fun p => p.2.1) e, hblend s hs'⟩

/-- **The two lines enter the coupon of the handle.** -/
theorem ringCore_legs (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hw : 0 < w) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (LegData ε R l w 4 top) (ringColumnLegs 4 top) xs := by
  have hπ := pi_gt_three
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := (0 : ℝ))
    ⟨by norm_num, by linarith⟩
  have hQ : HasDerivAt (fun x => columnAcross (w * (stepClamp x - 1 / 2))) (d * w) (1 / 2) := by
    have hg : HasDerivAt (fun x => w * (stepClamp x - 1 / 2)) w (1 / 2) := by
      refine ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul w).congr_deriv
        (mul_one w)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show -(1 / 100) < (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 101 / 100 by norm_num)] with x hx
      rw [stepClamp_of_mem hx]
      rfl
    exact hA.comp_of_eq (1 / 2 : ℝ) hg
      (by rw [stepClamp_of_mem ⟨by norm_num, by norm_num⟩]; ring)
  have hZ : ∀ t, HasDerivAt (fun t => columnLevel ε (-(16 * ε) + 4 * ε * t))
      (4 * ε / (50 * ε)) t := fun t =>
    ((((((hasDerivAt_id t).const_mul (4 * ε)).const_add (-(16 * ε))).div_const
      (50 * ε)).add_const (1 / 2 : ℝ))).congr_deriv (by simp)
  have hκ : ∀ t : ℝ, ∀ v : ℝ × ℝ, fderiv ℝ (ringPulledSquare ε l w 4) (1 / 2, t) v =
      (0, v.1 * (d * w), v.2 * (4 * ε / (50 * ε))) := fun t v => by
    set p : ℝ × ℝ := (1 / 2, t) with hp
    have hQ' : HasFDerivAt (fun x => columnAcross (w * (stepClamp x - 1 / 2)))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d * w)) p.1 := hQ.hasFDerivAt
    have hZ' : HasFDerivAt (fun t => columnLevel ε (-(16 * ε) + 4 * ε * t))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (4 * ε / (50 * ε))) p.2 := (hZ t).hasFDerivAt
    have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ),
        columnAcross (w * (stepClamp q.1 - 1 / 2)),
        columnLevel ε (-(16 * ε) + 4 * ε * q.2))) _ p :=
      (hasFDerivAt_const (1 / 2 : ℝ) p).prodMk
        ((hQ'.comp p hasFDerivAt_fst).prodMk (hZ'.comp p hasFDerivAt_snd))
    rw [show ringPulledSquare ε l w 4 = fun q : ℝ × ℝ => ((1 / 2 : ℝ),
      columnAcross (w * (stepClamp q.1 - 1 / 2)), columnLevel ε (-(16 * ε) + 4 * ε * q.2))
      from rfl, HasFDerivAt.fderiv h]
    simp
  have hpos : (0 : ℝ) < 4 * ε / (50 * ε) := by positivity
  have hbase : ∀ t, ringPulledSquare ε l w 4 (1 / 2, t) =
      (1 / 2, 1 / 4, columnLevel ε (-(16 * ε) + 4 * ε * t)) := fun t => by
    show ((1 / 2 : ℝ), columnAcross (w * (stepClamp (1 / 2) - 1 / 2)), _) = _
    rw [stepClamp_of_mem ⟨by norm_num, by norm_num⟩, sub_self, mul_zero, columnAcross_zero]
    rfl
  have leg : ∀ r : Fin 8, ∀ z t : ℝ, ringPulled ε R l r 1 =
        (1 / 2, 1 / 4, columnLevel ε (-(16 * ε) + 4 * ε * level top)) →
      deriv (ringPulled ε R l r) 1 = (0, 0, t) → t * outward top < 0 → z = 1 / 2 →
      0 < (ringPulledFraming ε R l r 1).1 → LegData ε R l w 4 top (r, true) z := by
    intro r z t he hd' ht hz hν
    subst hz
    refine ⟨⟨?_, ⟨0, -t * outward top / (4 * ε / (50 * ε)),
      div_pos (by linarith) hpos, ?_⟩, ?_⟩, by simpa [level] using hν⟩
    · rw [show (level true : ℝ) = 1 by simp [level], he, hbase]
    · rw [show (level true : ℝ) = 1 by simp [level], hd', hκ, hκ]
      have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
      simp only [show outward true = 1 by simp [outward], neg_one_smul, Prod.neg_mk, neg_zero,
        zero_smul, zero_add, one_mul, zero_mul, Prod.smul_mk, smul_eq_mul, mul_zero]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      field_simp
      linear_combination t * ho
    · rw [hκ, hκ]
      simp only [det3, one_mul, zero_mul, mul_zero, zero_sub, sub_zero, add_zero, mul_one]
      have := mul_pos (mul_pos hd hw) hpos
      linarith
  refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
  cases top
  · refine List.Forall₂.cons ?_ List.Forall₂.nil
    refine leg 0 _ (9 / 50) ?_ (hasDerivAt_ringLine hε hε1 hR ⟨zero_le_one, le_rfl⟩).deriv
      (by simp [outward]) rfl ?_
    · rw [ringLine_eq hε hε1 hR ⟨by norm_num, by norm_num⟩]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [columnLevel, level]
      norm_num
      field_simp
      ring
    · rw [ringLine_framing]
      norm_num
  · refine List.Forall₂.cons ?_ List.Forall₂.nil
    obtain ⟨-, e1, -⟩ := coreTime_values (ε := ε)
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hT := (deriv_corePulled_bottom (R := R) hε hε1 hR (u := π + 12 * ε)).2
      ⟨by linarith, by linarith⟩
    refine leg 1 _ (deriv (coreTime ε) 1 * (-1 / (50 * ε))) ?_ ?_ ?_ rfl ?_
    · show corePulled ε R (coreTime ε 1) = _
      rw [e1, (corePulled_bottom hε hε1 hR).2 _ ⟨by linarith, by linarith⟩]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show columnLevel ε (π - (π + 12 * ε)) = columnLevel ε (-(16 * ε) + 4 * ε * level true)
      congr 1
      simp [level]
      ring
    · rw [(hasDerivAt_ringPulled_core hε hε1 h1).deriv, e1, hT]
      simp
    · simp only [outward, if_true, mul_one]
      exact mul_neg_of_pos_of_neg (deriv_coreTime_pos hε h1)
        (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    · show 0 < ((1 - (1 - smoothStep (ε / 2) ε 1)) •
        fderiv ℝ (risingPull ε R) (coreTime ε 1, 0, 0) (0, 0, -1) +
          (1 - smoothStep (ε / 2) ε 1) • ((1, 0, 0) : ℝ × ℝ × ℝ)).1
      rw [smoothStep_of_ge (show ε / 2 < ε by linarith) (by linarith), e1]
      simp [(fderiv_risingPull_coreBottom (R := R) hε hε1
        (Or.inr (show π + 12 * ε ∈ Icc (π + ε) (π + 19 / 100) from
          ⟨by linarith, by linarith⟩))).1]

/-- **The two lines of the core in the drawing of the ring.** -/
theorem ring_core (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) (hw : 0 < w) :
    (∀ r ∈ ([0, 1] : List (Fin 8)),
      ContDiff ℝ ∞ (ringPulled ε R l r) ∧ ContDiff ℝ ∞ (ringPulledFraming ε R l r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![deriv (ringPulled ε R l r) s, ringPulledFraming ε R l r s] ∧
        (0 ≤ (depthCoord (deriv (ringPulled ε R l r) s) (ringPulledFraming ε R l r s)).re ∨
          (depthCoord (deriv (ringPulled ε R l r) s) (ringPulledFraming ε R l r s)).im ≤ 0) ∧
        (s = 0 ∨ ringPulled ε R l r s ∈ openCube)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (ringPulled ε R l 0 t).2.2) s ∧
      (ringPulled ε R l 0 s).1 = 1 / 2 ∧ (ringPulled ε R l 0 s).2.1 = 1 / 4) ∧
    (ringPulled ε R l 0 0 = (1 / 2, 1 / 4, 0) ∧ ringPulled ε R l 1 0 = (1 / 2, 3 / 4, 0) ∧
      (ringPulled ε R l 0 1).2.2 = ringBoxLevel ε l 4 0 ∧
      (∀ s, ringPulledFraming ε R l 0 s = (1, 0, 0)) ∧
      ringPulledFraming ε R l 1 0 = (1, 0, 0) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (ringPulled ε R l 1 s).1 = 1 / 2 ∧
        (ringPulled ε R l 1 s).2.1 = 3 / 4 ∧ ringPulledFraming ε R l 1 s = (1, 0, 0)) ∧
    ((ringPulled ε R l 1 1).2.2 = ringBoxLevel ε l 4 1 ∧
      ∀ s ∈ Ico (4 / 5 : ℝ) 1, ringBoxLevel ε l 4 1 < (ringPulled ε R l 1 s).2.2) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 1 s).2.2 < columnLevel ε (ε / 4 + 12 * R)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      (ringColumnHeight 1 s ≤ 37 / 5 ∧ (ringPulled ε R l 1 s).2.1 = 3 / 4 ∧
        (ringPulled ε R l 1 s).2.2 ≤ columnLevel ε (ε / 4) ∧
        (ringBoxLevel ε l 0 0 ≤ (ringPulled ε R l 1 s).2.2 →
          (ringPulled ε R l 1 s).2.2 < columnLevel ε (ε / 4) →
          (ringPulled ε R l 1 s).1 < 1 / 2)) ∨
      ((s ≤ 4 / 5 → columnLevel ε (ε / 4) < (ringPulled ε R l 1 s).2.2) ∧
        (1 / 2 < (ringPulled ε R l 1 s).1 ∨
          ((ringPulled ε R l 1 s).2.1 < columnAcross (π - 1 / 10) ∧ 9 / 40 ≤ s)))) ∧
    (AntitoneOn (fun t => (ringPulled ε R l 1 t).2.1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 1 s).2.1 ≤ 3 / 4) ∧
    ((∀ s ∈ Icc (0 : ℝ) (4 / 5), 0 < deriv (fun t => (ringPulled ε R l 1 t).2.2) s) ∧
      (∀ s ∈ Icc (4 / 5 : ℝ) (7 / 8), deriv (fun t => (ringPulled ε R l 1 t).2.1) s < 0) ∧
      ∀ s ∈ Icc (7 / 8 : ℝ) 1, deriv (fun t => (ringPulled ε R l 1 t).2.2) s < 0) ∧
    ∀ top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (LegData ε R l w 4 top) (ringColumnLegs 4 top) xs := by
  have hRε : R ≤ ε / 256 := by linarith
  have hH := fun {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) =>
    ringCore_height (l := l) hε hε1 hR hRε hs
  obtain ⟨hrY, hrate⟩ := ringCore_rates (l := l) hε hε1 hR hRε
  refine ⟨fun r hr => ⟨(contDiff_ringCore hε hε1 r hr).1, (contDiff_ringCore hε hε1 r hr).2,
    fun s hs => ?_⟩, fun s hs => ?_, ringCore_feet hε hε1 hR,
    ⟨(hH ⟨le_rfl, zero_le_one⟩).2.1, fun s hs => (hH ⟨by linarith [hs.1], hs.2.le⟩).2.2.1 hs⟩,
    fun s hs => (hH hs).2.2.2, fun s hs => ringCore_sides hε hε1 hR hRε hlε hs, hrY, hrate,
    ringCore_legs hε hε1 hR hw⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [(hasDerivAt_ringLine hε hε1 hR hs).deriv, ringLine_framing]
      refine ⟨linearIndependent_vertical (by norm_num) one_ne_zero,
        Or.inl (by rw [re_depthCoord]; norm_num), ?_⟩
      rcases hs.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      right
      rw [ringLine_eq hε hε1 hR ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith [hs.2]⟩
    · exact ⟨(ringCore_framing hε hε1 hR hRε hs).1, (ringCore_framing hε hε1 hR hRε hs).2,
        (hH hs).1⟩
  · have e := ringLine_eq (l := l) (R := R) hε hε1 hR
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ (s := s)
    refine ⟨?_, congrArg Prod.fst e, congrArg (fun p => p.2.1) e⟩
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_ringLine (l := l) hε hε1 hR hs)
    rw [show (fun t => (ringPulled ε R l 0 t).2.2) =
      (fun p : ℝ × ℝ × ℝ => p.2.2) ∘ ringPulled ε R l 0 from rfl]
    erw [h.deriv]
    norm_num

end DefectTQFT.FRS.Horseshoe

end
