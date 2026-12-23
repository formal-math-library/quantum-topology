/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegTangent
import Canon.Lemmas.Analysis.SmoothTransitionBound

/-!
# The height along a squeezed leg

A leg leaves the coupon in the direction given by the rate and ends in the direction given by the
corner of its face.  When they agree the height is strictly monotone along the whole leg; when
they disagree the tilt saturates and the height turns exactly once, nondegenerately, and is past
the middle level from there to the band of the face.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.legZ`: the height along a leg.
* `DefectTQFT.MoveBall.PatternPlan.IsTurned`: the legs that turn.
* `DefectTQFT.MoveBall.PatternPlan.IsSteep`: bounds of the rates.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.legZ_deriv_straight`: a leg that does not turn.
* `DefectTQFT.MoveBall.PatternPlan.exists_turn`: a leg that turns.
* `DefectTQFT.MoveBall.PatternPlan.legZ_one`: the end of a leg.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-! ### The slope of a saturation and the shift -/

theorem deriv_smoothTransition_pos_of_mem {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  rw [(Real.smoothTransition.hasDerivAt x).deriv]
  have := h.1
  have h₁ : 0 < 1 - x := by linarith [h.2]
  exact mul_pos (mul_pos (Real.smoothTransition.pos_of_pos h.1)
    (Real.smoothTransition.pos_of_pos h₁)) (by positivity)

/-- Past its linear range the slope of a saturation falls strictly. -/
theorem exists_hasDerivAt_saturationSlope {η u : ℝ} (hη : 0 < η) (hu : u ∈ Ioo η (3 * η)) :
    ∃ d < (0 : ℝ), HasDerivAt (Real.saturationSlope η) d u := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((u - η) / (2 * η))).hasDerivAt.comp (h := fun v => (v - η) / (2 * η)) u
      (((hasDerivAt_id u).sub_const η).div_const (2 * η))
  refine ⟨_, ?_, (h.const_sub 1).congr_of_eventuallyEq ?_⟩
  · refine neg_neg_of_pos (mul_pos (deriv_smoothTransition_pos_of_mem ⟨?_, ?_⟩) (by positivity))
    · exact div_pos (by linarith [hu.1]) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith [hu.2]
  · exact (eventually_gt_nhds (show -η < u by linarith [hu.1])).mono fun v hv =>
      Real.smoothSaturation.slope_eq hη hv.le

theorem strictAntiOn_saturationSlope {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (Real.saturationSlope η) (Icc η (3 * η)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Real.smoothSaturation.contDiff_slope η).continuous.continuousOn fun u hu => ?_
  rw [interior_Icc] at hu
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_saturationSlope hη hu
  rwa [h.deriv]

theorem deriv_push_ge (d : ℝ) : -1 / 100 ≤ deriv push d := by
  have hb : (0 : ℝ) < shiftBound / 2 := by norm_num [shiftBound]
  have ht : HasDerivAt (fun x : ℝ => Real.smoothTransition (400 * x - 1))
      (deriv Real.smoothTransition (400 * d - 1) * 400) d :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp d
      (by simpa using ((hasDerivAt_id d).const_mul (400 : ℝ)).sub_const 1)
  have h := (Real.smoothSaturation.hasDerivAt (shiftBound / 2) d).mul (ht.const_sub 1)
  rw [show deriv push d = _ from h.deriv]
  obtain ⟨s₀, -⟩ := Real.smoothSaturation.slope_mem (shiftBound / 2) d
  have := mul_nonneg s₀ (sub_nonneg.2 (Real.smoothTransition.le_one (400 * d - 1)))
  have hd₀ : (0 : ℝ) ≤ deriv Real.smoothTransition (400 * d - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hd₁ := Real.smoothTransition.deriv_le (400 * d - 1)
  have hs := (le_abs_self _).trans (Real.smoothSaturation.abs_le hb d)
  simp only [shiftBound] at hs this ⊢
  have hp := mul_le_mul hs hd₁ hd₀ (show (0 : ℝ) ≤ 2 * (1 / 1000000 / 2) by norm_num)
  linarith

theorem deriv_push_eq_zero {d : ℝ} (hd : 1 / 200 < d) : deriv push d = 0 := by
  have h : push =ᶠ[𝓝 d] fun _ => 0 :=
    (eventually_gt_nhds hd).mono fun x hx => push_eq_zero hx.le
  rw [h.deriv_eq, deriv_const]

theorem leg_one_height (j : Fin 4) : (leg j 1).2.2 = outward (DualModel.isUpper j) / 3 := by
  rw [DualModel.leg_snd_snd, DualModel.height]
  ring

theorem radiusSq_leg_lt {j : Fin 4} {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (15 / 17)) :
    radiusSq (leg j u) < innerRadiusSq := by
  have hz := DualModel.abs_height (j := j) hu.1
  have hz3 : |DualModel.height j u| ≤ 3 / 10 := by rw [hz]; linarith [hu.2]
  have hr := (DualModel.tenth_le_radius (DualModel.height j u)).2.trans
    (max_le (by norm_num : (1 / 10 : ℝ) ≤ 3 / 10) hz3)
  have e : radiusSq (leg j u) =
      DualModel.radius (DualModel.height j u) ^ 2 + DualModel.height j u ^ 2 := by
    have hside : DualModel.side j ^ 2 = 1 := by rw [← sq_abs, DualModel.abs_side, one_pow]
    simp only [radiusSq, leg, DualModel.turn]
    linear_combination (DualModel.radius (DualModel.height j u) ^ 2) * hside +
      (DualModel.side j * DualModel.radius (DualModel.height j u)) ^ 2 *
        Real.sin_sq_add_cos_sq (DualModel.angle (DualModel.height j u))
  rw [e, innerRadiusSq]
  nlinarith [DualModel.radius_pos (DualModel.height j u), abs_le.1 hz3]

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5) (j : Fin 4)

/-- The height along a leg. -/
def legZ (u : ℝ) : ℝ :=
  (plan.cellSpace k (leg j u)).2.2

/-- The direction in which a leg reaches its face. -/
def slotSign : ℝ :=
  outward (DualModel.isUpper (faceSlot plan.places k j))

/-- **The leg turns**: it leaves the coupon against the direction in which it reaches its face. -/
def IsTurned : Prop :=
  plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) * plan.slotSign k j < 0

/-- The tilt at the middle of the face. -/
def legRise : ℝ :=
  planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)

/-- **The rates are moderate**: neither too fast nor too slow, and brisk where a leg turns. -/
structure IsSteep : Prop where
  slow : plan.IsSlow
  fast : ∀ l, 1 / 200 ≤ |plan.couponRate l|
  turned : ∀ k j, plan.IsTurned k j → 7 / 500 ≤ |plan.couponRate (plan.places.symm k)|

theorem slotSign_mul_self : plan.slotSign k j * plan.slotSign k j = 1 := by
  cases h : DualModel.isUpper (faceSlot plan.places k j) <;> simp [slotSign, h, outward]

theorem abs_slotSign : |plan.slotSign k j| = 1 :=
  DualModel.abs_outward _

theorem legRise_eq (hc : plan.IsCoreTilt) : plan.legRise k j =
    plan.couponRate (plan.places.symm k) * (outward (DualModel.isUpper j) / 3) -
      plan.slotSign k j / 600 := by
  have h := hc k (leg j 1)
  rw [reslot_leg_one, leg_one_height, leg_one_height] at h
  simp only [legRise, faceShift, slotSign]
  linarith

variable {plan} {k} {j}

theorem abs_coreSign :
    |plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) * plan.slotSign k j| =
      |plan.couponRate (plan.places.symm k)| := by
  rw [abs_mul, abs_mul, abs_slotSign, DualModel.abs_outward, mul_one, mul_one]

theorem slotSign_mul_legRise_nonneg (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (hn : ¬ plan.IsTurned k j) : 0 ≤ plan.slotSign k j * plan.legRise k j := by
  have h : 1 / 200 ≤
      plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) * plan.slotSign k j := by
    rw [← abs_of_nonneg (not_lt.1 hn), abs_coreSign]
    exact hs.fast _
  rw [legRise_eq _ _ _ hc]
  linarith [plan.slotSign_mul_self k j]

theorem slotSign_mul_legRise_le (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) :
    plan.slotSign k j * plan.legRise k j ∈ Icc (-1 / 20 : ℝ) (-1 / 160) := by
  have h : plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
      plan.slotSign k j = -|plan.couponRate (plan.places.symm k)| := by
    rw [← abs_coreSign (j := j), abs_of_neg (show _ < (0 : ℝ) from ht), neg_neg]
  rw [legRise_eq _ _ _ hc]
  have := plan.slotSign_mul_self k j
  constructor <;> linarith [hs.turned k j ht, hs.slow (plan.places.symm k)]

/-! ### Where the height is smooth -/

theorem differentiableAt_cellSpace {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ i, leg i '' Ico (0 : ℝ) 1) :
    DifferentiableAt ℝ (plan.cellSpace k) p := by
  have hP := isPiecePoint_reslot plan.places k ((isPiecePoint_of_mem hp).smul
    (squeezeRate_pos (radiusSq p)) (squeezeRate_mem _).2)
  exact (((eventually_contDiffAt_cellMap plan.isTilt_tiltMap (plan.places.symm k)
    hP).self_of_nhds.comp (squeeze p) (contDiff_reslot _ k).contDiffAt).comp p
      contDiff_squeeze.contDiffAt).differentiableAt (by simp)

theorem differentiableAt_legZ {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    DifferentiableAt ℝ (plan.legZ k j) u :=
  (((differentiableAt_cellSpace (Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩))).comp u
    ((DualModel.contDiff_leg j).differentiable (by simp) u)).snd).snd

variable (plan k j) in
/-- The height along a leg is continuous up to its end. -/
theorem continuousOn_legZ : ContinuousOn (plan.legZ k j) (Icc 0 1) := by
  have hleg : ∀ u ∈ Icc (0 : ℝ) 1, leg j u ∈ solid := fun u hu i => by
    rcases hu.2.lt_or_eq with h | rfl
    · exact (DualModel.leg_mem_openTetrahedron j ⟨hu.1, h⟩ i).le
    · have := smul_leg_one_mem j (c := 1) ⟨zero_le_one, le_rfl⟩ i
      rwa [one_smul] at this
  refine continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn
    ((continuousOn_cellMap _ (fun l => plan.isTilt_tiltMap.continuous l) _).comp
      ((contDiff_reslot _ k).continuous.comp (contDiff_squeeze.continuous.comp
        (DualModel.contDiff_leg j).continuous)).continuousOn fun u hu => ?_))
  exact reslot_mem _ _ (squeeze_mem (hleg u hu))

variable (plan k j) in
/-- **The end of a leg** is at the level of its face. -/
theorem legZ_one : plan.legZ k j 1 =
    faceLevel (plan.places.symm k) (faceSlot plan.places k j) := by
  set a := faceSlot plan.places k j
  have hb : bary (leg a 1) a = 0 := by
    have := bary_smul_leg_one 1 a a
    simpa using this
  have hj : bary (leg j 1) j = 0 := by
    have := bary_smul_leg_one 1 j j
    simpa using this
  have hsol : leg a 1 ∈ solid := by simpa using smul_leg_one_mem a (c := 1) ⟨zero_le_one, le_rfl⟩
  have h := (eventually_cellMap_face (τ := plan.tiltMap) (plan.places.symm k) a).self_of_nhds hsol
  rw [legZ, cellSpace, squeeze_boundary hj, reslot_leg_one, h, hb]
  simp

/-! ### The two regimes -/

/-- The squeezed share at the point `u` of a leg. -/
def shareAt (u : ℝ) : ℝ :=
  squeezedShare ((3 + 17 * u) / 20)

theorem contDiff_shareAt : ContDiff ℝ ∞ shareAt := by
  have := contDiff_squeezeRate
  unfold shareAt squeezedShare
  fun_prop

theorem deriv_shareAt_pos (u : ℝ) : 0 < deriv shareAt u := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_squeezedShare ((3 + 17 * u) / 20)
  have h' := h.comp (h := fun x : ℝ => (3 + 17 * x) / 20) u
    ((((hasDerivAt_id u).const_mul (17 : ℝ)).const_add 3).div_const 20)
  rw [show deriv shareAt u = _ from h'.deriv]
  positivity

theorem shareAt_mem {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : shareAt u ∈ Ioo (0 : ℝ) 1 :=
  squeezedShare_mem ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem legZ_eq_rayHeight {u : ℝ} (hu : 4 / 5 ≤ u) : plan.legZ k j u =
    (cellMap plan.tiltMap (plan.places.symm k)
      (shareAt u • leg (faceSlot plan.places k j) 1)).2.2 := by
  rw [legZ, DualModel.leg_eq_smul hu, cellSpace_ray, shareAt, squeezedShare]
  ring_nf

/-- **The height at the coupon.** -/
theorem legZ_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (15 / 17)) : plan.legZ k j u = middleLevel (plan.places.symm k) +
      plan.couponRate (plan.places.symm k) * DualModel.height j u / 50 := by
  rw [legZ, plan.cellSpace_core k hc hs (fun i => (DualModel.leg_mem_openTetrahedron j
    ⟨hu.1, by linarith [hu.2]⟩ i).le) (radiusSq_leg_lt hu).le]
  rfl

theorem deriv_legZ_core (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (15 / 17)) : deriv (plan.legZ k j) u =
      plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) * (17 / 3000) := by
  have hl := (DualModel.contDiff_leg j).continuous
  have he : plan.legZ k j =ᶠ[𝓝 u] fun x => middleLevel (plan.places.symm k) +
      plan.couponRate (plan.places.symm k) * DualModel.height j x / 50 := by
    filter_upwards [hl.continuousAt.eventually (DualModel.isOpen_openTetrahedron.mem_nhds
        (DualModel.leg_mem_openTetrahedron j ⟨hu.1, by linarith [hu.2]⟩)),
      (contDiff_radiusSq.continuous.comp hl).continuousAt.eventually
        (gt_mem_nhds (radiusSq_leg_lt hu))] with x hx hxr
    rw [legZ, plan.cellSpace_core k hc hs (fun i => (hx i).le) hxr.le]
    rfl
  rw [he.deriv_eq]
  refine ((((DualModel.contDiff_height j).differentiable (by simp) u).hasDerivAt.const_mul
    _).div_const 50 |>.const_add _).deriv.trans ?_
  rw [DualModel.deriv_height]
  ring

theorem deriv_legZ_ray {u : ℝ} (hu : u ∈ Ioo (4 / 5 : ℝ) 1) : deriv (plan.legZ k j) u =
    (plan.rayVelocity k j (shareAt u)).2.2 * deriv shareAt u := by
  have hm := shareAt_mem ⟨by linarith [hu.1], hu.2⟩
  have h := plan.hasDerivAt_ray k j (Ioo_subset_Ico_self hm)
  have hz : HasDerivAt (fun c : ℝ => (cellMap plan.tiltMap (plan.places.symm k)
      (c • leg (faceSlot plan.places k j) 1)).2.2) (plan.rayVelocity k j (shareAt u)).2.2
      (shareAt u) :=
    (hasFDerivAt_snd.comp_hasDerivAt _ (hasFDerivAt_snd.comp_hasDerivAt _ h) :)
  refine ((hz.comp u ((contDiff_shareAt.differentiable (by simp) u).hasDerivAt)
    ).congr_of_eventuallyEq ?_).deriv
  exact (eventually_gt_nhds hu.1).mono fun x hx => legZ_eq_rayHeight hx.le

/-- What the vertical part of a ray contributes to the direction of its height. -/
theorem vertical_rate_pos {e : ℝ × ℝ} (he : IsSlope e) (a : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (-1 / 100 : ℝ) 1) :
    0 < (1 - p) / 3 - p * (outward (DualModel.isUpper a) * rise e a) := by
  have h₁ := outward_mul_rise he a
  have h₂ := he.abs_rise_le a
  rw [← one_mul |rise e a|, ← DualModel.abs_outward (DualModel.isUpper a), ← abs_mul] at h₂
  have h₂' := (abs_le.1 h₂).1
  rcases le_or_gt 0 p with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h₁ h, hp.2]
  · nlinarith [mul_le_mul_of_nonpos_left h₂' h.le, hp.1]

/-- The direction of the height along a ray short of the band of its face. -/
theorem slotSign_mul_rayVelocity {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 - band)) :
    plan.slotSign k j * (plan.rayVelocity k j c).2.2 =
      Real.saturationSlope tiltRange (rayShare c * plan.legRise k j) *
          ((1 - deriv push (1 - c)) * (plan.slotSign k j * plan.legRise k j)) +
        ((1 - deriv push (1 - c)) / 3 - deriv push (1 - c) *
          (plan.slotSign k j *
            rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j))) / 200 := by
  rw [plan.rayVelocity_middle k j hc, leg_one_height]
  have := plan.slotSign_mul_self k j
  simp only [slotSign, legRise] at this ⊢
  linear_combination ((1 - deriv push (1 - c)) / 600) * this

/-- A leg at the band of its face moves towards it. -/
theorem slotSign_mul_deriv_band {u : ℝ} (hu : u ∈ Ioo (4 / 5 : ℝ) 1)
    (h : 1 - band ≤ shareAt u) : 0 < plan.slotSign k j * deriv (plan.legZ k j) u := by
  rw [deriv_legZ_ray hu, ← mul_assoc]
  refine mul_pos (plan.rayVelocity_end k j ⟨?_, (shareAt_mem ⟨by linarith [hu.1], hu.2⟩).2⟩).2.2
    (deriv_shareAt_pos u)
  simp only [band] at h
  norm_num [shiftBound]
  linarith

/-- **A leg that does not turn is strictly monotone.** -/
theorem legZ_deriv_straight (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (hn : ¬ plan.IsTurned k j) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < plan.slotSign k j * deriv (plan.legZ k j) u := by
  rcases lt_or_ge u (15 / 17) with h | h
  · rw [deriv_legZ_core hc hs.slow ⟨hu.1, h⟩]
    have h₁ : 0 < plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
        plan.slotSign k j := by
      rw [← abs_of_nonneg (not_lt.1 hn), abs_coreSign]
      linarith [hs.fast (plan.places.symm k)]
    linarith
  have hu' : u ∈ Ioo (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2⟩
  rcases le_or_gt (1 - band) (shareAt u) with hb | hb
  · exact slotSign_mul_deriv_band hu' hb
  have hm := shareAt_mem hu
  rw [deriv_legZ_ray hu', ← mul_assoc, slotSign_mul_rayVelocity ⟨hm.1, hb⟩]
  refine mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (Real.smoothSaturation.slope_mem _ _).1
    (mul_nonneg (rayShare_deriv_nonneg hm.2.le) (slotSign_mul_legRise_nonneg hc hs hn)))
    (div_pos (vertical_rate_pos (isSlope_quadSlope _) _ ⟨?_, ?_⟩) (by norm_num)))
    (deriv_shareAt_pos u)
  · exact deriv_push_ge _
  · exact deriv_push_le_one (by linarith [hm.2])

/-- The height of a straight leg is strictly monotone up to its end. -/
theorem strictMonoOn_legZ (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : ¬ plan.IsTurned k j) :
    StrictMonoOn (fun x => plan.slotSign k j * plan.legZ k j x) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_const.mul (plan.continuousOn_legZ k j)) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [deriv_const_mul_field]
  exact legZ_deriv_straight hc hs hn (Ioo_subset_Ico_self hx)

/-- A straight leg stays on its side of the middle level. -/
theorem slotSign_mul_legZ_pos (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (hn : ¬ plan.IsTurned k j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < plan.slotSign k j * (plan.legZ k j u - middleLevel (plan.places.symm k)) := by
  have hmono := strictMonoOn_legZ hc hs hn
  have h := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
  simp only [legZ_core (k := k) (j := j) hc hs.slow ⟨le_rfl, by norm_num⟩, DualModel.height,
    mul_zero, add_zero] at h
  have h₁ : 1 / 200 ≤ plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
      plan.slotSign k j := by
    rw [← abs_of_nonneg (not_lt.1 hn), abs_coreSign]
    exact hs.fast _
  linarith

/-- **Up to the band of its face a leg keeps next to its middle level.** -/
theorem abs_rayHeight_sub_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hb : band ≤ 1 - c) :
    |(cellMap plan.tiltMap (plan.places.symm k) (c • leg (faceSlot plan.places k j) 1)).2.2 -
      middleLevel (plan.places.symm k)| ≤ 1 / 160 := by
  rw [plan.cellMap_ray_middle k j hc hb]
  have h₁ := abs_le.1 (Real.smoothSaturation.abs_le (by norm_num [tiltRange] : (0 : ℝ) < tiltRange)
    (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)))
  obtain ⟨s₀, s₁⟩ := rayShare_mem hc
  obtain ⟨p₀, p₁⟩ := push_mem (d := 1 - c) (by linarith [hc.2])
  have hr := abs_le.1 ((isSlope_quadSlope (plan.places.symm k)).abs_rise_le
    (faceSlot plan.places k j))
  have hz := abs_le.1 (show |(leg (faceSlot plan.places k j) 1).2.2| ≤ 1 / 3 by
    rw [leg_one_height, abs_div, DualModel.abs_outward]; norm_num)
  simp only [tiltRange, shiftBound] at h₁ p₁
  simp only [tiltRange]
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hz.1 s₀, mul_le_mul_of_nonneg_left hz.2 s₀,
    mul_le_mul_of_nonneg_left hr.1 p₀, mul_le_mul_of_nonneg_left hr.2 p₀]

theorem abs_legZ_sub_le (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (hb : band ≤ 1 - shareAt u) :
    |plan.legZ k j u - middleLevel (plan.places.symm k)| ≤ 1 / 160 := by
  rcases lt_or_ge u (15 / 17) with h | h
  · rw [legZ_core hc hs ⟨hu.1, h⟩, add_sub_cancel_left, abs_div, abs_mul,
      DualModel.abs_height hu.1, abs_of_pos (by norm_num : (0 : ℝ) < 50), div_le_iff₀ (by norm_num)]
    nlinarith [hs (plan.places.symm k), abs_nonneg (plan.couponRate (plan.places.symm k))]
  · rw [legZ_eq_rayHeight (by linarith)]
    exact abs_rayHeight_sub_le (Ioo_subset_Icc_self (shareAt_mem hu)) hb

/-! ### A turn -/

/-- The direction of the height of a turning leg short of the last share. -/
theorem slotSign_mul_rayVelocity_turned {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (199 / 200)) :
    plan.slotSign k j * (plan.rayVelocity k j c).2.2 = 1 / 600 -
      Real.saturationSlope tiltRange (c * -(plan.slotSign k j * plan.legRise k j)) *
        -(plan.slotSign k j * plan.legRise k j) := by
  rw [slotSign_mul_rayVelocity ⟨hc.1, by simp only [band]; linarith [hc.2]⟩,
    deriv_push_eq_zero (by linarith [hc.2]), rayShare_of_le hc.2.le]
  have e : Real.saturationSlope tiltRange (c * plan.legRise k j) =
      Real.saturationSlope tiltRange (c * -(plan.slotSign k j * plan.legRise k j)) := by
    rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with h | h <;> rw [h]
    · rw [one_mul, mul_neg, Real.smoothSaturation.slope_neg]
    · rw [neg_one_mul, neg_neg]
  rw [e]
  ring

/-- **A turning leg turns once**, nondegenerately, and is then past the middle level up to the
band of its face. -/
theorem exists_turn (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j) :
    ∃ u₀ ∈ Ioo (15 / 17 : ℝ) 1,
      (∀ u ∈ Ico (0 : ℝ) u₀, plan.slotSign k j * deriv (plan.legZ k j) u < 0) ∧
      deriv (plan.legZ k j) u₀ = 0 ∧
      (∀ u ∈ Ioo u₀ (1 : ℝ), 0 < plan.slotSign k j * deriv (plan.legZ k j) u) ∧
      iteratedDeriv 2 (plan.legZ k j) u₀ ≠ 0 ∧
      ∀ u ∈ Ico u₀ (1 : ℝ), band ≤ 1 - shareAt u →
        plan.slotSign k j * (plan.legZ k j u - middleLevel (plan.places.symm k)) < 0 := by
  set δ := plan.slotSign k j
  set A := -(δ * plan.legRise k j) with hA
  obtain ⟨hA₁, hA₀⟩ : A ≤ 1 / 20 ∧ 1 / 160 ≤ A := by
    have := slotSign_mul_legRise_le hc hs ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hη : (0 : ℝ) < tiltRange := by norm_num [tiltRange]
  -- the slope at which the height turns
  have h600 : 1 / (600 * A) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  obtain ⟨v, hv, hslope⟩ := intermediate_value_Ioo' (show tiltRange ≤ 3 * tiltRange by linarith)
    (Real.smoothSaturation.contDiff_slope tiltRange).continuous.continuousOn
    (show 1 / (600 * A) ∈ Ioo _ _ by
      rwa [Real.smoothSaturation.slope_eq_one hη (abs_of_pos hη).le,
        Real.smoothSaturation.slope_eq_zero hη (by rw [abs_of_pos (by linarith)])])
  set c₀ := v / A with hc₀def
  have hc₀ : c₀ ∈ Ioo (18 / 1000 : ℝ) (199 / 200) := by
    simp only [tiltRange] at hv
    rw [hc₀def, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith [hv.1, hv.2]
  have hψ : ∀ c ∈ Ioo (0 : ℝ) (199 / 200),
      (c < c₀ → δ * (plan.rayVelocity k j c).2.2 < 0) ∧
        (c₀ < c → 0 < δ * (plan.rayVelocity k j c).2.2) := by
    intro c hcm
    rw [slotSign_mul_rayVelocity_turned hcm, ← hA]
    have e : 1 / 600 = Real.saturationSlope tiltRange v * A := by
      rw [hslope]; field_simp
    have hA' : 0 < A := by linarith
    rw [e]
    constructor <;> intro h
    · have hlt : c * A < v := by rwa [hc₀def, lt_div_iff₀ hA'] at h
      have : Real.saturationSlope tiltRange v < Real.saturationSlope tiltRange (c * A) := by
        rcases le_or_gt (c * A) tiltRange with h1 | h1
        · rw [Real.smoothSaturation.slope_eq_one hη (u := c * A)
            (by rw [abs_of_nonneg (mul_nonneg hcm.1.le hA'.le)]; exact h1), hslope]
          exact h600.2
        · exact strictAntiOn_saturationSlope hη ⟨h1.le, by linarith [hv.2]⟩
            (Ioo_subset_Icc_self hv) hlt
      nlinarith
    · have hlt : v < c * A := by rwa [hc₀def, div_lt_iff₀ hA'] at h
      have : Real.saturationSlope tiltRange (c * A) < Real.saturationSlope tiltRange v := by
        rcases le_or_gt (3 * tiltRange) (c * A) with h1 | h1
        · rw [Real.smoothSaturation.slope_eq_zero hη (h1.trans (le_abs_self _)), hslope]
          exact h600.1
        · exact strictAntiOn_saturationSlope hη (Ioo_subset_Icc_self hv)
            ⟨by linarith [hv.1], h1.le⟩ hlt
      nlinarith
  -- the time of the turn
  have hmono : StrictMono shareAt := strictMono_of_deriv_pos deriv_shareAt_pos
  have hlow : shareAt (15 / 17) = 18 / 1000 := by
    rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num [innerRadiusSq])
        (by norm_num [innerRadiusSq, outerRadiusSq]))]
    norm_num
  have hone : shareAt 1 = 1 := by
    rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num [innerRadiusSq, outerRadiusSq])).2
        (by norm_num [innerRadiusSq, outerRadiusSq]))]
    norm_num
  obtain ⟨u₀, hu₀, he⟩ := intermediate_value_Ioo (show (15 / 17 : ℝ) ≤ 1 by norm_num)
    contDiff_shareAt.continuous.continuousOn
    (show c₀ ∈ Ioo _ _ by rw [hlow, hone]; exact ⟨hc₀.1, by linarith [hc₀.2]⟩)
  have hray : ∀ {u}, u ∈ Ioo (4 / 5 : ℝ) 1 →
      δ * deriv (plan.legZ k j) u = δ * (plan.rayVelocity k j (shareAt u)).2.2 * deriv shareAt u :=
    fun {u} hu => by rw [deriv_legZ_ray hu, mul_assoc]
  refine ⟨u₀, hu₀, fun u hu => ?_, ?_, fun u hu => ?_, ?_, fun u hu hb => ?_⟩
  · rcases lt_or_ge u (15 / 17) with h | h
    · rw [deriv_legZ_core hc hs.slow ⟨hu.1, h⟩]
      have : plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) * δ < 0 := ht
      linarith
    · rw [hray ⟨by linarith, by linarith [hu.2, hu₀.2]⟩]
      have hlt : shareAt u < c₀ := he ▸ hmono hu.2
      exact mul_neg_of_neg_of_pos ((hψ _ ⟨(shareAt_mem ⟨hu.1, by linarith [hu.2, hu₀.2]⟩).1,
        by linarith [hc₀.2]⟩).1 hlt) (deriv_shareAt_pos u)
  · have e := slotSign_mul_rayVelocity_turned (plan := plan) (k := k) (j := j)
      (c := c₀) ⟨by linarith [hc₀.1], hc₀.2⟩
    rw [← hA, show c₀ * A = v by rw [hc₀def]; field_simp, hslope] at e
    have h0 : (plan.rayVelocity k j c₀).2.2 = 0 := by
      have h1 : (1 : ℝ) / 600 - 1 / (600 * A) * A = 0 := by field_simp; ring
      rw [h1] at e
      exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul_eq_one (plan.slotSign_mul_self k j))
    rw [deriv_legZ_ray ⟨by linarith [hu₀.1], hu₀.2⟩, he, h0, zero_mul]
  · have hu' : u ∈ Ioo (4 / 5 : ℝ) 1 := ⟨by linarith [hu.1, hu₀.1], hu.2⟩
    have hgt : c₀ < shareAt u := he ▸ hmono hu.1
    have hm := shareAt_mem (u := u) ⟨by linarith [hu'.1], hu.2⟩
    rcases le_or_gt (1 - band) (shareAt u) with hb | hb
    · exact slotSign_mul_deriv_band hu' hb
    rw [hray hu']
    refine mul_pos ?_ (deriv_shareAt_pos u)
    rcases lt_or_ge (shareAt u) (199 / 200) with h | h
    · exact (hψ _ ⟨hm.1, h⟩).2 hgt
    · rw [slotSign_mul_rayVelocity ⟨hm.1, hb⟩]
      have hs₁ : 199 / 200 ≤ rayShare (shareAt u) := by
        rw [← rayShare_of_le (c := 199 / 200) le_rfl]
        exact monotoneOn_rayShare (show (199 / 200 : ℝ) ≤ 1 by norm_num) hm.2.le h
      have h0 : Real.saturationSlope tiltRange (rayShare (shareAt u) * plan.legRise k j) = 0 := by
        refine Real.smoothSaturation.slope_eq_zero hη ?_
        have habs : |plan.legRise k j| = A := by
          rw [← one_mul |plan.legRise k j|, ← plan.abs_slotSign k j, ← abs_mul,
            abs_of_nonpos (by linarith)]
        rw [abs_mul, habs, abs_of_nonneg (by linarith)]
        simp only [tiltRange]
        nlinarith
      rw [h0, zero_mul, zero_add]
      exact div_pos (vertical_rate_pos (isSlope_quadSlope _) _
        ⟨deriv_push_ge _, deriv_push_le_one (by linarith [hm.2])⟩) (by norm_num)
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (plan.legZ k j) =ᶠ[𝓝 u₀] fun u =>
        δ * ((1 / 600 - Real.saturationSlope tiltRange (shareAt u * A) * A) * deriv shareAt u) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show u₀ ∈ Ioo (4 / 5 : ℝ) 1 from
          ⟨by linarith [hu₀.1], hu₀.2⟩),
        contDiff_shareAt.continuous.continuousAt.eventually (gt_mem_nhds (he.symm ▸ hc₀.2))]
        with u hu hu'
      rw [deriv_legZ_ray hu, hA, ← slotSign_mul_rayVelocity_turned
        ⟨(shareAt_mem ⟨by linarith [hu.1], hu.2⟩).1, hu'⟩]
      linear_combination (-(plan.rayVelocity k j (shareAt u)).2.2 * deriv shareAt u) *
        plan.slotSign_mul_self k j
    rw [hev.deriv_eq]
    obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_saturationSlope hη hv
    have hcv : shareAt u₀ * A = v := by rw [he, hc₀def]; field_simp
    have h₁ : HasDerivAt (fun u => Real.saturationSlope tiltRange (shareAt u * A))
        (d * (deriv shareAt u₀ * A)) u₀ :=
      hD.comp_of_eq u₀ ((contDiff_shareAt.differentiable (by simp) u₀).hasDerivAt.mul_const A) hcv.symm
    have hφ : DifferentiableAt ℝ (deriv shareAt) u₀ :=
      (contDiff_shareAt.iterate_deriv 1).differentiable (by simp) u₀
    have h₂ := (((h₁.mul_const A).const_sub (1 / 600 : ℝ)).mul hφ.hasDerivAt).const_mul δ
    refine ne_of_eq_of_ne h₂.deriv ?_
    simp only [hcv, hslope]
    have hδ : δ ≠ 0 := left_ne_zero_of_mul_eq_one (plan.slotSign_mul_self k j)
    have hA' : A ≠ 0 := by linarith
    have : (1 : ℝ) / 600 - 1 / (600 * A) * A = 0 := by field_simp; ring
    rw [this, zero_mul, add_zero]
    exact mul_ne_zero hδ (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hd.ne
      (mul_ne_zero (deriv_shareAt_pos u₀).ne' hA')) hA')) (deriv_shareAt_pos u₀).ne')
  · rw [legZ_eq_rayHeight (by linarith [hu.1, hu₀.1])]
    have hm := shareAt_mem (u := u) ⟨by linarith [hu.1, hu₀.1], hu.2⟩
    rw [plan.cellMap_ray_middle k j (Ioo_subset_Icc_self hm) hb, leg_one_height]
    set s := rayShare (shareAt u)
    have hge : c₀ ≤ s := by
      rw [← rayShare_of_le hc₀.2.le]
      exact monotoneOn_rayShare (show c₀ ≤ 1 by linarith [hc₀.2]) hm.2.le (he ▸ hmono.monotone hu.1)
    obtain ⟨-, hs₁⟩ := rayShare_mem (Ioo_subset_Icc_self hm)
    have hsat : tiltRange ≤ Real.smoothSaturation tiltRange (s * A) := by
      have h := Real.smoothSaturation.monotone tiltRange (show tiltRange ≤ s * A by
        have : v ≤ s * A := by rwa [hc₀def, div_le_iff₀ (by linarith)] at hge
        linarith [hv.1])
      rwa [Real.smoothSaturation.of_abs_le hη (abs_of_pos hη).le] at h
    have hodd : δ * Real.smoothSaturation tiltRange
        (s * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) =
          -Real.smoothSaturation tiltRange (s * A) := by
      change δ * Real.smoothSaturation tiltRange (s * plan.legRise k j) = _
      rw [hA]
      rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with h | h <;> rw [show δ = _ from h]
      · rw [one_mul, one_mul, mul_neg, Real.smoothSaturation.neg, neg_neg]
      · rw [neg_one_mul, neg_one_mul, neg_neg]
    obtain ⟨p₀, -⟩ := push_mem (d := 1 - shareAt u) (by linarith [hm.2])
    have hr := outward_mul_rise (isSlope_quadSlope (plan.places.symm k)) (faceSlot plan.places k j)
    have hδ := plan.slotSign_mul_self k j
    simp only [tiltRange] at hsat hodd ⊢
    simp only [slotSign] at hδ
    change plan.slotSign k j * _ < 0
    simp only [slotSign, δ] at hodd ⊢
    nlinarith [mul_le_mul_of_nonneg_left hr p₀]

end PatternPlan

end DefectTQFT.MoveBall

end
