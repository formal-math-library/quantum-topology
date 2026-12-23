/-
The ports of the picture and the side vectors of its ribbons in space.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.PictureCurves

/-!
# Ports and sides

At their ports the curves of the picture run straight across the bases.  Next to a curve there is
a vector with normal coordinate zero that is on the band: to the left of the curve in the tilted
drawing and in a right-handed frame with the velocity and the normal.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.velocitySign`, `pictureVelocity`: the velocity in the
  direction of a ribbon.
* `SkeinStructure.GraphBasis.Pairing.pictureSide`: the vector on the band.

## Main results

* `SkeinStructure.GraphBasis.Pairing.exists_deriv_pictureCurve_level`: straight ends.
* `SkeinStructure.GraphBasis.Pairing.exists_sideGain`, `det3_pictureSide_pos`,
  `pictureSide_left`: the side vectors are side vectors and point to the left.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set Filter
open DGGPR.Spanning (legPlace)
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_mid loopProfile_of_le loopProfile_of_ge)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable {G n : ℕ} {c : ℝ}

/-- Where a cutoff takes its least or its greatest value it is stationary. -/
theorem hasDerivAt_cutoff_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a ∨ b ≤ t) :
    HasDerivAt (smoothStep a b) 0 t := by
  have hd := ((contDiff_smoothStep a b).differentiable (by simp) t).hasDerivAt
  have h0 : deriv (smoothStep a b) t = 0 := by
    rcases ht with h | h
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [smoothStep_of_le hab h]; exact smoothStep_nonneg _ _ _)
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [smoothStep_of_ge hab h]; exact smoothStep_le_one _ _ _)
  exact h0 ▸ hd

/-- On the lower coupon its fan is stationary. -/
theorem hasDerivAt_lowerFan_eq_zero {y : ℝ} (h : y ≤ -(3 / 2)) : HasDerivAt lowerFan 0 y := by
  have h1 := (hasDerivAt_cutoff_eq_zero
    (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num) (Or.inl h)).const_sub 1
  exact neg_zero (G := ℝ) ▸ h1

/-- On the upper coupon its fan is stationary. -/
theorem hasDerivAt_upperFan_eq_zero {y : ℝ} (h : upperLevel G ≤ y) :
    HasDerivAt (upperFan G) 0 y :=
  hasDerivAt_cutoff_eq_zero (by linarith [upperLevel_pos G]) (Or.inr h)

/-- A curve whose abscissa is an affine function of a cutoff of its ordinate runs straight where
the cutoff is stationary. -/
theorem deriv_fst_eq_zero {γ : ℝ → ℝ × ℝ × ℝ} {F : ℝ → ℝ} {s p q : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hF : HasDerivAt F 0 (γ s).2.1)
    (h : (fun t => (γ t).1) =ᶠ[𝓝 s] fun t => p + F (γ t).2.1 * q) : (deriv γ s).1 = 0 := by
  have h1 : HasDerivAt (fun t => (γ t).1) (deriv γ s).1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt :)
  have h2 : HasDerivAt (fun t => (γ t).2.1) (deriv γ s).2.1 s :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt :)
  have h3 : HasDerivAt (fun t => p + F (γ t).2.1 * q) (0 * (deriv γ s).2.1 * q) s :=
    ((hF.comp s h2).mul_const q).const_add p
  rw [(h1.congr_of_eventuallyEq h.symm).unique h3]
  ring

/-- A leg leaves the lower coupon straight. -/
theorem deriv_lowerLeg_zero (i : Fin n) : ∃ a, deriv (lowerLeg G n i) 0 = (0, a, 0) := by
  have hy : lowerLegOrdinate 0 = -(3 / 2) := by
    rw [lowerLegOrdinate, smoothStep_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    ring
  have hz : deriv (lowerLegDepth G) 0 = 0 := by
    have e : lowerLegDepth G =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
      rw [lowerLegDepth, smoothStep_of_le (by norm_num) (le_of_lt hs), mul_zero, mul_zero]
    rw [e.deriv_eq, deriv_const]
  refine ⟨deriv lowerLegOrdinate 0, Prod.ext ?_ ?_⟩
  · refine deriv_fst_eq_zero ((contDiff_lowerLeg G n i).differentiable (by simp) 0)
      (hasDerivAt_lowerFan_eq_zero (show lowerLegOrdinate 0 ≤ _ from hy.le))
      (Eventually.of_forall fun t => ?_) (p := markPlace n i)
      (q := portPlace G (n + 2 * G) (rowPort G n i) - markPlace n i)
    rfl
  · rw [deriv_lowerLeg_snd, hz]

/-- A leg comes to the upper coupon straight. -/
theorem deriv_upperLeg_straight (i : Fin n) : ∃ a, deriv (upperLeg G n i) 1 = (0, a, 0) := by
  obtain ⟨a, b, -, hd⟩ := deriv_upperLeg_one G n i
  have h0 : (deriv (upperLeg G n i) 1).1 = 0 := by
    refine deriv_fst_eq_zero ((contDiff_upperLeg G n i).differentiable (by simp) 1)
      (hasDerivAt_upperFan_eq_zero (G := G)
        (show upperLevel G ≤ upperLegOrdinate G 1 from ?_))
      (Eventually.of_forall fun t => ?_) (p := markPlace n i)
      (q := portPlace G (n + 2 * G) (rowPort G n i) - markPlace n i)
    · rw [upperLegOrdinate_of_ge G (by norm_num), mul_one]
    · rfl
  exact ⟨b, by rw [hd] at h0 ⊢; simp_all⟩

/-- A loop is straight at its feet. -/
theorem deriv_loop_level (j : Fin G) (e : Bool) :
    ∃ a, deriv (loop G n j) (level e) = (0, a, 0) := by
  have hy : loopOrdinate G j (level e) = -(3 / 2) := by
    cases e <;> simp [loopOrdinate, level]
  refine ⟨loopRise G j * (π * cos (π * level e)), Prod.ext ?_ (deriv_loop_snd G n j _)⟩
  have hp : loopProfile =ᶠ[𝓝 (level e)] fun _ => (if e then -1 else 1 : ℝ) := by
    cases e
    · filter_upwards [Iio_mem_nhds (show level false < 1 / 8 by norm_num [level])] with s hs
      simp [loopProfile_of_le (le_of_lt hs)]
    · filter_upwards [Ioi_mem_nhds (show 7 / 8 < level true by norm_num [level])] with s hs
      simp [loopProfile_of_ge (le_of_lt hs)]
  refine deriv_fst_eq_zero ((contDiff_loop G n j).differentiable (by simp) _)
    (hasDerivAt_lowerFan_eq_zero (show loopOrdinate G j (level e) ≤ _ from hy.le))
    (hp.mono fun t ht => ?_) (p := centre j - 29 / 20 * (if e then -1 else 1))
    (q := (1 + (if e then -1 else 1)) / 2 * footShift G n j false (centre j - 29 / 20) +
      (1 - (if e then -1 else 1)) / 2 * footShift G n j true (centre j + 29 / 20))
  show (loop G n j t).1 = _
  simp only [loop, ht]

/-- A hook is straight at its feet. -/
theorem deriv_hook_straight (j : Fin G) (e : Bool) :
    ∃ a, deriv (hook G n j) (level e) = (0, a, 0) := by
  obtain ⟨a, b, -, hd⟩ := deriv_hook_level G n j e
  have hy : hookOrdinate G j (level e) = upperLevel G := by
    cases e <;> norm_num [hookOrdinate, level]
  have hw := hookWidth_pos G
  have hw' := hookWidth_le (G := G)
  have hp : hookProfile G =ᶠ[𝓝 (level e)] fun _ => (if e then -1 else 1 : ℝ) := by
    cases e
    · filter_upwards [Iio_mem_nhds (show level false < 1 / 4 by norm_num [level])] with s hs
      have hle : (2 * s - 1) / hookWidth G ≤ -1 := by
        rw [div_le_iff₀ hw]
        linarith [show s < 1 / 4 from hs]
      simp [hookProfile, loopProfile_of_le (show (1 + (2 * s - 1) / hookWidth G) / 2 ≤ 1 / 8 by
        linarith)]
    · filter_upwards [Ioi_mem_nhds (show 3 / 4 < level true by norm_num [level])] with s hs
      have hle : 1 ≤ (2 * s - 1) / hookWidth G := by
        rw [le_div_iff₀ hw]
        linarith [show 3 / 4 < s from hs]
      simp [hookProfile, loopProfile_of_ge (show 7 / 8 ≤ (1 + (2 * s - 1) / hookWidth G) / 2 by
        linarith)]
  have h0 : (deriv (hook G n j) (level e)).1 = 0 := by
    refine deriv_fst_eq_zero ((contDiff_hook G n j).differentiable (by simp) _)
      (hasDerivAt_upperFan_eq_zero (G := G)
        (show upperLevel G ≤ hookOrdinate G j (level e) from hy.ge))
      (hp.mono fun t ht => ?_) (p := centre j + 1 / 24 - 7 / 24 * (if e then -1 else 1))
      (q := (1 + (if e then -1 else 1)) / 2 * footShift G n j false (centre j - 1 / 4) +
        (1 - (if e then -1 else 1)) / 2 * footShift G n j true (centre j + 1 / 3))
    show (hook G n j t).1 = _
    simp only [hook, ht]
  have hs2 := congrArg Prod.snd hd
  simp only [Prod.smul_snd] at hs2
  refine ⟨-outward e * -b, Prod.ext h0 ?_⟩
  have := congrArg (fun w : ℝ × ℝ => -outward e • w) hs2
  simp only [smul_smul] at this
  cases e <;> simpa [outward] using this

/-- The ribbons run straight across the bases at their ends. -/
theorem exists_deriv_pictureCurve_level (r : Fin (n + (G + G))) (e : Bool) :
    ∃ a, deriv (pictureCurve G n r) (level e) = (0, a, 0) := by
  induction r using pictureRibbon_cases with
  | hleg i =>
    rw [pictureCurve_leg]
    cases e
    · obtain ⟨a, ha⟩ := deriv_lowerLeg_zero (G := G) i
      refine ⟨2 * a, ?_⟩
      rw [deriv_joinedLeg_lower i (by norm_num [level])]
      norm_num [level, ha]
    · obtain ⟨a, ha⟩ := deriv_upperLeg_straight (G := G) i
      refine ⟨2 * a, ?_⟩
      rw [deriv_joinedLeg_upper i (by norm_num [level])]
      norm_num [level, ha]
  | hloop j => rw [pictureCurve_loop]; exact deriv_loop_level j e
  | hhook j => rw [pictureCurve_hook]; exact deriv_hook_straight j e

/-! ### The side vectors -/

/-- The sign of the velocity in the direction of a ribbon. -/
def velocitySign (dir : Fin n → Bool) : Fin (n + (G + G)) → ℝ :=
  pictureCases n G (fun i => outward (dir i)) (fun _ => -1) (fun _ => -1)

/-- The velocity in the direction of a ribbon of the picture. -/
def pictureVelocity (G : ℕ) (dir : Fin n → Bool) (r : Fin (n + (G + G))) (s : ℝ) : ℝ × ℝ × ℝ :=
  velocitySign dir r • deriv (pictureCurve G n r) s

/-- The vector on the band of a ribbon: along a leg it is horizontal in the drawing; the gain `K`
weighs the abscissa of the velocity on loops and hooks. -/
def pictureSide (G : ℕ) (c K : ℝ) (dir : Fin n → Bool) (r : Fin (n + (G + G))) (s : ℝ) :
    ℝ × ℝ × ℝ :=
  pictureCases n G
    (fun _ => ((-((pictureVelocity G dir r s).2.1 + c * (pictureVelocity G dir r s).2.2), 0, 0) :
      ℝ × ℝ × ℝ))
    (fun _ => (-(pictureVelocity G dir r s).2.1, K * (pictureVelocity G dir r s).1, 0))
    (fun _ => (-(pictureVelocity G dir r s).2.1, K * (pictureVelocity G dir r s).1, 0)) r

/-- The sign of a velocity squares to one. -/
theorem velocitySign_sq (dir : Fin n → Bool) (r : Fin (n + (G + G))) :
    velocitySign dir r * velocitySign dir r = 1 := by
  induction r using pictureRibbon_cases with
  | hleg i => rw [velocitySign, pictureCases_leg]; cases dir i <;> simp [outward]
  | hloop j => rw [velocitySign, pictureCases_loop]; norm_num
  | hhook j => rw [velocitySign, pictureCases_hook]; norm_num

/-- The velocities in the direction of the ribbons are smooth. -/
theorem contDiff_pictureVelocity (dir : Fin n → Bool) (r : Fin (n + (G + G))) :
    ContDiff ℝ ∞ (pictureVelocity G dir r) :=
  (contDiff_infty_iff_deriv.1 (contDiff_pictureCurve r)).2.const_smul _

/-- The side vectors are smooth. -/
theorem contDiff_pictureSide (c K : ℝ) (dir : Fin n → Bool) (r : Fin (n + (G + G))) :
    ContDiff ℝ ∞ (pictureSide G c K dir r) := by
  have h := contDiff_pictureVelocity (G := G) dir r
  induction r using pictureRibbon_cases with
  | hleg i =>
    unfold pictureSide
    simp only [pictureCases_leg]
    generalize pictureVelocity G dir _ = v at h ⊢
    fun_prop
  | hloop j =>
    unfold pictureSide
    simp only [pictureCases_loop]
    generalize pictureVelocity G dir _ = v at h ⊢
    fun_prop
  | hhook j =>
    unfold pictureSide
    simp only [pictureCases_hook]
    generalize pictureVelocity G dir _ = v at h ⊢
    fun_prop

/-- At a port the side runs along the base. -/
theorem pictureSide_level (c K : ℝ) (dir : Fin n → Bool) (r : Fin (n + (G + G))) (e : Bool) :
    pictureSide G c K dir r (level e) = (-(pictureVelocity G dir r (level e)).2.1, 0, 0) := by
  obtain ⟨a, ha⟩ := exists_deriv_pictureCurve_level r e
  induction r using pictureRibbon_cases with
  | hleg i => simp [pictureSide, pictureCases_leg, pictureVelocity, ha]
  | hloop j => simp [pictureSide, pictureCases_loop, pictureVelocity, ha]
  | hhook j => simp [pictureSide, pictureCases_hook, pictureVelocity, ha]

/-- The height along a joined leg rises. -/
theorem deriv_joinedLeg_height_pos (hc : IsSmallTilt G c) (i : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (deriv (joinedLeg G n i) u).2.1 + c * (deriv (joinedLeg G n i) u).2.2 := by
  rcases le_total u (1 / 2) with h | h
  · have := deriv_lowerLegHeight_pos G (c := c) hc.pos
      (show 2 * u ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith⟩)
    rw [deriv_lowerLegHeight] at this
    rw [deriv_joinedLeg_lower i (by linarith)]
    simp only [Prod.smul_snd, deriv_lowerLeg_snd, Prod.smul_mk, smul_eq_mul]
    linarith
  · have := hc.deriv_upperLegHeight_pos
      (show 2 * u - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [hu.2]⟩)
    rw [deriv_upperLegHeight] at this
    rw [deriv_joinedLeg_upper i (by linarith)]
    simp only [Prod.smul_snd, deriv_upperLeg_snd, Prod.smul_mk, smul_eq_mul]
    linarith

/-- The gains of the sides serve on one hook when small negative products are outweighed. -/
theorem exists_gain {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f s = 0 → 0 < g s) :
    ∀ᶠ K in atTop, ∀ s ∈ Icc (0 : ℝ) 1, 0 < K * f s ^ 2 + g s := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ {s | g s ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hg continuous_const)
  rcases (Icc (0 : ℝ) 1 ∩ {s | g s ≤ 0}).eq_empty_or_nonempty with he | hne
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK s hs
    have : ¬ g s ≤ 0 := fun hle => he.le ⟨hs, hle⟩
    nlinarith [sq_nonneg (f s), not_le.1 this]
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hne (hf.pow 2).continuousOn
  obtain ⟨b, hb, hbmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hg.continuousOn
  have hpos : 0 < f a ^ 2 := by
    refine pow_two_pos_of_ne_zero fun h0 => ?_
    exact absurd (h a ha.1 h0) (not_lt.2 ha.2)
  filter_upwards [eventually_gt_atTop (max 0 (-g b / f a ^ 2))] with K hK s hs
  rw [max_lt_iff] at hK
  rcases le_or_gt (g s) 0 with hle | hlt
  · have h1 : f a ^ 2 ≤ f s ^ 2 := hmin ⟨hs, hle⟩
    have h2 : g b ≤ g s := hbmin hs
    have h3 := (div_lt_iff₀ hpos).1 hK.2
    nlinarith [mul_le_mul_of_nonneg_left h1 hK.1.le]
  · nlinarith [mul_nonneg hK.1.le (sq_nonneg (f s))]

/-- Where a hook stands upright in the drawing it rises or falls with its ordinate. -/
theorem mul_height_pos_of_deriv_fst_eq_zero (hc : IsSmallTilt G c) (j : Fin G) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : (deriv (hook G n j) s).1 = 0) :
    0 < (deriv (hook G n j) s).2.1 *
      ((deriv (hook G n j) s).2.1 + c * (deriv (hook G n j) s).2.2) := by
  have hd := ((contDiff_hook G n j).differentiable (by simp) s).hasDerivAt
  have h2 : (deriv (hook G n j) s).2.1 = (upperLevel G - stagger G j) * (4 * (2 * s - 1)) :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt s hd :).unique (hasDerivAt_hookOrdinate G j s) :)
  have h3 : (deriv (hook G n j) s).2.2 = deriv (hookDepth G j) s :=
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt s hd :).unique
        ((contDiff_hookDepth G j).differentiable (by simp) s).hasDerivAt :)
  have hY := four_le_upperLevel G
  obtain ⟨g0, g1⟩ := stagger_mem G j
  have hw := hookWidth_pos G
  have hw' := hookWidth_le (G := G)
  rcases lt_or_ge |2 * s - 1| (hookWidth G / 4) with hu | hu
  · exfalso
    obtain ⟨u0, u1⟩ := abs_lt.1 hu
    have harg : (1 + (2 * s - 1) / hookWidth G) / 2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      constructor
      · have : -(1 / 2 : ℝ) < (2 * s - 1) / hookWidth G := by rw [lt_div_iff₀ hw]; linarith
        linarith
      · have : (2 * s - 1) / hookWidth G < 1 / 2 := by rw [div_lt_iff₀ hw]; linarith
        linarith
    have hev : (fun t => (hook G n j t).1) =ᶠ[𝓝 s]
        fun t => centre j + 1 / 24 - 7 / 24 * cos (π * ((1 + (2 * t - 1) / hookWidth G) / 2)) := by
      have hcO : Continuous (hookOrdinate G j) := by unfold hookOrdinate; fun_prop
      have hq : Continuous fun t : ℝ => (1 + (2 * t - 1) / hookWidth G) / 2 := by fun_prop
      filter_upwards [(hcO.tendsto _).eventually (Iio_mem_nhds
          (show hookOrdinate G j s < 15 / 16 * upperLevel G by
            have hsq : (2 * s - 1) ^ 2 ≤ 1 / 4 := by nlinarith
            simp only [hookOrdinate]
            nlinarith)),
        (hq.tendsto _).eventually (Ioo_mem_nhds harg.1 harg.2)] with t ht ht'
      simp [hook, hookProfile, upperFan_of_le G (le_of_lt ht), loopProfile_mid ht'.1.le ht'.2.le]
    have hlin : HasDerivAt (fun t : ℝ => π * ((1 + (2 * t - 1) / hookWidth G) / 2))
        (π * (2 / hookWidth G / 2)) s := by
      simpa using (((((hasDerivAt_id s).const_mul 2).sub_const 1).div_const
        (hookWidth G)).const_add 1 |>.div_const 2).const_mul π
    have hx := (((hasDerivAt_cos _).comp s hlin).const_mul (7 / 24 : ℝ)).const_sub
      (centre j + 1 / 24)
    have h1 : HasDerivAt (fun t => (hook G n j t).1) (deriv (hook G n j) s).1 s :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd :)
    rw [(h1.congr_of_eventuallyEq hev.symm).unique hx] at h
    have hsin : 0 < sin (π * ((1 + (2 * s - 1) / hookWidth G) / 2)) :=
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith [harg.1]))
        (mul_lt_of_lt_one_right pi_pos (by linarith [harg.2]))
    simp [hsin.ne', pi_ne_zero, hw.ne'] at h
  · rw [h2, h3]
    have hsl := hc.slide j s hs
    have hb : (upperLevel G - 1) * hookWidth G <
        |(upperLevel G - stagger G j) * (4 * (2 * s - 1))| := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < upperLevel G - stagger G j by linarith),
        abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      nlinarith
    have hcz : |c * deriv (hookDepth G j) s| <
        |(upperLevel G - stagger G j) * (4 * (2 * s - 1))| := by
      rw [abs_mul, abs_of_pos hc.pos]
      exact hsl.trans hb
    rcases lt_or_ge 0 ((upperLevel G - stagger G j) * (4 * (2 * s - 1))) with hp | hp
    · rw [abs_of_pos hp] at hcz
      exact mul_pos hp (by linarith [neg_abs_le (c * deriv (hookDepth G j) s)])
    · rw [abs_of_nonpos hp] at hcz
      exact mul_pos_of_neg_of_neg (by linarith [abs_nonneg (c * deriv (hookDepth G j) s)])
        (by linarith [le_abs_self (c * deriv (hookDepth G j) s)])

/-- A gain exists for which all sides of hooks are on the bands and on the left. -/
theorem exists_sideGain (hc : IsSmallTilt G c) :
    ∃ K, 0 < K ∧ ∀ j : Fin G, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < K * (deriv (hook G n j) s).1 ^ 2 + (deriv (hook G n j) s).2.1 *
        ((deriv (hook G n j) s).2.1 + c * (deriv (hook G n j) s).2.2) := by
  have hd : ∀ j : Fin G, Continuous (deriv (hook G n j)) := fun j =>
    (contDiff_infty_iff_deriv.1 (contDiff_hook G n j)).2.continuous
  obtain ⟨K, hK, hK0⟩ := ((eventually_all.2 fun j : Fin G =>
    exists_gain (f := fun s => (deriv (hook G n j) s).1)
      (g := fun s => (deriv (hook G n j) s).2.1 *
        ((deriv (hook G n j) s).2.1 + c * (deriv (hook G n j) s).2.2))
      ((hd j).fst) ((hd j).snd.fst.mul ((hd j).snd.fst.add (continuous_const.mul (hd j).snd.snd)))
      fun s hs h => mul_height_pos_of_deriv_fst_eq_zero hc j hs h).and
        (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨K, hK0, hK⟩

variable {K : ℝ}

/-- **The side vectors are on the bands**: with velocity and normal they are right-handed. -/
theorem det3_pictureSide_pos (hc : IsSmallTilt G c) (dir : Fin n → Bool) (hK : 0 < K)
    (r : Fin (n + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < det3 (pictureVelocity G dir r s) (pictureSide G c K dir r s)
      (pictureNormal G n r s) := by
  have hsq := velocitySign_sq (G := G) dir r
  induction r using pictureRibbon_cases with
  | hleg i =>
    rw [pictureSide, pictureCases_leg, pictureNormal_leg, pictureVelocity, pictureCurve_leg]
    set d := velocitySign dir (pictureLeg n G i)
    have key : ∀ {v : ℝ × ℝ × ℝ} {a b : ℝ}, (a ≠ 0 ∨ b ≠ 0) → v.2 = (2 * a, 2 * b) →
        0 < v.2.1 + c * v.2.2 →
        0 < det3 (d • v) ((-((d • v).2.1 + c * (d • v).2.2), 0, 0) : ℝ × ℝ × ℝ) (0, -b, a) := by
      intro v a b hab hv hpos
      have hab' : 0 < a ^ 2 + b ^ 2 := by rcases hab with h | h <;> positivity
      have e1 := congrArg Prod.fst hv
      have e2 := congrArg Prod.snd hv
      simp only at e1 e2
      simp [det3, e1, e2] at hpos ⊢
      nlinarith [mul_pos hab' hpos]
    have hpos := deriv_joinedLeg_height_pos hc i hs
    rcases le_total s (1 / 2) with h | h
    · rw [(joinedLeg_of_lt i (by linarith)).2]
      refine key (deriv_lowerLeg_ne_zero G ⟨by linarith [hs.1], by linarith⟩) ?_ hpos
      rw [deriv_joinedLeg_lower i (by linarith), Prod.smul_snd, deriv_lowerLeg_snd]
      simp
    · rw [(joinedLeg_of_gt i (by linarith)).2]
      refine key (by simpa [deriv_upperLeg_snd] using deriv_upperLeg_ne_zero G n i (2 * s - 1))
        ?_ hpos
      rw [deriv_joinedLeg_upper i (by linarith), Prod.smul_snd, deriv_upperLeg_snd]
      simp
  | hloop j =>
    rw [pictureSide, pictureCases_loop, pictureNormal_loop, pictureVelocity, pictureCurve_loop]
    set d := velocitySign dir (pictureLoop n G j)
    simp [det3]
    rcases deriv_loop_ne_zero G n j hs with h | h
    · nlinarith [mul_pos hK (pow_two_pos_of_ne_zero h), sq_nonneg (deriv (loop G n j) s).2.1]
    · nlinarith [pow_two_pos_of_ne_zero h, mul_nonneg hK.le (sq_nonneg (deriv (loop G n j) s).1)]
  | hhook j =>
    rw [pictureSide, pictureCases_hook, pictureNormal_hook, pictureVelocity, pictureCurve_hook]
    set d := velocitySign dir (pictureHook n G j)
    simp [det3]
    rcases deriv_hook_ne_zero G n j s with h | h
    · nlinarith [mul_pos hK (pow_two_pos_of_ne_zero h), sq_nonneg (deriv (hook G n j) s).2.1]
    · nlinarith [pow_two_pos_of_ne_zero h, mul_nonneg hK.le (sq_nonneg (deriv (hook G n j) s).1)]

/-- **The side vectors point to the left** in the drawing. -/
theorem pictureSide_left (hc : IsSmallTilt G c) (dir : Fin n → Bool) (hK : 0 < K)
    (hgain : ∀ j : Fin G, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < K * (deriv (hook G n j) s).1 ^ 2 + (deriv (hook G n j) s).2.1 *
        ((deriv (hook G n j) s).2.1 + c * (deriv (hook G n j) s).2.2))
    (r : Fin (n + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (pictureSide G c K dir r s).2.2 = 0 ∧
      0 < (pictureVelocity G dir r s).1 * (pictureSide G c K dir r s).2.1 -
        ((pictureVelocity G dir r s).2.1 + c * (pictureVelocity G dir r s).2.2) *
          (pictureSide G c K dir r s).1 := by
  have hsq := velocitySign_sq (G := G) dir r
  induction r using pictureRibbon_cases with
  | hleg i =>
    simp only [pictureSide, pictureCases_leg, pictureVelocity, pictureCurve_leg]
    set d := velocitySign dir (pictureLeg n G i)
    refine ⟨trivial, ?_⟩
    have h := deriv_joinedLeg_height_pos hc i hs
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_pos h h]
  | hloop j =>
    simp only [pictureSide, pictureCases_loop, pictureVelocity, pictureCurve_loop]
    set d := velocitySign dir (pictureLoop n G j)
    refine ⟨trivial, ?_⟩
    have hz : (deriv (loop G n j) s).2.2 = 0 := by rw [deriv_loop_snd]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hz]
    rcases deriv_loop_ne_zero G n j hs with h | h
    · nlinarith [mul_pos hK (pow_two_pos_of_ne_zero h), sq_nonneg (deriv (loop G n j) s).2.1]
    · nlinarith [pow_two_pos_of_ne_zero h, mul_nonneg hK.le (sq_nonneg (deriv (loop G n j) s).1)]
  | hhook j =>
    simp only [pictureSide, pictureCases_hook, pictureVelocity, pictureCurve_hook]
    set d := velocitySign dir (pictureHook n G j)
    refine ⟨trivial, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hgain j s hs]

end SkeinStructure.GraphBasis.Pairing

end
