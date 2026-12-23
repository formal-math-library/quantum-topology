/-
The pull to the drawing at the poles, at the bottom and along the core.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RisingShear

/-!
# The pull at the places of the figures

Near the poles and at the bottom the steps before the shear are affine, and along the core they
keep the vertical coordinate `0`.  So there the pull is the shear in explicit coordinates.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.polesUndo_lowerPole`, `DefectTQFT.FRS.Horseshoe.polesUndo_upperPole`,
  `DefectTQFT.FRS.Horseshoe.polesUndo_lowerBottom`,
  `DefectTQFT.FRS.Horseshoe.polesUndo_upperBottom`: the steps before the shear.
* `DefectTQFT.FRS.Horseshoe.risingPull_lowerPole`: the pull of the slice at the lower pole.
* `DefectTQFT.FRS.Horseshoe.risingPull_axis`: the pull of the core and of points beside it.
-/

open Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-- The steps before the shear, from a value of the chart. -/
theorem polesUndo_of_loopChart {p q : ℝ × ℝ × ℝ} (h : loopChart ε p = q) :
    polesUndo ε (spiralsUndo (tubeUndo q)) =
      discTurn (π / 2) (fun _ => π / 2) (middleRadius ε) (bendStep ε p) := by
  rw [← h]
  simp only [loopChart, turns, polesUndo, Function.comp_apply, tubeUndo_toTube,
    spiralsUndo_spirals, discTurn_neg]

/-- **The steps before the shear near the lower pole.** -/
theorem polesUndo_lowerPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : u ∈ Icc (-(ε / 16)) (1 / 5)) (hb : |b| ≤ 1 / 4) :
    polesUndo ε (spiralsUndo (tubeUndo (u, a, b))) = (u, π + b, a) := by
  have hc := loopChart_lowerPole hε hε1 (η := u + ε * cubeDepth (a / ε)) (x := π + b) (z := a)
    (by rwa [add_sub_cancel_right]) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_right, add_sub_cancel_left] at hc
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hπ := pi_gt_three
  have e : bendStep ε (u + ε * cubeDepth (a / ε), π + b, a) = (u, π + b, a) := by
    simp only [bendStep, add_sub_cancel_right, lowerWeight_div_of_ge hε hu.1, mul_zero, zero_mul,
      sub_zero]
  rw [polesUndo_of_loopChart hc, e,
    discTurn_middle_of_far hε _ (by rw [abs_of_pos] <;> linarith)]

/-- **The steps before the shear near the upper pole.** -/
theorem polesUndo_upperPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : u ∈ Icc (π - 1 / 5) (π + ε / 16)) (hb : |b| ≤ 1 / 4) :
    polesUndo ε (spiralsUndo (tubeUndo (u, a, b))) = (π - u, b, -a) := by
  have hh : π - u ∈ Icc (-(ε / 16)) (1 / 5) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hc := loopChart_upperPole hε hε1 (η := π - u + ε * cubeDepth (-a / ε)) (x := b) (z := -a)
    (by rwa [add_sub_cancel_right]) hb
  rw [add_sub_cancel_right, sub_sub_cancel, neg_neg] at hc
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hπ := pi_gt_three
  have e : bendStep ε (π - u + ε * cubeDepth (-a / ε), b, -a) = (π - u, b, -a) := by
    simp only [bendStep, add_sub_cancel_right, lowerWeight_div_of_ge hε hh.1, mul_zero, zero_mul,
      sub_zero]
  rw [polesUndo_of_loopChart hc, e,
    discTurn_middle_of_far hε _ (by rw [abs_of_neg] <;> linarith)]

/-- **The steps before the shear on the lower vertical at the bottom.** -/
theorem polesUndo_lowerBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : u + b ∈ Icc (-(1 / 5)) (-(ε / 4))) (hb : |b| ≤ ε / 16)
    (hr : a ^ 2 + b ^ 2 ≤ ε ^ 2) :
    polesUndo ε (spiralsUndo (tubeUndo (u, a, b))) = (u, π - a, b) := by
  have hc := loopChart_lowerBottom hε hε1 (η := -b) (x := π - a) (z := u + b) hu
    (by rwa [abs_neg]) (by simpa using hr)
  rw [sub_sub_cancel, neg_neg, show -b + (u + b) = u by ring] at hc
  have hπ := pi_gt_three
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := a) (b := ε)
    (by nlinarith [sq_nonneg b]) hε.le)
  rw [polesUndo_of_loopChart hc, bendStep_bottom hε hu.2 (by rwa [abs_neg])
    (Or.inr (by rw [sub_sub_cancel_left, abs_neg, abs_le]; constructor <;> linarith)), neg_neg,
    show -b + (u + b) = u by ring, discTurn_middle_of_far hε _ (by rw [abs_of_pos] <;> linarith)]

/-- **The steps before the shear on the upper vertical at the bottom.** -/
theorem polesUndo_upperBottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : π - u + b ∈ Icc (-(1 / 5)) (-(ε / 4))) (hb : |b| ≤ ε / 16)
    (hr : a ^ 2 + b ^ 2 ≤ ε ^ 2) :
    polesUndo ε (spiralsUndo (tubeUndo (u, a, b))) = (π - u, a, b) := by
  have hc := loopChart_upperBottom hε hε1 (η := -b) (x := a) (z := π - u + b) hu
    (by rwa [abs_neg]) (by simpa using hr)
  rw [neg_neg, show -b + (π - u + b) = π - u by ring, sub_sub_cancel] at hc
  have hπ := pi_gt_three
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := a) (b := ε)
    (by nlinarith [sq_nonneg b]) hε.le)
  rw [polesUndo_of_loopChart hc, bendStep_bottom hε hu.2 (by rwa [abs_neg])
    (Or.inl (by rw [abs_le]; constructor <;> linarith)), neg_neg,
    show -b + (π - u + b) = π - u by ring,
    discTurn_middle_of_far hε _ (by rw [abs_of_neg] <;> linarith)]

/-- The slice at the lower pole is raised by `ε / 4` times the cutoff. -/
theorem shearWeight_lowerPole (hε : 0 < ε) {x z : ℝ} (hx : |x - π| ≤ 1 / 4) :
    shearWeight ε R (0, x, z) = shearCutoff ε (0, x, z) * (ε / 4) := by
  have h : riseShift R 0 = 0 := by simp [riseShift]
  have ha : archShift R 0 = 0 := by
    rw [archShift, h, smoothTransition.zero_of_nonpos (by nlinarith [pi_gt_three])]
    ring
  have h' : peakShift R 0 = 0 := by
    rw [peakShift, h, smoothTransition.zero_of_nonpos (by nlinarith [pi_gt_three])]
    ring
  rw [shearWeight, lowerWeight_div_of_ge hε (by linarith), sliceAngle_slice hx, ha, h']
  ring

/-- Past the lower pole the rise is not negative. -/
theorem riseShift_nonneg (hR : 0 < R) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ riseShift R u := by
  have ht : 0 ≤ tanh (2 * u) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 (by linarith)) (cosh_pos _).le
  rw [riseShift]
  have := mul_nonneg hR.le ht
  nlinarith

/-- Along a vertical the shear keeps the order. -/
theorem strictMono_add_shearWeight (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) (h x : ℝ) :
    StrictMono fun z => z + shearWeight ε R (h, x, z) := by
  refine strictMono_of_deriv_pos fun z => ?_
  have hF : HasFDerivAt (shearWeight ε R) (fderiv ℝ (shearWeight ε R) (h, x, z)) (h, x, z) :=
    (contDiff_shearWeight.differentiable (by simp) _).hasFDerivAt
  have hd : HasDerivAt (fun z => z + shearWeight ε R (h, x, z))
      (1 + fderiv ℝ (shearWeight ε R) (h, x, z) (0, 0, 1)) z :=
    (hasDerivAt_id z).add (hF.comp_hasDerivAt (f := fun t => (h, x, t)) z
      ((hasDerivAt_const z h).prodMk ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))))
  rw [hd.deriv]
  linarith [(abs_lt.1 (abs_fderiv_shearWeight_lt hε hR hRε (h, x, z))).1]

/-- **The slice at the lower pole is drawn in the plane of the centres.** -/
theorem risingPull_lowerPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a b : ℝ}
    (ha : |a| ≤ 4 * ε) (ha0 : -(ε / 4) ≤ a) (hb : |b| ≤ 1 / 20) :
    risingPull ε R (0, a, b) = columnUndo ε (0, π + b, a + ε / 4) := by
  have h0 : 0 ≤ (a + ε / 4) / ε := div_nonneg (by linarith) hε.le
  simp only [risingPull, Function.comp_apply]
  rw [polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ (hb.trans (by norm_num))]
  simp only [risingShear, shearWeight_slice hε (show |π + b - π| ≤ 1 / 20 by simpa using hb) ha,
    bendUndo, zero_mul, add_zero, cubeDepth_of_nonneg h0, mul_zero]

/-- The place of a point of the core before the shear. -/
theorem exists_corePlace {t : ℝ} (ht : t ∈ Icc 0 π) :
    ∃ h x : ℝ, spiralsUndo (0, π - t, 0) = (h, x, 0) ∧ h ∈ Icc 0 (3 / 5) ∧ x ∈ Icc 0 π := by
  have hπ := pi_gt_three
  obtain ⟨t0, t1⟩ := ht
  have key : ∀ q : ℝ, spiralTurn q ∈ Icc 0 (π / 2) := fun q =>
    ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
      mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
  have hs : ∀ q, 0 ≤ sin (spiralTurn q) ∧ 0 ≤ cos (spiralTurn q) := fun q =>
    ⟨sin_nonneg_of_mem_Icc ⟨(key q).1, by linarith [(key q).2]⟩,
      cos_nonneg_of_mem_Icc ⟨by linarith [(key q).1], (key q).2⟩⟩
  simp only [spiralsUndo, Function.comp_apply]
  rcases lt_or_ge t (3 / 5) with h | h
  · obtain ⟨hsin, hcos⟩ := hs (t ^ 2)
    set θ := spiralTurn (t ^ 2)
    have e : spiral π (-1) (0, π - t, 0) = (t * sin θ, π - t * cos θ, 0) := by
      simp only [spiral, sub_sub_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero, neg_one_mul,
        planeSpin, cos_neg, sin_neg]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    have hc1 : t * cos θ ≤ t := mul_le_of_le_one_right t0 (cos_le_one θ)
    refine ⟨t * sin θ, π - t * cos θ, ?_, ⟨mul_nonneg t0 hsin, ?_⟩,
      ⟨by linarith, by linarith [mul_nonneg t0 hcos]⟩⟩
    · rw [e, spiral_of_far _ (c := 0) (p := (t * sin θ, π - t * cos θ, 0))
        (by nlinarith [sq_nonneg (t * sin θ)])]
    · exact (mul_le_of_le_one_right t0 (sin_le_one θ)).trans h.le
  · rw [spiral_of_far _ (c := π) (p := (0, π - t, 0)) (by nlinarith)]
    rcases le_or_gt (3 / 5) (π - t) with h' | h'
    · exact ⟨0, π - t, spiral_of_far _ (by nlinarith), ⟨le_rfl, by norm_num⟩,
        ⟨by linarith, by linarith⟩⟩
    obtain ⟨hsin, hcos⟩ := hs ((π - t) ^ 2)
    set θ := spiralTurn ((π - t) ^ 2)
    have hx : 0 ≤ π - t := by linarith
    refine ⟨(π - t) * sin θ, (π - t) * cos θ, ?_, ⟨mul_nonneg hx hsin, ?_⟩,
      ⟨mul_nonneg hx hcos, ?_⟩⟩
    · simp only [spiral, sub_zero, zero_pow two_ne_zero, add_zero, one_mul, planeSpin]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    · exact (mul_le_of_le_one_right hx (sin_le_one θ)).trans h'.le
    · exact (mul_le_of_le_one_right hx (cos_le_one θ)).trans (by linarith)

/-- The angle of the turns across falls with the radius, so its cosine grows. -/
theorem monotoneOn_mul_cos_spiralTurn :
    MonotoneOn (fun t : ℝ => t * cos (spiralTurn (t ^ 2))) (Ici 0) := by
  intro s hs t _ hst
  have hq : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have hmem : ∀ q : ℝ, spiralTurn q ∈ Icc 0 (π / 2) := fun q =>
    ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
      mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
  have hle : spiralTurn (t ^ 2) ≤ spiralTurn (s ^ 2) :=
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) (by positivity)
  exact mul_le_mul hst (cos_le_cos_of_nonneg_of_le_pi (hmem _).1
    (by linarith [(hmem (s ^ 2)).2, pi_pos]) hle)
    (cos_nonneg_of_mem_Icc ⟨by linarith [(hmem (s ^ 2)).1, pi_pos], (hmem _).2⟩)
    (le_trans hs hst)

/-- **The place of the core in the slab moves one way.** -/
theorem antitoneOn_corePlace :
    AntitoneOn (fun t => (spiralsUndo (0, π - t, 0)).2.1) (Icc 0 π) := by
  have hπ := pi_gt_three
  have hval : ∀ t ∈ Icc (0 : ℝ) π, (spiralsUndo (0, π - t, 0)).2.1 =
      if t ≤ π / 2 then π - t * cos (spiralTurn (t ^ 2))
      else (π - t) * cos (spiralTurn ((π - t) ^ 2)) := by
    intro t ht
    simp only [spiralsUndo, Function.comp_apply]
    by_cases h : t ≤ π / 2
    · rw [if_pos h]
      rcases lt_or_ge t (3 / 5) with h' | h'
      · have e : spiral π (-1) (0, π - t, 0) =
            (t * sin (spiralTurn (t ^ 2)), π - t * cos (spiralTurn (t ^ 2)), 0) := by
          simp only [spiral, sub_sub_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero,
            neg_one_mul, planeSpin, cos_neg, sin_neg]
          refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
        rw [e, spiral_of_far]
        nlinarith [sq_nonneg (t * sin (spiralTurn (t ^ 2))),
          mul_le_of_le_one_right ht.1 (cos_le_one (spiralTurn (t ^ 2)))]
      · rw [spiralTurn_of_ge (by nlinarith), cos_zero, mul_one,
          spiral_of_far _ (c := π) (p := (0, π - t, 0)) (by nlinarith),
          spiral_of_far _ (c := 0) (p := (0, π - t, 0)) (by nlinarith)]
    · rw [if_neg h, spiral_of_far _ (c := π) (p := (0, π - t, 0)) (by nlinarith)]
      rcases lt_or_ge (π - t) (3 / 5) with h' | h'
      · simp only [spiral, sub_zero, zero_pow two_ne_zero, add_zero, one_mul, planeSpin]
        ring
      · rw [spiralTurn_of_ge (by nlinarith), cos_zero, mul_one,
          spiral_of_far _ (c := 0) (p := (0, π - t, 0)) (by nlinarith)]
  intro s hs t ht hst
  dsimp only
  rw [hval s hs, hval t ht]
  have hmono := monotoneOn_mul_cos_spiralTurn
  have hc : ∀ {u : ℝ}, 3 / 5 ≤ u → u * cos (spiralTurn (u ^ 2)) = u := fun {u} hu => by
    rw [spiralTurn_of_ge (by nlinarith), cos_zero, mul_one]
  split_ifs with h1 h2 h2
  · linarith [hmono (show s ∈ Ici (0 : ℝ) from hs.1) ht.1 hst]
  · exfalso; linarith
  · have a1 : s * cos (spiralTurn (s ^ 2)) ≤ π / 2 :=
      (mul_le_of_le_one_right hs.1 (cos_le_one _)).trans h2
    have a2 : (π - t) * cos (spiralTurn ((π - t) ^ 2)) ≤ π / 2 :=
      (mul_le_of_le_one_right (by linarith [ht.2]) (cos_le_one _)).trans (by linarith)
    linarith
  · exact hmono (show π - t ∈ Ici (0 : ℝ) from sub_nonneg.2 ht.2)
      (show π - s ∈ Ici (0 : ℝ) from sub_nonneg.2 hs.2) (by linarith)

/-- The place of a point over the core, on the side of the arc, before the shear. -/
theorem exists_axisPlace (hε : 0 < ε) {u a : ℝ} (hu : u ∈ Icc 0 π) (ha : a ∈ Icc (-(3 / 5)) 0) :
    ∃ h x : ℝ,
      polesUndo ε (spiralsUndo (tubeUndo (u, a, 0))) = (h, x, a * cos (tubeTurn (π - u))) ∧
        h ∈ Icc 0 (3 / 5) ∧ x ∈ Icc 0 π ∧ sliceAngle (h, x, 0) = u := by
  have hπ := pi_gt_three
  obtain ⟨u0, u1⟩ := hu
  have htt : tubeTurn (π - u) ∈ Icc 0 π :=
    ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
      mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩
  have hsin := sin_nonneg_of_mem_Icc htt
  have e0 : tubeUndo (u, a, 0) =
      (-a * sin (tubeTurn (π - u)), π - u, a * cos (tubeTurn (π - u))) := by
    simp only [tubeUndo, planeSpin, cos_neg, sin_neg]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring
  have hid : ∀ h x z : ℝ, -(ε / 16) ≤ h → polesUndo ε (h, x, z) = (h, x, z) :=
    fun h x z => polesUndo_of_ge hε (p := (h, x, z))
  set z := a * cos (tubeTurn (π - u)) with hzdef
  rw [e0]
  by_cases hmid : 3 / 5 ≤ u ∧ 3 / 5 ≤ π - u
  · set h := -a * sin (tubeTurn (π - u))
    have hh : h ∈ Icc 0 (3 / 5) := ⟨mul_nonneg (neg_nonneg.2 ha.2) hsin,
      (mul_le_of_le_one_right (neg_nonneg.2 ha.2) (sin_le_one _)).trans (by linarith [ha.1])⟩
    have e : spiralsUndo (h, π - u, z) = (h, π - u, z) := by
      simp only [spiralsUndo, Function.comp_apply]
      rw [spiral_of_far _ (c := π) (p := (h, π - u, z)) (by nlinarith),
        spiral_of_far _ (c := 0) (p := (h, π - u, z)) (by nlinarith)]
    refine ⟨h, π - u, ?_, hh, ⟨by linarith, by linarith⟩, ?_⟩
    · rw [e, hid _ _ _ (by linarith [hh.1])]
    · simp only [sliceAngle, spirals, Function.comp_apply]
      rw [spiral_of_far _ (c := 0) (p := (h, π - u, 0)) (by nlinarith),
        spiral_of_far _ (c := π) (p := (h, π - u, 0)) (by nlinarith)]
      exact sub_sub_cancel π u
  -- near the poles the point is in the plane of the turn
  have hs0 : sin (tubeTurn (π - u)) = 0 := by
    rcases not_and_or.1 hmid with h | h <;> rw [not_le] at h
    · rw [tubeTurn_of_ge (by linarith), sin_zero]
    · rw [tubeTurn_of_le (by linarith), sin_pi]
  obtain ⟨h, x, e, hh, hx⟩ := exists_corePlace (t := u) ⟨u0, u1⟩
  have hz : spiralsUndo (0, π - u, z) = (h, x, z) := by
    obtain ⟨e1, e2⟩ : (spiralsUndo (0, π - u, 0)).1 = h ∧
        (spiralsUndo (0, π - u, 0)).2.1 = x := by simp [e]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    exacts [e1, e2]
  refine ⟨h, x, ?_, hh, hx, ?_⟩
  · rw [hs0, mul_zero, hz, hid _ _ _ (by linarith [hh.1])]
  · rw [sliceAngle, ← e, spirals_spiralsUndo]
    exact sub_sub_cancel π u

/-- **Beside the core the pull is drawn above the bend**: the arc and, at `a = 0`, the core. -/
theorem risingPull_axis (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) {u a : ℝ}
    (hu : u ∈ Icc 0 π) (ha : a ∈ Icc (-(ε / 32)) 0) (hε1 : ε ≤ 1) :
    ∃ h x z : ℝ, h ∈ Icc 0 (3 / 5) ∧ x ∈ Icc 0 π ∧ z = a * cos (tubeTurn (π - u)) ∧
      polesUndo ε (spiralsUndo (tubeUndo (u, a, 0))) = (h, x, z) ∧
      0 < z + ε / 4 + archShift R u + shearSide R z * (peakShift R u - archShift R u) ∧
      risingPull ε R (u, a, 0) = columnUndo ε
        (h, x, z + ε / 4 + archShift R u + shearSide R z * (peakShift R u - archShift R u)) := by
  obtain ⟨h, x, e, hh, hx, hsl⟩ :=
    exists_axisPlace hε hu (show a ∈ Icc (-(3 / 5)) 0 from ⟨by linarith [ha.1], ha.2⟩)
  refine ⟨h, x, _, hh, hx, rfl, e, ?_⟩
  have hπ := pi_gt_three
  have h1 : -(ε / 16) ≤ h := by linarith [hh.1]
  set z := a * cos (tubeTurn (π - u))
  have hz : |z| ≤ ε / 32 := by
    rw [abs_mul, abs_of_nonpos ha.2]
    exact (mul_le_of_le_one_right (neg_nonneg.2 ha.2) (abs_cos_le_one _)).trans (by linarith [ha.1])
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hu' : u ≤ π + 3 / 5 := by linarith [hu.2]
  have hr := riseShift_nonneg hR hu.1
  have hg := archShift_mem hR u
  obtain ⟨p1, p2⟩ := abs_le.1 (abs_peakShift_sub_le hR hu')
  have s0 : 0 ≤ shearSide R z := smoothTransition.nonneg _
  have s1 : shearSide R z ≤ 1 := smoothTransition.le_one _
  have hpos : 0 < z + ε / 4 + archShift R u +
      shearSide R z * (peakShift R u - archShift R u) := by
    nlinarith [hg.1, hg.2]
  refine ⟨hpos, ?_⟩
  have hc : shearCutoff ε (h, x, z) = 1 := by
    simp only [shearCutoff]
    rw [smoothTransition.one_of_one_le (x := (400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2)) (by
        rw [le_div_iff₀ (by positivity)]
        nlinarith),
      smoothTransition.one_of_one_le (x := 2 * (1 - h ^ 2)) (by nlinarith [hh.1, hh.2]),
      smoothTransition.one_of_one_le (x := (x + 1 / 10) * 20) (by linarith [hx.1]),
      smoothTransition.one_of_one_le (x := (π + 1 / 10 - x) * 20) (by linarith [hx.2])]
    ring
  have hu2 : sliceAngle (h, x, z) = u := hsl
  have hw : z + shearWeight ε R (h, x, z) =
      z + ε / 4 + archShift R u + shearSide R z * (peakShift R u - archShift R u) := by
    rw [shearWeight, lowerWeight_div_of_ge hε h1, hc, hu2]
    ring
  simp only [risingPull, Function.comp_apply, e, risingShear, hw, bendUndo,
    lowerWeight_div_of_ge hε h1, mul_zero, zero_mul, add_zero,
    cubeDepth_of_nonneg (div_nonneg hpos.le hε.le)]

/-- Where the cutoff is `1`. -/
theorem shearCutoff_eq_one (hε : 0 < ε) {h x z : ℝ} (hh : |h| ≤ 7 / 10)
    (hx : x ∈ Icc (-(1 / 20)) (π + 1 / 20)) (hz : |z| ≤ 4 * ε) :
    shearCutoff ε (h, x, z) = 1 := by
  simp only [shearCutoff]
  rw [smoothTransition.one_of_one_le (x := (400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2)) (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_abs z, abs_nonneg z]),
    smoothTransition.one_of_one_le (x := 2 * (1 - h ^ 2)) (by nlinarith [sq_abs h, abs_nonneg h]),
    smoothTransition.one_of_one_le (x := (x + 1 / 10) * 20) (by linarith [hx.1]),
    smoothTransition.one_of_one_le (x := (π + 1 / 10 - x) * 20) (by linarith [hx.2])]
  ring

/-- A turn keeps its axis. -/
theorem discTurn_axis (c : ℝ) (φ ρ : ℝ → ℝ) (h : ℝ) : discTurn c φ ρ (h, c, 0) = (h, c, 0) := by
  simp [discTurn, planeSpin]

/-- On the lower vertical the steps before the shear are the passage to the slab. -/
theorem polesUndo_lowerCore (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : |u| ≤ 7 / 20) :
    polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0))) = (u, π, 0) ∧ sliceAngle (u, π, 0) = u := by
  have hπ := pi_gt_three
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have e : spirals (u, π, 0) = (0, π - u, 0) := by
    simp only [spirals, Function.comp_apply]
    rw [spiral_of_far _ (c := 0) (p := (u, π, 0)) (by nlinarith)]
    simp only [spiral, sub_self,
      spiralTurn_of_le (show (0 : ℝ) ^ 2 + u ^ 2 ≤ 49 / 400 by nlinarith),
      one_mul, planeSpin, cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  refine ⟨?_, by rw [sliceAngle, e]; exact sub_sub_cancel π u⟩
  rw [show tubeUndo (u, 0, 0) = spirals (u, π, 0) by rw [e]; simp [tubeUndo, planeSpin],
    spiralsUndo_spirals, polesUndo, Function.comp_apply,
    discTurn_pole_of_far hε _ (c := 0) (by rw [sub_zero, abs_of_pos pi_pos]; linarith),
    discTurn_axis]

/-- On the upper vertical likewise. -/
theorem polesUndo_upperCore (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : |π - u| ≤ 7 / 20) :
    polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0))) = (π - u, 0, 0) ∧
      sliceAngle (π - u, 0, 0) = u := by
  have hπ := pi_gt_three
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have e : spirals (π - u, 0, 0) = (0, π - u, 0) := by
    simp only [spirals, Function.comp_apply]
    have e1 : spiral 0 (-1) (π - u, 0, 0) = (0, π - u, 0) := by
      simp only [spiral, sub_zero,
        spiralTurn_of_le (show (0 : ℝ) ^ 2 + (π - u) ^ 2 ≤ 49 / 400 by nlinarith), neg_one_mul,
        planeSpin, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    rw [e1, spiral_of_far _ (c := π) (p := (0, π - u, 0)) (by nlinarith)]
  refine ⟨?_, by rw [sliceAngle, e]; exact sub_sub_cancel π u⟩
  rw [show tubeUndo (u, 0, 0) = spirals (π - u, 0, 0) by rw [e]; simp [tubeUndo, planeSpin],
    spiralsUndo_spirals, polesUndo, Function.comp_apply, discTurn_axis,
    discTurn_pole_of_far hε _ (c := π) (by rw [zero_sub, abs_neg, abs_of_pos pi_pos]; linarith)]

/-- The place along the arc of the slice at the upper pole is `π`. -/
theorem sliceAngle_upperSlice {x z : ℝ} (hx : |x| ≤ 1 / 4) : sliceAngle (0, x, z) = π := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  simp only [sliceAngle, spirals, Function.comp_apply]
  have e : spiral 0 (-1) (0, x, 0) = (-x, 0, 0) := by
    simp only [spiral, sub_zero,
      spiralTurn_of_le (show x ^ 2 + (0 : ℝ) ^ 2 ≤ 49 / 400 by nlinarith), neg_one_mul, planeSpin,
      cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  rw [e, spiral_of_far _ (c := π) (p := (-x, 0, 0)) (by nlinarith)]
  exact sub_zero π

/-- The slice at the upper pole is raised. -/
theorem shearWeight_upperPole (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) {x : ℝ} (z : ℝ)
    (hx : |x| ≤ 1 / 4) : 0 ≤ shearWeight ε R (0, x, z) := by
  have hπ := pi_gt_three
  have hu : π ∈ Icc (-(3 / 5)) (π + 3 / 5) := ⟨by linarith, by linarith⟩
  have h1 := abs_le.1 (abs_riseShift_le hR hu)
  have h2 := abs_le.1 (abs_peakShift_sub_le hR hu.2)
  have h3 := archShift_mem hR π
  have h4 := riseShift_nonneg hR pi_pos.le
  have s0 : 0 ≤ shearSide R z := smoothTransition.nonneg _
  have s1 : shearSide R z ≤ 1 := smoothTransition.le_one _
  rw [shearWeight, sliceAngle_upperSlice hx, lowerWeight_div_of_ge hε (by linarith)]
  refine mul_nonneg (mul_nonneg (by norm_num) ?_) (by dsimp only; nlinarith [h3.1, h3.2])
  exact mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))

/-- **The slice at the upper pole is drawn in the plane of the centres.** -/
theorem risingPull_upperPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {a b : ℝ} (ha : a ≤ 0) (hb : |b| ≤ 1 / 4) :
    risingPull ε R (π, a, b) = columnUndo ε (0, b, -a + shearWeight ε R (0, b, -a)) := by
  have hw := shearWeight_upperPole hε hR hRε (-a) hb
  have h0 : 0 ≤ (-a + shearWeight ε R (0, b, -a)) / ε := div_nonneg (by linarith) hε.le
  simp only [risingPull, Function.comp_apply]
  rw [polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ hb, sub_self]
  simp only [risingShear, bendUndo, zero_mul, add_zero, cubeDepth_of_nonneg h0, mul_zero]

end DefectTQFT.FRS.Horseshoe

end
