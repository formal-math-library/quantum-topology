/-
The core of the new tube in the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pulled
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# The pulled core

Along the core the pull is a turn of the place and the depth about each pole and a height which is
the rise, bent into the verticals below the poles.  So the place falls, the depth has the signs of
the turns, the height rises up to `π - 7 / 10` and falls from `π - 11 / 20`, and the framing
omits a ray across the ribbon.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.polePlace`, `DefectTQFT.FRS.Horseshoe.poleDepth`: the turn of the core
  about a pole.
* `DefectTQFT.FRS.Horseshoe.coreRise`: the height of the core in the slab.

## Main results

* `DefectTQFT.FRS.Horseshoe.corePulled_place`, `DefectTQFT.FRS.Horseshoe.corePulled_depth`,
  `DefectTQFT.FRS.Horseshoe.corePulled_bottom`, `DefectTQFT.FRS.Horseshoe.corePulled_height`,
  `DefectTQFT.FRS.Horseshoe.depthCoord_corePulled`.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The place of a point of the core at the distance `t` from a pole, after the turn across. -/
def polePlace (t : ℝ) : ℝ :=
  t * cos (spiralTurn (t ^ 2))

/-- Its depth. -/
def poleDepth (t : ℝ) : ℝ :=
  t * sin (spiralTurn (t ^ 2))

/-- The height of the core in the slab at the distance `w` from the nearer pole, negative beyond
it. -/
def coreRise (ε R w u : ℝ) : ℝ :=
  (1 - lowerWeight (w / ε)) * (ε / 4 + peakShift R u) + w * lowerWeight (w / ε)

variable {ε R : ℝ}

/-! ### The turn about a pole -/

theorem spiralTurn_angle_mem (q : ℝ) : spiralTurn q ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩

/-- Near a pole the turn is a quarter, far from it there is none. -/
theorem pole_cases {t : ℝ} :
    (|t| ≤ 7 / 20 → polePlace t = 0 ∧ poleDepth t = t) ∧
      (3 / 5 ≤ |t| → polePlace t = t ∧ poleDepth t = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hq : t ^ 2 ≤ 49 / 400 := by nlinarith [sq_abs t, abs_nonneg t]
    simp [polePlace, poleDepth, spiralTurn_of_le hq]
  · have hq : 9 / 25 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    simp [polePlace, poleDepth, spiralTurn_of_ge hq]

/-- Where the turn keeps a point of the core. -/
theorem polePlace_mem {t : ℝ} (ht : t ∈ Icc (-(7 / 20)) (π - 3 / 5)) :
    poleDepth t ∈ Icc (min t 0) (3 / 5) ∧ polePlace t ∈ Icc 0 (π - 3 / 5) := by
  have hπ := pi_gt_three
  rcases le_or_gt |t| (7 / 20) with h | h
  · obtain ⟨e1, e2⟩ := pole_cases.1 h
    rw [e1, e2]
    exact ⟨⟨min_le_left _ _, by linarith [(abs_le.1 h).2]⟩, le_rfl, by linarith⟩
  have t0 : 0 ≤ t := by
    rcases lt_abs.1 h with h | h <;> linarith [ht.1]
  obtain ⟨hc, hs⟩ := spiralTurn_mem (t ^ 2)
  refine ⟨⟨(min_le_right _ _).trans (mul_nonneg t0 hs), ?_⟩, mul_nonneg t0 hc,
    (mul_le_of_le_one_right t0 (cos_le_one _)).trans ht.2⟩
  rcases le_or_gt (3 / 5) t with h' | h'
  · rw [(pole_cases.2 (le_abs.2 (Or.inl h'))).2]
    norm_num
  · exact (mul_le_of_le_one_right t0 (sin_le_one _)).trans h'.le

/-- The turn about a pole along the core. -/
theorem exists_hasDerivAt_pole {t : ℝ} (ht : 0 ≤ t) :
    ∃ a b, HasDerivAt polePlace a t ∧ HasDerivAt poleDepth b t ∧ 0 ≤ a ∧ (7 / 20 < t → 0 < a) ∧
      cos (spiralTurn (t ^ 2)) * a + sin (spiralTurn (t ^ 2)) * b = 1 := by
  obtain ⟨θ', hθ', hle⟩ : ∃ d, HasDerivAt (fun t => spiralTurn (t ^ 2)) d t ∧ d ≤ 0 := by
    refine ⟨π / 2 * (deriv smoothTransition ((9 / 25 - t ^ 2) * (80 / 19)) *
      (-(2 * t) * (80 / 19))), ((hasDerivAt_smoothTransition _).comp t
        ((((hasDerivAt_pow 2 t).const_sub (9 / 25)).mul_const (80 / 19)).congr_deriv
          (by norm_num))).const_mul _, ?_⟩
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (deriv_smoothTransition_nonneg _) ?_)
    linarith
  obtain ⟨hc, hs⟩ := spiralTurn_mem (t ^ 2)
  set θ := spiralTurn (t ^ 2) with hθ
  refine ⟨cos θ + t * (-sin θ * θ'), sin θ + t * (cos θ * θ'), ?_, ?_, ?_, fun h => ?_, ?_⟩
  · exact ((hasDerivAt_id t).mul hθ'.cos).congr_deriv (by simp [hθ])
  · exact ((hasDerivAt_id t).mul hθ'.sin).congr_deriv (by simp [hθ])
  · exact add_nonneg hc (mul_nonneg ht
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hs) hle))
  · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg ht
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hs) hle))
    refine cos_pos_of_mem_Ioo ⟨by linarith [(spiralTurn_angle_mem (t ^ 2)).1, pi_pos], ?_⟩
    exact mul_lt_of_lt_one_right (by positivity)
      (smoothTransition.lt_one_of_lt_one (by nlinarith))
  · linear_combination cos_sq_add_sin_sq θ

/-- The core before the shear, on the side of the lower pole. -/
theorem corePlace_lower {u : ℝ} (hu : u ∈ Icc (-(7 / 20)) (π - 3 / 5)) :
    spiralsUndo (0, π - u, 0) = (poleDepth u, π - polePlace u, 0) := by
  have hπ := pi_gt_three
  have e : spiral π (-1) (0, π - u, 0) = (poleDepth u, π - polePlace u, 0) := by
    simp only [spiral, sub_sub_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero, neg_one_mul,
      planeSpin, cos_neg, sin_neg, polePlace, poleDepth]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  simp only [spiralsUndo, Function.comp_apply, e]
  refine spiral_of_far _ ?_
  obtain ⟨-, -, h2⟩ := polePlace_mem hu
  nlinarith [sq_nonneg (poleDepth u)]

/-- On the side of the upper pole. -/
theorem corePlace_upper {u : ℝ} (hu : u ∈ Icc (3 / 5) (π + 7 / 20)) :
    spiralsUndo (0, π - u, 0) = (poleDepth (π - u), polePlace (π - u), 0) := by
  simp only [spiralsUndo, Function.comp_apply]
  rw [spiral_of_far _ (c := π) (p := (0, π - u, 0)) (by nlinarith [hu.1])]
  simp only [spiral, sub_zero, zero_pow two_ne_zero, add_zero, one_mul, planeSpin, polePlace,
    poleDepth]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring

/-- The core after the steps before the shear. -/
theorem polesUndo_core (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ} :
    (u ∈ Icc (-(7 / 20)) (π - 3 / 5) →
      polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0))) = (poleDepth u, π - polePlace u, 0)) ∧
    (u ∈ Icc (3 / 5) (π + 7 / 20) →
      polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0))) =
        (poleDepth (π - u), polePlace (π - u), 0)) := by
  have hπ := pi_gt_three
  have e0 : tubeUndo (u, 0, 0) = (0, π - u, 0) := by simp [tubeUndo, planeSpin]
  have hid : ∀ h x : ℝ, -(ε / 16) ≤ h → polesUndo ε (h, x, 0) = (h, x, 0) :=
    fun h x => polesUndo_of_ge hε (p := (h, x, 0))
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · rcases le_or_gt u (7 / 20) with h | h
    · have ha : |u| ≤ 7 / 20 := abs_le.2 ⟨hu.1, h⟩
      rw [(polesUndo_lowerCore hε hε1 ha).1, (pole_cases.1 ha).1, (pole_cases.1 ha).2, sub_zero]
    · rw [e0, corePlace_lower hu, hid]
      have := (polePlace_mem hu).1.1
      rw [min_eq_right (by linarith)] at this
      linarith
  · rcases le_or_gt (π - 7 / 20) u with h | h
    · have ha : |π - u| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hu.2], by linarith⟩
      rw [(polesUndo_upperCore hε hε1 ha).1, (pole_cases.1 ha).1, (pole_cases.1 ha).2]
    · rw [e0, corePlace_upper hu, hid]
      have := (polePlace_mem (t := π - u) ⟨by linarith, by linarith [hu.1]⟩).1.1
      rw [min_eq_right (by linarith)] at this
      linarith

/-- The place along the arc is the angle of the core. -/
theorem sliceAngle_core {u h x : ℝ} (e : spiralsUndo (0, π - u, 0) = (h, x, 0)) :
    sliceAngle (h, x, 0) = u := by
  rw [sliceAngle, ← e, spirals_spiralsUndo]
  exact sub_sub_cancel π u

/-- The pull near the core, from the place before the shear. -/
theorem risingPull_of_place (hε : 0 < ε) (hR : 0 < R) {q : ℝ × ℝ × ℝ} {h x z w u : ℝ}
    (e : polesUndo ε (spiralsUndo (tubeUndo q)) = (h, x, z))
    (hh : h ∈ Icc (-(7 / 20)) (7 / 10)) (hx : x ∈ Icc (-(1 / 20)) (π + 1 / 20))
    (hzR : |z| ≤ R / 4) (hzε : |z| ≤ 4 * ε) (hu : sliceAngle (h, x, 0) = u)
    (hw : (h = w ∧ (|x| ≤ 1 / 4 ∨ |x - π| ≤ 1 / 4)) ∨ (-(ε / 16) ≤ h ∧ -(ε / 16) ≤ w)) :
    risingPull ε R q = columnUndo ε
      (h + ε * cubeDepth ((z + coreRise ε R w u) / ε), x, z + coreRise ε R w u) := by
  have hc : shearCutoff ε (h, x, z) = 1 :=
    shearCutoff_eq_one hε (abs_le.2 ⟨by linarith [hh.1], hh.2⟩) hx hzε
  have hside : shearSide R z = 1 := smoothTransition.one_of_one_le (by
    rw [← mul_div_assoc, le_div_iff₀ hR]
    linarith [(abs_le.1 hzR).2])
  have hu' : sliceAngle (h, x, z) = u := hu
  have hz : z + shearWeight ε R (h, x, z) + h * lowerWeight (h / ε) * bendCutoff x =
      z + coreRise ε R w u := by
    rcases hw with ⟨rfl, hx'⟩ | ⟨h0, w0⟩
    · rw [shearWeight, hc, hu', hside, bendCutoff_of_near hx', coreRise]
      ring
    · rw [shearWeight, hc, hu', hside, coreRise, lowerWeight_div_of_ge hε h0,
        lowerWeight_div_of_ge hε w0]
      ring
  simp only [risingPull, Function.comp_apply, e, risingShear, bendUndo, hz]

/-- **The core on the side of the lower pole.** -/
theorem corePulled_lower (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {u : ℝ}
    (hu : u ∈ Icc (-(7 / 20)) (π - 3 / 5)) :
    corePulled ε R u = columnUndo ε
      (poleDepth u + ε * cubeDepth (coreRise ε R u u / ε), π - polePlace u,
        coreRise ε R u u) := by
  obtain ⟨hd, hp⟩ := polePlace_mem hu
  have hπ := pi_gt_three
  rw [corePulled, risingPull_of_place hε hR (w := u) ((polesUndo_core hε hε1).1 hu)
    ⟨(le_min hu.1 (by norm_num)).trans hd.1, hd.2.trans (by norm_num)⟩
    ⟨by linarith [hp.2], by linarith [hp.1]⟩ (by rw [abs_zero]; positivity)
    (by rw [abs_zero]; positivity) (sliceAngle_core (corePlace_lower hu)) ?_, zero_add]
  rcases le_total u 0 with h | h
  · have ha : |u| ≤ 7 / 20 := abs_le.2 ⟨hu.1, by linarith⟩
    exact Or.inl ⟨(pole_cases.1 ha).2, Or.inr (by rw [(pole_cases.1 ha).1]; norm_num)⟩
  · have := hd.1
    rw [min_eq_right h] at this
    exact Or.inr ⟨by linarith, by linarith⟩

/-- **The core on the side of the upper pole.** -/
theorem corePulled_upper (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) {u : ℝ}
    (hu : u ∈ Icc (3 / 5) (π + 7 / 20)) :
    corePulled ε R u = columnUndo ε
      (poleDepth (π - u) + ε * cubeDepth (coreRise ε R (π - u) u / ε), polePlace (π - u),
        coreRise ε R (π - u) u) := by
  have hu' : π - u ∈ Icc (-(7 / 20)) (π - 3 / 5) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨hd, hp⟩ := polePlace_mem hu'
  have hπ := pi_gt_three
  rw [corePulled, risingPull_of_place hε hR (w := π - u) ((polesUndo_core hε hε1).2 hu)
    ⟨(le_min hu'.1 (by norm_num)).trans hd.1, hd.2.trans (by norm_num)⟩
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ (by rw [abs_zero]; positivity)
    (by rw [abs_zero]; positivity) (sliceAngle_core (corePlace_upper hu)) ?_, zero_add]
  rcases le_total (π - u) 0 with h | h
  · have ha : |π - u| ≤ 7 / 20 := abs_le.2 ⟨hu'.1, by linarith⟩
    exact Or.inl ⟨(pole_cases.1 ha).2, Or.inl (by rw [(pole_cases.1 ha).1]; norm_num)⟩
  · have := hd.1
    rw [min_eq_right h] at this
    exact Or.inr ⟨by linarith, by linarith⟩

/-- The place in the column, for any rise. -/
theorem corePulled_across (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ} :
    (u ∈ Icc (-(7 / 20)) (π - 3 / 5) →
      (corePulled ε R u).2.1 = columnAcross (π - polePlace u)) ∧
    (u ∈ Icc (3 / 5) (π + 7 / 20) →
      (corePulled ε R u).2.1 = columnAcross (polePlace (π - u))) := by
  have key : (corePulled ε R u).2.1 =
      columnAcross (polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0)))).2.1 := rfl
  exact ⟨fun hu => by rw [key, (polesUndo_core hε hε1).1 hu],
    fun hu => by rw [key, (polesUndo_core hε hε1).2 hu]⟩

/-- **The core is smooth over the poles and between them.** -/
theorem contDiffAt_corePulled (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Ioo (-(7 / 20)) (π + 7 / 20)) : ContDiffAt ℝ ∞ (corePulled ε R) u := by
  have hπ := pi_gt_three
  refine ContDiffAt.comp u (contDiffAt_risingPull ?_)
    (contDiff_id.prodMk contDiff_const).contDiffAt
  rcases le_or_gt u (π - 3 / 5) with h | h
  · rw [(polesUndo_core hε hε1).1 ⟨hu.1.le, h⟩]
    obtain ⟨-, h1, h2⟩ := polePlace_mem (t := u) ⟨hu.1.le, h⟩
    exact ⟨by linarith, by linarith⟩
  · rw [(polesUndo_core hε hε1).2 ⟨by linarith, hu.2.le⟩]
    obtain ⟨-, h1, h2⟩ :=
      polePlace_mem (t := π - u) ⟨by linarith [hu.2], by linarith⟩
    exact ⟨by linarith, by linarith⟩

/-! ### The place -/

/-- **The place of the core**: still at the two ends, falling between. -/
theorem corePulled_place (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    (∀ u ∈ Icc (-(25 * ε)) (7 / 20), (corePulled ε R u).2.1 = 3 / 4) ∧
    (∀ u ∈ Icc (π - 7 / 20) (π + 25 * ε), (corePulled ε R u).2.1 = 1 / 4) ∧
    AntitoneOn (fun u => (corePulled ε R u).2.1) (Icc (-(25 * ε)) (π + 25 * ε)) ∧
    ∀ u ∈ Ioo (7 / 20) (π - 7 / 20), deriv (fun u => (corePulled ε R u).2.1) u < 0 := by
  have hπ := pi_gt_three
  have hlo : ∀ u ∈ Icc (-(25 * ε)) (7 / 20), (corePulled ε R u).2.1 = 3 / 4 := fun u hu => by
    rw [(corePulled_across hε hε1).1 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      (pole_cases.1 (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)).1, sub_zero, columnAcross_pi]
  have hhi : ∀ u ∈ Icc (π - 7 / 20) (π + 25 * ε), (corePulled ε R u).2.1 = 1 / 4 := fun u hu => by
    rw [(corePulled_across hε hε1).2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      (pole_cases.1 (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)).1, columnAcross_zero]
  refine ⟨hlo, hhi, ?_, fun u hu => ?_⟩
  · have hc : ∀ u ∈ Icc (-(25 * ε)) (π + 25 * ε),
        ∃ c ∈ Icc (0 : ℝ) π, (corePulled ε R u).2.1 = (corePulled ε R c).2.1 ∧
          c = max 0 (min π u) := by
      intro u hu
      refine ⟨max 0 (min π u), ⟨le_max_left _ _, max_le pi_pos.le (min_le_left _ _)⟩, ?_, rfl⟩
      rcases le_or_gt u 0 with h | h
      · rw [min_eq_right (h.trans pi_pos.le), max_eq_left h, hlo u ⟨hu.1, by linarith⟩,
          hlo 0 ⟨by linarith, by norm_num⟩]
      rcases le_or_gt π u with h' | h'
      · rw [min_eq_left h', max_eq_right pi_pos.le, hhi u ⟨by linarith, hu.2⟩,
          hhi π ⟨by linarith, by linarith⟩]
      · rw [min_eq_right h'.le, max_eq_right h.le]
    intro s hs t ht hst
    obtain ⟨a, ha, ea, ra⟩ := hc s hs
    obtain ⟨b, hb, eb, rb⟩ := hc t ht
    have hab : a ≤ b := by rw [ra, rb]; exact max_le_max le_rfl (min_le_min le_rfl hst)
    have hval : ∀ c ∈ Icc (0 : ℝ) π, (corePulled ε R c).2.1 =
        columnAcross (spiralsUndo (0, π - c, 0)).2.1 ∧
        (spiralsUndo (0, π - c, 0)).2.1 ∈ Icc 0 π := by
      intro c hc'
      rcases le_or_gt c (π - 3 / 5) with h | h
      · have hc'' : c ∈ Icc (-(7 / 20)) (π - 3 / 5) := ⟨by linarith [hc'.1], h⟩
        obtain ⟨-, h1, h2⟩ := polePlace_mem hc''
        rw [corePlace_lower hc'']
        exact ⟨(corePulled_across hε hε1).1 hc'', by linarith, by linarith⟩
      · have hc'' : c ∈ Icc (3 / 5) (π + 7 / 20) := ⟨by linarith, by linarith [hc'.2]⟩
        obtain ⟨-, h1, h2⟩ := polePlace_mem (t := π - c) ⟨by linarith [hc'.2], by linarith⟩
        rw [corePlace_upper hc'']
        exact ⟨(corePulled_across hε hε1).2 hc'', h1, by linarith⟩
    dsimp only
    rw [ea, eb, (hval a ha).1, (hval b hb).1]
    exact (strictMonoOn_columnAcross.mono fun x hx => (⟨by linarith [hx.1], by linarith [hx.2]⟩ :
        x ∈ Ioo (-(1 / 8)) (π + 1 / 8))).monotoneOn (hval b hb).2 (hval a ha).2
      (antitoneOn_corePlace ha hb hab)
  · rcases le_or_gt (π / 2) u with h | h
    · obtain ⟨a, b, ha, -, -, hpos, -⟩ :=
        exists_hasDerivAt_pole (t := π - u) (by linarith [hu.2])
      obtain ⟨-, h1, h2⟩ :=
        polePlace_mem (t := π - u) ⟨by linarith [hu.2], by linarith⟩
      obtain ⟨d, hd, hA⟩ :=
        exists_hasDerivAt_columnAcross (x := polePlace (π - u)) ⟨by linarith, by linarith⟩
      have hg := hA.comp u (ha.comp u ((hasDerivAt_id u).const_sub π))
      rw [(hg.congr_of_eventuallyEq ?_).deriv]
      · nlinarith [hpos (by linarith [hu.2]), mul_pos hd (hpos (by linarith [hu.2]))]
      · filter_upwards [Ioo_mem_nhds (show 3 / 5 < u by linarith)
          (show u < π + 7 / 20 by linarith [hu.2])] with y hy
        exact (corePulled_across hε hε1).2 ⟨hy.1.le, hy.2.le⟩
    · obtain ⟨a, b, ha, -, -, hpos, -⟩ := exists_hasDerivAt_pole (t := u) (by linarith [hu.1])
      obtain ⟨-, h1, h2⟩ := polePlace_mem (t := u) ⟨by linarith [hu.1], by linarith⟩
      obtain ⟨d, hd, hA⟩ :=
        exists_hasDerivAt_columnAcross (x := π - polePlace u) ⟨by linarith, by linarith⟩
      have hg := hA.comp u (ha.const_sub π)
      rw [(hg.congr_of_eventuallyEq ?_).deriv]
      · nlinarith [mul_pos hd (hpos hu.1)]
      · filter_upwards [Ioo_mem_nhds (show -(7 / 20 : ℝ) < u by linarith [hu.1])
          (show u < π - 3 / 5 by linarith)] with y hy
        exact (corePulled_across hε hε1).1 ⟨hy.1.le, hy.2.le⟩

/-! ### The height -/

/-- The rise of the core is at most `9 R`. -/
theorem abs_peakShift_le (hR : 0 < R) {u : ℝ} (hu : u ∈ Icc (-(3 / 5)) (π + 3 / 5)) :
    |peakShift R u| ≤ 9 * R := by
  obtain ⟨a, b⟩ := abs_le.1 (abs_riseShift_le hR hu)
  obtain ⟨c, d⟩ := abs_le.1 (abs_peakShift_sub_le hR hu.2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The slope of the rise along the arc. -/
theorem hasDerivAt_riseShift (R u : ℝ) :
    HasDerivAt (riseShift R) (8 * R * (2 / cosh (2 * u) ^ 2) + R / 100) u := by
  have ht : HasDerivAt tanh (1 / cosh (2 * u) ^ 2) (2 * u) := by
    rw [show tanh = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    refine ((hasDerivAt_sinh _).div (hasDerivAt_cosh _) (cosh_pos _).ne').congr_deriv ?_
    rw [← cosh_sq_sub_sinh_sq (2 * u)]
    ring
  exact (((ht.comp u ((hasDerivAt_id u).const_mul (2 : ℝ))).const_mul (8 * R)).add
    ((hasDerivAt_id u).const_mul (R / 100))).congr_deriv (by ring)

/-- The rise of the core grows up to `π - 7/10` and falls from `π - 11/20`. -/
theorem exists_hasDerivAt_peakShift (hR : 0 < R) (u : ℝ) :
    ∃ d, HasDerivAt (peakShift R) d u ∧ (u ≤ π - 7 / 10 → 0 < d) ∧
      (π - 11 / 20 ≤ u → d < 0) := by
  have hπ := pi_gt_three
  have hr := hasDerivAt_riseShift R u
  set v := u - (π - 7 / 10) with hv
  have hb : HasDerivAt
      (fun u => (u - (π - 7 / 10)) * smoothTransition ((u - (π - 7 / 10)) * (20 / 3)))
      (smoothTransition (v * (20 / 3)) + v * (deriv smoothTransition (v * (20 / 3)) * (20 / 3)))
      u :=
    (((hasDerivAt_id u).sub_const (π - 7 / 10)).mul ((hasDerivAt_smoothTransition _).comp u
      (((hasDerivAt_id u).sub_const (π - 7 / 10)).mul_const (20 / 3)))).congr_deriv
      (by simp [hv])
  refine ⟨_, hr.sub (hb.const_mul (R / 50)), fun h => ?_, fun h => ?_⟩
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      deriv_smoothTransition_of_nonpos (by linarith)]
    have := cosh_pos (2 * u)
    have h1 : 0 ≤ 8 * R * (2 / cosh (2 * u) ^ 2) := by positivity
    linarith
  · rw [smoothTransition.one_of_one_le (by linarith),
      deriv_smoothTransition_of_one_le (by linarith)]
    have hc : 40 < cosh (2 * u) := by
      have h5 : exp 5 ≤ exp (2 * u) := exp_le_exp.2 (by linarith [pi_gt_d2])
      have h1 : (27 / 10 : ℝ) ^ 5 ≤ exp 1 ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
      rw [← exp_nat_mul] at h1
      norm_num at h1
      rw [cosh_eq]
      linarith [exp_pos (-(2 * u))]
    have h2 : 8 * R * (2 / cosh (2 * u) ^ 2) < R / 100 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hR (show 0 < cosh (2 * u) ^ 2 - 1600 by nlinarith)]
    linarith

/-- The weight below the slice falls, and only below it. -/
theorem exists_hasDerivAt_lowerWeight (hε : 0 < ε) (w : ℝ) :
    ∃ d ≤ 0, HasDerivAt (fun w => lowerWeight (w / ε)) d w ∧ (d ≠ 0 → w < 0) := by
  refine ⟨deriv smoothTransition (-(16 * (w / ε)) - 1) * -(16 / ε), ?_,
    (hasDerivAt_smoothTransition _).comp w
      (((((hasDerivAt_id w).div_const ε).const_mul (16 : ℝ)).neg.sub_const 1).congr_deriv
        (by ring)), fun hd => ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (deriv_smoothTransition_nonneg _)
      (neg_nonpos.2 (by positivity))
  · by_contra hn
    exact hd (by rw [deriv_smoothTransition_of_nonpos
      (by linarith [div_nonneg (not_lt.1 hn) hε.le]), zero_mul])

/-- The height of the core rises up to `π - 7/10`. -/
theorem exists_hasDerivAt_coreRise_lower (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 256) {u : ℝ}
    (hu : u ∈ Icc (-(3 / 5)) (π - 7 / 10)) :
    ∃ d > 0, HasDerivAt (fun u => coreRise ε R u u) d u := by
  obtain ⟨p', hp, hpos, -⟩ := exists_hasDerivAt_peakShift hR u
  obtain ⟨l', hl', hl, hl0⟩ := exists_hasDerivAt_lowerWeight hε u
  have l0 : 0 ≤ lowerWeight (u / ε) := smoothTransition.nonneg _
  have l1 : lowerWeight (u / ε) ≤ 1 := smoothTransition.le_one _
  refine ⟨-l' * (ε / 4 + peakShift R u - u) + (1 - lowerWeight (u / ε)) * p' +
    lowerWeight (u / ε), ?_, ?_⟩
  · have hP := abs_le.1 (abs_peakShift_le hR (u := u) ⟨hu.1, by linarith [hu.2]⟩)
    have h1 : 0 ≤ -l' * (ε / 4 + peakShift R u - u) := by
      rcases eq_or_ne l' 0 with h | h
      · rw [h, neg_zero, zero_mul]
      · exact mul_nonneg (neg_nonneg.2 hl') (by linarith [hl0 h])
    rcases eq_or_lt_of_le l1 with h | h
    · rw [h]
      linarith
    · nlinarith [mul_pos (sub_pos.2 h) (hpos hu.2)]
  · exact ((((hl.const_sub 1).mul (hp.const_add (ε / 4)))).add
      ((hasDerivAt_id u).mul hl)).congr_deriv (by simp; ring)

/-- The height of the core falls from `π - 11/20` on. -/
theorem exists_hasDerivAt_coreRise_upper (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 256) {u : ℝ}
    (hu : u ∈ Icc (π - 11 / 20) (π + 3 / 5)) :
    ∃ d < 0, HasDerivAt (fun u => coreRise ε R (π - u) u) d u := by
  obtain ⟨p', hp, -, hneg⟩ := exists_hasDerivAt_peakShift hR u
  obtain ⟨l', hl', hl, hl0⟩ := exists_hasDerivAt_lowerWeight hε (π - u)
  have hl2 := hl.comp u ((hasDerivAt_id u).const_sub π)
  have l0 : 0 ≤ lowerWeight ((π - u) / ε) := smoothTransition.nonneg _
  have l1 : lowerWeight ((π - u) / ε) ≤ 1 := smoothTransition.le_one _
  have hπ := pi_gt_three
  refine ⟨l' * (ε / 4 + peakShift R u - (π - u)) + (1 - lowerWeight ((π - u) / ε)) * p' -
    lowerWeight ((π - u) / ε), ?_, ?_⟩
  · have hP := abs_le.1 (abs_peakShift_le hR (u := u) ⟨by linarith [hu.1], hu.2⟩)
    have h1 : l' * (ε / 4 + peakShift R u - (π - u)) ≤ 0 := by
      rcases eq_or_ne l' 0 with h | h
      · rw [h, zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg hl' (by linarith [hl0 h])
    rcases eq_or_lt_of_le l1 with h | h
    · rw [h]
      linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h) (hneg hu.1)]
  · exact ((((hl2.const_sub 1).mul (hp.const_add (ε / 4)))).add
      (((hasDerivAt_id u).const_sub π).mul hl2)).congr_deriv (by simp; ring)

/-- Between the poles the height of the core is its rise above `ε / 4`, and positive. -/
theorem coreRise_of_nonneg (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 256) {w u : ℝ} (hw : 0 ≤ w)
    (hu : u ∈ Icc (-(3 / 5)) (π + 3 / 5)) :
    coreRise ε R w u = ε / 4 + peakShift R u ∧ 0 < coreRise ε R w u := by
  have e : coreRise ε R w u = ε / 4 + peakShift R u := by
    rw [coreRise, lowerWeight_div_of_ge hε (by linarith)]
    ring
  exact ⟨e, by rw [e]; linarith [(abs_le.1 (abs_peakShift_le hR hu)).1]⟩

/-- The height is at most that of the rise. -/
theorem coreRise_le (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 256) {w u : ℝ}
    (hu : u ∈ Icc (-(3 / 5)) (π + 3 / 5)) : coreRise ε R w u ≤ ε / 4 + 9 * R := by
  have hP := abs_le.1 (abs_peakShift_le hR hu)
  have l0 : 0 ≤ lowerWeight (w / ε) := smoothTransition.nonneg _
  have l1 : lowerWeight (w / ε) ≤ 1 := smoothTransition.le_one _
  rcases le_or_gt 0 w with h | h
  · rw [(coreRise_of_nonneg hε hR hRε h hu).1]
    linarith
  · rw [coreRise]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le l0]

/-- **The core below the two poles is straight.** -/
theorem corePulled_bottom (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) :
    (∀ u ∈ Icc (-(7 / 20)) (-(ε / 4)), corePulled ε R u = (1 / 2, 3 / 4, columnLevel ε u)) ∧
    ∀ u ∈ Icc (π + ε / 4) (π + 7 / 20),
      corePulled ε R u = (1 / 2, 1 / 4, columnLevel ε (π - u)) := by
  have hπ := pi_gt_three
  have key : ∀ w u : ℝ, w ≤ -(ε / 4) → coreRise ε R w u = w ∧
      w + ε * cubeDepth (w / ε) = 0 := by
    intro w u h
    have h1 : w / ε ≤ -(1 / 8) := by rw [div_le_iff₀ hε]; linarith
    refine ⟨?_, ?_⟩
    · rw [coreRise, (cubeWeights_of_low h1).2]
      ring
    · rw [cubeDepth_of_le h1, mul_neg, mul_div_cancel₀ _ hε.ne', add_neg_cancel]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨e1, e2⟩ := key u u hu.2
    have ha : |u| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      (pole_cases.1 ha).1, (pole_cases.1 ha).2, e1, e2, columnUndo_mk, sub_zero, columnAcross_pi]
    norm_num
  · obtain ⟨e1, e2⟩ := key (π - u) u (by linarith [hu.1])
    have ha : |π - u| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [corePulled_upper hε hε1 hR ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      (pole_cases.1 ha).1, (pole_cases.1 ha).2, e1, e2, columnUndo_mk, columnAcross_zero]
    norm_num

/-- The turn leaves the slice between the pole and the end of the turn. -/
theorem poleDepth_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 3 / 5) : 0 < poleDepth t := by
  refine mul_pos h0 (sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos (by positivity) (smoothTransition.pos_of_pos (by nlinarith))
  · linarith [(spiralTurn_angle_mem (t ^ 2)).2, pi_pos]

/-- **The depth of the core**: behind below the slice where it is over it, in front near the
poles, else the plane of the centres. -/
theorem corePulled_depth (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (∀ u ∈ Ico (-(25 * ε)) 0, 1 / 2 < (corePulled ε R u).2.2 → (corePulled ε R u).1 < 1 / 2) ∧
    (∀ u ∈ Ioo 0 (3 / 5), 1 / 2 < (corePulled ε R u).1) ∧
    (∀ u ∈ Icc (3 / 5) (π - 3 / 5), (corePulled ε R u).1 = 1 / 2) ∧
    (∀ u ∈ Ioo (π - 3 / 5) π, 1 / 2 < (corePulled ε R u).1) ∧
    (corePulled ε R 0).1 = 1 / 2 ∧
    ∀ u ∈ Ioo 0 (7 / 20), (corePulled ε R u).1 = 5 / 12 * u + 1 / 2 := by
  have hπ := pi_gt_three
  have hlow : ∀ u ∈ Icc (0 : ℝ) (π - 3 / 5), (corePulled ε R u).1 =
      5 / 12 * poleDepth u + 1 / 2 := fun u hu => by
    obtain ⟨-, hp⟩ := coreRise_of_nonneg hε hR hRε hu.1 (u := u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], hu.2⟩,
      cubeDepth_of_nonneg (div_nonneg hp.le hε.le), mul_zero, add_zero]
    rfl
  refine ⟨fun u hu hz => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · have ha : |u| ≤ 7 / 20 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], by linarith [hu.2]⟩, columnUndo_mk]
      at hz ⊢
    simp only [columnLevel] at hz ⊢
    have hz' : 0 < coreRise ε R u u :=
      (div_pos_iff_of_pos_right (show 0 < 50 * ε by positivity)).1 (by linarith)
    rw [cubeDepth_of_nonneg (div_nonneg hz'.le hε.le), (pole_cases.1 ha).2]
    linarith [hu.2]
  · rw [hlow u ⟨hu.1.le, by linarith [hu.2]⟩]
    linarith [poleDepth_pos hu.1 hu.2]
  · rw [hlow u ⟨by linarith [hu.1], hu.2⟩,
      (pole_cases.2 (le_abs.2 (Or.inl hu.1))).2]
    ring
  · obtain ⟨-, hp⟩ := coreRise_of_nonneg hε hR hRε (w := π - u) (by linarith [hu.2]) (u := u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [corePulled_upper hε hε1 hR ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      cubeDepth_of_nonneg (div_nonneg hp.le hε.le), mul_zero, add_zero, columnUndo_mk]
    dsimp only
    linarith [poleDepth_pos (t := π - u) (by linarith [hu.2]) (by linarith [hu.1])]
  · rw [hlow 0 ⟨le_rfl, by linarith⟩, poleDepth, zero_mul]
    ring
  · rw [hlow u ⟨hu.1.le, by linarith [hu.2]⟩,
      (pole_cases.1 (abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩)).2]

/-- **The height of the core.** -/
theorem corePulled_height (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (∀ u ∈ Icc (-(25 * ε)) (π - 7 / 10), 0 < deriv (fun u => (corePulled ε R u).2.2) u) ∧
    (∀ u ∈ Icc (π - 11 / 20) (π + 25 * ε), deriv (fun u => (corePulled ε R u).2.2) u < 0) ∧
    (∀ u ∈ Icc 0 π, (corePulled ε R u).2.2 = columnLevel ε (ε / 4 + peakShift R u)) ∧
    ∀ u ∈ Icc (-(25 * ε)) (π + 25 * ε),
      (corePulled ε R u).2.2 ≤ columnLevel ε (ε / 4 + 9 * R) := by
  have hπ := pi_gt_three
  have hlev : ∀ {z z' : ℝ}, z ≤ z' → columnLevel ε z ≤ columnLevel ε z' := fun {z z'} h => by
    simp only [columnLevel]
    linarith [div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 50 * ε by positivity)]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_coreRise_lower hε hR hRε (u := u)
      ⟨by linarith [hu.1], hu.2⟩
    rw [(((h.div_const (50 * ε)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_).deriv]
    · positivity
    · filter_upwards [Ioo_mem_nhds (show -(7 / 20 : ℝ) < u by linarith [hu.1])
        (show u < π - 3 / 5 by linarith [hu.2])] with y hy
      rw [corePulled_lower hε hε1 hR ⟨hy.1.le, hy.2.le⟩]
      rfl
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_coreRise_upper hε hR hRε (u := u)
      ⟨hu.1, by linarith [hu.2]⟩
    rw [(((h.div_const (50 * ε)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq ?_).deriv]
    · exact div_neg_of_neg_of_pos hd (by positivity)
    · filter_upwards [Ioo_mem_nhds (show 3 / 5 < u by linarith [hu.1])
        (show u < π + 7 / 20 by linarith [hu.2])] with y hy
      rw [corePulled_upper hε hε1 hR ⟨hy.1.le, hy.2.le⟩]
      rfl
  · have hu' : u ∈ Icc (-(3 / 5)) (π + 3 / 5) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases le_or_gt u (π - 3 / 5) with h | h
    · rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], h⟩, columnUndo_mk,
        (coreRise_of_nonneg hε hR hRε hu.1 hu').1]
    · rw [corePulled_upper hε hε1 hR ⟨by linarith, by linarith [hu.2]⟩, columnUndo_mk,
        (coreRise_of_nonneg hε hR hRε (sub_nonneg.2 hu.2) hu').1]
  · have hu' : u ∈ Icc (-(3 / 5)) (π + 3 / 5) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases le_or_gt u (π - 3 / 5) with h | h
    · rw [corePulled_lower hε hε1 hR ⟨by linarith [hu.1], h⟩]
      exact hlev (coreRise_le hε hR hRε hu')
    · rw [corePulled_upper hε hε1 hR ⟨by linarith, by linarith [hu.2]⟩]
      exact hlev (coreRise_le hε hR hRε hu')

/-! ### The framing -/

/-- Near a pole the turns across are a quarter turn. -/
theorem spirals_near {h x z : ℝ} :
    ((x - π) ^ 2 + h ^ 2 ≤ 49 / 400 → spirals (h, x, z) = (x - π, π - h, z)) ∧
      (x ^ 2 + h ^ 2 ≤ 49 / 400 → spirals (h, x, z) = (-x, h, z)) := by
  have hπ := pi_gt_three
  refine ⟨fun hq => ?_, fun hq => ?_⟩ <;> simp only [spirals, Function.comp_apply]
  · have hx := abs_le.1 (abs_le_of_sq_le_sq (a := x - π) (b := 7 / 20)
      (by nlinarith [sq_nonneg h]) (by norm_num))
    rw [spiral_of_far _ (c := 0) (p := (h, x, z)) (by nlinarith)]
    simp only [spiral, spiralTurn_of_le hq, one_mul, planeSpin, cos_pi_div_two, sin_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  · have hh := abs_le.1 (abs_le_of_sq_le_sq (a := h) (b := 7 / 20)
      (by nlinarith [sq_nonneg x]) (by norm_num))
    have e : spiral 0 (-1) (h, x, z) = (-x, h, z) := by
      simp only [spiral, sub_zero, spiralTurn_of_le hq, neg_one_mul, planeSpin, cos_neg, sin_neg,
        cos_pi_div_two, sin_pi_div_two]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    rw [e, spiral_of_far _ (c := π) (p := (-x, h, z)) (by nlinarith)]

/-- The velocity of the core and the framing pulled, component by component. -/
theorem corePulled_jets (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u : ℝ}
    (hu : u ∈ Ioo (-(7 / 20)) (π + 7 / 20)) {T ν : ℝ × ℝ × ℝ}
    (hT : T = deriv (corePulled ε R) u)
    (hν : ν = fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1)) :
    (HasDerivAt (fun y => (corePulled ε R y).1) T.1 u ∧
      HasDerivAt (fun y => (corePulled ε R y).2.1) T.2.1 u ∧
      HasDerivAt (fun y => (corePulled ε R y).2.2) T.2.2 u) ∧
    HasDerivAt (fun s => (risingPull ε R (u, 0, -s)).1) ν.1 0 ∧
      HasDerivAt (fun s => (risingPull ε R (u, 0, -s)).2.1) ν.2.1 0 ∧
      HasDerivAt (fun s => (risingPull ε R (u, 0, -s)).2.2) ν.2.2 0 := by
  have h1 : HasDerivAt (corePulled ε R) T u := hT ▸
    ((contDiffAt_corePulled hε hε1 hu).differentiableAt (by simp)).hasDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((u, 0, -s) : ℝ × ℝ × ℝ)) (0, 0, -1) 0 :=
    (hasDerivAt_const (0 : ℝ) u).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)).neg)
  have hq : DifferentiableAt ℝ (risingPull ε R) (u, 0, 0) := by
    refine (contDiffAt_risingPull ?_).differentiableAt (by simp)
    have hπ := pi_gt_three
    rcases le_or_gt u (π - 3 / 5) with h | h
    · rw [(polesUndo_core hε hε1).1 ⟨hu.1.le, h⟩]
      obtain ⟨-, h1, h2⟩ := polePlace_mem (t := u) ⟨hu.1.le, h⟩
      exact ⟨by linarith, by linarith⟩
    · rw [(polesUndo_core hε hε1).2 ⟨by linarith, hu.2.le⟩]
      obtain ⟨-, h1, h2⟩ := polePlace_mem (t := π - u) ⟨by linarith [hu.2], by linarith⟩
      exact ⟨by linarith, by linarith⟩
  have h0 : HasFDerivAt (risingPull ε R) (fderiv ℝ (risingPull ε R) (u, 0, 0))
      ((fun s : ℝ => ((u, 0, -s) : ℝ × ℝ × ℝ)) 0) := by
    simpa only [neg_zero] using hq.hasFDerivAt
  have h2 : HasDerivAt (fun s => risingPull ε R (u, 0, -s)) ν 0 :=
    hν ▸ (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((u, 0, -s) : ℝ × ℝ × ℝ)) 0 h0 hline :)
  set p1 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set p2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set p3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ⟨⟨(p1.hasFDerivAt.comp_hasDerivAt u h1 :), (p2.hasFDerivAt.comp_hasDerivAt u h1 :),
      (p3.hasFDerivAt.comp_hasDerivAt u h1 :)⟩,
    (p1.hasFDerivAt.comp_hasDerivAt 0 h2 :), (p2.hasFDerivAt.comp_hasDerivAt 0 h2 :),
    (p3.hasFDerivAt.comp_hasDerivAt 0 h2 :)⟩

/-- Along a line across the core the turn has no rate. -/
theorem hasDerivAt_spiralTurn_across (a : ℝ) :
    HasDerivAt (fun s => spiralTurn (a ^ 2 + s ^ 2)) 0 0 := by
  have hd : Differentiable ℝ spiralTurn := by
    have h : ContDiff ℝ ∞ spiralTurn :=
      contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
    exact h.differentiable (by simp)
  exact ((hd _).hasDerivAt.comp (0 : ℝ)
    ((hasDerivAt_pow 2 (0 : ℝ)).const_add (a ^ 2))).congr_deriv (by simp)

/-- A turn about a pole at a radius below `ε` is a quarter times the weight below the slice. -/
theorem polesUndo_near_pole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {h s : ℝ} (hs : |s| ≤ ε) :
    let φ := π / 2 * lowerWeight (h / ε)
    polesUndo ε (h, π - s, 0) = (h, π - s * cos φ, -(s * sin φ)) ∧
      polesUndo ε (h, -s, 0) = (h, -(s * cos φ), -(s * sin φ)) := by
  intro φ
  have hπ := pi_gt_three
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hr : poleRadius ε (s ^ 2) = 1 := smoothTransition.one_of_one_le (by
    have : s ^ 2 / ε ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [sq_abs s])
    linarith)
  have hφ : -poleTurn ε h * 1 = φ := by simp only [poleTurn, φ]; ring
  refine ⟨?_, ?_⟩ <;> simp only [polesUndo, Function.comp_apply]
  · rw [discTurn_pole_of_far hε _ (c := 0) (by rw [sub_zero, abs_of_pos] <;> linarith)]
    simp only [discTurn, sub_sub_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero, hr, hφ,
      planeSpin, mul_zero, sub_zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · have e : discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε) (h, -s, 0) =
        (h, -(s * cos φ), -(s * sin φ)) := by
      simp only [discTurn, sub_zero, neg_sq, zero_pow two_ne_zero, add_zero, hr, hφ, planeSpin,
        mul_zero]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    rw [e]
    refine discTurn_pole_of_far hε _ ?_
    have hc : |s * cos φ| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one φ)).trans hs
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    rw [abs_of_neg] <;> linarith

/-- The framing of the core across it, on the side of the lower pole up to `3 / 5`. -/
theorem im_depthCoord_lower (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u : ℝ} (hu : u ∈ Ico (-(25 * ε)) (3 / 5)) :
    (depthCoord (deriv (corePulled ε R) u)
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1))).im ≤ 0 := by
  have hπ := pi_gt_three
  set T := deriv (corePulled ε R) u with hT
  set ν := fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) with hν
  obtain ⟨⟨-, hTy, hTz⟩, -, hνy, hνz⟩ :=
    corePulled_jets hε hε1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hT hν
  have hz : 0 < T.2.2 := by
    rw [← hTz.deriv]
    exact (corePulled_height hε hε1 hR hRε).1 u ⟨hu.1, by linarith [hu.2]⟩
  rw [im_depthCoord]
  have htube : ∀ᶠ s in 𝓝 (0 : ℝ), tubeUndo (u, 0, -s) = (-s, π - u, 0) :=
    Eventually.of_forall fun s => by
      simp [tubeUndo, tubeTurn_of_ge (show 6 / 5 ≤ π - u by linarith [hu.2]), planeSpin]
  rcases lt_or_ge u (7 / 20) with hlt | hge
  · -- the place stands still
    have e0 : T.2.1 = 0 := hTy.unique ((hasDerivAt_const u (3 / 4 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (show -(7 / 20 : ℝ) < u by linarith [hu.1]) hlt] with y hy
      rw [(corePulled_across hε hε1).1 ⟨hy.1.le, by linarith [hy.2]⟩,
        (pole_cases.1 (abs_le.2 ⟨hy.1.le, hy.2.le⟩)).1, sub_zero, columnAcross_pi]))
    set φ := π / 2 * lowerWeight (u / ε) with hφ
    obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := π) ⟨by linarith, by linarith⟩
    have hx : HasDerivAt (fun s => π - s * cos φ) (-cos φ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (cos φ)).const_sub π
    have e1 : ν.2.1 = d * -cos φ := by
      refine hνy.unique ((hA.comp_of_eq (0 : ℝ) hx (by simp)).congr_of_eventuallyEq ?_)
      have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| ≤ ε ∧ s ^ 2 + u ^ 2 ≤ 49 / 400 := by
        refine ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds hε)).and ?_
        refine ((show Continuous fun s : ℝ => s ^ 2 + u ^ 2 by fun_prop).tendsto' 0 (u ^ 2)
          (by simp)).eventually (Iic_mem_nhds (by nlinarith [hu.1]))
      filter_upwards [htube, hsmall] with s e hs
      have e2 : spiralsUndo (-s, π - u, 0) = (u, π - s, 0) := by
        have h := (spirals_near (h := u) (x := π - s) (z := 0)).1
          (by rw [sub_sub_cancel_left, neg_sq]; exact hs.2)
        rw [sub_sub_cancel_left] at h
        rw [← h, spiralsUndo_spirals]
      show columnAcross (polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s)))).2.1 = _
      rw [e, e2, (polesUndo_near_pole hε hε1 hs.1).1]
      rfl
    have hc : 0 ≤ cos φ := by
      refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ φ := mul_nonneg (by positivity) (smoothTransition.nonneg _)
        linarith [pi_pos]
      · exact mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)
    rw [e0, e1, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith))
      hz.le
  -- the turn about the pole
  set θ := fun s : ℝ => spiralTurn (u ^ 2 + s ^ 2) with hθdef
  have hθ : HasDerivAt θ 0 0 := hasDerivAt_spiralTurn_across u
  have hs0 := (spiralTurn_mem (u ^ 2)).2
  have e2 : ∀ s, spiral π (-1) (-s, π - u, 0) =
      (u * sin (θ s) - s * cos (θ s), π - u * cos (θ s) - s * sin (θ s), 0) := fun s => by
    simp only [spiral, sub_sub_cancel_left, neg_sq, neg_one_mul, planeSpin, cos_neg, sin_neg, θ]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  have hcur : ∀ᶠ s in 𝓝 (0 : ℝ),
      polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s))) =
          (u * sin (θ s) - s * cos (θ s), π - u * cos (θ s) - s * sin (θ s), 0) ∧
        sliceAngle (u * sin (θ s) - s * cos (θ s), π - u * cos (θ s) - s * sin (θ s), 0) = u ∧
        |s| < ε / 16 := by
    filter_upwards [htube, (continuous_abs.tendsto' 0 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with s e hs
    obtain ⟨s1, s2⟩ := abs_lt.1 hs
    obtain ⟨c0, s0⟩ := spiralTurn_mem (u ^ 2 + s ^ 2)
    have c1 := cos_le_one (θ s)
    have h1 : -(ε / 16) ≤ u * sin (θ s) - s * cos (θ s) := by
      have : |s * cos (θ s)| ≤ ε / 16 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)).trans hs.le
      have h0 : 0 ≤ u * sin (θ s) := mul_nonneg (by linarith) s0
      linarith [(abs_le.1 this).2]
    have hx : 3 / 5 ≤ π - u * cos (θ s) - s * sin (θ s) := by
      have : |s * sin (θ s)| ≤ ε / 16 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg s) (abs_sin_le_one _)).trans hs.le
      have h0 : u * cos (θ s) ≤ u := mul_le_of_le_one_right (by linarith) c1
      linarith [(abs_le.1 this).2, hu.2]
    have e3 : spiralsUndo (-s, π - u, 0) =
        (u * sin (θ s) - s * cos (θ s), π - u * cos (θ s) - s * sin (θ s), 0) := by
      simp only [spiralsUndo, Function.comp_apply, e2]
      refine spiral_of_far _ ?_
      nlinarith [sq_nonneg (u * sin (θ s) - s * cos (θ s))]
    refine ⟨by rw [e, e3, polesUndo_of_ge hε h1], ?_, hs⟩
    rw [sliceAngle, ← e3, spirals_spiralsUndo]
    exact sub_sub_cancel π u
  have e0 : ν.2.2 = 0 := by
    refine hνz.unique ((hasDerivAt_const (0 : ℝ)
      (columnLevel ε (0 + coreRise ε R u u))).congr_of_eventuallyEq ?_)
    filter_upwards [hcur] with s hs
    obtain ⟨e, hsl, hs'⟩ := hs
    obtain ⟨s1, s2⟩ := abs_lt.1 hs'
    obtain ⟨c0, s0⟩ := spiralTurn_mem (u ^ 2 + s ^ 2)
    have c1 := cos_le_one (θ s)
    have n1 := sin_le_one (θ s)
    have a1 : |s * cos (θ s)| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)).trans hs'.le
    have a2 : |s * sin (θ s)| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_sin_le_one _)).trans hs'.le
    have b1 : 0 ≤ u * sin (θ s) := mul_nonneg (by linarith) s0
    have b2 : u * sin (θ s) ≤ u := mul_le_of_le_one_right (by linarith) n1
    have b3 : 0 ≤ u * cos (θ s) := mul_nonneg (by linarith) c0
    have b4 : u * cos (θ s) ≤ u := mul_le_of_le_one_right (by linarith) c1
    obtain ⟨a11, a12⟩ := abs_le.1 a1
    obtain ⟨a21, a22⟩ := abs_le.1 a2
    rw [risingPull_of_place hε hR (w := u) e ⟨by linarith, by linarith [hu.2]⟩
      ⟨by linarith [hu.2], by linarith⟩ (by rw [abs_zero]; positivity)
      (by rw [abs_zero]; positivity) hsl (Or.inr ⟨by linarith, by linarith⟩)]
    rfl
  obtain ⟨-, h2, h3⟩ := polePlace_mem (t := u) ⟨by linarith, by linarith [hu.2]⟩
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := π - polePlace u)
    ⟨by linarith, by linarith⟩
  have hx : HasDerivAt (fun s => π - u * cos (θ s) - s * sin (θ s)) (-sin (θ 0)) 0 :=
    (((hθ.cos.const_mul u).const_sub π).sub ((hasDerivAt_id (0 : ℝ)).mul hθ.sin)).congr_deriv
      (by simp)
  have e1 : ν.2.1 = d * -sin (θ 0) := by
    refine hνy.unique ((hA.comp_of_eq (0 : ℝ) hx (by simp [θ, polePlace])).congr_of_eventuallyEq
      ?_)
    filter_upwards [hcur] with s hs
    show columnAcross (polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s)))).2.1 = _
    rw [hs.1]
    rfl
  rw [e0, e1, zero_mul, sub_zero]
  refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd.le ?_) hz.le
  simp only [θ, zero_pow two_ne_zero, add_zero]
  linarith

/-- In the middle of the arc. -/
theorem im_depthCoord_middle (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    {u : ℝ} (hu : u ∈ Icc (3 / 5) (π - 3 / 5)) :
    (depthCoord (deriv (corePulled ε R) u)
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1))).im ≤ 0 := by
  have hπ := pi_gt_three
  set T := deriv (corePulled ε R) u with hT
  set ν := fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) with hν
  obtain ⟨⟨-, hTy, -⟩, -, hνy, hνz⟩ :=
    corePulled_jets hε hε1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hT hν
  have hy : T.2.1 < 0 := by
    rw [← hTy.deriv]
    exact (corePulled_place hε hε1).2.2.2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set τ := tubeTurn (π - u) with hτ
  have hS : 0 ≤ sin τ := sin_nonneg_of_mem_Icc ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩
  have hcur : ∀ᶠ s in 𝓝 (0 : ℝ),
      polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s))) = (-(s * cos τ), π - u, -(s * sin τ)) ∧
        sliceAngle (-(s * cos τ), π - u, 0) = u ∧ |s| < min (ε / 16) (R / 4) := by
    filter_upwards [(continuous_abs.tendsto' 0 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < min (ε / 16) (R / 4) by positivity))] with s hs
    have hfar : ∀ h z : ℝ, spirals (h, π - u, z) = (h, π - u, z) ∧
        spiralsUndo (h, π - u, z) = (h, π - u, z) := fun h z => by
      have f0 : ∀ σ, spiral 0 σ (h, π - u, z) = (h, π - u, z) := fun σ =>
        spiral_of_far _ (by nlinarith [hu.2])
      have f1 : ∀ σ, spiral π σ (h, π - u, z) = (h, π - u, z) := fun σ =>
        spiral_of_far _ (by nlinarith [hu.1])
      simp only [spirals, spiralsUndo, Function.comp_apply, f0, f1, and_self]
    have e0 : tubeUndo (u, 0, -s) = (-(s * cos τ), π - u, -(s * sin τ)) := by
      simp only [tubeUndo, planeSpin, cos_neg, sin_neg, τ]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring
    have h1 : -(ε / 16) ≤ -(s * cos τ) := by
      have : |s * cos τ| ≤ ε / 16 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)).trans
          (hs.le.trans (min_le_left _ _))
      linarith [(abs_le.1 this).2]
    refine ⟨by rw [e0, (hfar _ _).2, polesUndo_of_ge hε h1], ?_, hs⟩
    rw [sliceAngle, (hfar _ _).1]
    exact sub_sub_cancel π u
  have e1 : ν.2.1 = 0 := by
    refine hνy.unique ((hasDerivAt_const (0 : ℝ) (columnAcross (π - u))).congr_of_eventuallyEq ?_)
    filter_upwards [hcur] with s hs
    show columnAcross (polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s)))).2.1 = _
    rw [hs.1]
  have e2 : ν.2.2 = -sin τ / (50 * ε) := by
    have hl : HasDerivAt (fun s => columnLevel ε (-(s * sin τ) + coreRise ε R u u))
        (-sin τ / (50 * ε)) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (sin τ)).neg.add_const
        (coreRise ε R u u)).div_const (50 * ε)).add_const (1 / 2 : ℝ)
      exact h.congr_deriv (by simp)
    refine hνz.unique (hl.congr_of_eventuallyEq ?_)
    filter_upwards [hcur] with s hs
    obtain ⟨e, hsl, hs'⟩ := hs
    have a1 : |s * cos τ| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)).trans
        (hs'.le.trans (min_le_left _ _))
    obtain ⟨a11, a12⟩ := abs_le.1 a1
    have hz : ∀ b, min (ε / 16) (R / 4) ≤ b → |-(s * sin τ)| ≤ b := fun b hb => by
      rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_sin_le_one _)).trans (hs'.le.trans hb)
    rw [risingPull_of_place hε hR (w := u) e ⟨by linarith, by linarith⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (hz _ (min_le_right _ _))
      (hz _ ((min_le_left _ _).trans (by linarith))) hsl
      (Or.inr ⟨by linarith, by linarith [hu.1]⟩)]
    rfl
  rw [im_depthCoord, e1, e2, zero_mul, zero_sub, ← neg_mul, neg_div, neg_neg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le

/-- On the side of the upper pole, up to the end of its quarter turn. -/
theorem re_depthCoord_upper (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u : ℝ} (hu : u ∈ Ioc (π - 3 / 5) (π - 7 / 20)) :
    0 ≤ (depthCoord (deriv (corePulled ε R) u)
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1))).re := by
  have hπ := pi_gt_three
  set T := deriv (corePulled ε R) u with hT
  set ν := fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) with hν
  obtain ⟨⟨hTx, hTy, -⟩, hνx, hνy, hνz⟩ :=
    corePulled_jets hε hε1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hT hν
  set v := π - u with hv
  have hv0 : 7 / 20 ≤ v ∧ v < 3 / 5 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨a, b, ha, hb, ha0, -, hab⟩ := exists_hasDerivAt_pole (t := v) (by linarith)
  obtain ⟨-, h2, h3⟩ := polePlace_mem (t := v) ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, hA⟩ :=
    exists_hasDerivAt_columnAcross (x := polePlace v) ⟨by linarith, by linarith⟩
  set θ := fun s : ℝ => spiralTurn (v ^ 2 + s ^ 2) with hθdef
  have hθ : HasDerivAt θ 0 0 := hasDerivAt_spiralTurn_across v
  have hcur : ∀ᶠ s in 𝓝 (0 : ℝ),
      risingPull ε R (u, 0, -s) = columnUndo ε
        (v * sin (θ s) + s * cos (θ s), v * cos (θ s) - s * sin (θ s), coreRise ε R v u) := by
    filter_upwards [(continuous_abs.tendsto' 0 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with s hs
    obtain ⟨c0, s0⟩ := spiralTurn_mem (v ^ 2 + s ^ 2)
    have e0 : tubeUndo (u, 0, -s) = (s, v, 0) := by
      simp [tubeUndo, planeSpin, tubeTurn_of_le (show v ≤ 4 / 5 by linarith), ← hv]
    have e3 : spiralsUndo (s, v, 0) =
        (v * sin (θ s) + s * cos (θ s), v * cos (θ s) - s * sin (θ s), 0) := by
      simp only [spiralsUndo, Function.comp_apply]
      rw [spiral_of_far _ (c := π) (p := (s, v, 0)) (by nlinarith)]
      simp only [spiral, sub_zero, one_mul, planeSpin, add_zero, θ]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    have a1 : |s * cos (θ s)| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)).trans hs.le
    have a2 : |s * sin (θ s)| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (abs_sin_le_one _)).trans hs.le
    have b1 : 0 ≤ v * sin (θ s) := mul_nonneg (by linarith) s0
    have b2 : v * sin (θ s) ≤ v := mul_le_of_le_one_right (by linarith) (sin_le_one _)
    have b3 : 0 ≤ v * cos (θ s) := mul_nonneg (by linarith) c0
    have b4 : v * cos (θ s) ≤ v := mul_le_of_le_one_right (by linarith) (cos_le_one _)
    obtain ⟨a11, a12⟩ := abs_le.1 a1
    obtain ⟨a21, a22⟩ := abs_le.1 a2
    have h1 : -(ε / 16) ≤ v * sin (θ s) + s * cos (θ s) := by linarith
    have hpl : polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s))) =
        (v * sin (θ s) + s * cos (θ s), v * cos (θ s) - s * sin (θ s), 0) := by
      rw [e0, e3, polesUndo_of_ge hε h1]
    have hsl : sliceAngle
        (v * sin (θ s) + s * cos (θ s), v * cos (θ s) - s * sin (θ s), 0) = u := by
      rw [sliceAngle, ← e3, spirals_spiralsUndo]
      show π - v = u
      linarith
    obtain ⟨-, hp⟩ := coreRise_of_nonneg hε hR hRε (w := v) (by linarith) (u := u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [risingPull_of_place hε hR (w := v) hpl ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by rw [abs_zero]; positivity)
      (by rw [abs_zero]; positivity) hsl (Or.inr ⟨h1, by linarith⟩), zero_add,
      cubeDepth_of_nonneg (div_nonneg hp.le hε.le), mul_zero, add_zero]
  have n0 : ν.2.2 = 0 := hνz.unique ((hasDerivAt_const (0 : ℝ)
    (columnLevel ε (coreRise ε R v u))).congr_of_eventuallyEq
      (hcur.mono fun s e => by simp only [e]; rfl))
  have n1 : ν.1 = 5 / 12 * cos (θ 0) := hνx.unique
    (((((hθ.sin.const_mul v).add ((hasDerivAt_id (0 : ℝ)).mul hθ.cos)).const_mul
      (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)).congr_deriv (by simp) |>.congr_of_eventuallyEq
        (hcur.mono fun s e => by simp only [e]; rfl))
  have n2 : ν.2.1 = d * -sin (θ 0) := by
    have hx : HasDerivAt (fun s => v * cos (θ s) - s * sin (θ s)) (-sin (θ 0)) 0 :=
      ((hθ.cos.const_mul v).sub ((hasDerivAt_id (0 : ℝ)).mul hθ.sin)).congr_deriv (by simp)
    exact hνy.unique ((hA.comp_of_eq (0 : ℝ) hx (by simp [θ, polePlace])).congr_of_eventuallyEq
      (hcur.mono fun s e => by simp only [e]; rfl))
  have hvd : HasDerivAt (fun y => π - y) (-1) u := (hasDerivAt_id u).const_sub π
  have t1 : T.1 = 5 / 12 * (b * -1) := hTx.unique
    ((((hb.comp u hvd).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hu.1 (show u < π by linarith [hu.2])] with y hy
      obtain ⟨-, hp⟩ := coreRise_of_nonneg hε hR hRε (w := π - y) (by linarith [hy.2]) (u := y)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [corePulled_upper hε hε1 hR ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        cubeDepth_of_nonneg (div_nonneg hp.le hε.le), mul_zero, add_zero]
      rfl))
  have t2 : T.2.1 = d * (a * -1) := hTy.unique
    ((hA.comp u (ha.comp u hvd)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hu.1 (show u < π by linarith [hu.2])] with y hy
      exact (corePulled_across hε hε1).2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  rw [re_depthCoord, n0, n1, n2, t1, t2]
  obtain ⟨c0, -⟩ := spiralTurn_mem (v ^ 2)
  simp only [θ, zero_pow two_ne_zero, add_zero] at *
  have key : 5 / 12 * cos (spiralTurn (v ^ 2)) * ((d * (a * -1)) ^ 2 + T.2.2 ^ 2) -
      5 / 12 * (b * -1) * (d * (a * -1) * (d * -sin (spiralTurn (v ^ 2))) + T.2.2 * 0) =
      5 / 12 * (d ^ 2 * a + cos (spiralTurn (v ^ 2)) * T.2.2 ^ 2) := by
    linear_combination 5 / 12 * d ^ 2 * a * hab
  rw [key]
  positivity

/-- Beside and below the upper pole. -/
theorem re_depthCoord_upperCore (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {u : ℝ} (hu : u ∈ Ioc (π - 7 / 20) (π + 25 * ε)) :
    0 ≤ (depthCoord (deriv (corePulled ε R) u)
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1))).re := by
  have hπ := pi_gt_three
  set T := deriv (corePulled ε R) u with hT
  set ν := fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1) with hν
  obtain ⟨⟨hTx, hTy, hTz⟩, hνx, -, hνz⟩ :=
    corePulled_jets hε hε1 ⟨by linarith [hu.1], by linarith [hu.2]⟩ hT hν
  obtain ⟨z', hz', hZ⟩ := exists_hasDerivAt_coreRise_upper hε hR hRε (u := u)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set v := π - u with hv
  set Z := coreRise ε R v u with hZdef
  set S := sin (π / 2 * lowerWeight (v / ε)) with hS
  have hS0 : 0 ≤ S := sin_nonneg_of_mem_Icc
    ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
      (mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)).trans
        (by linarith [pi_pos])⟩
  have hcd : ∀ y : ℝ, HasDerivAt cubeDepth (deriv cubeDepth y) y := fun y =>
    (contDiff_cubeDepth.differentiable (by simp) y).hasDerivAt
  set D := deriv cubeDepth (Z / ε) with hD
  have hcur : ∀ᶠ s in 𝓝 (0 : ℝ), risingPull ε R (u, 0, -s) = columnUndo ε
      (v + ε * cubeDepth ((-(s * S) + Z) / ε), -(s * cos (π / 2 * lowerWeight (v / ε))),
        -(s * S) + Z) := by
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min (ε / 16) (R / 4) ∧ s ^ 2 + v ^ 2 ≤ 49 / 400 := by
      refine ((continuous_abs.tendsto' 0 0 abs_zero).eventually
        (Iio_mem_nhds (show (0 : ℝ) < min (ε / 16) (R / 4) by positivity))).and ?_
      refine ((show Continuous fun s : ℝ => s ^ 2 + v ^ 2 by fun_prop).tendsto' 0 (v ^ 2)
        (by simp)).eventually (Iic_mem_nhds (by nlinarith [hu.1, hu.2]))
    filter_upwards [hsmall] with s ⟨hs, hq⟩
    have e0 : tubeUndo (u, 0, -s) = (s, v, 0) := by
      simp [tubeUndo, planeSpin, tubeTurn_of_le (show v ≤ 4 / 5 by linarith [hu.1]), ← hv]
    have e1 : spiralsUndo (s, v, 0) = (v, -s, 0) := by
      have h := (spirals_near (h := v) (x := -s) (z := 0)).2 (by rwa [neg_sq])
      rw [neg_neg] at h
      rw [← h, spiralsUndo_spirals]
    have hb : ∀ t : ℝ, |t| ≤ 1 → ∀ b, min (ε / 16) (R / 4) ≤ b → |-(s * t)| ≤ b :=
      fun t ht b hb => by
        rw [abs_neg, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg s) ht).trans (hs.le.trans hb)
    have hpl : polesUndo ε (spiralsUndo (tubeUndo (u, 0, -s))) =
        (v, -(s * cos (π / 2 * lowerWeight (v / ε))), -(s * S)) := by
      rw [e0, e1, (polesUndo_near_pole hε hε1
        (hs.le.trans ((min_le_left _ _).trans (by linarith)))).2]
    have hx := abs_le.1 (hb _ (abs_cos_le_one (π / 2 * lowerWeight (v / ε))) (ε / 16)
      (min_le_left _ _))
    have hsl : sliceAngle (v, -(s * cos (π / 2 * lowerWeight (v / ε))), 0) = u := by
      rw [sliceAngle, (spirals_near (z := 0)).2 ?_]
      · show π - v = u
        linarith
      · have hc : |-(s * cos (π / 2 * lowerWeight (v / ε)))| ≤ |s| := by
          rw [abs_neg, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg s) (abs_cos_le_one _)
        linarith [sq_le_sq.2 hc]
    rw [risingPull_of_place hε hR (w := v) hpl
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith, by linarith⟩
      (hb _ (abs_sin_le_one _) _ (min_le_right _ _))
      (hb _ (abs_sin_le_one _) _ ((min_le_left _ _).trans (by linarith))) hsl
      (Or.inl ⟨rfl, Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)⟩)]
  have hl : HasDerivAt (fun s : ℝ => -(s * S) + Z) (-S) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const S).neg.add_const Z
  have n2 : ν.2.2 = -S / (50 * ε) := hνz.unique
    (((hl.div_const (50 * ε)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq
      (hcur.mono fun s e => by simp only [e]; rfl))
  have n1 : ν.1 = 5 / 12 * (ε * (D * (-S / ε))) := hνx.unique
    ((((((hcd (Z / ε)).comp_of_eq (0 : ℝ) (hl.div_const ε) (by simp)).const_mul ε).const_add
      v).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ) |>.congr_of_eventuallyEq
        (hcur.mono fun s e => by simp only [e]; rfl))
  have hev : ∀ᶠ y in 𝓝 u, y ∈ Ioo (π - 7 / 20) (π + 7 / 20) :=
    Ioo_mem_nhds hu.1 (by linarith [hu.2])
  have t2 : T.2.1 = 0 := hTy.unique
    ((hasDerivAt_const u (1 / 4 : ℝ)).congr_of_eventuallyEq (hev.mono fun y hy => by
      beta_reduce
      rw [(corePulled_across hε hε1).2 ⟨by linarith [hy.1], hy.2.le⟩,
        (pole_cases.1 (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)).1, columnAcross_zero]))
  have t3 : T.2.2 = z' / (50 * ε) := hTz.unique
    (((hZ.div_const (50 * ε)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun y hy => by
        beta_reduce
        rw [corePulled_upper hε hε1 hR ⟨by linarith [hy.1], hy.2.le⟩]
        rfl))
  have hvd : HasDerivAt (fun y => π - y) (-1) u := (hasDerivAt_id u).const_sub π
  have t1 : T.1 = 5 / 12 * (-1 + ε * (D * (z' / ε))) := hTx.unique
    ((((hvd.add (((hcd (Z / ε)).comp u (hZ.div_const ε)).const_mul ε))).const_mul
      (5 / 12 : ℝ)).add_const (1 / 2 : ℝ) |>.congr_of_eventuallyEq (hev.mono fun y hy => by
        beta_reduce
        rw [corePulled_upper hε hε1 hR ⟨by linarith [hy.1], hy.2.le⟩,
          (pole_cases.1 (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)).2]
        rfl))
  rw [re_depthCoord, n1, n2, t1, t2, t3]
  have key : 5 / 12 * (ε * (D * (-S / ε))) * (0 ^ 2 + (z' / (50 * ε)) ^ 2) -
      5 / 12 * (-1 + ε * (D * (z' / ε))) * (0 * ν.2.1 + z' / (50 * ε) * (-S / (50 * ε))) =
      5 / 12 * (S * -z') / (50 * ε) ^ 2 := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hS0 (neg_nonneg.2 hz'.le))) (sq_nonneg _)

/-- **The framing of the core omits the ray at `3 π / 4` across it.** -/
theorem depthCoord_corePulled (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u : ℝ} (hu : u ∈ Icc (-(25 * ε)) (π + 25 * ε)) :
    let c := depthCoord (deriv (corePulled ε R) u)
      (fderiv ℝ (risingPull ε R) (u, 0, 0) (0, 0, -1))
    0 ≤ c.re ∨ c.im ≤ 0 := by
  intro c
  rcases lt_or_ge u (3 / 5) with h1 | h1
  · exact Or.inr (im_depthCoord_lower hε hε1 hR hRε ⟨hu.1, h1⟩)
  rcases le_or_gt u (π - 3 / 5) with h2 | h2
  · exact Or.inr (im_depthCoord_middle hε hε1 hR ⟨h1, h2⟩)
  rcases le_or_gt u (π - 7 / 20) with h3 | h3
  · exact Or.inl (re_depthCoord_upper hε hε1 hR hRε ⟨h2, h3⟩)
  · exact Or.inl (re_depthCoord_upperCore hε hε1 hR hRε ⟨h3, hu.2⟩)

end DefectTQFT.FRS.Horseshoe

end
