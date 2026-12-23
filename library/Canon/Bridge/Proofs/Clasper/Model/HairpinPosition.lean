/-
The position of the loop of half an edge in a star chart.
-/
import Canon.Bridge.Proofs.Clasper.Model.HairpinLoop
import Canon.Bridge.Proofs.Clasper.Polar.Core

/-!
# The position of the loop of half an edge

The loop of the hairpins has three parts: behind the middle of the constituent, along the two
lines in front of it at the distance `Clasper.ModelBridge.breadth` from the axis, and beyond the
middle of the edge, where it is the standard core.

## Main results

* `Clasper.ModelBridge.IsPlaneShape.loop_back`, `IsPlaneShape.loop_front`,
  `IsPlaneShape.loop_far`: the three parts.
* `Clasper.ModelBridge.nodeLoop_height`: the height of the loop at a node, short of the arm.
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (hairpinProfile profile_eq_of_le half_le_profile profile_le_one)
open Canon.ClaspModel (clamp clamp_props)

/-! ### The profile -/

theorem smoothTransition_le_self {x : ℝ} (h0 : 0 < x) (h : x ≤ 1 / 2) :
    Real.smoothTransition x ≤ x := by
  have h1 : 0 < 1 - x := by linarith
  rw [Real.smoothTransition, div_le_iff₀ (smoothTransition.pos_denom x)]
  simp only [expNegInvGlue, not_le.2 h0, not_le.2 h1, if_false]
  have hs := add_one_le_exp (x⁻¹ - (1 - x)⁻¹)
  have hsplit : exp (-(1 - x)⁻¹) = exp (-x⁻¹) * exp (x⁻¹ - (1 - x)⁻¹) := by
    rw [← exp_add]; congr 1; ring
  have e : x * (x⁻¹ - (1 - x)⁻¹ + 1) - (1 - x) = x * (1 - 2 * x) / (1 - x) := by
    field_simp
    ring
  have hpos : 0 ≤ x * (1 - 2 * x) / (1 - x) :=
    div_nonneg (mul_nonneg h0.le (by linarith)) h1.le
  rw [hsplit]
  nlinarith [exp_pos (-x⁻¹), mul_nonneg (exp_pos (-x⁻¹)).le
    (show 0 ≤ x * exp (x⁻¹ - (1 - x)⁻¹) - (1 - x) by nlinarith)]

/-- A bound of the profile near `-1`. -/
theorem profile_le_quad {a : ℝ} (h1 : -1 < a) (h2 : a ≤ -3 / 4) :
    hairpinProfile a ≤ (a + 3 / 2) + (2 * a + 2) * (-a - 1 / 2) := by
  have h := smoothTransition_le_self (x := 2 * a + 2) (by linarith) (by linarith)
  rw [hairpinProfile]
  nlinarith

variable {arm : V → ℝ × ℂ} {k m : ℝ}

/-! ### The three parts -/

/-- Near the middle of the constituent the loop is linear in the squeezed coordinates, but for the
pull where it passes the next arm, and the pull stops short of `1` along the next arm. -/
theorem IsPlaneShape.loop_centre (h : IsPlaneShape arm k m) {t : ℝ} (ht : loopA t < 1 / 2) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ (0 ≤ loopA t ∨ loopB t ≤ 0 → c = 1) ∧
      min (loopB t) (1 + m * squeeze (loopA t)) ≤ c * loopB t ∧
      (loop arm t).2 = ⟨k * (squeeze (loopA t) - m * (c * loopB t)), breadth * (c * loopB t)⟩ := by
  obtain ⟨W, hW, hc⟩ := h.centre
  obtain ⟨m0, m1⟩ := h.mem_Icc
  have hb := loopB_sq.1 (by linarith : loopA t ≤ 6)
  have hB := abs_le.1 (abs_loopB_le t)
  have hsq : squeeze (loopB t) = loopB t := squeeze_eq_self (abs_loopB_le t)
  obtain ⟨hx, hm1, hm2⟩ := along_bounds h.mem_Icc (abs_squeeze_lt (loopA t)) (abs_loopB_le t)
    (by simpa [hsq] using profile_along_lt hb)
  obtain ⟨c, hc0, hc1, hfree, hmin, ec⟩ : ∃ c, 0 < c ∧ c ≤ 1 ∧
      (0 ≤ loopA t ∨ loopB t ≤ 0 → c = 1) ∧
      min (loopB t) (1 + m * squeeze (loopA t)) ≤ c * loopB t ∧
      m * squeeze (loopA t) + W (loopB t - m * squeeze (loopA t)) = c * loopB t := by
    rcases le_or_gt (loopB t - m * squeeze (loopA t)) 1 with hle | hgt
    · exact ⟨1, one_pos, le_rfl, fun _ => rfl, by rw [one_mul]; exact min_le_left _ _,
        by rw [hW.eq_self _ hle]; ring⟩
    · have hBpos : 0 < loopB t := by linarith
      have hW1 : 1 ≤ W (loopB t - m * squeeze (loopA t)) :=
        (hW.eq_self 1 le_rfl).symm.le.trans (hW.monotone hgt.le)
      refine ⟨_, div_pos (by linarith) hBpos, ?_, fun h' => ?_, ?_,
        (div_mul_cancel₀ _ hBpos.ne').symm⟩
      · rw [div_le_one hBpos]
        linarith [hW.le_self _ hx.le]
      · exfalso
        rcases h' with h' | h'
        · have := strictMono_squeeze.monotone h'
          rw [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
          nlinarith
        · linarith
      · rw [div_mul_cancel₀ _ hBpos.ne']
        exact (min_le_right _ _).trans (by linarith)
  refine ⟨c, hc0, hc1, hfree, hmin, ?_⟩
  rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt t), (hc _ _ ht hb).self_of_nhds,
    hsq, ec]

/-- Behind the middle, and where it passes the next arm, the loop is behind the axis of the
slot. -/
theorem IsPlaneShape.loop_back (h : IsPlaneShape arm k m) {t : ℝ}
    (ht : loopA t < -1 / 2 ∨ loopA t < 0 ∧ 0 < loopB t) : (loop arm t).2.re < 0 := by
  obtain ⟨m0, m1⟩ := h.mem_Icc
  obtain ⟨c, hc0, hc1, -, -, e⟩ := h.loop_centre (t := t)
      (by rcases ht with ht | ht <;> linarith [ht])
  rw [e]
  refine mul_neg_of_pos_of_neg h.pos ?_
  rcases ht with ht | ⟨ht, hB⟩
  · have hA := strictMono_squeeze ht
    rw [squeeze_eq_self (by norm_num : |(-1 : ℝ) / 2| ≤ 1)] at hA
    have hB : |c * loopB t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_one₀ hc1 (abs_nonneg _) (abs_loopB_le t)
    nlinarith [(abs_le.1 hB).1, (abs_le.1 hB).2]
  · have hA := strictMono_squeeze ht
    rw [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at hA
    nlinarith [mul_nonneg m0 (mul_pos hc0 hB).le]

theorem breadth_sq : breadth ^ 2 = 62001 / 40000 := by norm_num [breadth]

/-- In front of the middle and before the middle of the edge, where it does not pass the next
arm, the loop keeps close to the two lines. -/
theorem IsPlaneShape.loop_front (h : IsPlaneShape arm k m) {t : ℝ} (h0 : -1 / 2 ≤ loopA t)
    (h1 : loopA t < 79 / 8) (hpull : 0 ≤ loopA t ∨ loopB t ≤ 0) :
    -3 / 2 ≤ (loop arm t).2.re ∧ (loop arm t).2.re ≤ 77 / 30 ∧
      15455 / 10000 ≤ (loop arm t).2.im ^ 2 ∧ (loop arm t).2.im ^ 2 ≤ breadth ^ 2 ∧
      ((loop arm t).2.re < 513 / 200 → (loop arm t).2.im ^ 2 = breadth ^ 2) ∧
      (4 ≤ loopA t → 211 / 100 ≤ (loop arm t).2.re) := by
  have hB := loopB_sq_eq_one h0 (by linarith)
  have hB1 := abs_loopB_le t
  have hbs := breadth_sq
  have hk := h.pos
  have hk2 := reach_bounds.2
  have hkr := h.le_reach
  have hmB : |m * loopB t| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg h.mem_Icc.1]
    nlinarith [h.mem_Icc.1, h.mem_Icc.2, abs_nonneg (loopB t)]
  obtain ⟨hm1, hm2⟩ := abs_le.1 hmB
  rcases lt_or_ge (loopA t) (1 / 2) with hc | hc
  · obtain ⟨c, -, -, hfree, -, ec⟩ := h.loop_centre hc
    rw [ec, hfree hpull, one_mul]
    have hA1 := strictMono_squeeze.monotone h0
    have hA2 := strictMono_squeeze hc
    rw [squeeze_eq_self (by norm_num : |(-1 : ℝ) / 2| ≤ 1)] at hA1
    rw [squeeze_eq_self (by norm_num : |(1 : ℝ) / 2| ≤ 1)] at hA2
    have e : (breadth * loopB t) ^ 2 = breadth ^ 2 := by rw [mul_pow, hB, mul_one]
    refine ⟨?_, ?_, ?_, ?_, fun _ => e, fun h4 => absurd h4 (by linarith)⟩
    · show -3 / 2 ≤ k * _
      nlinarith
    · show k * _ ≤ 77 / 30
      nlinarith
    · show 15455 / 10000 ≤ (breadth * loopB t) ^ 2
      rw [e, hbs]; norm_num
    · exact e.le
  rcases lt_or_ge (loopA t) 6 with h6 | h6
  · obtain ⟨U, hU⟩ := h.side _ hB
    have e : (loop arm t).2 = ⟨U (loopA t), breadth * loopB t⟩ := by
      rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt t)]
      exact (hU _ (by linarith) h6).2
    have hmono : StrictMonoOn U (Ioo 0 6) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 6) (fun a ha => ?_) fun a ha => ?_
      · obtain ⟨⟨d, -, hd⟩, -⟩ := hU a ha.1 ha.2
        exact hd.continuousAt.continuousWithinAt
      · rw [interior_Ioo] at ha
        obtain ⟨⟨d, hd0, hd⟩, -⟩ := hU a ha.1 ha.2
        rwa [hd.deriv]
    have harm : ∀ a, 5 / 2 ≤ a → a < 6 → U a = 419 / 200 + a / 200 := fun a ha ha' => by
      have := congrArg Complex.re (hU a (by linarith) ha').2
      rw [h.isArmMap.2 _ (by simpa [planePoint] using ha)
        (by simp [planePoint]; linarith [loopB_lt t]) (by simp [planePoint])] at this
      simpa [armPoint, planePoint] using this.symm
    have hq : U (1 / 4) = k * (1 / 4 - m * loopB t) := by
      obtain ⟨W, hW, hWc⟩ := h.centre
      have := congrArg Complex.re (hU (1 / 4) (by norm_num) (by norm_num)).2
      rw [(hWc (1 / 4) (loopB t) (by norm_num)
        (by rw [hB, Canon.Clasper.profile_eq_one (by norm_num)])).self_of_nhds] at this
      rw [squeeze_eq_self hB1, squeeze_eq_self (by norm_num : |(1 : ℝ) / 4| ≤ 1),
        hW.eq_self _ (by nlinarith [h.mem_Icc.1, (abs_le.1 hB1).2]), add_sub_cancel] at this
      exact this.symm
    have hlo : k * (1 / 4 - m * loopB t) < U (loopA t) :=
      hq ▸ hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith, h6⟩ (by linarith)
    have hhi : U (loopA t) ≤ 85 / 40 := by
      rcases lt_or_ge (loopA t) 4 with h4 | h4
      · have := hmono ⟨by linarith, h6⟩ ⟨by norm_num, by norm_num⟩ h4
        rw [harm 4 (by norm_num) (by norm_num)] at this
        linarith
      · rw [harm _ (by linarith) h6]; linarith
    have ei : (breadth * loopB t) ^ 2 = breadth ^ 2 := by rw [mul_pow, hB, mul_one]
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, fun _ => ei, fun h4 => ?_⟩
    · show -3 / 2 ≤ U _
      nlinarith
    · show U _ ≤ 77 / 30
      linarith
    · show 15455 / 10000 ≤ (breadth * loopB t) ^ 2
      rw [ei, hbs]; norm_num
    · exact ei.le
    · show 211 / 100 ≤ U _
      rw [harm _ (by linarith) h6]
      linarith
  set x := loopA t - 10 with hx
  obtain ⟨-, hS0, hS⟩ := ownScale_div (show x ≤ 1 / 2 by linarith)
  obtain ⟨e0, e1⟩ := halfStages_side (show x ≤ 1 / 2 by linarith) hB1
  have e : (loop arm t).2 = ⟨edgeU x, sideScale x * loopB t⟩ := by
    rw [loop, planeArm_eq_edge h.isArmMap (by linarith) (loopB_lt t), planeChart_apply]
    exact Complex.ext e0 e1
  have ei : (sideScale x * loopB t) ^ 2 = sideScale x ^ 2 := by rw [mul_pow, hB, mul_one]
  have hu1 : edgeU x ≤ 77 / 30 := by
    have := strictMono_edgeU (show x < -1 / 8 by linarith)
    rw [edgeU_eq_middle (by norm_num : (-8 : ℝ) / 5 ≤ -1 / 8)] at this
    linarith
  have hu0 : 211 / 100 ≤ edgeU x := by
    have := strictMono_edgeU.monotone (show -6 ≤ x by linarith)
    rw [edgeU_eq_outer (by norm_num : (-6 : ℝ) ≤ -17 / 10)] at this
    linarith
  rw [e]
  refine ⟨show -3 / 2 ≤ edgeU x by linarith, hu1, ?_, ?_, fun hlt => ?_, fun _ => hu0⟩
  · show 15455 / 10000 ≤ (sideScale x * loopB t) ^ 2
    rw [ei]
    rcases le_or_gt x (-13 / 100) with hw | hw
    · simp only [sideScale, mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8) hw, hbs]
      norm_num
    · have hc : 15455 / 10000 ≤ (circScale x / 2) ^ 2 := by
        have hy : loopB t ^ 2 = hairpinProfile (-x) := by
          rw [loopB_sq.2 (by linarith), hx, neg_sub]
        have := circScale_circle (abs_le.2 ⟨by linarith, by linarith⟩) hy
        rw [div_pow, mul_pow, hB] at this
        rw [div_pow]
        nlinarith
      rcases le_total breadth (circScale x / 2) with hle | hle
      · have : breadth ≤ sideScale x := le_mix le_rfl hle
        nlinarith
      · have : circScale x / 2 ≤ sideScale x := le_mix hle le_rfl
        nlinarith [circScale_pos x]
  · show (sideScale x * loopB t) ^ 2 ≤ breadth ^ 2
    rw [ei]
    exact pow_le_pow_left₀ hS0.le hS 2
  · have hlt' : edgeU x < 513 / 200 := hlt
    have hw : x ≤ -13 / 100 := by
      by_contra hw
      have := strictMono_edgeU (not_le.1 hw)
      rw [edgeU_eq_middle (by norm_num : (-8 : ℝ) / 5 ≤ -13 / 100)] at this
      linarith
    show (sideScale x * loopB t) ^ 2 = breadth ^ 2
    rw [ei, sideScale, mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8) hw]

/-- Beyond the middle of the edge the loop is the standard core. -/
theorem IsPlaneShape.loop_far (h : IsPlaneShape arm k m) {t : ℝ} (h1 : 79 / 8 ≤ loopA t) :
    ‖(loop arm t).2 - 1‖ = 2 ∧ 513 / 200 ≤ (loop arm t).2.re ∧
      (loop arm t).2.im ^ 2 ≤ breadth ^ 2 ∧
      (loop arm t).1 = Polar.coreSurface (loop arm t).2 := by
  obtain ⟨e, hc⟩ := loop_clasp h.isArmMap h1
  set x := loopA t - 10 with hx
  set v := circScale x * loopB t / 2 with hv
  have hx1 : -1 / 8 ≤ x := by linarith
  have hx2 : x ≤ 3 / 2 := by linarith [(loopA_bounds t).2]
  have hnorm : ‖(loop arm t).2 - 1‖ = 2 := by
    rw [← pow_left_inj₀ (norm_nonneg _) two_pos.le two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply, e]
    simp
    linarith
  have him : v ^ 2 ≤ breadth ^ 2 := by
    rw [breadth_sq]
    nlinarith [hc, hx1, show 0 ≤ (x + 1 / 8) * (x + 1 / 8) from mul_self_nonneg _]
  have hre : 513 / 200 ≤ 13 / 5 + 4 * x / 15 := by linarith
  refine ⟨hnorm, e ▸ hre, e ▸ him, ?_⟩
  have hy : loopB t ^ 2 = hairpinProfile (-x) := by rw [loopB_sq.2 (by linarith), hx, neg_sub]
  have hw := abs_circScale_mul_le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) hy
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hcv : clamp (17 / 10) (9 / 5) v = v :=
    (clamp_props (by norm_num : (0 : ℝ) ≤ 17 / 10) (by norm_num : (17 / 10 : ℝ) < 9 / 5) _).1
      (hw.trans (by norm_num))
  set u := 13 / 5 + 4 * x / 15 with hu
  have hh : (loop arm t).1 = clamp (3 / 5) (9 / 10) (-bend u v * v) := by
    rw [loop, planeArm_eq_edge h.isArmMap (by linarith) (loopB_lt t), planeChart_apply]
    simp only [halfStages, halfShear, halfScale, planePoint, ← hx]
    simp [hz0, squeeze_eq_self (abs_loopB_le t), tilt_eq_one (by linarith : -2 ≤ x),
      ownScale_eq_circScale hx1, edgeU_eq_middle (by linarith : -8 / 5 ≤ x), rawHeight, ← hu]
    rw [show circScale x * loopB t / (1 + 1) = v by rw [hv]; norm_num, hcv]
    congr 1
    ring
  have hb := abs_bend_mul_le (u := u) hcv
  rw [hh, neg_mul, (clamp_props (by norm_num : (0 : ℝ) ≤ 3 / 5)
    (by norm_num : (3 / 5 : ℝ) < 9 / 10) _).1 (by rw [abs_neg]; linarith), Polar.coreSurface,
    hnorm, e, bend, hcv,
    (clamp_props (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 53 / 100) _).1
      (abs_le.2 ⟨by linarith, by linarith⟩)]
  have hX : (8 / 5 + (u - 13 / 5)) ^ 2 + v ^ 2 = 4 := by linear_combination hc
  rw [hX, show (√4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le]
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

/-- On the loop the coordinate across the band is at most `breadth`. -/
theorem IsPlaneShape.im_sq_le (h : IsPlaneShape arm k m) (t : ℝ) :
    (loop arm t).2.im ^ 2 ≤ breadth ^ 2 := by
  rcases lt_or_ge (loopA t) 0 with h0 | h0
  · obtain ⟨c, hc0, hc1, -, -, e⟩ := h.loop_centre (t := t) (by linarith)
    rw [e]
    show (breadth * (c * loopB t)) ^ 2 ≤ _
    have hB : |c * loopB t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_one₀ hc1 (abs_nonneg _) (abs_loopB_le t)
    nlinarith [(sq_le_one_iff_abs_le_one _).2 hB, sq_nonneg breadth]
  rcases lt_or_ge (loopA t) (79 / 8) with h1 | h1
  · exact (h.loop_front (by linarith) h1 (.inl h0)).2.2.2.1
  · exact (h.loop_far h1).2.2.1

/-! ### At a node -/

/-- Short of the arm the height of the loop at a node is linear, and larger where it is pulled
back from the next arm. -/
theorem nodeLoop_height {t : ℝ} (h : (loop nodeMap t).2.re < reach * (141 / 100)) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 2 ∧ (loop nodeMap t).1 =
      ((loop nodeMap t).2.re / reach + 3 / 2 * ((loop nodeMap t).2.im / breadth) + δ) / 100 ∧
      ((loop nodeMap t).2.re ≤ reach ∧
        3 / 4 * ((loop nodeMap t).2.im / breadth) - (loop nodeMap t).2.re / (2 * reach) < 1 →
          δ = 0) := by
  have hS := isPlaneShape_nodeMap
  have hb0 : breadth ≠ 0 := by norm_num [breadth]
  have hr0 := reach_pos.ne'
  have hsq := squeeze_eq_self (abs_loopB_le t)
  have hone : nodeU 1 = 1 := nodeU_eq_self (by norm_num)
  rcases lt_or_ge (loopA t) (1 / 2) with hc | hc
  · have hx : loopB t - squeeze (loopA t) / 2 < 141 / 100 := by
      simpa [hsq] using profile_along_lt (loopB_sq.1 (by linarith : loopA t ≤ 6))
    rw [loop, planeArm_eq_arm isArmMap_nodeMap (by linarith) (loopB_lt t),
      nodeMap_plane_centre hc (loopB_lt t), hsq]
    set x := loopB t - squeeze (loopA t) / 2
    refine ⟨x - nodeU x, by linarith [nodeU_le hx.le], ?_, ?_, fun ⟨_, hlt⟩ => ?_⟩
    · rcases le_or_gt x 1 with h1 | h1
      · rw [nodeU_eq_self (by linarith)]; norm_num
      · have := strictMono_nodeU h1
        linarith
    · simp only [x]
      field_simp
      ring
    · have e : nodeU x < 1 := by
        simp at hlt
        field_simp at hlt
        linarith
      rw [← hone] at e
      rw [nodeU_eq_self (by linarith [strictMono_nodeU.lt_iff_lt.1 e]), sub_self]
  have hr := reach_bounds.2
  rcases lt_or_ge (loopA t) 4 with h4 | h4
  · rw [loop, planeArm_eq_arm isArmMap_nodeMap (by linarith) (loopB_lt t),
      nodeMap_plane_side (by linarith) (loopB_lt t)] at h ⊢
    have hlt : nodeU (sideAlong (loopA t) (loopB t)) < 141 / 100 :=
      lt_of_mul_lt_mul_left h reach_pos.le
    set x := sideAlong (loopA t) (loopB t) with hx
    have h29 : x < 29 / 20 := by
      by_contra hge
      have := reach_mul_nodeU (not_lt.1 hge)
      nlinarith [reach_bounds.2, not_lt.1 hge]
    have hle : nodeU x ≤ x := by
      rcases le_or_gt x (141 / 100) with h1 | h1
      · exact nodeU_le h1
      · linarith
    refine ⟨x - nodeU x, by linarith, ?_, ?_, fun ⟨hr1, _⟩ => ?_⟩
    · rcases le_or_gt x 1 with h1 | h1
      · rw [nodeU_eq_self (by linarith)]; norm_num
      · have := strictMono_nodeU h1
        linarith
    · simp [hsq]
      rw [hx, sideAlong, hsq]
      field_simp
      ring
    · have e : nodeU x ≤ nodeU 1 := by
        rw [hone]
        exact le_of_mul_le_mul_left (by simpa using hr1) reach_pos
      rw [nodeU_eq_self (by linarith [strictMono_nodeU.le_iff_le.1 e]), sub_self]
  rcases lt_or_ge (loopA t) (79 / 8) with h1 | h1
  · have := (hS.loop_front (by linarith) h1 (.inl (by linarith))).2.2.2.2.2 h4
    nlinarith
  · have := (hS.loop_far h1).2.1
    nlinarith

end Clasper.ModelBridge
