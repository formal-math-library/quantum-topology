/-
The conformal map of the disc onto the right triangle with the corners `0`, `1` and `i`.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.PlaneRegion

/-!
# The conformal right triangle

An explicit map of the closed disc onto the triangle `x ≥ 0`, `y ≥ 0`, `x + y ≤ 1` that sends `-i`,
`i` and `-1` to `0`, `1` and `i` and keeps the orientation makes this triangle a triangular region,
so there is a conformal map with the same corners and sides.

## Main results

* `FloerAnalysis.exists_conformal_rightTriangle`: the conformal map.
-/

open scoped Manifold Real Topology
open Set Metric Filter Complex FloerAnalysis FloerAnalysis.NICE HeegaardFloer
open HeegaardFloer.ModelDisk FloerTheory FloerTheory.FingerTriangle

noncomputable section

namespace FloerAnalysis.RightTriangle

/-- The triangle in the plane. -/
def rightTriangle : Set ℂ := {w | 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re + w.im ≤ 1}

/-- The inside of the triangle. -/
def openRightTriangle : Set ℂ := {w | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}

/-- The map of the disc to the triangle. -/
def triangleChart (z : ℂ) : ℂ := ⟨(1 + share z) / 2 * (1 - level z), level z⟩

/-- The values lie in the triangle, those of the open disc inside. -/
theorem triangleChart_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    triangleChart z ∈ rightTriangle ∧ (‖z‖ < 1 → triangleChart z ∈ openRightTriangle) := by
  obtain ⟨h0, -, h1⟩ := level_mem hz
  obtain ⟨s1, s2⟩ := abs_le.1 (abs_share_le hz)
  refine ⟨⟨mul_nonneg (by linarith) (by linarith), h0, ?_⟩, fun hlt => ?_⟩
  · show (1 + share z) / 2 * (1 - level z) + level z ≤ 1
    nlinarith
  obtain ⟨l0, -, l1, -⟩ := level_mem_ball hlt
  obtain ⟨t1, t2⟩ := abs_lt.1 (abs_share_lt hlt)
  refine ⟨mul_pos (by linarith) (by linarith), l0, ?_⟩
  show (1 + share z) / 2 * (1 - level z) + level z < 1
  nlinarith

/-- The inverse of the map away from the corner `i`. -/
def inverse (w : ℂ) : ℂ :=
  let i := (2 * w.re / (1 - w.im) - 1) * √(1 - w.im ^ 2)
  ⟨√(1 - i ^ 2) - 2 * w.im, i⟩

/-- The inverse is a right inverse away from the corner `i`. -/
theorem triangleChart_inverse {w : ℂ} (hw : w ∈ rightTriangle) (h : w.im < 1) :
    triangleChart (inverse w) = w ∧ ‖inverse w‖ ≤ 1 ∧
      (w ∈ openRightTriangle → ‖inverse w‖ < 1) := by
  obtain ⟨h1, h2, h3⟩ := hw
  set l := w.im with hl
  set s := 2 * w.re / (1 - l) - 1 with hs
  set i := s * √(1 - l ^ 2) with hi
  have hl1 : 0 < 1 - l := by linarith
  have hs1 : s * (1 - l) = 2 * w.re - (1 - l) := by
    rw [hs, sub_mul, one_mul, div_mul_cancel₀ _ hl1.ne']
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - l ^ 2 by nlinarith)
  have hs2 : s ^ 2 ≤ 1 := by
    have : -1 ≤ s ∧ s ≤ 1 := ⟨le_of_mul_le_mul_right (by linarith) hl1,
      le_of_mul_le_mul_right (by linarith) hl1⟩
    nlinarith
  have hi2 : i ^ 2 ≤ 1 - l ^ 2 := by
    rw [hi, mul_pow, hsq]
    exact mul_le_of_le_one_left (by nlinarith) hs2
  have hle : l ≤ √(1 - i ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsi := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - i ^ 2 by nlinarith)
  have hz : inverse w = ⟨√(1 - i ^ 2) - 2 * l, i⟩ := rfl
  have hlev : level (inverse w) = l := by rw [hz, level]; ring
  have hsh : share (inverse w) = s := by
    rw [share, hlev, hz]
    exact mul_div_cancel_right₀ s (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hn : ‖inverse w‖ ^ 2 = 1 - 4 * l * (√(1 - i ^ 2) - l) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    linear_combination hsi
  have hn1 : ‖inverse w‖ ≤ 1 := by
    nlinarith [norm_nonneg (inverse w), mul_nonneg h2 (sub_nonneg.2 hle)]
  clear_value i s
  refine ⟨Complex.ext ?_ ?_, hn1, fun ho => ?_⟩
  · simp only [triangleChart, hlev, hsh]
    linear_combination (1 / 2 : ℝ) * hs1
  · simp only [triangleChart, hlev]
    rfl
  · obtain ⟨o1, o2, o3⟩ := ho
    have hs3 : s ^ 2 < 1 := by
      have : -1 < s ∧ s < 1 := ⟨lt_of_mul_lt_mul_right (by linarith) hl1.le,
        lt_of_mul_lt_mul_right (by linarith) hl1.le⟩
      nlinarith
    have hi3 : i ^ 2 < 1 - l ^ 2 := by
      rw [hi, mul_pow, hsq]
      exact mul_lt_of_lt_one_left (by nlinarith) hs3
    have hlt : l < √(1 - i ^ 2) := (Real.lt_sqrt h2).2 (by linarith)
    refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hn, mul_assoc]
    linarith [mul_pos o2 (sub_pos.2 hlt)]

/-- The corner `i` is the value at `-1`. -/
theorem triangleChart_corners :
    triangleChart (-I) = 0 ∧ triangleChart I = 1 ∧ triangleChart (-1) = I := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [triangleChart, level, share]

/-- The closed disc goes onto the triangle. -/
theorem image_closedBall : triangleChart '' closedBall 0 1 = rightTriangle := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (triangleChart_mem (mem_closedBall_zero_iff.1 hz)).1
  · obtain ⟨h1, h2, h3⟩ := hw
    rcases (show w.im ≤ 1 by linarith).lt_or_eq with h | h
    · exact ⟨inverse w, mem_closedBall_zero_iff.2 (triangleChart_inverse ⟨h1, h2, h3⟩ h).2.1,
        (triangleChart_inverse ⟨h1, h2, h3⟩ h).1⟩
    · exact ⟨-1, by simp, triangleChart_corners.2.2.trans
        (Complex.ext (by simp; linarith) (by simp [h]))⟩

/-- The open disc goes onto the inside. -/
theorem image_ball : triangleChart '' ball 0 1 = openRightTriangle := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact (triangleChart_mem hz.le).2 hz
  · obtain ⟨h1, h2, h3⟩ := hw
    obtain ⟨he, -, hlt⟩ := triangleChart_inverse ⟨h1.le, h2.le, h3.le⟩ (by linarith)
    exact ⟨inverse w, mem_ball_zero_iff.2 (hlt ⟨h1, h2, h3⟩), he⟩

/-- The map is injective on the closed disc. -/
theorem injOn_triangleChart : InjOn triangleChart (closedBall 0 1) := by
  intro z hz w hw h
  have hl : level z = level w := congrArg Complex.im h
  refine injOn_closedBall_planeMap hz hw ?_
  have hr : (1 + share z) / 2 * (1 - level z) = (1 + share w) / 2 * (1 - level w) :=
    congrArg Complex.re h
  rw [← hl] at hr
  have hc : (1 + share z) / 2 * Real.cos (π / 2 * level z) =
      (1 + share w) / 2 * Real.cos (π / 2 * level z) := by
    rcases eq_or_ne (level z) 1 with h1 | h1
    · rw [h1, mul_one, Real.cos_pi_div_two, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ (sub_ne_zero.2 h1.symm) hr]
  exact Complex.ext (by simp only [planeMap, ← hl, hc]) (by simp only [planeMap, hl])

/-- The map is continuous on the closed disc. -/
theorem continuousOn_triangleChart : ContinuousOn triangleChart (closedBall 0 1) := by
  have hp : ContinuousOn (fun z => (1 + share z) / 2 * (1 - level z)) (closedBall 0 1) := by
    intro z hz
    have hl : ContinuousAt (fun w => 1 - level w) z :=
      (continuous_const.sub continuous_level).continuousAt
    rcases (level_mem (mem_closedBall_zero_iff.1 hz)).2.2.lt_or_eq with hlt | heq
    · have hne : √(1 - level z ^ 2) ≠ 0 := by
        have h0 := (level_mem (mem_closedBall_zero_iff.1 hz)).1
        exact (Real.sqrt_pos.2 (by nlinarith)).ne'
      refine (((continuousAt_const.add ?_).div_const 2).mul hl).continuousWithinAt
      exact Complex.continuous_im.continuousAt.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_level.pow 2))).continuousAt hne
    · rw [ContinuousWithinAt, heq, sub_self, mul_zero]
      have hlim := hl.tendsto.mono_left (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))
      rw [heq, sub_self] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' := mem_closedBall_zero_iff.1 hw
      have hs := abs_le.1 (abs_share_le hw')
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (level_mem hw').2.2)]
      exact mul_le_of_le_one_left (sub_nonneg.2 (level_mem hw').2.2)
        (abs_le.2 ⟨by linarith, by linarith⟩)
  have he : triangleChart = fun z => (((1 + share z) / 2 * (1 - level z) : ℝ) : ℂ) +
      (level z : ℂ) * Complex.I := funext fun z => (Complex.re_add_im (triangleChart z)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp_continuousOn hp).add
    ((Complex.continuous_ofReal.comp continuous_level).mul continuous_const).continuousOn

/-- At the centre the map keeps the orientation. -/
theorem hasFDerivAt_triangleChart_zero :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt triangleChart L 0 ∧ 0 < L.det := by
  have h12 : level 0 = 1 / 2 := by simp [level]
  have hre : ContDiffAt ℝ 1 (fun w : ℂ => w.re) 0 := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ 1 (fun w : ℂ => w.im) 0 := Complex.imCLM.contDiff.contDiffAt
  have hl' : ContDiffAt ℝ 1 level 0 :=
    (((contDiffAt_const.sub (him.pow 2)).sqrt (by simp)).sub hre).div_const 2
  have hs' : ContDiffAt ℝ 1 share 0 :=
    him.div ((contDiffAt_const.sub (hl'.pow 2)).sqrt (by rw [h12]; norm_num))
      (by rw [h12]; exact (Real.sqrt_pos.2 (by norm_num)).ne')
  have he : triangleChart = fun z => (((1 + share z) / 2 * (1 - level z) : ℝ) : ℂ) +
      (level z : ℂ) * Complex.I := funext fun z => (Complex.re_add_im (triangleChart z)).symm
  have hd : DifferentiableAt ℝ triangleChart 0 := by
    rw [he]
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp (0 : ℂ)
        (((contDiffAt_const.add hs').div_const 2).mul (contDiffAt_const.sub hl'))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (0 : ℂ) hl').mul
        contDiffAt_const)).differentiableAt one_ne_zero
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  set L := fderiv ℝ triangleChart 0
  have hline : ∀ v : ℂ, HasDerivAt (fun t : ℝ => triangleChart ((t : ℂ) * v)) (L v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v
    have h2 : HasFDerivAt triangleChart L (((0 : ℝ) : ℂ) * v) := by simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h1 : (L 1).im = -(1 / 2) := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline 1)
    refine h.unique (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => (1 - t) / 2) ?_
      (Eventually.of_forall fun t => ?_))
    · exact (((hasDerivAt_id (0 : ℝ)).const_sub 1).div_const 2).congr_deriv (by ring)
    · simp [triangleChart, level]
  have h2 : (L I).im = 0 := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hline I)
    refine h.unique (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ => √(1 - t ^ 2) / 2) ?_
      (Eventually.of_forall fun t => ?_))
    · exact ((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)).div_const 2
        |>.congr_deriv (by simp)
    · simp [triangleChart, level]
  have h3 : 0 < (L I).re := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hline I)
    have hsq : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)
    have hl := hsq.div_const 2
    have hden := ((hl.pow 2).const_sub 1).sqrt (by norm_num)
    have hsh := (hasDerivAt_id (0 : ℝ)).div hden (by norm_num)
    have hre := ((hsh.const_add 1).div_const 2).mul (hl.const_sub 1)
    have heq : (⇑Complex.reCLM ∘ fun t : ℝ => triangleChart ((t : ℂ) * I)) =ᶠ[𝓝 0] _ :=
      Eventually.of_forall fun t => by
        simp only [Function.comp_apply, Complex.reCLM_apply, triangleChart, level, share]
        simp
        rfl
    have hval := h.unique (hre.congr_of_eventuallyEq heq)
    simp only [Complex.reCLM_apply] at hval
    rw [hval]
    have hq : 0 < √(1 - ((2 : ℝ) ^ 2)⁻¹) := Real.sqrt_pos.2 (by norm_num)
    simp
    positivity
  rw [clm_det]
  simp [clmHol, clmAnti, Complex.normSq_apply, h1, h2]
  nlinarith

/-- The inside is open and contains every interior point of the triangle. -/
theorem openRightTriangle_spec :
    IsOpen openRightTriangle ∧ interior rightTriangle ⊆ openRightTriangle := by
  have hr := Complex.continuous_re
  have hi := Complex.continuous_im
  refine ⟨(isOpen_lt continuous_const hr).inter ((isOpen_lt continuous_const hi).inter
    (isOpen_lt (hr.add hi) continuous_const)), fun w hw => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  have hd : ∀ d : ℂ, ‖d‖ = ε / 2 → w + d ∈ rightTriangle := fun d hd => hb <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hd]
    linarith
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by simp [abs_of_pos hε]
  have a1 := hd _ hn
  have a2 := hd _ ((norm_neg _).trans hn)
  have a3 := hd (-(((ε / 2 : ℝ) : ℂ) * I)) (by
    rw [norm_neg, norm_mul, hn, Complex.norm_I, mul_one])
  simp only [rightTriangle, mem_ofPred_eq, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, sub_zero, neg_zero] at a1 a2 a3
  exact ⟨by linarith [a2.1], by linarith [a3.2.1], by linarith [a1.2.2]⟩

/-- The half chord of a point of the disc. -/
theorem sq_add_sq_of_sqrt_eq {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (h : √(1 - z.im ^ 2) = r)
    (hr : r ^ 2 = z.re ^ 2) : ‖z‖ = 1 := by
  have hi : 0 ≤ 1 - z.im ^ 2 := by
    nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im, norm_nonneg z]
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  have := Real.sq_sqrt hi
  rw [h] at this
  nlinarith [norm_nonneg z]

/-- Only the right half of the circle goes to the lower side. -/
theorem of_im_triangleChart {z : ℂ} (hz : ‖z‖ ≤ 1) (h : (triangleChart z).im = 0) :
    ‖z‖ = 1 ∧ 0 ≤ z.re := by
  have hl : level z = 0 := h
  have hre : √(1 - z.im ^ 2) = z.re := by
    have : level z = (√(1 - z.im ^ 2) - z.re) / 2 := rfl
    linarith
  exact ⟨sq_add_sq_of_sqrt_eq hz hre rfl, hre ▸ Real.sqrt_nonneg _⟩

/-- Only the left half of the circle goes to the other sides. -/
theorem of_left_triangleChart {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : (triangleChart z).re = 0 ∨ (triangleChart z).re + (triangleChart z).im = 1) :
    ‖z‖ = 1 ∧ z.re ≤ 0 := by
  obtain ⟨h0, h0', h1⟩ := level_mem hz
  have key : level z = 1 ∨ z.im ^ 2 = 1 - level z ^ 2 := by
    rcases h1.lt_or_eq with hlt | heq
    · have hq : 0 < 1 - level z ^ 2 := by nlinarith
      have hs : share z ^ 2 = 1 := by
        rcases h with h | h <;> simp only [triangleChart] at h <;>
          [rw [show share z = -1 by nlinarith]; rw [show share z = 1 by nlinarith]] <;> norm_num
      rw [share, div_pow, Real.sq_sqrt hq.le, div_eq_one_iff_eq hq.ne'] at hs
      exact Or.inr hs
    · exact Or.inl heq
  have hsq : √(1 - z.im ^ 2) = level z := by
    rcases key with h | h
    · exact le_antisymm (by rw [h]; exact Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.im])) h0'
    · rw [h, show 1 - (1 - level z ^ 2) = level z ^ 2 by ring, Real.sqrt_sq h0]
  have hre : z.re = -level z := by
    have : level z = (√(1 - z.im ^ 2) - z.re) / 2 := rfl
    linarith
  exact ⟨sq_add_sq_of_sqrt_eq hz hsq (by rw [hre, neg_sq]), by linarith⟩

/-- The sides: the values on the three arcs of the circle. -/
theorem triangleChart_sides {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (triangleChart z).im = 0) ∧
    (z.re ≤ 0 → 0 ≤ z.im → (triangleChart z).re + (triangleChart z).im = 1) ∧
    (z.re ≤ 0 → z.im ≤ 0 → (triangleChart z).re = 0) := by
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at hn
  refine ⟨fun hre => ?_, fun hre him => ?_, fun hre him => ?_⟩
  · show level z = 0
    rw [level, show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre, sub_self, zero_div]
  · obtain ⟨hl, hs⟩ := level_left hz hre
    show (1 + share z) / 2 * (1 - level z) + level z = 1
    rcases him.lt_or_eq with hlt | heq
    · rw [show share z = 1 by
        rw [share, hs, Real.sqrt_sq_eq_abs, abs_of_pos hlt, div_self hlt.ne']]
      ring
    · rw [show level z = 1 by rw [hl]; rw [← heq] at hn; nlinarith]
      ring
  · obtain ⟨hl, hs⟩ := level_left hz hre
    show (1 + share z) / 2 * (1 - level z) = 0
    rcases him.lt_or_eq with hlt | heq
    · rw [show share z = -1 by
        rw [share, hs, Real.sqrt_sq_eq_abs, abs_of_neg hlt, div_neg, div_self hlt.ne]]
      ring
    · rw [show level z = 1 by rw [hl]; rw [heq] at hn; nlinarith]
      ring

/-- **The conformal right triangle**: a map of the closed disc, holomorphic inside, that sends `-i`,
`i` and `-1` to `0`, `1` and `i` and the arcs between them to the lines through these corners. -/
theorem exists_conformal_rightTriangle :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ (closedBall 0 1) ∧ DifferentiableOn ℂ Ψ (ball 0 1) ∧
      Ψ (-I) = 0 ∧ Ψ I = 1 ∧ Ψ (-1) = I ∧ ∀ z : ℂ, ‖z‖ = 1 → (0 ≤ z.re → (Ψ z).im = 0) ∧
        (z.re ≤ 0 → 0 ≤ z.im → (Ψ z).re + (Ψ z).im = 1) ∧
        (z.re ≤ 0 → z.im ≤ 0 → (Ψ z).re = 0) := by
  obtain ⟨ho, hint⟩ := openRightTriangle_spec
  obtain ⟨L, hL, hdet⟩ := hasFDerivAt_triangleChart_zero
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_plane
    continuousOn_triangleChart injOn_triangleChart (image_ball ▸ ho)
    (by rw [image_closedBall, image_ball]; exact hint) hL hdet
    (A := {w | w.im = 0}) (B := {w | w.re = 0 ∨ w.re + w.im = 1})
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := of_im_triangleChart (mem_closedBall_zero_iff.1 hz) h
      exact mem_image_of_mem _ ((mem_halfArc h1).1 h2))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := of_left_triangleChart (mem_closedBall_zero_iff.1 hz) h
      exact mem_image_of_mem _ ((mem_halfArc h1).2 h2))
  obtain ⟨c0, c1, c2⟩ := triangleChart_corners
  have hpt : ∀ {a b : ℝ} {u : ℂ}, u ∈ triangleChart '' arc a b →
      ∃ t ∈ Icc a b, u = triangleChart (circlePoint t) := by
    rintro a b _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  have hq : ∀ t : ℝ, (circlePoint t).re = Real.cos t ∧ (circlePoint t).im = Real.sin t := fun t =>
    ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩
  have hπ := Real.pi_pos
  refine ⟨Ψ, hR.inv_continuousOn, fun z hz => ((mdifferentiableAt_iff_differentiableAt.1
    (hR.inv_mdifferentiable z hz))).differentiableWithinAt, v0.trans c0, v1.trans c1, v2.trans c2,
    fun z hz => ⟨fun hre => ?_, fun hre him => ?_, fun hre him => ?_⟩⟩
  · obtain ⟨t, ht, e⟩ := hpt (s0 z hz hre)
    rw [e]
    exact (triangleChart_sides (norm_circlePoint t)).1 (by
      rw [(hq t).1]; exact Real.cos_nonneg_of_mem_Icc ht)
  · obtain ⟨t, ht, e⟩ := hpt (s1 z hz hre him)
    rw [e]
    refine (triangleChart_sides (norm_circlePoint t)).2.1 ?_ ?_
    · rw [(hq t).1]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
    · rw [(hq t).2]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
  · obtain ⟨t, ht, e⟩ := hpt (s2 z hz hre him)
    rw [e]
    refine (triangleChart_sides (norm_circlePoint t)).2.2 ?_ ?_
    · rw [(hq t).1]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
    · rw [(hq t).2, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])

end FloerAnalysis.RightTriangle

end
