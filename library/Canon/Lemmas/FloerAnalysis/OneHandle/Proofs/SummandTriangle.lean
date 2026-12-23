/-
The triangle in the torus summand of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion
import Canon.Lemmas.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangleIndex
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Mathlib.Analysis.Calculus.DSlope

/-!
# The triangle of the summand

In the plane the axis, the graph of the height of the lenses and the upright line over `π / 2`
bound a triangle with the corners `0`, `π / 2` and `π / 2 + i`.  It is a triangular region.  A
holomorphic map of the disc with the first corner at the origin and the three sides on the axis,
a translate of the upright line by a multiple of `2π` and the graph has its values in the
triangle: it cannot leave the lens over `[0, π]`, and it winds zero times about the points of the
lens beyond the upright line.  So on the torus exactly one holomorphic triangle between the lower
circle, the upper circle and the meridian over `π / 2` has the top as a corner (Ozsváth and Szabó,
holomorphic triangles and invariants for smooth four-manifolds, section 4.3).

## Main definitions

* `FloerAnalysis.OneHandle.handleMeridian`, `upperCorner`, `lowerCorner`: the third circle and
  its crossings with the other two.
* `FloerAnalysis.OneHandle.handleWedge`: the triangle in the plane.

## Main results

* `FloerAnalysis.OneHandle.exists_handleWedge_region`: it is a triangular region.
* `FloerAnalysis.OneHandle.mapsTo_handleWedge`: the holomorphic triangles of the plane.
* `FloerAnalysis.OneHandle.exists_handleTriangle`: the one triangle on the torus.
* `FloerAnalysis.OneHandle.exists_bandTriangle`, `isStraightTriangle_band`: triangles of the
  torus in the band as triangles of the model.
* `FloerAnalysis.OneHandle.exists_summandTriangle`: the triangle in the band of the model.
-/

open Set Metric Complex Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

/-! ### The region in the plane -/

/-- Every point of the standard triangle is the image of a point of the closed disc. -/
theorem exists_triangleCoord_eq {p q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ p) (h2 : p ≤ 1) :
    ∃ z ∈ closedBall (0 : ℂ) 1, HS.triangleCoord z = (p, q) := by
  set v : ℝ := 2 * q - p with hv
  have hvp : |v| ≤ p := abs_le.2 ⟨by linarith, by linarith⟩
  set k := √((1 - |v|) / (1 + |v|)) with hk
  have hpos : 0 < 1 + |v| := by linarith [abs_nonneg v]
  rcases eq_or_lt_of_le (hvp.trans h2) with h | h
  · refine ⟨(v : ℂ) * I, by simp [h], ?_⟩
    simp only [HS.triangleCoord, HS.discDepth, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    refine Prod.ext ?_ ?_ <;> simp [h] <;> linarith [hvp]
  · have hk0 : 0 < k := Real.sqrt_pos.2 (div_pos (by linarith) hpos)
    have hk2 : k ^ 2 * (1 + |v|) = 1 - |v| := by
      rw [hk, Real.sq_sqrt (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
    set r : ℝ := (2 * p - 1 - |v|) / k with hr
    have hrk : r * k = 2 * p - 1 - |v| := div_mul_cancel₀ _ hk0.ne'
    have habs : |r * k| ≤ 1 - |v| := by
      rw [hrk, abs_le]
      constructor <;> linarith
    have hn : r ^ 2 + v ^ 2 ≤ 1 := by
      have h3 : (r * k) ^ 2 ≤ (1 - |v|) ^ 2 := sq_le_sq.2 (habs.trans (le_abs_self _))
      have h4 : r ^ 2 * (1 - |v|) ≤ (1 + |v|) * (1 - |v|) * (1 - |v|) := by
        nlinarith
      have h5 := le_of_mul_le_mul_right h4 (by linarith)
      nlinarith [sq_abs v]
    refine ⟨(r : ℂ) + (v : ℂ) * I, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      simpa [sq] using hn
    · simp only [HS.triangleCoord, HS.discDepth, add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
      rw [← hk, hrk]
      exact Prod.ext (by ring) (by rw [hv]; ring)

/-- The triangle under the first half of the first lens. -/
def handleWedge : Set ℂ :=
  {w | w.re ∈ Icc 0 (π / 2) ∧ w.im ∈ Icc 0 (lensHeight w.re)}

/-- The two left sides of the triangle: the upright line and the graph. -/
def wedgeSides : Set ℂ := {w | w.re = π / 2 ∨ w.im = lensHeight w.re}

/-- The height over the angle, one at zero. -/
def heightSlope : ℝ → ℝ := dslope lensHeight 0

/-- The height is the angle times the slope. -/
theorem mul_heightSlope (x : ℝ) : x * heightSlope x = lensHeight x := by
  have h := sub_smul_dslope lensHeight 0 x
  rwa [sub_zero, lensHeight_eq_zero_iff.2 Real.sin_zero, sub_zero, smul_eq_mul] at h

/-- The height is positive inside the first lens. -/
theorem lensHeight_pos {x : ℝ} (h0 : 0 < x) (hπ : x < π) : 0 < lensHeight x :=
  profile_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ)

/-- The slope is positive over the triangle. -/
theorem heightSlope_pos {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 0 < heightSlope x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · rw [heightSlope, dslope_same]
    have h := deriv_lensHeight_int_mul_pi 0
    rw [Int.cast_zero, zero_mul, zpow_zero] at h
    rw [h]
    exact one_pos
  · have h := lensHeight_pos h0 (by linarith [hx.2, Real.pi_pos])
    rw [← mul_heightSlope x] at h
    exact (mul_pos_iff_of_pos_left h0).1 h

/-- The slope is continuous, and differentiable away from zero. -/
theorem continuous_heightSlope :
    Continuous heightSlope ∧ ∀ x : ℝ, x ≠ 0 → DifferentiableAt ℝ heightSlope x := by
  have hd : Differentiable ℝ lensHeight := contDiff_lensHeight.differentiable (by simp)
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.2 (hd 0)
    · exact (continuousAt_dslope_of_ne hx).2 (hd x).continuousAt
  · exact (differentiableAt_dslope_of_ne hx).2 (hd x)

/-- The closed disc as the triangle, by the angle and the height over the slope. -/
def wedgeParam (z : ℂ) : ℂ :=
  (((π / 2) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2) : ℝ) : ℂ) +
    ((heightSlope ((π / 2) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2)) *
      ((π / 2) * (1 - (HS.triangleCoord z).1)) : ℝ) : ℂ) * I

/-- The two coordinates of the parametrisation. -/
theorem wedgeParam_re_im (z : ℂ) :
    (wedgeParam z).re = (π / 2) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2) ∧
      (wedgeParam z).im = heightSlope (wedgeParam z).re *
        ((π / 2) * (1 - (HS.triangleCoord z).1)) := by
  simp [wedgeParam]

/-- The parametrisation is onto the triangle's range of angles. -/
theorem wedgeParam_re_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (wedgeParam z).re ∈ Icc 0 (π / 2) := by
  obtain ⟨h0, h1, h2⟩ := HS.triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  rw [(wedgeParam_re_im z).1]
  constructor <;> nlinarith [Real.pi_pos]

/-- The parametrisation has values in the triangle. -/
theorem wedgeParam_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : wedgeParam z ∈ handleWedge := by
  obtain ⟨hre, him⟩ := wedgeParam_re_im z
  obtain ⟨h0, h1, h2⟩ := HS.triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  have hX := wedgeParam_re_mem hz
  have hs := heightSlope_pos hX
  refine ⟨hX, ?_⟩
  rw [him]
  refine ⟨mul_nonneg hs.le (mul_nonneg (by positivity) (by linarith)), ?_⟩
  rw [← mul_heightSlope, mul_comm _ (heightSlope _), hre]
  rw [← hre]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  rw [hre]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The parametrisation is injective on the closed disc. -/
theorem injOn_wedgeParam : InjOn wedgeParam (closedBall 0 1) := by
  intro z hz w hw h
  refine HS.injOn_triangleCoord hz hw ?_
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [(wedgeParam_re_im z).2, (wedgeParam_re_im w).2, ← hre] at him
  rw [(wedgeParam_re_im z).1, (wedgeParam_re_im w).1] at hre
  have hp := mul_left_cancel₀ (show (π / 2 : ℝ) ≠ 0 by positivity)
    (mul_left_cancel₀ (heightSlope_pos (wedgeParam_re_mem hz)).ne' him)
  have hq := mul_left_cancel₀ (show (π / 2 : ℝ) ≠ 0 by positivity) hre
  exact Prod.ext (by linarith) (by linarith)

/-- **The triangle in the plane is a triangular region**, holomorphically the disc with the
corners at `-i`, `-1` and `i`. -/
theorem exists_handleWedge_region : ∃ (Φ Ψ : ℂ → ℂ) (K : Set ℂ), K ⊆ handleWedge ∧
    handleWedge ⊆ K ∧ IsTriangleRegion K {w | w.im = 0} wedgeSides Φ Ψ ∧
    Ψ (-I) = 0 ∧ Ψ (-1) = (π / 2 : ℝ) + I ∧ Ψ I = ((π / 2 : ℝ) : ℂ) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Ψ z).im = 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (Ψ z).re = π / 2) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (Ψ z).im = lensHeight (Ψ z).re := by
  obtain ⟨hsc, hsd⟩ := continuous_heightSlope
  have hec : Continuous wedgeParam := by
    have hX : Continuous fun z => (π / 2) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2) :=
      continuous_const.mul ((continuous_const.sub HS.continuous_triangleCoord.fst).add
        HS.continuous_triangleCoord.snd)
    exact (continuous_ofReal.comp hX).add ((continuous_ofReal.comp ((hsc.comp hX).mul
      (continuous_const.mul (continuous_const.sub HS.continuous_triangleCoord.fst)))).mul
        continuous_const)
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec.continuousOn injOn_wedgeParam
  obtain ⟨Lt, hLt, hdt, ha, hat⟩ := HS.exists_hasFDerivAt_triangleCoord
  have hX : HasFDerivAt
      (fun z => (π / 2) * (1 - (HS.triangleCoord z).1 + (HS.triangleCoord z).2))
      ((π / 2) • (-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lt +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Lt)) (I / 2) :=
    ((hLt.fst.const_sub 1).add hLt.snd).const_mul (π / 2)
  have hT : HasFDerivAt (fun z => (π / 2) * (1 - (HS.triangleCoord z).1))
      ((π / 2) • -(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lt) (I / 2) :=
    (hLt.fst.const_sub 1).const_mul (π / 2)
  set x₀ : ℝ := π / 2 * (7 / 8) with hx₀
  have hx0 : π / 2 * (1 - (HS.triangleCoord (I / 2)).1 + (HS.triangleCoord (I / 2)).2) = x₀ := by
    rw [hat, hx₀]
    norm_num
  have hS := (HasDerivAt.comp_hasFDerivAt (I / 2)
    (hx0 ▸ (hsd x₀ (by positivity)).hasDerivAt) hX).mul hT
  have hL : HasFDerivAt wedgeParam _ (I / 2) := (Complex.ofRealCLM.hasFDerivAt.comp (I / 2) hX).add
    ((Complex.ofRealCLM.hasFDerivAt.comp (I / 2) hS).mul_const I)
  have hpos : 0 < signedArea
      (fderiv ℝ wedgeParam (I / 2) 1) (fderiv ℝ wedgeParam (I / 2) I) := by
    rw [hL.fderiv]
    have hs := heightSlope_pos (x := x₀)
      ⟨by positivity, by rw [hx₀]; nlinarith [Real.pi_pos]⟩
    have e := mul_pos (mul_pos (sq_pos_of_pos (show (0 : ℝ) < π / 2 by positivity)) hs) hdt
    simp [signedArea, hx0]
    nlinarith
  have hchart : chartAt ℂ (wedgeParam (I / 2)) ∘ wedgeParam = wedgeParam := by
    funext z
    simp [chartAt_self_eq]
  have hπ := Real.pi_pos
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((wedgeParam z).im = 0 → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧
      ((wedgeParam z).re = π / 2 → ‖z‖ = 1 ∧ z.re ≤ 0) ∧
      ((wedgeParam z).im = lensHeight (wedgeParam z).re → ‖z‖ = 1 ∧ z.re ≤ 0) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    obtain ⟨hre, him⟩ := wedgeParam_re_im z
    have hs := (heightSlope_pos (wedgeParam_re_mem hz)).ne'
    refine ⟨fun h => HS.eq_of_triangleCoord_fst hz' ?_, fun h => ?_, fun h => ?_⟩
    · rw [him] at h
      have := ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hs)).resolve_left (by positivity))
      linarith
    · obtain ⟨h1, h2, -⟩ := HS.eq_of_triangleCoord_diag hz' (by
        rw [hre] at h
        nlinarith)
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := HS.eq_of_triangleCoord_snd hz' (by
        rw [him, ← mul_heightSlope, mul_comm _ (heightSlope _)] at h
        have h' := mul_left_cancel₀ hs h
        rw [hre] at h'
        nlinarith)
      exact ⟨h1, h2⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive
    (A := {w : ℂ | w.im = 0}) (B := wedgeSides) hec.continuousOn injOn_wedgeParam ho hne ha
    (by rw [hchart]; exact hL.differentiableAt.hasFDerivAt) hpos (θ₁ := π / 2) (θ₂ := π)
    (by linarith) (by linarith) (by linarith)
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
      obtain ⟨h1, h2⟩ := (hval z hz).1 hzA
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonneg h1 h2))
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
      obtain ⟨h1, h2⟩ := hzB.elim (hval z hz).2.1 (hval z hz).2.2
      exact mem_image_of_mem _ (HS.mem_arc_of_re_nonpos h1 h2))
  refine ⟨Φ, Ψ, _, image_subset_iff.2 fun z hz => wedgeParam_mem hz, ?_, hR, ?_, ?_, ?_,
    fun z hz hre => ?_, fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · -- every point of the triangle is a value
    intro w hw
    obtain ⟨⟨hw0, hw1⟩, hw2, hw3⟩ := hw
    have hs := heightSlope_pos ⟨hw0, hw1⟩
    have ht : w.im / heightSlope w.re ≤ w.re := by
      rw [div_le_iff₀ hs, mul_heightSlope]
      exact hw3
    obtain ⟨z, hz, he⟩ : ∃ z ∈ closedBall (0 : ℂ) 1, HS.triangleCoord z =
        (1 - w.im / heightSlope w.re / (π / 2),
          (w.re - w.im / heightSlope w.re) / (π / 2)) := by
      obtain ⟨hp, hq⟩ :
          0 ≤ (w.re - w.im / heightSlope w.re) / (π / 2) ∧
          (w.re - w.im / heightSlope w.re) / (π / 2) ≤ 1 - w.im / heightSlope w.re / (π / 2) :=
        ⟨div_nonneg (by linarith) (by positivity), by
          rw [sub_div]
          linarith [(div_le_one (by positivity : (0 : ℝ) < π / 2)).2 hw1]⟩
      exact exists_triangleCoord_eq hp hq
        (by linarith [div_nonneg (div_nonneg hw2 hs.le) (by positivity : (0 : ℝ) ≤ π / 2)])
    refine ⟨z, hz, ?_⟩
    obtain ⟨hre, him⟩ := wedgeParam_re_im z
    rw [he] at hre him
    have hX' : (wedgeParam z).re = w.re := by
      rw [hre]
      field_simp
      ring
    refine Complex.ext hX' ?_
    rw [him, hX']
    field_simp
    ring
  · rw [v0]
    simp [wedgeParam, HS.triangleCoord_corners.1]
  · rw [v2, show NICE.circlePoint π = -1 by simp [NICE.circlePoint, exp_pi_mul_I]]
    have h := mul_heightSlope (π / 2)
    rw [lensHeight_of_sin_eq_one Real.sin_pi_div_two] at h
    simp [wedgeParam, HS.triangleCoord_corners.2.2]
    rw [mul_comm] at h
    have h' : ((heightSlope (π / 2) * (π / 2) : ℝ) : ℂ) = 1 := by rw [h, Complex.ofReal_one]
    push_cast at h'
    exact h'
  · rw [v1, show NICE.circlePoint (π / 2) = I by
      simp [NICE.circlePoint, exp_pi_div_two_mul_I]]
    simp [wedgeParam, HS.triangleCoord_corners.2.1]
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s0 z hz hre
    rw [← e', (wedgeParam_re_im _).2, HS.triangleCoord_fst_of_re_nonneg (NICE.norm_circlePoint t)
      (by rw [(HS.circlePoint_re_im t).1]; exact Real.cos_nonneg_of_mem_Icc ht)]
    ring
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s1 z hz hre him
    rw [← e', (wedgeParam_re_im _).1, HS.triangleCoord_diag_of_im_nonneg (NICE.norm_circlePoint t)
      (by rw [(HS.circlePoint_re_im t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by rw [(HS.circlePoint_re_im t).2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)]
    ring
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s2 z hz hre him
    have h0 := HS.triangleCoord_snd_of_im_nonpos (NICE.norm_circlePoint t)
      (by rw [(HS.circlePoint_re_im t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by rw [(HS.circlePoint_re_im t).2, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
    rw [← e', ← mul_heightSlope, (wedgeParam_re_im _).2, (wedgeParam_re_im _).1, h0]
    ring

/-! ### The holomorphic triangles of the plane -/

/-- A continuous argument along the upright line and the graph seen from a point under the graph
and off the line. -/
def lowArg (p w : ℂ) : ℝ := Complex.arg (-I * (w - p)) + π / 2

/-- Off the downward ray from the point it is a continuous argument. -/
theorem lowArg_facts {p w : ℂ} (h : w.re ≠ p.re ∨ p.im < w.im) :
    ContinuousAt (lowArg p) w ∧ Complex.exp (lowArg p w * I) = (w - p) / ‖w - p‖ := by
  have hs : -I * (w - p) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases h with h | h
    · right; simpa [sub_eq_zero] using h.symm
    · left; simpa using h
  have hc : Continuous fun u : ℂ => -I * (u - p) := by fun_prop
  refine ⟨(ContinuousAt.comp (f := fun u : ℂ => -I * (u - p)) (Complex.continuousAt_arg hs)
    hc.continuousAt).add continuousAt_const, ?_⟩
  rw [lowArg]
  push_cast
  rw [add_mul, Complex.exp_add, exp_arg_mul_I (slitPlane_ne_zero hs),
    Complex.exp_pi_div_two_mul_I, norm_mul, norm_neg, norm_I, one_mul, div_mul_eq_mul_div]
  congr 1
  linear_combination (-(w - p)) * I_mul_I

/-- On the axis to the left of a point above it this argument exceeds that along the axis by one
turn. -/
theorem lowArg_sub_graphArg {p : ℂ} (hp : 0 < p.im) {w : ℂ} (hw : w.im = 0) (hlt : w.re < p.re) :
    lowArg p w - graphArg (fun _ => 0) p w.re = 2 * π := by
  have hR : graphSide (fun _ => 0) p = -1 := if_neg (not_lt.2 hp.le)
  have e : -(((-1 : ℝ) : ℂ) * I) * graphVec (fun _ => 0) p w.re = I * (w - p) := by
    apply Complex.ext <;> simp [graphVec, hw]
  rw [lowArg, graphArg, hR, e,
    show -I * (w - p) = -(I * (w - p)) by ring, arg_neg_eq_arg_add_pi_of_im_neg (by simp [hlt])]
  ring

/-- A set of reals that is connected contains what is strictly between two limits of it. -/
theorem mem_of_mem_closure {R : Set ℝ} (hR : IsPreconnected R) {a b x : ℝ} (ha : a ∈ closure R)
    (hb : b ∈ closure R) (hax : a < x) (hxb : x < b) : x ∈ R := by
  obtain ⟨r₁, h1, h1'⟩ := mem_closure_iff.1 ha (Iio x) isOpen_Iio hax
  obtain ⟨r₂, h2, h2'⟩ := mem_closure_iff.1 hb (Ioi x) isOpen_Ioi hxb
  exact hR.Icc_subset h1' h2' ⟨(mem_Iio.1 h1).le, (mem_Ioi.1 h2).le⟩

/-- The values of a holomorphic triangle between the axis, the graph and an upright line are
between the axis and the graph. -/
theorem strict_between_of_mem_image {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1))
    (hd : DifferentiableOn ℂ F (ball 0 1)) (ho : IsOpen (F '' ball 0 1)) {c : ℝ}
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).re = c ∨ (F z).im = lensHeight (F z).re)
    {w : ℂ} (hw : w ∈ F '' ball 0 1) :
    min 0 (lensHeight w.re) < w.im ∧ w.im < max 0 (lensHeight w.re) := by
  set A : Set ℂ := {u | u.im = 0 ∨ u.re = c ∨ u.im = lensHeight u.re}
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → F z ∈ A := fun z hz => by
    rcases le_total 0 z.re with h | h
    · exact Or.inl (hA z hz h)
    · exact Or.inr (hB z hz h)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  -- off the upright line the rays beyond the two curves miss the values
  have hray : ∀ (σ : ℝ), |σ| = 1 → ∀ u ∈ F '' ball 0 1, u.re ≠ c →
      ¬ (max 0 (σ * lensHeight u.re) < σ * u.im) := by
    intro σ hσ u hu hne hlt
    set m := max 0 (σ * lensHeight u.re)
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    set C : Set ℂ := (fun t : ℝ => (u.re : ℂ) + ((σ * t : ℝ) : ℂ) * I) '' Ioi m
    have hCA : Disjoint C A := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h
      simp only [A, mem_ofPred_eq, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at h
      have h0 : 0 < t := (le_max_left _ _).trans_lt ht
      rcases h with h | h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · simp [h'] at hσ
        · linarith
      · exact hne h
      · have : t = σ * lensHeight u.re := by rw [← h, ← mul_assoc, hσ2, one_mul]
        linarith [le_max_right 0 (σ * lensHeight u.re), mem_Ioi.1 ht]
    refine Set.disjoint_left.1 (QuarterDisc.disjoint_image_of_escape hc hd hbd
      (isPreconnected_Ioi.image _ (by fun_prop)) hCA ?_)
      ⟨σ * u.im, hlt, ?_⟩ (image_mono ball_subset_closedBall hu)
    · refine ⟨_, mem_image_of_mem _ (mem_Ioi.2 ((lt_add_one m).trans_le
        (le_max_left (m + 1) (|M| + 1)))), ?_⟩
      rintro ⟨z, hz, he⟩
      have h1 := (abs_im_le_norm _).trans (hM z hz)
      rw [he] at h1
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero, abs_mul, hσ, one_mul] at h1
      linarith [le_max_right (m + 1) (|M| + 1), le_abs_self (max (m + 1) (|M| + 1)), le_abs_self M]
    · apply Complex.ext <;> simp [← mul_assoc, hσ2]
  -- no value lies on one of the two curves or beyond
  have hkey : ∀ σ : ℝ, |σ| = 1 → σ * w.im < max 0 (σ * lensHeight w.re) := by
    intro σ hσ
    by_contra hle
    push Not at hle
    set V := F '' ball 0 1 ∩ {u : ℂ | max 0 (σ * lensHeight u.re) < σ * u.im} with hV
    have hVo : IsOpen V := ho.inter (isOpen_lt
      (continuous_const.max (continuous_const.mul (contDiff_lensHeight.continuous.comp
        continuous_re))) (continuous_const.mul continuous_im))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho w hw
    have hσ0 : 0 < σ * σ := by rw [← abs_mul_abs_self, hσ]; norm_num
    have hVn : V.Nonempty := ⟨w + ((σ * (r / 2) : ℝ) : ℂ) * I, hball (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (half_pos hr)]
      linarith), by
      simp only [mem_ofPred_eq, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, mul_add, ← mul_assoc]
      nlinarith⟩
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ V, u.re ≠ c := by
      by_contra! hall
      have h1 : V ⊆ interior (Complex.re ⁻¹' {c}) := interior_maximal hall hVo
      rw [Complex.interior_preimage_re, interior_singleton, preimage_empty] at h1
      exact (hVn.mono h1).ne_empty rfl
    exact hray σ hσ u hu.1 hne hu.2
  have h1 := hkey 1 (by simp)
  have h2 := hkey (-1) (by simp)
  simp only [one_mul, neg_mul] at h1 h2
  refine ⟨?_, h1⟩
  rcases le_total 0 (lensHeight w.re) with h | h
  · rw [max_eq_left (by linarith)] at h2
    rw [min_eq_left h]
    linarith
  · rw [max_eq_right (by linarith)] at h2
    rw [min_eq_right h]
    linarith

/-- **The holomorphic triangles of the plane**: with the first corner at the origin they have
their values in the triangle. -/
theorem mapsTo_handleWedge {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall 0 1))
    (hd : DifferentiableOn ℂ F (ball 0 1)) (h0 : F (-I) = 0) {n : ℤ}
    (hI : (F I).re = π / 2 + n * (2 * π))
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
      (F z).re = π / 2 + n * (2 * π) ∨ (F z).im = lensHeight (F z).re) :
    n = 0 ∧ MapsTo F (closedBall 0 1) handleWedge := by
  have hπ := Real.pi_pos
  have hmI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hpI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hre0 : (F (-I)).re = 0 := by simp [h0]
  have ho : IsOpen (F '' ball 0 1) := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have h := EqOn.of_subset_closure (g := fun _ => w) hw hc continuousOn_const
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
      rw [show F (-I) = w from h hmI, ← show F I = w from h hpI, hI] at hre0
      have h2 : (4 * n + 1 : ℤ) = 0 := by
        have h3 : π / 2 * ((4 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast (mul_eq_zero.1 h3).resolve_left (by positivity)
      omega
    · exact ho _ Subset.rfl isOpen_ball
  have hbetween := fun w hw => strict_between_of_mem_image hc hd ho hA hB (w := w) hw
  set R : Set ℝ := Complex.re '' (F '' ball 0 1) with hR
  have hRc : IsPreconnected R := (((convex_ball (0 : ℂ) 1).isPreconnected.image _
    (hc.mono ball_subset_closedBall)).image _ continuous_re.continuousOn)
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, (F z).re ∈ closure R := fun z hz => by
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hc hz
    exact image_closure_subset_closure_image continuous_re
      (mem_image_of_mem _ (hc.image_closure (mem_image_of_mem F hz)))
  have hsin : ∀ x ∈ R, Real.sin x ≠ 0 := by
    rintro x ⟨w, hw, rfl⟩ h
    obtain ⟨h1, h2⟩ := hbetween w hw
    rw [lensHeight_eq_zero_iff.2 h] at h1 h2
    simp at h1 h2
    linarith
  have hz : 0 ∈ closure R := hre0 ▸ hcl _ hmI
  have hI' := hI ▸ hcl _ hpI
  have hn : n = 0 := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      exact absurd (by simp)
        (hsin (-π) (mem_of_mem_closure hRc hI' hz (by nlinarith) (by linarith)))
    · exact hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact absurd Real.sin_pi
        (hsin π (mem_of_mem_closure hRc hz hI' hπ (by nlinarith)))
  subst hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hI hI' hB
  refine ⟨rfl, ?_⟩
  have hin : F '' ball 0 1 ⊆ handleWedge := by
    intro p hp
    have hpR : p.re ∈ R := mem_image_of_mem _ hp
    obtain ⟨hp0, hpπ⟩ : 0 < p.re ∧ p.re < π := by
      constructor
      · by_contra! hle
        rcases eq_or_lt_of_le hle with h | h
        · exact hsin _ hpR (by rw [h]; exact Real.sin_zero)
        · exact hsin _ (mem_of_mem_closure hRc (subset_closure hpR) hI' h (by linarith))
            Real.sin_zero
      · by_contra! hle
        rcases eq_or_lt_of_le hle with h | h
        · exact hsin _ hpR (by rw [← h]; exact Real.sin_pi)
        · exact hsin _ (mem_of_mem_closure hRc hI' (subset_closure hpR) (by linarith) h)
            Real.sin_pi
    obtain ⟨hlo, hhi⟩ := hbetween p hp
    have hh := lensHeight_pos hp0 hpπ
    rw [min_eq_left hh.le] at hlo
    rw [max_eq_right hh.le] at hhi
    refine ⟨⟨hp0.le, ?_⟩, hlo.le, hhi.le⟩
    by_contra! hbeyond
    -- beyond the upright line there is no winding
    have hp0' : (fun _ : ℝ => (0 : ℝ)) p.re ≠ p.im := hlo.ne
    have hcirc : Continuous fun t : ℝ => Complex.exp (t * I) := by fun_prop
    have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
    have hFc : Continuous fun t : ℝ => F (Complex.exp (t * I)) :=
      hc.comp_continuous hcirc hmem
    have hleft : ∀ t ∈ Icc (π / 2) (3 * π / 2),
        (F (Complex.exp (t * I))).re ≠ p.re ∨ p.im < (F (Complex.exp (t * I))).im := by
      intro t ht
      rcases hB _ (Complex.norm_exp_ofReal_mul_I t) (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])) with h | h
      · left; linarith
      · by_cases he : (F (Complex.exp (t * I))).re = p.re
        · right; rwa [h, he]
        · exact Or.inl he
    have hright : ∀ t ∈ Icc (-(π / 2)) (π / 2), (F (Complex.exp (t * I))).im = 0 := fun t ht =>
      hA _ (Complex.norm_exp_ofReal_mul_I t) (by
        rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    have hw : HasWinding (fun z => F z - p) 0 := by
      refine ⟨fun t => graphArg (fun _ => 0) p (F (Complex.exp (t * I))).re,
        fun t => lowArg p (F (Complex.exp (t * I))),
        ((continuous_graphArg continuous_const hp0').comp
          (continuous_re.comp hFc)).continuousOn,
        fun t ht => ((lowArg_facts (hleft t ht)).1.comp
          (f := fun t : ℝ => F (Complex.exp (t * I))) hFc.continuousAt).continuousWithinAt,
        fun t ht => ?_, fun t ht => (lowArg_facts (hleft t ht)).2, ?_⟩
      · rw [exp_graphArg hp0']
        have e : graphVec (fun _ => 0) p (F (Complex.exp (t * I))).re =
            F (Complex.exp (t * I)) - p := by
          apply Complex.ext <;> simp [graphVec, hright t ht]
        rw [e]
      · simp only [exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I,
          HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I, Int.cast_zero, mul_zero]
        have e1 := lowArg_sub_graphArg hlo (hA _ (by simp) (by simp) : (F I).im = 0)
          (by rw [hI]; exact hbeyond)
        have e2 := lowArg_sub_graphArg hlo (hA _ (by simp) (by simp) : (F (-I)).im = 0)
          (by rw [hre0]; linarith)
        linarith
    obtain ⟨z, hz, he⟩ := hp
    exact hw.forall_ne_zero_of_zero (hc.sub continuousOn_const) (hd.sub_const _) z
      (ball_subset_closedBall hz) (by simp [he])
  have hclosed : IsClosed handleWedge := by
    have h1 : Continuous fun w : ℂ => lensHeight w.re :=
      contDiff_lensHeight.continuous.comp continuous_re
    exact ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const)).inter
      ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im h1))
  intro z hz
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc hz
  exact hclosed.closure_subset_iff.2 hin (hc.image_closure (mem_image_of_mem F hz))

/-! ### The triangle on the torus -/

/-- The meridian over the angle `π / 2`. -/
def handleMeridian (t : Circle) : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) t

/-- The crossing of the upper circle and the meridian. -/
def upperCorner : AngleTorus := AngleTorus.proj ((π / 2 : ℝ) + I)

/-- The crossing of the lower circle and the meridian. -/
def lowerCorner : AngleTorus := AngleTorus.proj ((π / 2 : ℝ) : ℂ)

open AngleTorus

/-- A point of the plane over one of the three circles, with the parameter of that circle. -/
theorem proj_eq_circle (w : ℂ) :
    (w.im = 0 → torusLower (Circle.exp w.re) = proj w) ∧
      (w.im = lensHeight w.re → handleUpper (Circle.exp w.re) = proj w) ∧
      (w.re = π / 2 → handleMeridian (Circle.exp w.im) = proj w) := by
  refine ⟨fun h => Prod.ext rfl ?_, fun h => by rw [handleUpper_exp, ← h, Complex.re_add_im],
    fun h => Prod.ext ?_ rfl⟩
  · show (1 : Circle) = Circle.exp w.im
    rw [h, Circle.exp_zero]
  · show Circle.exp (π / 2) = Circle.exp w.re
    rw [h]

/-- The projection of the plane is holomorphic. -/
theorem mdifferentiableAt_proj (w : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) proj w := by
  obtain ⟨k, hk⟩ := eventually_chartAt_proj (proj w) w (mem_chart_source ℂ _)
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_proj.continuousAt, DifferentiableAt.differentiableWithinAt ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  exact (differentiableAt_id.add_const k).congr_of_eventuallyEq hk

/-- A point of the triangle over the top is the origin. -/
theorem eq_zero_of_mem_handleWedge {w : ℂ} (h : w ∈ handleWedge) (hp : proj w = handleTop) :
    w = 0 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  have := (abs_le.1 (abs_lensHeight_le_one w.re)).2
  exact Complex.ext
    (eq_zero_of_exp_eq_one (congrArg Prod.fst hp)
      (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
    (eq_zero_of_exp_eq_one (congrArg Prod.snd hp)
      (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩))

/-- The top is the projection of the origin. -/
theorem proj_zero : proj 0 = handleTop := by simp [proj, handleTop]

/-- **The triangle of the torus.**  Exactly one holomorphic triangle between the lower circle, the
upper circle and the meridian has the top as first corner; it is the projection of the disc onto
the triangle of the plane. -/
theorem exists_handleTriangle : ∃ g : C(closedBall (0 : ℂ) 1, ℂ),
    (∀ z, g z ∈ handleWedge) ∧
    (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (diskExtension g) z) ∧
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (0 ≤ (z : ℂ).re → (g z).im = 0) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → (g z).im = lensHeight (g z).re) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → (g z).re = π / 2)) ∧
    IsWhitneyTriangle (range torusLower) (range handleUpper) (range handleMeridian) handleTop
      upperCorner lowerCorner ⟨fun z => proj (g z), continuous_proj.comp g.continuous⟩ ∧
    ∀ u : C(closedBall (0 : ℂ) 1, AngleTorus),
      IsWhitneyTriangle (range torusLower) (range handleUpper) (range handleMeridian) handleTop
        upperCorner lowerCorner u →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) →
      ∀ z, u z = proj (g z) := by
  obtain ⟨Φ, Ψ, K, hK, hK', hR, vm, v1, vp, sA, sG, sB⟩ := exists_handleWedge_region
  set g : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z => Ψ z, hR.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩
  have hπ := Real.pi_pos
  refine ⟨g, fun z => hK (hR.inv_mapsTo z.2), fun z hz => ?_,
    fun z hz => ⟨fun h => sA z hz h, fun h h' => sB z hz h h', fun h h' => sG z hz h h'⟩,
    ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
      fun z hz h => ⟨_, (proj_eq_circle _).1 (sA z hz h)⟩,
      fun z hz h h' => ⟨_, (proj_eq_circle _).2.1 (sB z hz h h')⟩,
      fun z hz h h' => ⟨_, (proj_eq_circle _).2.2 (sG z hz h h')⟩⟩,
    fun u hu hol z => ?_⟩
  · refine (mdifferentiableAt_iff_differentiableAt.1
      (hR.inv_mdifferentiable z hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact dif_pos (ball_subset_closedBall hw)
  · show proj (Ψ z) = handleTop
    rw [hz, vm, proj_zero]
  · show proj (Ψ z) = upperCorner
    rw [hz, v1]
    rfl
  · show proj (Ψ z) = lowerCorner
    rw [hz, vp]
    rfl
  obtain ⟨hux, huy, huv, huA, huB, huG⟩ := hu
  set zm := circlePt (-(π / 2)) with hzm
  have hm : (zm : ℂ) = -I := coe_circlePt_neg_pi_div_two
  obtain ⟨v, hv0, hv⟩ := TorusDisk.exists_lift u zm 0 (proj_zero.trans (hux zm hm).symm)
  have hA' : ∀ s ∈ Icc (-(π / 2)) (π / 2), (v (circlePt s)).im = 0 := by
    intro s hs
    refine (TorusDisk.apply_circlePt_eq ⟨fun w => (v w).im, by fun_prop⟩ (c := 1)
      (t₀ := -(π / 2)) (t₁ := π / 2) (fun r hr => ?_) hs ⟨le_rfl, by linarith⟩).trans
      (by simp [← hzm, hv0])
    obtain ⟨q, hq⟩ := huA (circlePt r) (norm_circlePt r)
      (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hr)
    exact (congrArg Prod.snd (hq.trans (hv _).symm)).symm
  have hG' : ∀ s ∈ Icc (π / 2) π,
      (v (circlePt s)).re = (v (circlePt (π / 2))).re ∧
        Circle.exp (v (circlePt s)).re = Circle.exp (π / 2) := by
    have key : ∀ r ∈ Icc (π / 2) π, Circle.exp (v (circlePt r)).re = Circle.exp (π / 2) := by
      intro r hr
      obtain ⟨q, hq⟩ := huG (circlePt r) (norm_circlePt r)
        (by rw [re_circlePt]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hr.1 (by linarith [hr.2]))
        (by rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) hr.2)
      exact (congrArg Prod.fst (hq.trans (hv _).symm)).symm
    exact fun s hs => ⟨TorusDisk.apply_circlePt_eq ⟨fun w => (v w).re, by fun_prop⟩
      (c := Circle.exp (π / 2)) key hs ⟨le_rfl, by linarith⟩, key s hs⟩
  have hB' : ∀ s ∈ Icc π (3 * π / 2), (v (circlePt s)).im = lensHeight (v (circlePt s)).re := by
    intro s hs
    have h := TorusDisk.apply_circlePt_eq
      ⟨fun w => (v w).im - lensHeight (v w).re, (continuous_im.comp v.continuous).sub
        (contDiff_lensHeight.continuous.comp (continuous_re.comp v.continuous))⟩ (c := 1)
      (t₀ := π) (t₁ := 3 * π / 2) (fun r hr => ?_) hs (t' := 3 * π / 2) ⟨by linarith, le_rfl⟩
    · rw [TorusDisk.circlePt_three_pi_div_two] at h
      simp [← hzm, hv0, lensHeight_eq_zero_iff.2 Real.sin_zero] at h
      linarith
    · obtain ⟨q, hq⟩ := huB (circlePt r) (norm_circlePt r)
        (by rw [re_circlePt]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hr.1]) (by linarith [hr.2]))
        (by rw [coe_circlePt, Complex.exp_ofReal_mul_I_im,
              show r = r - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
            exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2]) (by linarith [hr.1]))
      rw [← hv] at hq
      obtain rfl : q = Circle.exp (v (circlePt r)).re := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      rw [handleUpper, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
      show Circle.exp ((v (circlePt r)).im - lensHeight (v (circlePt r)).re) = 1
      rw [Circle.exp_sub]
      exact div_eq_one.2 h2.symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hG' _ ⟨le_rfl, by linarith⟩).2
  set F := diskExtension v with hF
  have hFv : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), F z = v ⟨z, h⟩ := fun z h =>
    HeegaardFloer.PlaneModel.diskExtension_of_mem v h
  have hFc : ContinuousOn F (closedBall 0 1) := PlaneModel.continuousOn_diskExtension v
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun z hz =>
    (differentiableAt_lift hv hz (hol z hz)).differentiableWithinAt
  have hpt : ∀ s : ℝ, F (circlePt s : ℂ) = v (circlePt s) := fun s => hFv _ (circlePt s).2
  have hFm : F (-I) = 0 := by rw [← hm, hzm, hpt, ← hzm, hv0]
  have hFp : (F I).re = π / 2 + n * (2 * π) := by
    rw [← coe_circlePt_pi_div_two, hpt, hn]
  have hFA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0 := by
    intro z hz hre
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_re_nonneg (z := ⟨z, by simp [hz]⟩) hz hre
    rw [← show (circlePt t : ℂ) = z from congrArg Subtype.val he.symm, hpt]
    exact hA' t ht
  have hFB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
      (0 ≤ z.im → (F z).re = π / 2 + n * (2 * π)) ∧
        (z.im ≤ 0 → (F z).im = lensHeight (F z).re) := by
    intro z hz hre
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_re_nonpos (z := ⟨z, by simp [hz]⟩) hz hre
    rw [← show (circlePt t : ℂ) = z from congrArg Subtype.val he.symm, hpt, coe_circlePt,
      Complex.exp_ofReal_mul_I_im]
    refine ⟨fun h => ?_, fun h => hB' t ⟨?_, ht.2⟩⟩
    · rw [(hG' t ⟨ht.1, ?_⟩).1, hn]
      by_contra! hlt
      have := Real.sin_pos_of_pos_of_lt_pi (x := t - π) (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at this
      linarith
    · by_contra! hlt
      linarith [Real.sin_pos_of_pos_of_lt_pi (x := t) (by linarith [ht.1]) hlt]
  obtain ⟨rfl, hmaps⟩ := mapsTo_handleWedge hFc hFd hFm hFp hFA fun z hz hre =>
    (le_total 0 z.im).imp (hFB z hz hre).1 (hFB z hz hre).2
  simp only [Int.cast_zero, zero_mul, add_zero] at hFp hFB
  have hvert : ∀ z : ℂ, z = -I ∨ z = -1 ∨ z = I → F z = Ψ z := by
    rintro z (rfl | rfl | rfl)
    · rw [hFm, vm]
    · obtain ⟨h1, h2⟩ := hFB (-1) (by simp) (by simp)
      rw [v1]
      apply Complex.ext
      · rw [h1 (by simp)]; simp
      · rw [h2 (by simp), h1 (by simp), lensHeight_of_sin_eq_one Real.sin_pi_div_two]; simp
    · rw [vp]
      exact Complex.ext (by rw [hFp, ofReal_re]) (by rw [hFA I (by simp) (by simp), ofReal_im])
  have heq := hR.eqOn_inverse hFc (fun z hz => hK' (hmaps hz))
    (fun z hz => mdifferentiableAt_iff_differentiableAt.2
      (hFd.differentiableAt (isOpen_ball.mem_nhds hz)))
    hFA (fun z hz hre => (le_total 0 z.im).imp (hFB z hz hre).1 (hFB z hz hre).2) hvert z.2
  show u z = proj (Ψ z)
  rw [← hv z, ← heq, hFv _ z.2]

/-- The meridian avoids the coordinate at the puncture. -/
theorem handleMeridian_notMem (t : Circle) :
    handleMeridian t ∉ (torusCoordinates.coord 0).source := by
  intro h
  obtain ⟨-, h4⟩ := (mem_scaledChart_source _ 0 _ _).1 h
  rw [sub_zero, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, handleMeridian, torusCenter,
    AngleTorus.chartAt_mk_apply] at h4
  have hre := abs_re_le_norm ((((Circle.exp (π / 2) / Circle.exp π : Circle) : ℂ).arg : ℂ) +
    (((t / Circle.exp π : Circle) : ℂ).arg : ℂ) * I)
  rw [← Circle.exp_sub, Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    at hre h4
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
    add_zero, show π / 2 - π = -(π / 2) by ring, abs_neg,
    abs_of_pos (half_pos Real.pi_pos)] at hre h4
  linarith [Real.two_le_pi]

/-- The upper corner in coordinates. -/
theorem upperCorner_eq : upperCorner = AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1) := by
  simp [upperCorner, proj]

/-- The lower corner in coordinates. -/
theorem lowerCorner_eq : lowerCorner = AngleTorus.mk (Circle.exp (π / 2)) 1 := by
  simp [lowerCorner, proj]

/-- The crossings of the meridian with the other two circles. -/
theorem handleMeridian_inter :
    range torusLower ∩ range handleMeridian = {lowerCorner} ∧
      range handleUpper ∩ range handleMeridian = {upperCorner} := by
  have him : ((Circle.exp (π / 2) : Circle) : ℂ).im = 1 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  constructor
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨Circle.exp (π / 2), lowerCorner_eq.symm⟩, 1, lowerCorner_eq.symm⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain rfl : Circle.exp (π / 2) = s := congrArg Prod.fst ht
    exact lowerCorner_eq.symm
  · have hu : handleUpper (Circle.exp (π / 2)) = upperCorner := by
      rw [upperCorner_eq, handleUpper, him, profile_one]
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨_, hu⟩, Circle.exp 1, upperCorner_eq.symm⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain rfl : Circle.exp (π / 2) = s := congrArg Prod.fst ht
    exact hu

/-- The meridian is a smooth curve of velocity `i`. -/
theorem contMDiff_handleMeridian :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => handleMeridian (Circle.exp θ)) ∧
      ∀ s, velocity handleMeridian s = I :=
  ⟨AngleTorus.contMDiff_snd _, fun s => AngleTorus.deriv_chartAt_snd _ s⟩

/-- The velocity in a chart of a curve given in the plane. -/
theorem chartVelocity_chart_of_eq_proj {p : AngleTorus} {δ : Circle → AngleTorus} {s : Circle}
    {f : ℝ → ℂ} {f' : ℂ} (hf : ∀ θ : ℝ, δ (s * Circle.exp θ) = proj (f θ))
    (hd : HasDerivAt f f' 0) (hs : δ s ∈ (AngleTorus.chart p).source) :
    chartVelocity (AngleTorus.chart p) δ s = f' := by
  have h0 : δ s = proj (f 0) := by simpa using hf 0
  obtain ⟨k, hk⟩ := eventually_chart_proj p (f 0) (h0 ▸ hs)
  refine ((hd.add_const k).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hd.continuousAt.eventually hk] with θ hθ
  rw [hf, hθ]

/-- The velocities of the three circles along points of the plane over them, in a chart. -/
theorem chartVelocity_circles {p : AngleTorus} {w : ℂ} (hw : proj w ∈ (AngleTorus.chart p).source) :
    (w.im = 0 → chartVelocity (AngleTorus.chart p) torusLower (Circle.exp w.re) = 1) ∧
      (w.im = lensHeight w.re → chartVelocity (AngleTorus.chart p) handleUpper (Circle.exp w.re) =
        1 + ((deriv lensHeight w.re : ℝ) : ℂ) * I) ∧
      (w.re = π / 2 →
        chartVelocity (AngleTorus.chart p) handleMeridian (Circle.exp w.im) = I) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine chartVelocity_chart_of_eq_proj (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ))
      (fun θ => ?_) ?_ ((proj_eq_circle w).1 h ▸ hw)
    · rw [← Circle.exp_add]
      simpa using (proj_eq_circle ((w.re + θ : ℝ) : ℂ)).1 (ofReal_im _)
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.re).ofReal_comp
  · refine chartVelocity_chart_of_eq_proj
      (f := fun θ : ℝ => ((w.re + θ : ℝ) : ℂ) + ((lensHeight (w.re + θ) : ℝ) : ℂ) * I)
      (fun θ => by rw [← Circle.exp_add, handleUpper_exp]) ?_ ((proj_eq_circle w).2.1 h ▸ hw)
    have h2 : HasDerivAt (fun θ : ℝ => lensHeight (w.re + θ)) (deriv lensHeight w.re) 0 :=
      HasDerivAt.comp_const_add (a := w.re) (x := (0 : ℝ))
        (by simpa using ((contDiff_lensHeight.differentiable (by simp)) w.re).hasDerivAt)
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add w.re).ofReal_comp).fun_add
      (h2.ofReal_comp.mul_const I)
  · refine chartVelocity_chart_of_eq_proj
      (f := fun θ : ℝ => ((π / 2 : ℝ) : ℂ) + ((w.im + θ : ℝ) : ℂ) * I)
      (fun θ => by rw [proj_ofReal_add, ← Circle.exp_add]; rfl) ?_
      ((proj_eq_circle w).2.2 h ▸ hw)
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add w.im).ofReal_comp.mul_const I).const_add
      ((π / 2 : ℝ) : ℂ)

/-- The points over `[0, π]` of height in `[0, 1]` project into the chart at the lower corner. -/
theorem proj_mem_chart_lowerCorner {w : ℂ} (hre : w.re ∈ Icc 0 π) (him : w.im ∈ Icc 0 1) :
    proj w ∈ (AngleTorus.chart lowerCorner).source := by
  have h : (AngleTorus.chart lowerCorner).symm (w - (π / 2 : ℝ)) = proj w := by
    rw [lowerCorner_eq, chart_symm_apply, proj]
    simp [AngleTorus.mk]
    rfl
  rw [← h]
  refine (AngleTorus.chart lowerCorner).map_target ?_
  show (w - (π / 2 : ℝ)).re ∈ Ioo (-π) π ∧ (w - (π / 2 : ℝ)).im ∈ Ioo (-π) π
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  exact ⟨⟨by linarith [hre.1, Real.pi_pos], by linarith [hre.2, Real.pi_pos]⟩,
    ⟨by linarith [him.1, Real.pi_pos], by linarith [him.2, Real.two_le_pi]⟩⟩

/-- The angle of the upper circle is continuous. -/
theorem continuous_upperVelocity :
    Continuous fun w : ℂ => (1 : ℂ) + ((deriv lensHeight w.re : ℝ) : ℂ) * I :=
  continuous_const.add ((continuous_ofReal.comp
    ((contDiff_lensHeight.continuous_deriv (by simp)).comp continuous_re)).mul continuous_const)

/-- The turn of a number by its argument. -/
theorem turn_eq_exp_arg {v : ℂ} (hv : v ≠ 0) :
    ClassMaslov.turn v = Complex.exp ((2 * v.arg : ℝ) * I) := by
  rw [ClassMaslov.turn, ← exp_arg_mul_I hv, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The height is flat over `π / 2`. -/
theorem deriv_lensHeight_pi_div_two : deriv lensHeight (π / 2) = 0 := by
  have h : HasDerivAt lensHeight (deriv profile (Real.sin (π / 2)) * Real.cos (π / 2)) (π / 2) :=
    ((contDiff_profile.differentiable (by simp)) _).hasDerivAt.comp (π / 2) (Real.hasDerivAt_sin _)
  rw [h.deriv, Real.cos_pi_div_two, mul_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1) (hc : (c.coord 0).target = ball 0 4)

include hc

/-- A circle off the coordinate at the puncture is a smooth curve of the model with the same
velocity. -/
theorem contMDiff_newMap_comp {δ : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source)
    (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ))
    (hv : ∀ s, velocity δ s ≠ 0) :
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (newMap c ∘ δ) (Circle.exp θ)) ∧
      ∀ s, velocity (newMap c ∘ δ) s ≠ 0 :=
  ⟨((contMDiffOn_real (contMDiffOn_newMap c).1).comp_contMDiff hs fun θ => by
      rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ _)).of_le (by simp),
    fun s => by rw [velocity_newMap_comp c hc hδ]; exact hv s⟩

/-- A triangle of the torus in the band, the projection of a map of the disc into the plane, is
one of the model, and it is the only one there when it is the only one on the torus. -/
theorem exists_bandTriangle {δA δB δG : Circle → AngleTorus} {p q r : AngleTorus}
    (hA : ∀ t, δA t ∉ (torusCoordinates.coord 0).source)
    (hB : ∀ t, δB t ∉ (torusCoordinates.coord 0).source)
    (hG : ∀ t, δG t ∉ (torusCoordinates.coord 0).source) {g : C(closedBall (0 : ℂ) 1, ℂ)}
    (hcore : ∀ z, proj (g z) ∈ handleCore)
    (hgd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (diskExtension g) z)
    (hw : IsWhitneyTriangle (range δA) (range δB) (range δG) p q r
      ⟨fun z => proj (g z), continuous_proj.comp g.continuous⟩)
    (huniq : ∀ u : C(closedBall (0 : ℂ) 1, AngleTorus),
      IsWhitneyTriangle (range δA) (range δB) (range δG) p q r u →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) →
      ∀ z, u z = proj (g z)) :
    ∃ e₀ : C(closedBall (0 : ℂ) 1, ModelSurface c), (∀ z, e₀ z = newMap c (proj (g z))) ∧
      (∀ z, e₀ z ∈ summandCore c) ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z) ∧
      IsWhitneyTriangle (range (newMap c ∘ δA)) (range (newMap c ∘ δB)) (range (newMap c ∘ δG))
        (newMap c p) (newMap c q) (newMap c r) e₀ ∧
      ∀ f : C(closedBall (0 : ℂ) 1, ModelSurface c), (∀ z, f z ∈ torusBand c) →
        IsWhitneyTriangle (range (newMap c ∘ δA)) (range (newMap c ∘ δB)) (range (newMap c ∘ δG))
          (newMap c p) (newMap c q) (newMap c r) f →
        (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) → f = e₀ := by
  have hsrc : ∀ z, proj (g z) ∈ (newMap c).source := fun z =>
    handleCore_subset_source c hc (hcore z)
  set e₀ : C(closedBall (0 : ℂ) 1, ModelSurface c) := ⟨fun z => newMap c (proj (g z)),
    (newMap c).continuousOn.comp_continuous (continuous_proj.comp g.continuous) hsrc⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  have hp : p ∈ (newMap c).source := w1 ⟨-I, by simp⟩ rfl ▸ hsrc _
  have hq : q ∈ (newMap c).source := w2 ⟨-1, by simp⟩ rfl ▸ hsrc _
  have hr : r ∈ (newMap c).source := w3 ⟨I, by simp⟩ rfl ▸ hsrc _
  refine ⟨e₀, fun z => rfl, fun z => mem_image_of_mem _ (hcore z), fun z hz => ?_,
    ⟨fun z hz => congrArg (newMap c) (w1 z hz), fun z hz => congrArg (newMap c) (w2 z hz),
      fun z hz => congrArg (newMap c) (w3 z hz),
      fun z hz h => range_comp (newMap c) δA ▸ mem_image_of_mem _ (w4 z hz h),
      fun z hz h h' => range_comp (newMap c) δB ▸ mem_image_of_mem _ (w5 z hz h h'),
      fun z hz h h' => range_comp (newMap c) δG ▸ mem_image_of_mem _ (w6 z hz h h')⟩,
    fun f hf hw hol => ?_⟩
  · have e : diskExtension e₀ = fun w => newMap c (proj (diskExtension g w)) := by
      funext w
      simp only [diskExtension]
      split_ifs <;> rfl
    rw [e]
    refine MDifferentiableAt.comp z (((contMDiffOn_newMap c).1.contMDiffAt
      ((newMap c).open_source.mem_nhds ?_)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_proj _).comp z (mdifferentiableAt_iff_differentiableAt.2 (hgd z hz)))
    rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
    exact hsrc _
  · have ftgt : ∀ z, f z ∈ (newMap c).target := fun z => by
      obtain ⟨y, hy, he⟩ := hf z
      exact he ▸ (newMap c).map_source hy.1
    let u : C(closedBall (0 : ℂ) 1, AngleTorus) := ⟨fun z => (newMap c).symm (f z),
      (newMap c).continuousOn_symm.comp_continuous f.continuous ftgt⟩
    have hpull : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
        ∀ z, f z ∈ range (newMap c ∘ δ) → u z ∈ range δ := by
      rintro δ hδ z ⟨t, ht⟩
      refine ⟨t, ?_⟩
      show δ t = (newMap c).symm (f z)
      rw [← ht, Function.comp_apply, (newMap c).left_inv]
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (hδ t)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hw
    have hcorner : ∀ {y : AngleTorus}, y ∈ (newMap c).source → ∀ z, f z = newMap c y → u z = y :=
      fun hy z h => by
        show (newMap c).symm (f z) = _
        rw [h, (newMap c).left_inv hy]
    have hu : IsWhitneyTriangle (range δA) (range δB) (range δG) p q r u :=
      ⟨fun z hz => hcorner hp z (k1 z hz), fun z hz => hcorner hq z (k2 z hz),
        fun z hz => hcorner hr z (k3 z hz), fun z hz h => hpull hA z (k4 z hz h),
        fun z hz h h' => hpull hB z (k5 z hz h h'), fun z hz h h' => hpull hG z (k6 z hz h h')⟩
    have hol' : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z := by
      intro z hz
      rw [show diskExtension u = fun w => (newMap c).symm (diskExtension f w) by
        funext w
        simp only [diskExtension]
        split_ifs <;> rfl]
      refine MDifferentiableAt.comp z (((contMDiffOn_newMap c).2.contMDiffAt
        ((newMap c).open_target.mem_nhds ?_)).mdifferentiableAt (by simp)) (hol z hz)
      rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
      exact ftgt _
    refine ContinuousMap.ext fun z => ?_
    show f z = newMap c (proj (g z))
    rw [← huniq u hu hol' z]
    exact ((newMap c).right_inv (ftgt z)).symm

omit hc in
/-- A chart of the torus gives one of the model. -/
theorem modelChart_mem_maximalAtlas (P : AngleTorus) :
    (newMap c).symm ≫ₕ AngleTorus.chart P ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) :=
  Stab.trans_mem_maximalAtlas (contMDiffOn_newMap c).2
    (by rw [OpenPartialHomeomorph.symm_symm]; exact (contMDiffOn_newMap c).1)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) P)

omit [RiemannSurface X] in
/-- A triangle in the band turns as a straight one in the chart of the model that a chart of the
torus gives, when the velocities of the three circles along it are continuous functions of the
points of the plane with values off the negative axis and with the turns of a straight one at the
corners. -/
theorem isStraightTriangle_band {P : AngleTorus} {δA δB δG : Circle → AngleTorus}
    (hA₀ : ∀ t, δA t ∉ (torusCoordinates.coord 0).source)
    (hB₀ : ∀ t, δB t ∉ (torusCoordinates.coord 0).source)
    (hG₀ : ∀ t, δG t ∉ (torusCoordinates.coord 0).source)
    {g : C(closedBall (0 : ℂ) 1, ℂ)} {e₀ : C(closedBall (0 : ℂ) 1, ModelSurface c)}
    (he₀ : ∀ z, e₀ z = newMap c (proj (g z))) (hcore : ∀ z, proj (g z) ∈ handleCore)
    (hsrc : ∀ z, proj (g z) ∈ (AngleTorus.chart P).source) {vA vB vG : ℂ → ℂ}
    (cA : Continuous vA) (cB : Continuous vB) (cG : Continuous vG) (sA : ∀ w, vA w ∈ slitPlane)
    (sB : ∀ w, vB w ∈ slitPlane) (sG : ∀ w, vG w ∈ slitPlane)
    (hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → ∃ s,
      δA s = proj (g z) ∧ chartVelocity (AngleTorus.chart P) δA s = vA (g z))
    (hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → ∃ s,
      δB s = proj (g z) ∧ chartVelocity (AngleTorus.chart P) δB s = vB (g z))
    (hG : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → ∃ s,
      δG s = proj (g z) ∧ chartVelocity (AngleTorus.chart P) δG s = vG (g z))
    {mx my mv : ℤ}
    (hx : (vB (g (circlePt (-(π / 2))))).arg - (vA (g (circlePt (-(π / 2))))).arg + mx * π ∈
      Ioo 0 π)
    (hy : (vG (g (circlePt π))).arg - (vB (g (circlePt π))).arg + my * π ∈ Ioo 0 π)
    (hv : (vG (g (circlePt (π / 2)))).arg - (vA (g (circlePt (π / 2)))).arg + mv * π ∈ Ioo 0 π)
    (hm : mv = mx + my) :
    IsStraightTriangle e₀ ((newMap c).symm ≫ₕ AngleTorus.chart P)
      (newMap c ∘ δA) (newMap c ∘ δB) (newMap c ∘ δG) := by
  have hls : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      ∀ t, δ t ∈ (newMap c).source := fun hδ t => by
    rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates (hδ t)
  have hvel : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∈ (newMap c).source) → ∀ s,
      chartVelocity ((newMap c).symm ≫ₕ AngleTorus.chart P) (newMap c ∘ δ) s =
        chartVelocity (AngleTorus.chart P) δ s := fun hδ s => by
    simp only [chartVelocity, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (newMap c).left_inv (hδ _)]
  have hπ := Real.pi_pos
  have hcos : ∀ t ∈ Icc (π / 2) (3 * π / 2), Real.cos t ≤ 0 := fun t ht =>
    Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have him : ∀ t : ℝ, (circlePt t : ℂ).im = Real.sin t := fun t => by
    rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
  have hcA : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∃ s, δA s = proj (g (circlePt t)) ∧
      chartVelocity (AngleTorus.chart P) δA s = vA (g (circlePt t)) := fun t ht =>
    hA _ (norm_circlePt t) (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hcG : ∀ t ∈ Icc (π / 2) π, ∃ s, δG s = proj (g (circlePt t)) ∧
      chartVelocity (AngleTorus.chart P) δG s = vG (g (circlePt t)) := fun t ht =>
    hG _ (norm_circlePt t) (by rw [re_circlePt]; exact hcos t ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
  have hcB : ∀ t ∈ Icc π (3 * π / 2), ∃ s, δB s = proj (g (circlePt t)) ∧
      chartVelocity (AngleTorus.chart P) δB s = vB (g (circlePt t)) := fun t ht =>
    hB _ (norm_circlePt t) (by rw [re_circlePt]; exact hcos t ⟨by linarith [ht.1], ht.2⟩)
      (by rw [him, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
  choose! σa ha using hcA
  choose! σc hg using hcG
  choose! σb hb using hcB
  have hext : ∀ t : ℝ, diskExtension e₀ (Complex.exp (t * I)) = newMap c (proj (g (circlePt t))) :=
    fun t =>
      (dif_pos (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le)).trans (he₀ _)
  have hcont : ∀ {v : ℂ → ℂ}, Continuous v → (∀ w, v w ∈ slitPlane) →
      Continuous fun t => (v (g (circlePt t))).arg := fun {v} hv' hs =>
    continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hs _)).comp
      (f := fun t => v (g (circlePt t)))
      (hv'.comp (g.continuous.comp continuous_circlePt)).continuousAt
  refine ⟨fun z => ?_, σa, σb, σc, fun t => (vA (g (circlePt t))).arg,
    fun t => (vB (g (circlePt t))).arg, fun t => (vG (g (circlePt t))).arg, mx, my, mv,
    fun t ht => by rw [hext, Function.comp_apply, (ha t ht).1],
    fun t ht => by rw [hext, Function.comp_apply, (hg t ht).1],
    fun t ht => by rw [hext, Function.comp_apply, (hb t ht).1],
    (hcont cA sA).continuousOn, (hcont cG sG).continuousOn, (hcont cB sB).continuousOn,
    fun t ht => by rw [hvel (hls hA₀), (ha t ht).2, turn_eq_exp_arg (slitPlane_ne_zero (sA _))],
    fun t ht => by rw [hvel (hls hG₀), (hg t ht).2, turn_eq_exp_arg (slitPlane_ne_zero (sG _))],
    fun t ht => by rw [hvel (hls hB₀), (hb t ht).2, turn_eq_exp_arg (slitPlane_ne_zero (sB _))],
    ?_, hy, hv, hm⟩
  · have hz := handleCore_subset_source c hc (hcore z)
    rw [he₀]
    exact ⟨(newMap c).map_source hz, by simpa [(newMap c).left_inv hz] using hsrc z⟩
  · simpa only [TorusDisk.circlePt_three_pi_div_two] using hx

/-- **The triangle of the summand**: in the band of the model exactly one holomorphic triangle
between the three new circles has the top as first corner, and it turns as a straight one. -/
theorem exists_summandTriangle :
    ∃ (e₀ : C(closedBall (0 : ℂ) 1, ModelSurface c)) (φ : OpenPartialHomeomorph (ModelSurface c) ℂ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) ∧
      IsWhitneyTriangle (range (newMap c ∘ torusLower)) (range (newMap c ∘ handleUpper))
        (range (newMap c ∘ handleMeridian)) (summandTop c) (newMap c upperCorner)
        (newMap c lowerCorner) e₀ ∧
      (∀ z, e₀ z ∈ summandCore c) ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z) ∧
      IsStraightTriangle e₀ φ (newMap c ∘ torusLower) (newMap c ∘ handleUpper)
        (newMap c ∘ handleMeridian) ∧
      ∀ f : C(closedBall (0 : ℂ) 1, ModelSurface c), (∀ z, f z ∈ torusBand c) →
        IsWhitneyTriangle (range (newMap c ∘ torusLower)) (range (newMap c ∘ handleUpper))
          (range (newMap c ∘ handleMeridian)) (summandTop c) (newMap c upperCorner)
          (newMap c lowerCorner) f →
        (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) → f = e₀ := by
  obtain ⟨g, hg, hgd, hgs, hgw, huniq⟩ := exists_handleTriangle
  have hA₀ := fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t)
  have hB₀ := fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t)
  have him1 : ∀ z, (g z).im ∈ Icc 0 1 := fun z =>
    ⟨(hg z).2.1, (hg z).2.2.trans (abs_le.1 (abs_lensHeight_le_one _)).2⟩
  have hcore : ∀ z, proj (g z) ∈ handleCore := fun z =>
    ⟨(g z).im, ⟨by linarith [(him1 z).1], (him1 z).2⟩, rfl⟩
  have hsrc : ∀ z, proj (g z) ∈ (AngleTorus.chart lowerCorner).source := fun z =>
    proj_mem_chart_lowerCorner ⟨(hg z).1.1, by linarith [(hg z).1.2, Real.pi_pos]⟩ (him1 z)
  obtain ⟨e₀, he₀, hmem, hol, hw, hu⟩ :=
    exists_bandTriangle c hc hA₀ hB₀ handleMeridian_notMem hcore hgd hgw huniq
  refine ⟨e₀, _, modelChart_mem_maximalAtlas c lowerCorner, hw, hmem, hol,
    isStraightTriangle_band c hc hA₀ hB₀ handleMeridian_notMem he₀ hcore hsrc
      (vA := fun _ => 1) (vB := fun w => 1 + ((deriv lensHeight w.re : ℝ) : ℂ) * I)
      (vG := fun _ => I) (mx := 0) (my := 0) (mv := 0) continuous_const continuous_upperVelocity
      continuous_const (fun _ => one_mem_slitPlane) (fun _ => Or.inl (by simp))
      (fun _ => Or.inr (by simp))
      (fun z hz h => ⟨_, (proj_eq_circle _).1 ((hgs z hz).1 h),
        (chartVelocity_circles (hsrc z)).1 ((hgs z hz).1 h)⟩)
      (fun z hz h h' => ⟨_, (proj_eq_circle _).2.1 ((hgs z hz).2.1 h h'),
        (chartVelocity_circles (hsrc z)).2.1 ((hgs z hz).2.1 h h')⟩)
      (fun z hz h h' => ⟨_, (proj_eq_circle _).2.2 ((hgs z hz).2.2 h h'),
        (chartVelocity_circles (hsrc z)).2.2 ((hgs z hz).2.2 h h')⟩) ?_ ?_ ?_ rfl, hu⟩
  · -- the angle at the top
    have h : g (circlePt (-(π / 2))) = 0 :=
      eq_zero_of_mem_handleWedge (hg _) (hgw.1 _ coe_circlePt_neg_pi_div_two)
    have h1 : deriv lensHeight 0 = 1 := by simpa using deriv_lensHeight_int_mul_pi 0
    simp only [h, zero_re, h1, arg_one, Int.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 (by simp)) fun e => by
      simpa using (arg_eq_zero_iff.1 e.symm).2, arg_lt_pi_iff.2 (Or.inl (by simp))⟩
  · -- the angle at the upper corner
    have h : (g (circlePt π)).re = π / 2 := (hgs _ (norm_circlePt π)).2.2
      (by rw [re_circlePt, Real.cos_pi]; norm_num)
      (by rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, Real.sin_pi])
    simp only [h, deriv_lensHeight_pi_div_two, ofReal_zero, zero_mul, add_zero, arg_one, arg_I,
      Int.cast_zero, sub_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · simp only [arg_one, arg_I, Int.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

end FloerAnalysis.OneHandle
