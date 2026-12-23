/-
The cube over the columns of a bulk insertion, in the coordinates of a frame.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The cube over the columns of a bulk insertion

Points are `(η, x, y)`, with `η` a height over the plane of a frame.  The cube is bent so that its
bottom crosses the middle line `x = 2` of the plane and the two vertical lines over the origin,
from above and from below: it is read through shears along the three coordinates and a turn of the
horizontal planes away from the slice, which brings the direction towards the viewer over a given
angle.  Over `y ≥ 0` and near the slice the coordinates are affine.

## Main definitions

* `DefectTQFT.FRS.cubeMap κ`, `DefectTQFT.FRS.cubeCoord κ`: the cube and its inverse.

## Main results

* `DefectTQFT.FRS.cubeMap_mem_frame`: the column goes over the disc of radius `10`.
* `DefectTQFT.FRS.cubeCoord_of_near`, `DefectTQFT.FRS.cubeCoord_vertical`: the coordinates near the
  slice and on the vertical lines.
* `DefectTQFT.FRS.det_fderiv_cubeMap_pos`: the cube keeps the orientation.
-/

open Set Real RibbonGraphB
open DGGPR.Spanning (column)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- `1` high above the slice. -/
def upperWeight (η : ℝ) : ℝ :=
  smoothTransition (16 * η - 1)

/-- `1` far below the slice. -/
def lowerWeight (η : ℝ) : ℝ :=
  smoothTransition (-(16 * η) - 1)

/-- The height of the bottom of the cube, downwards. -/
def cubeDepth (z : ℝ) : ℝ :=
  -z * smoothTransition (-(8 * z))

/-- The side of the place `x` of the cube: `1`, `0` and `-1` at the three places. -/
def cubeSide (x : ℝ) : ℝ :=
  1 - smoothTransition (x - 1) - smoothTransition (x - 2)

/-- The shift along the first axis at the height `η`. -/
def cubeShiftX (η : ℝ) : ℝ :=
  -upperWeight η - 3 * lowerWeight η

/-- The shift along the second axis at the height `η`. -/
def cubeShiftY (η : ℝ) : ℝ :=
  η * (upperWeight η - lowerWeight η)

/-- The angle of the turn at the height `η`. -/
def cubeAngle (κ η : ℝ) : ℝ :=
  κ * (upperWeight η + lowerWeight η)

/-- The turn of the plane by the angle `φ`. -/
def planeSpin (φ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (cos φ * q.1 - sin φ * q.2, sin φ * q.1 + cos φ * q.2)

/-- The height of a point of the cube. -/
def cubeLift (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 - 1 / 2 + cubeSide (5 * p.2.1 - 1 / 2) * cubeDepth (5 / 2 * p.2.2 - 1 / 4)

/-- The cube in the coordinates of a frame, turned by the angle `κ`. -/
def cubeMap (κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (cubeLift p, planeSpin (cubeAngle κ (cubeLift p))
    (5 * p.2.1 - 1 / 2 + cubeShiftX (cubeLift p), 5 / 2 * p.2.2 - 1 / 4 + cubeShiftY (cubeLift p)))

/-- The coordinates in the cube. -/
def cubeCoord (κ : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (u.1 - cubeSide ((planeSpin (-cubeAngle κ u.1) u.2).1 - cubeShiftX u.1) *
      cubeDepth ((planeSpin (-cubeAngle κ u.1) u.2).2 - cubeShiftY u.1)),
    ((planeSpin (-cubeAngle κ u.1) u.2).1 - cubeShiftX u.1 + 1 / 2) / 5,
    ((planeSpin (-cubeAngle κ u.1) u.2).2 - cubeShiftY u.1 + 1 / 4) * (2 / 5))

theorem planeSpin_neg (φ : ℝ) (q : ℝ × ℝ) : planeSpin (-φ) (planeSpin φ q) = q := by
  simp only [planeSpin, cos_neg, sin_neg]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · linear_combination q.1 * cos_sq_add_sin_sq φ
  · linear_combination q.2 * cos_sq_add_sin_sq φ

theorem planeSpin_neg' (φ : ℝ) (q : ℝ × ℝ) : planeSpin φ (planeSpin (-φ) q) = q := by
  simpa using planeSpin_neg (-φ) q

theorem cubeCoord_cubeMap (κ : ℝ) (p : ℝ × ℝ × ℝ) : cubeCoord κ (cubeMap κ p) = p := by
  simp only [cubeCoord, cubeMap, planeSpin_neg, cubeLift]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring_nf

theorem cubeMap_cubeCoord (κ : ℝ) (u : ℝ × ℝ × ℝ) : cubeMap κ (cubeCoord κ u) = u := by
  have hl : cubeLift (cubeCoord κ u) = u.1 := by
    simp only [cubeLift, cubeCoord]
    ring_nf
  simp only [cubeMap, hl]
  refine Prod.ext rfl ?_
  dsimp only [cubeCoord]
  rw [show (5 * (((planeSpin (-cubeAngle κ u.1) u.2).1 - cubeShiftX u.1 + 1 / 2) / 5) - 1 / 2 +
      cubeShiftX u.1, 5 / 2 * (((planeSpin (-cubeAngle κ u.1) u.2).2 - cubeShiftY u.1 + 1 / 4) *
      (2 / 5)) - 1 / 4 + cubeShiftY u.1) = planeSpin (-cubeAngle κ u.1) u.2 from
    Prod.ext (by ring) (by ring)]
  exact planeSpin_neg' _ _

theorem contDiff_upperWeight : ContDiff ℝ ∞ upperWeight := by
  unfold upperWeight
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_lowerWeight : ContDiff ℝ ∞ lowerWeight := by
  unfold lowerWeight
  exact smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_cubeDepth : ContDiff ℝ ∞ cubeDepth :=
  contDiff_neg.mul (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_cubeSide : ContDiff ℝ ∞ cubeSide :=
  (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).sub
    (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_planeSpin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {q : E → ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => planeSpin (φ x) (q x) := by
  unfold planeSpin
  exact ((hφ.cos.mul hq.fst).sub (hφ.sin.mul hq.snd)).prodMk
    ((hφ.sin.mul hq.fst).add (hφ.cos.mul hq.snd))

theorem contDiff_cubeMap (κ : ℝ) : ContDiff ℝ ∞ (cubeMap κ) := by
  have h1 : ContDiff ℝ ∞ cubeLift := by
    unfold cubeLift
    exact (contDiff_fst.sub contDiff_const).add
      ((contDiff_cubeSide.comp (by fun_prop)).mul (contDiff_cubeDepth.comp (by fun_prop)))
  have hu := contDiff_upperWeight.comp h1
  have hl := contDiff_lowerWeight.comp h1
  exact h1.prodMk (contDiff_planeSpin (contDiff_const.mul (hu.add hl))
    (((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 5 * p.2.1 - 1 / 2).add
        (hu.neg.sub (contDiff_const.mul hl))).prodMk
      ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 5 / 2 * p.2.2 - 1 / 4).add
        (h1.mul (hu.sub hl)))))

theorem contDiff_cubeCoord (κ : ℝ) : ContDiff ℝ ∞ (cubeCoord κ) := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ × ℝ × ℝ => u.1 := contDiff_fst
  have hu := contDiff_upperWeight.comp h1
  have hl := contDiff_lowerWeight.comp h1
  have hq := contDiff_planeSpin (contDiff_const.mul (hu.add hl)).neg
    (contDiff_snd : ContDiff ℝ ∞ fun u : ℝ × ℝ × ℝ => u.2) (φ := fun u => -cubeAngle κ u.1)
  have hx : ContDiff ℝ ∞ fun u : ℝ × ℝ × ℝ =>
      (planeSpin (-cubeAngle κ u.1) u.2).1 - cubeShiftX u.1 :=
    hq.fst.sub (hu.neg.sub (contDiff_const.mul hl))
  have hy : ContDiff ℝ ∞ fun u : ℝ × ℝ × ℝ =>
      (planeSpin (-cubeAngle κ u.1) u.2).2 - cubeShiftY u.1 := hq.snd.sub (h1.mul (hu.sub hl))
  exact (contDiff_const.add (h1.sub ((contDiff_cubeSide.comp hx).mul
    (contDiff_cubeDepth.comp hy)))).prodMk
      (((hx.add contDiff_const).div_const 5).prodMk ((hy.add contDiff_const).mul contDiff_const))

theorem abs_cubeSide_le (x : ℝ) : |cubeSide x| ≤ 1 := by
  have := smoothTransition.nonneg (x - 1); have := smoothTransition.le_one (x - 1)
  have := smoothTransition.nonneg (x - 2); have := smoothTransition.le_one (x - 2)
  exact abs_le.2 ⟨by rw [cubeSide]; linarith, by rw [cubeSide]; linarith⟩

theorem cubeDepth_of_nonneg {z : ℝ} (hz : 0 ≤ z) : cubeDepth z = 0 := by
  rw [cubeDepth, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem cubeDepth_of_le {z : ℝ} (hz : z ≤ -(1 / 8)) : cubeDepth z = -z := by
  rw [cubeDepth, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cubeDepth_mem (z : ℝ) : cubeDepth z ∈ Icc 0 |z| := by
  have h0 := smoothTransition.nonneg (-(8 * z)); have h1 := smoothTransition.le_one (-(8 * z))
  rcases le_total 0 z with hz | hz
  · rw [cubeDepth_of_nonneg hz]; exact ⟨le_rfl, abs_nonneg z⟩
  · rw [cubeDepth, abs_of_nonpos hz]
    exact ⟨mul_nonneg (by linarith) h0, mul_le_of_le_one_right (by linarith) h1⟩

theorem cubeWeights_of_near {η : ℝ} (h : |η| ≤ 1 / 16) : upperWeight η = 0 ∧ lowerWeight η = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)⟩

theorem cubeWeights_of_high {η : ℝ} (h : 1 / 8 ≤ η) : upperWeight η = 1 ∧ lowerWeight η = 0 :=
  ⟨smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)⟩

theorem cubeWeights_of_low {η : ℝ} (h : η ≤ -(1 / 8)) : upperWeight η = 0 ∧ lowerWeight η = 1 :=
  ⟨smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith)⟩

/-- **Near the slice, over the upper half, the coordinates are affine.** -/
theorem cubeCoord_of_near (κ : ℝ) {η : ℝ} {q : ℝ × ℝ} (h : |η| ≤ 1 / 16) (hq : 0 ≤ q.2) :
    cubeCoord κ (η, q) = (1 / 2 + η, (q.1 + 1 / 2) / 5, (q.2 + 1 / 4) * (2 / 5)) := by
  obtain ⟨h1, h2⟩ := cubeWeights_of_near h
  simp [cubeCoord, cubeAngle, cubeShiftX, cubeShiftY, planeSpin, h1, h2, cubeDepth_of_nonneg hq]

/-- In the slice the coordinates are affine. -/
theorem cubeCoord_slice (κ : ℝ) (q : ℝ × ℝ) :
    cubeCoord κ (0, q) = (1 / 2 - cubeSide q.1 * cubeDepth q.2, (q.1 + 1 / 2) / 5,
      (q.2 + 1 / 4) * (2 / 5)) := by
  obtain ⟨h1, h2⟩ := cubeWeights_of_near (η := 0) (by norm_num)
  simp [cubeCoord, cubeAngle, cubeShiftX, cubeShiftY, planeSpin, h1, h2]
  ring

theorem cubeSide_two : cubeSide 2 = 0 := by
  rw [cubeSide, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

/-- **On the vertical lines far from the slice the coordinates are those of the two straight
lines.** -/
theorem cubeCoord_vertical (κ : ℝ) {η : ℝ} (h : 1 / 8 ≤ |η|) :
    cubeCoord κ (η, 0, 0) =
      (1 / 2, if 0 < η then 3 / 10 else 7 / 10, (1 / 4 - |η|) * (2 / 5)) := by
  rcases le_abs'.1 h with hl | hu
  · obtain ⟨h1, h2⟩ := cubeWeights_of_low hl
    have e : cubeSide (0 + 3) = -1 := by
      rw [cubeSide, smoothTransition.one_of_one_le (by norm_num),
        smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    simp only [cubeCoord, cubeShiftX, cubeShiftY, planeSpin, h1, h2, mul_zero, sub_zero,
      add_zero, zero_sub, mul_one, neg_neg, if_neg (show ¬ 0 < η by linarith),
      abs_of_neg (show η < 0 by linarith), mul_neg, neg_zero]
    norm_num at e ⊢
    rw [e, cubeDepth_of_le (by linarith)]
    exact ⟨by ring, by ring⟩
  · obtain ⟨h1, h2⟩ := cubeWeights_of_high hu
    have e : cubeSide (0 + 1) = 1 := by
      rw [cubeSide, smoothTransition.zero_of_nonpos (by norm_num),
        smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num
    simp only [cubeCoord, cubeShiftX, cubeShiftY, planeSpin, h1, h2, mul_zero, sub_zero,
      add_zero, zero_sub, mul_one, neg_neg, if_pos (show 0 < η by linarith),
      abs_of_pos (show 0 < η by linarith)]
    norm_num at e ⊢
    rw [e, cubeDepth_of_le (by linarith)]
    exact ⟨by ring, by ring⟩

/-- **The column goes over the disc of radius `10`.** -/
theorem cubeMap_mem_frame (κ : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (cubeMap κ p).2 ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
  obtain ⟨⟨⟨a0, a1⟩, b0, b1⟩, c0, c1⟩ := hp
  set x := 5 * p.2.1 - 1 / 2 with hx
  set z := 5 / 2 * p.2.2 - 1 / 4 with hz
  set η := cubeLift p with hη
  have hd := cubeDepth_mem z
  have hz' : |z| ≤ 19 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hneg : cubeDepth z ≤ 11 / 4 := by
    rcases le_total 0 z with h | h
    · rw [cubeDepth_of_nonneg h]; norm_num
    · exact hd.2.trans (by rw [abs_of_nonpos h]; linarith)
  have hs := abs_le.1 (abs_cubeSide_le x)
  have hηb : |η| ≤ 13 / 4 := by
    rw [hη, cubeLift, ← hx, ← hz]
    exact abs_le.2 ⟨by nlinarith [hd.1], by nlinarith [hd.1]⟩
  have wu := smoothTransition.nonneg (16 * η - 1); have wu' := smoothTransition.le_one (16 * η - 1)
  have wl := smoothTransition.nonneg (-(16 * η) - 1)
  have wl' := smoothTransition.le_one (-(16 * η) - 1)
  have hxb : |x + cubeShiftX η| ≤ 9 / 2 := by
    have hsum : upperWeight η + lowerWeight η ≤ 1 := by
      rcases le_or_gt η 0 with h | h
      · rw [upperWeight, smoothTransition.zero_of_nonpos (by linarith), zero_add]; exact wl'
      · rw [lowerWeight, smoothTransition.zero_of_nonpos (by linarith), add_zero]; exact wu'
    rw [cubeShiftX]
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [upperWeight, lowerWeight] at hsum ⊢ <;> linarith
  have hyb : |z + cubeShiftY η| ≤ 8 := by
    have h1 : |cubeShiftY η| ≤ |η| := by
      rw [cubeShiftY, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
        simp only [upperWeight, lowerWeight] <;> linarith
    exact (abs_add_le _ _).trans (by linarith)
  set φ := cubeAngle κ η
  show planeSpin φ (x + cubeShiftX η, z + cubeShiftY η) ∈ _
  have hr : (x + cubeShiftX η) ^ 2 + (z + cubeShiftY η) ^ 2 < 100 := by
    nlinarith [sq_abs (x + cubeShiftX η), sq_abs (z + cubeShiftY η), abs_nonneg (x + cubeShiftX η),
      abs_nonneg (z + cubeShiftY η)]
  set u := x + cubeShiftX η
  set v := z + cubeShiftY η
  have hcs := cos_sq_add_sin_sq φ
  simp only [planeSpin, mem_prod, mem_Ioo]
  refine ⟨abs_lt.1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_),
    abs_lt.1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_)⟩ <;> rw [sq_abs]
  · nlinarith [sq_nonneg (sin φ * u + cos φ * v)]
  · nlinarith [sq_nonneg (cos φ * u - sin φ * v)]

/-- **The cube keeps the orientation.** -/
theorem det_fderiv_cubeMap_pos (κ : ℝ) (p : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ (cubeMap κ) p).det := by
  have hne : ∀ p, (fderiv ℝ (cubeMap κ) p).det ≠ 0 := fun p h => by
    have hc : (fderiv ℝ (cubeCoord κ) (cubeMap κ p)).comp (fderiv ℝ (cubeMap κ) p) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
      rw [← fderiv_comp p ((contDiff_cubeCoord κ).differentiable (by simp) _)
        ((contDiff_cubeMap κ).differentiable (by simp) _),
        show cubeCoord κ ∘ cubeMap κ = id from funext (cubeCoord_cubeMap κ), fderiv_id]
    have h1 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L.det) hc
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h1 h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have hc : Continuous fun p => (fderiv ℝ (cubeMap κ) p).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_cubeMap κ).continuous_fderiv (by simp))
  -- at the middle of the coupon the cube is affine
  have h0 : cubeMap κ =ᶠ[𝓝 ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ))]
      fun p => (p.1 - 1 / 2, 5 * p.2.1 - 1 / 2, 5 / 2 * p.2.2 - 1 / 4) := by
    filter_upwards [(isOpen_Ioo.prod (isOpen_univ.prod (isOpen_Ioi (a := (1 / 10 : ℝ))))).mem_nhds
      (show ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
        Ioo (7 / 16 : ℝ) (9 / 16) ×ˢ univ ×ˢ Ioi (1 / 10 : ℝ) by norm_num)] with p hp
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := hp
    have hl : cubeLift p = p.1 - 1 / 2 := by
      rw [cubeLift, cubeDepth_of_nonneg (by rw [mem_Ioi] at h3; linarith), mul_zero, add_zero]
    obtain ⟨w1, w2⟩ := cubeWeights_of_near (η := p.1 - 1 / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    simp only [cubeMap, hl, cubeAngle, cubeShiftX, cubeShiftY, planeSpin, w1, w2]
    simp
  have hpos : 0 < (fderiv ℝ (cubeMap κ) ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ))).det := by
    set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((5 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((5 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hL
    have e : (fun p : ℝ × ℝ × ℝ => (p.1 - 1 / 2, 5 * p.2.1 - 1 / 2, 5 / 2 * p.2.2 - 1 / 4)) =
        fun p => L p - (1 / 2, 1 / 2, 1 / 4) := by
      funext p; simp [hL]
    rw [h0.fderiv_eq, e, fderiv_sub_const, L.fderiv]
    show 0 < LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hL, spaceCoord]
  by_contra hp
  obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ p)
    (mem_univ ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ))) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hp, hpos.le⟩)
  exact hne r hr

end DefectTQFT.FRS

end
