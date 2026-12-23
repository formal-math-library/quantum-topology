/-
The shapes of the pieces of a drawn tree.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The shapes of the pieces of a drawn tree

A vertex is the square with its three windows spread apart along the level: the middle of each
keeps the slope `1 / 2`, so its width becomes that of the strips.  An edge between two vertices
rises with one horizontal step, and a loop goes straight up, round a half circle and straight
down; half a turn of the second shape joins two vertices from below.

## Main definitions

* `Canon.BHMVPlanar.windowWarp`, `risingMap`, `archMap`.

## Main results

* `Canon.BHMVPlanar.exists_vertexChart`;
* `Canon.BHMVPlanar.det_risingMap`, `risingMap_injective`, `risingMap_bounds`;
* `Canon.BHMVPlanar.det_archMap`, `injOn_archMap`, `archMap_bounds`.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Manifold Real

namespace Canon.BHMVPlanar

/-- A map of the plane that is affine on each vertical line. -/
def ruledMap (p₁ q₁ p₂ q₂ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨p₁ z.re + q₁ z.re * z.im, p₂ z.re + q₂ z.re * z.im⟩

/-- Such a map is smooth with smooth coefficients. -/
theorem contDiff_ruledMap {p₁ q₁ p₂ q₂ : ℝ → ℝ} (hp₁ : ContDiff ℝ ∞ p₁) (hq₁ : ContDiff ℝ ∞ q₁)
    (hp₂ : ContDiff ℝ ∞ p₂) (hq₂ : ContDiff ℝ ∞ q₂) :
    ContDiff ℝ ∞ (ruledMap p₁ q₁ p₂ q₂) := by
  have h : ∀ p q : ℝ → ℝ, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
      ContDiff ℝ ∞ fun z : ℂ => p z.re + q z.re * z.im := fun p q hp hq =>
    (hp.comp reCLM.contDiff).add ((hq.comp reCLM.contDiff).mul imCLM.contDiff)
  exact equivRealProdCLM.symm.contDiff.comp ((h _ _ hp₁ hq₁).prodMk (h _ _ hp₂ hq₂))

/-- The Jacobian of such a map. -/
theorem det_ruledMap {p₁ q₁ p₂ q₂ : ℝ → ℝ} {z : ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hp₁ : HasDerivAt p₁ a₁ z.re) (hq₁ : HasDerivAt q₁ b₁ z.re)
    (hp₂ : HasDerivAt p₂ a₂ z.re) (hq₂ : HasDerivAt q₂ b₂ z.re) :
    (fderiv ℝ (ruledMap p₁ q₁ p₂ q₂) z).det =
      (a₁ + b₁ * z.im) * q₂ z.re - q₁ z.re * (a₂ + b₂ * z.im) := by
  have h : ∀ {p q : ℝ → ℝ} {a b : ℝ}, HasDerivAt p a z.re → HasDerivAt q b z.re →
      HasFDerivAt (fun w : ℂ => p w.re + q w.re * w.im)
        (a • reCLM + (q z.re • imCLM + z.im • (b • reCLM))) z := fun {p q a b} hp hq =>
    (HasDerivAt.comp_hasFDerivAt (h₂ := p) z hp reCLM.hasFDerivAt).add
      ((HasDerivAt.comp_hasFDerivAt (h₂ := q) z hq reCLM.hasFDerivAt).mul imCLM.hasFDerivAt)
  have hF : HasFDerivAt (ruledMap p₁ q₁ p₂ q₂)
      ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((a₁ • reCLM + (q₁ z.re • imCLM + z.im • (b₁ • reCLM))).prod
          (a₂ • reCLM + (q₂ z.re • imCLM + z.im • (b₂ • reCLM))))) z :=
    equivRealProdCLM.symm.hasFDerivAt.comp z ((h hp₁ hq₁).prodMk (h hp₂ hq₂))
  rw [hF.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  ring

/-! ### The square of a vertex -/

/-- The line with its three windows spread apart. -/
def windowWarp (x : ℝ) : ℝ :=
  x / 2 + 7 / 8 * (Real.smoothTransition (20 * (x - 9 / 40)) -
    Real.smoothTransition (20 * (-x - 9 / 40)))

/-- The middle window. -/
theorem windowWarp_middle {x : ℝ} (h : |x| ≤ 9 / 40) : windowWarp x = x / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [windowWarp, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The right window and beyond. -/
theorem windowWarp_right {x : ℝ} (h : 11 / 40 ≤ x) : windowWarp x = x / 2 + 7 / 8 := by
  rw [windowWarp, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The left window and beyond. -/
theorem windowWarp_left {x : ℝ} (h : x ≤ -(11 / 40)) : windowWarp x = x / 2 - 7 / 8 := by
  rw [windowWarp, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The spreading is smooth. -/
theorem contDiff_windowWarp : ContDiff ℝ ∞ windowWarp :=
  (contDiff_id.div_const 2).add (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.neg.sub contDiff_const)))))

/-- The spreading is strictly increasing, with slope at least `1 / 2`. -/
theorem half_le_deriv_windowWarp (x : ℝ) : 1 / 2 ≤ deriv windowWarp x := by
  have hS : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have h1 := HasDerivAt.comp x (h₂ := Real.smoothTransition) (hS _)
    (((hasDerivAt_id' x).sub_const (9 / 40)).const_mul (20 : ℝ))
  have h2 := HasDerivAt.comp x (h₂ := Real.smoothTransition) (hS _)
    (((hasDerivAt_id' x).neg.sub_const (9 / 40)).const_mul (20 : ℝ))
  have h : HasDerivAt windowWarp _ x :=
    ((hasDerivAt_id' x).div_const 2).add ((h1.sub h2).const_mul (7 / 8))
  rw [h.deriv]
  simp only [Pi.neg_apply]
  have := (Real.smoothTransition.monotone.deriv_nonneg : 0 ≤ deriv Real.smoothTransition
    (20 * (x - 9 / 40)))
  have := (Real.smoothTransition.monotone.deriv_nonneg : 0 ≤ deriv Real.smoothTransition
    (20 * (-x - 9 / 40)))
  linarith

/-- The spreading is strictly increasing. -/
theorem strictMono_windowWarp : StrictMono windowWarp :=
  strictMono_of_deriv_pos fun x => lt_of_lt_of_le (by norm_num) (half_le_deriv_windowWarp x)

/-- The spreading on the square. -/
theorem abs_windowWarp_le {x r : ℝ} (h : |x| ≤ r) (hr : 11 / 40 ≤ r) :
    |windowWarp x| ≤ r / 2 + 7 / 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le, show -(r / 2 + 7 / 8) = windowWarp (-r) by rw [windowWarp_left (by linarith)]; ring,
    show r / 2 + 7 / 8 = windowWarp r by rw [windowWarp_right hr]]
  exact ⟨strictMono_windowWarp.monotone h1, strictMono_windowWarp.monotone h2⟩

/-- The spreading takes every value. -/
theorem surjective_windowWarp : Function.Surjective windowWarp := fun y => by
  have hr : 11 / 40 ≤ 2 * |y| + 2 := by linarith [abs_nonneg y]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(2 * |y| + 2) ≤ 2 * |y| + 2 by linarith)
    contDiff_windowWarp.continuous.continuousOn (show y ∈ _ from
      ⟨by rw [windowWarp_left (by linarith)]; linarith [neg_abs_le y],
        by rw [windowWarp_right hr]; linarith [le_abs_self y]⟩)
  exact ⟨x, hx⟩

/-- **The square of a vertex**, spread out about its middle. -/
theorem exists_vertexChart (x y : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, Φ z = ⟨x + windowWarp z.re, y + η * z.im⟩) ∧
      ∀ z, 0 < (fderiv ℝ Φ z).det := by
  set f := ruledMap (fun t => x + windowWarp t) (fun _ => 0) (fun _ => y) (fun _ => η) with hf
  have hval : ∀ z, f z = ⟨x + windowWarp z.re, y + η * z.im⟩ := fun z => by simp [f, ruledMap]
  have hdet : ∀ z, 0 < (fderiv ℝ f z).det := fun z => by
    rw [hf, det_ruledMap
      (((contDiff_windowWarp.differentiable (by simp) _).hasDerivAt).const_add x)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
    simp only [zero_mul, add_zero, mul_zero, sub_zero]
    exact mul_pos (lt_of_lt_of_le (by norm_num) (half_le_deriv_windowWarp _)) hη
  have hfc : ContDiff ℝ ∞ f := contDiff_ruledMap (contDiff_const.add contDiff_windowWarp)
    contDiff_const contDiff_const contDiff_const
  have hbij : Function.Bijective f := by
    refine ⟨fun z w h => ?_, fun u => ?_⟩
    · rw [hval, hval, Complex.ext_iff] at h
      simp only [add_right_inj, mul_eq_mul_left_iff, hη.ne', or_false] at h
      exact Complex.ext (strictMono_windowWarp.injective h.1) h.2
    · obtain ⟨t, ht⟩ := surjective_windowWarp (u.re - x)
      exact ⟨⟨t, (u.im - y) / η⟩, by
        rw [hval, ht, mul_div_cancel₀ _ hη.ne']
        exact Complex.ext (by simp) (by simp)⟩
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective hfc hbij fun z v w h => by
    have hu : IsUnit (fderiv ℝ f z).det := isUnit_iff_ne_zero.2 (hdet z).ne'
    exact (LinearMap.equivOfIsUnitDet hu).injective (by simpa using h)
  exact ⟨Φ, fun z => by rw [hΦ, hval], fun z => by rw [hΦ]; exact hdet z⟩

/-! ### An edge that rises -/

/-- The step from `0` to `1` in the middle of an edge. -/
def middleStep (t : ℝ) : ℝ := Real.smoothTransition (2 * (t - 1 / 4))

/-- The edge from the level `y₀` at `x₀` to the level `y₁` at `x₁`, of slope `η` at both ends. -/
def risingMap (x₀ x₁ y₀ y₁ η : ℝ) : ℂ → ℂ :=
  ruledMap (fun t => x₀ + (x₁ - x₀) * middleStep t) (fun _ => -(1 / 20))
    (fun t => y₀ + η * t + (y₁ - y₀ - η) * middleStep t) (fun _ => 0)

variable {x₀ x₁ y₀ y₁ η : ℝ}

/-- The step is smooth. -/
theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- An edge is smooth. -/
theorem contDiff_risingMap : ContDiff ℝ ∞ (risingMap x₀ x₁ y₀ y₁ η) :=
  contDiff_ruledMap (contDiff_const.add (contDiff_const.mul contDiff_middleStep)) contDiff_const
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul contDiff_middleStep)) contDiff_const

/-- Near the lower end an edge is straight. -/
theorem risingMap_low {z : ℂ} (h : z.re ≤ 1 / 4) :
    risingMap x₀ x₁ y₀ y₁ η z = ⟨x₀ - z.im / 20, y₀ + η * z.re⟩ := by
  have hs : middleStep z.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  apply Complex.ext <;> simp [risingMap, ruledMap, hs]
  ring

/-- Near the upper end an edge is straight. -/
theorem risingMap_high {z : ℂ} (h : 3 / 4 ≤ z.re) :
    risingMap x₀ x₁ y₀ y₁ η z = ⟨x₁ - z.im / 20, y₁ - η * (1 - z.re)⟩ := by
  have hs : middleStep z.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  apply Complex.ext <;> simp [risingMap, ruledMap, hs] <;> ring

variable (hη : 0 < η) (hy : y₀ + η ≤ y₁)
include hη hy

/-- The height of an edge increases. -/
theorem strictMono_risingHeight :
    StrictMono fun t => y₀ + η * t + (y₁ - y₀ - η) * middleStep t := fun s t hst => by
  have : middleStep s ≤ middleStep t := Real.smoothTransition.monotone (by linarith)
  dsimp only
  nlinarith

/-- An edge keeps the orientation. -/
theorem det_risingMap (z : ℂ) : 0 < (fderiv ℝ (risingMap x₀ x₁ y₀ y₁ η) z).det := by
  have hS : HasDerivAt middleStep (deriv middleStep z.re) z.re :=
    (contDiff_middleStep.differentiable (by simp) _).hasDerivAt
  have hm : Monotone middleStep := fun s t hst =>
    Real.smoothTransition.monotone (by linarith)
  have h₂ : HasDerivAt (fun t => y₀ + η * t + (y₁ - y₀ - η) * middleStep t)
      (η * 1 + (y₁ - y₀ - η) * deriv middleStep z.re) z.re :=
    (((hasDerivAt_id' z.re).const_mul η).const_add _).add (hS.const_mul _)
  rw [risingMap, det_ruledMap ((hS.const_mul _).const_add _) (hasDerivAt_const _ _) h₂
    (hasDerivAt_const _ _)]
  have := mul_nonneg (sub_nonneg.2 (by linarith : η ≤ y₁ - y₀))
    (hm.deriv_nonneg : 0 ≤ deriv middleStep z.re)
  norm_num
  linarith

/-- An edge does not cross itself. -/
theorem risingMap_injective : Function.Injective (risingMap x₀ x₁ y₀ y₁ η) := fun z w h => by
  rw [Complex.ext_iff] at h
  simp only [risingMap, ruledMap, zero_mul, add_zero] at h
  have ht := (strictMono_risingHeight hη hy).injective h.2
  rw [ht] at h
  exact Complex.ext ht (by linarith [h.1])

/-- Where an edge lies. -/
theorem risingMap_bounds {z : ℂ} (ht : z.re ∈ Icc (0 : ℝ) 1) :
    ((risingMap x₀ x₁ y₀ y₁ η z).re ∈
      Icc (min x₀ x₁ - |z.im| / 20) (max x₀ x₁ + |z.im| / 20)) ∧
    (risingMap x₀ x₁ y₀ y₁ η z).im ∈ Icc y₀ y₁ ∧
    ((risingMap x₀ x₁ y₀ y₁ η z).im = y₀ → z.re = 0) ∧
    ((risingMap x₀ x₁ y₀ y₁ η z).im = y₁ → z.re = 1) := by
  have hw0 : 0 ≤ middleStep z.re := Real.smoothTransition.nonneg _
  have hw1 : middleStep z.re ≤ 1 := Real.smoothTransition.le_one _
  have hs0 : middleStep 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hs1 : middleStep 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hm := strictMono_risingHeight hη hy
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |z.im|)
  refine ⟨?_, ?_⟩
  · simp only [risingMap, ruledMap]
    rcases le_total x₀ x₁ with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith
  · simp only [risingMap, ruledMap, zero_mul, add_zero]
    refine ⟨⟨?_, ?_⟩, fun e => hm.injective ?_, fun e => hm.injective ?_⟩
    · simpa [hs0] using hm.monotone ht.1
    · have h := hm.monotone ht.2
      simp only [hs1] at h
      linarith
    · simpa [hs0] using e
    · simp only [hs1]
      rw [e]
      ring

omit hη hy

/-! ### A loop -/

/-- The share of the straight part of a loop. -/
def legShare (t : ℝ) : ℝ := 1 - Real.smoothTransition (16 * (t - 1 / 8))

/-- The height of the foot of a loop on one side: it climbs by `K` early, and to the axis later. -/
def legHeight (y₀ η K t : ℝ) : ℝ :=
  legShare t * (y₀ + η * t + K * Real.smoothTransition (32 * (t - 1 / 32)))

/-- The angle reached along a loop. -/
def archAngle (t : ℝ) : ℝ := π * Real.smoothTransition ((t - 5 / 32) / (11 / 16))

/-- The loop with straight parts from the level `y₀`, round a half circle of radius `R`. -/
def archMap (R y₀ η K : ℝ) : ℂ → ℂ :=
  ruledMap (fun t => -(R * Real.cos (archAngle t))) (fun t => -(Real.cos (archAngle t) / 20))
    (fun t => legHeight y₀ η K t + legHeight y₀ η K (1 - t) + R * Real.sin (archAngle t))
    (fun t => Real.sin (archAngle t) / 20)

variable {R K : ℝ}

/-- The angle is smooth. -/
theorem contDiff_archAngle : ContDiff ℝ ∞ archAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- The straight part is smooth. -/
theorem contDiff_legHeight : ContDiff ℝ ∞ (legHeight y₀ η K) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp
          (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

/-- A loop is smooth. -/
theorem contDiff_archMap : ContDiff ℝ ∞ (archMap R y₀ η K) :=
  contDiff_ruledMap (contDiff_const.mul (Real.contDiff_cos.comp contDiff_archAngle)).neg
    ((Real.contDiff_cos.comp contDiff_archAngle).div_const _).neg
    ((contDiff_legHeight.add (contDiff_legHeight.comp (contDiff_const.sub contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_archAngle)))
    ((Real.contDiff_sin.comp contDiff_archAngle).div_const _)

/-- The straight part on one side is absent on the other. -/
theorem legHeight_eq_zero {t : ℝ} (h : 3 / 16 ≤ t) : legHeight y₀ η K t = 0 := by
  rw [legHeight, legShare, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The loop is symmetric. -/
theorem archAngle_one_sub (t : ℝ) : archAngle (1 - t) = π - archAngle t := by
  rw [archAngle, archAngle,
    show (1 - t - 5 / 32) / (11 / 16 : ℝ) = 1 - (t - 5 / 32) / (11 / 16) by ring,
    Real.smoothTransition_one_sub]
  ring

/-- The angle does not decrease. -/
theorem monotone_archAngle : Monotone archAngle := fun s t hst =>
  mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith)) Real.pi_pos.le

/-- The angle has positive slope during the turn. -/
theorem deriv_archAngle_pos {t : ℝ} (ht : t ∈ Ioo (5 / 32 : ℝ) (27 / 32)) :
    0 < deriv archAngle t := by
  have h : HasDerivAt archAngle _ t :=
    (HasDerivAt.comp t (h₂ := Real.smoothTransition)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      (((hasDerivAt_id' t).sub_const (5 / 32)).div_const (11 / 16))).const_mul π
  rw [h.deriv]
  refine mul_pos Real.pi_pos (mul_pos (Real.deriv_smoothTransition_pos ?_ ?_) (by norm_num))
  · rw [lt_div_iff₀ (by norm_num)]
    linarith [ht.1]
  · rw [div_lt_one (by norm_num)]
    linarith [ht.2]

/-- The angle increases during the turn. -/
theorem strictMonoOn_archAngle : StrictMonoOn archAngle (Icc (5 / 32) (27 / 32)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_archAngle.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_archAngle_pos ht

/-- The angle at the middle. -/
theorem archAngle_half : archAngle (1 / 2) = π / 2 := by
  have h := archAngle_one_sub (1 / 2)
  norm_num at h
  linarith

/-- The angle before the turn. -/
theorem archAngle_eq_zero {t : ℝ} (h : t ≤ 5 / 32) : archAngle t = 0 := by
  rw [archAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero]

/-- The angle on the first half. -/
theorem archAngle_mem {t : ℝ} (h : t ≤ 1 / 2) : archAngle t ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
    archAngle_half ▸ monotone_archAngle h⟩

/-- Where the straight part ends, the turn has barely begun. -/
theorem cos_archAngle_ge {t : ℝ} (h : t ≤ 3 / 16) : 19 / 20 ≤ Real.cos (archAngle t) := by
  have h0 : Real.smoothTransition ((t - 5 / 32) / (11 / 16)) ≤ 1 / 20 := by
    refine (Real.smoothTransition.monotone (show (t - 5 / 32) / (11 / 16) ≤ 1 / 22 by
      rw [div_le_iff₀ (by norm_num)]; linarith)).trans ?_
    rw [Real.smoothTransition, div_le_iff₀ (Real.smoothTransition.pos_denom _)]
    have h1 : expNegInvGlue (1 / 22) = Real.exp (-22) := by norm_num [expNegInvGlue]
    have h2 : expNegInvGlue (1 - 1 / 22) = Real.exp (-(22 / 21)) := by norm_num [expNegInvGlue]
    rw [h1, h2, show (-(22 / 21) : ℝ) = -22 + 440 / 21 by norm_num, Real.exp_add]
    have := Real.add_one_le_exp (440 / 21 : ℝ)
    nlinarith [Real.exp_pos (-22 : ℝ)]
  have h1 : 0 ≤ Real.smoothTransition ((t - 5 / 32) / (11 / 16)) := Real.smoothTransition.nonneg _
  refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := archAngle t))
  have hle : archAngle t ≤ π * (1 / 20) := mul_le_mul_of_nonneg_left h0 Real.pi_pos.le
  have h4 : π * (1 / 20) ≤ 1 / 5 := by linarith [Real.pi_le_four]
  have h5 : 0 ≤ archAngle t := mul_nonneg Real.pi_pos.le h1
  nlinarith

variable (hη : 0 < η) (hK : 0 ≤ K) (hb : y₀ + η + K < 0)
include hη hK hb

/-- The straight part is at or below the axis. -/
theorem legHeight_nonpos (t : ℝ) : legHeight y₀ η K t ≤ 0 := by
  rcases le_or_gt (3 / 16) t with h | h
  · exact (legHeight_eq_zero h).le
  · refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _)) ?_
    have h1 : K * Real.smoothTransition (32 * (t - 1 / 32)) ≤ K :=
      mul_le_of_le_one_right hK (Real.smoothTransition.le_one _)
    have h2 : η * t ≤ η := mul_le_of_le_one_right hη.le (by linarith)
    linarith

/-- The straight part rises. -/
theorem legHeight_deriv (t : ℝ) :
    0 ≤ deriv (legHeight y₀ η K) t ∧ (t < 3 / 16 → 0 < deriv (legHeight y₀ η K) t) := by
  set x := 16 * (t - 1 / 8)
  have hS := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have hs : HasDerivAt legShare (-(deriv Real.smoothTransition x * 16)) t :=
    ((HasDerivAt.comp t (h₂ := Real.smoothTransition) hS
      (((hasDerivAt_id' t).sub_const (1 / 8)).const_mul 16)).const_sub 1).congr_deriv (by ring)
  set k := deriv Real.smoothTransition (32 * (t - 1 / 32)) with hk
  set σ := Real.smoothTransition (32 * (t - 1 / 32)) with hσ
  have hk' : HasDerivAt (fun u => Real.smoothTransition (32 * (u - 1 / 32))) (k * 32) t :=
    (HasDerivAt.comp t (h₂ := Real.smoothTransition)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      (((hasDerivAt_id' t).sub_const (1 / 32)).const_mul 32)).congr_deriv (by ring)
  have h : HasDerivAt (legHeight y₀ η K)
      (-(deriv Real.smoothTransition x * 16) * (y₀ + η * t + K * σ) +
        legShare t * (η + K * (k * 32))) t :=
    (hs.mul ((((hasDerivAt_id' t).const_mul η).const_add y₀).add
      (hk'.const_mul K))).congr_deriv (by simp [σ])
  rw [h.deriv]
  have hu : 0 ≤ legShare t := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hd : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg
  have hk0 : 0 ≤ K * (k * 32) :=
    mul_nonneg hK (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num))
  have hterm : 0 ≤ -(deriv Real.smoothTransition x * 16) * (y₀ + η * t + K * σ) := by
    rcases le_or_gt t (3 / 16) with ht | ht
    · have := mul_le_of_le_one_right hK (Real.smoothTransition.le_one (32 * (t - 1 / 32)))
      have : y₀ + η * t + K * σ ≤ 0 := by nlinarith
      nlinarith
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show 1 < x by simp only [x]; linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      simp [hev.deriv_eq]
  refine ⟨by nlinarith, fun ht => ?_⟩
  have : 0 < legShare t :=
    sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith))
  nlinarith

/-- The straight part does not decrease. -/
theorem monotone_legHeight : Monotone (legHeight y₀ η K) :=
  monotone_of_deriv_nonneg (contDiff_legHeight.differentiable (by simp))
    fun t => (legHeight_deriv hη hK hb t).1

/-- A loop keeps the orientation. -/
theorem det_archMap {z : ℂ} (hR : 0 < R + z.im / 20) :
    0 < (fderiv ℝ (archMap R y₀ η K) z).det := by
  set t := z.re
  set θ := archAngle t
  have hθ : HasDerivAt archAngle (deriv archAngle t) t :=
    (contDiff_archAngle.differentiable (by simp) _).hasDerivAt
  have hh : ∀ s, HasDerivAt (legHeight y₀ η K) (deriv (legHeight y₀ η K) s) s := fun s =>
    (contDiff_legHeight.differentiable (by simp) _).hasDerivAt
  have hh1 : HasDerivAt (fun s => legHeight y₀ η K (1 - s)) (-deriv (legHeight y₀ η K) (1 - t)) t :=
    (HasDerivAt.comp t (h₂ := legHeight y₀ η K) (hh _)
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have h₂ : HasDerivAt
      (fun s => legHeight y₀ η K s + legHeight y₀ η K (1 - s) + R * Real.sin (archAngle s))
      (deriv (legHeight y₀ η K) t + -deriv (legHeight y₀ η K) (1 - t) +
        R * (Real.cos (archAngle t) * deriv archAngle t)) t :=
    ((hh t).add hh1).add (hθ.sin.const_mul R)
  have h₁ : HasDerivAt (fun s => -(R * Real.cos (archAngle s)))
      (-(R * (-Real.sin (archAngle t) * deriv archAngle t))) t := (hθ.cos.const_mul R).neg
  have hq₁ : HasDerivAt (fun s => -(Real.cos (archAngle s) / 20))
      (-((-Real.sin (archAngle t) * deriv archAngle t) / 20)) t := (hθ.cos.div_const 20).neg
  rw [archMap, det_ruledMap h₁ hq₁ h₂ (hθ.sin.div_const 20)]
  have key : 0 < (R + z.im / 20) * deriv archAngle t +
      (deriv (legHeight y₀ η K) t - deriv (legHeight y₀ η K) (1 - t)) * Real.cos θ := by
    have h0 : 0 ≤ (R + z.im / 20) * deriv archAngle t :=
      mul_nonneg hR.le monotone_archAngle.deriv_nonneg
    have hzero : ∀ s, 3 / 16 < s → deriv (legHeight y₀ η K) s = 0 := fun s hs => by
      have hev : legHeight y₀ η K =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with r hr
        exact legHeight_eq_zero hr.le
      rw [hev.deriv_eq, deriv_const]
    by_cases hout : t < 3 / 16 ∨ 13 / 16 < t
    · rcases hout with ht | ht
      · rw [hzero (1 - t) (by linarith), sub_zero]
        have hc : 0 < Real.cos θ := lt_of_lt_of_le (by norm_num) (cos_archAngle_ge ht.le)
        have := mul_pos ((legHeight_deriv hη hK hb t).2 ht) hc
        linarith
      · rw [hzero t (by linarith), zero_sub]
        have hc : Real.cos θ < 0 := by
          rw [show θ = π - archAngle (1 - t) by rw [archAngle_one_sub]; ring, Real.cos_pi_sub]
          linarith [cos_archAngle_ge (t := 1 - t) (by linarith)]
        have := mul_pos ((legHeight_deriv hη hK hb (1 - t)).2 (by linarith)) (neg_pos.2 hc)
        linarith
    · push Not at hout
      have hd : 0 < deriv archAngle t :=
        deriv_archAngle_pos ⟨by linarith, by linarith⟩
      have h1 : 0 ≤
          (deriv (legHeight y₀ η K) t - deriv (legHeight y₀ η K) (1 - t)) * Real.cos θ := by
        rcases le_or_gt t (1 / 2) with ht | ht
        · rw [hzero (1 - t) (by linarith), sub_zero]
          obtain ⟨ha, ha'⟩ := archAngle_mem ht
          exact mul_nonneg (legHeight_deriv hη hK hb t).1
            (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ha')
        · rw [hzero t (by linarith), zero_sub]
          obtain ⟨ha, ha'⟩ := archAngle_mem (t := 1 - t) (by linarith)
          have : Real.cos θ ≤ 0 := by
            rw [show θ = π - archAngle (1 - t) by rw [archAngle_one_sub]; ring, Real.cos_pi_sub]
            linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le
              (by linarith [Real.pi_pos] : -(π / 2) ≤ archAngle (1 - t)) ha']
          nlinarith [(legHeight_deriv hη hK hb (1 - t)).1]
      have := mul_pos hR hd
      linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (0 : ℝ) < 1 / 20 * ((R + z.im / 20) * deriv archAngle t +
      (deriv (legHeight y₀ η K) t - deriv (legHeight y₀ η K) (1 - t)) * Real.cos θ) := by positivity
    _ = _ := by linear_combination (-(1 / 20) * (R + z.im / 20) * deriv archAngle t) * hsc

omit hη hK hb in
/-- The second half of a loop mirrors the first. -/
theorem archMap_one_sub (z : ℂ) :
    archMap R y₀ η K ⟨1 - z.re, z.im⟩ =
      ⟨-(archMap R y₀ η K z).re, (archMap R y₀ η K z).im⟩ := by
  apply Complex.ext <;>
    simp [archMap, ruledMap, archAngle_one_sub, Real.cos_pi_sub, Real.sin_pi_sub] <;> ring

omit hη hK hb in
/-- The values along a loop. -/
theorem archMap_apply (z : ℂ) :
    archMap R y₀ η K z = ⟨-((R + z.im / 20) * Real.cos (archAngle z.re)),
      legHeight y₀ η K z.re + legHeight y₀ η K (1 - z.re) +
        (R + z.im / 20) * Real.sin (archAngle z.re)⟩ := by
  apply Complex.ext <;> simp [archMap, ruledMap] <;> ring

/-- A loop does not cross itself. -/
theorem injOn_archMap : InjOn (archMap R y₀ η K) {z | 0 < R + z.im / 20} := by
  -- the first half, then the second by the mirror
  have key : ∀ z w : ℂ, 0 < R + z.im / 20 → 0 < R + w.im / 20 → z.re ≤ 1 / 2 → w.re ≤ 1 / 2 →
      archMap R y₀ η K z = archMap R y₀ η K w → z = w := by
    intro z w hz hw hz2 hw2 h
    wlog hle : z.re ≤ w.re generalizing z w
    · exact (this w z hw hz hw2 hz2 h.symm (le_of_not_ge hle)).symm
    rw [archMap_apply, archMap_apply, legHeight_eq_zero (t := 1 - z.re) (by linarith),
      legHeight_eq_zero (t := 1 - w.re) (by linarith), add_zero, add_zero, Complex.ext_iff] at h
    obtain ⟨hx, hy'⟩ := h
    simp only [neg_inj] at hx
    obtain ⟨ha0, ha1⟩ := archAngle_mem hz2
    obtain ⟨hb0, hb1⟩ := archAngle_mem hw2
    have hab := monotone_archAngle hle
    have hmh := monotone_legHeight hη hK hb hle
    have hca := Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos]) hab
    have hsa := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb1 hab
    have hcb : 0 ≤ Real.cos (archAngle w.re) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hb1
    have hsb : 0 ≤ Real.sin (archAngle w.re) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
    -- the distance is the same
    have hrr : z.im ≤ w.im ∧ (z.im = w.im →
        archAngle z.re = archAngle w.re ∧ legHeight y₀ η K z.re = legHeight y₀ η K w.re) := by
      have hle' : (R + z.im / 20) ≤ R + w.im / 20 := by
        by_contra hlt
        rcases hcb.eq_or_lt with hc | hc
        · -- both at the top
          rw [← hc, mul_zero] at hx
          have hca0 : Real.cos (archAngle z.re) = 0 :=
            (mul_eq_zero.1 hx).resolve_left hz.ne'
          have : archAngle z.re = π / 2 :=
            Real.injOn_cos ⟨ha0, by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (by rw [hca0, Real.cos_pi_div_two])
          have hb : archAngle w.re = π / 2 := le_antisymm hb1 (this ▸ hab)
          have ht : 3 / 16 ≤ z.re := by
            by_contra hlt'
            have := cos_archAngle_ge (le_of_not_ge hlt')
            linarith
          rw [legHeight_eq_zero ht, legHeight_eq_zero (ht.trans hle), this, hb,
            Real.sin_pi_div_two] at hy'
          linarith
        · nlinarith
      refine ⟨by linarith, fun he => ?_⟩
      rw [he] at hx hy'
      have hc : Real.cos (archAngle z.re) = Real.cos (archAngle w.re) :=
        mul_left_cancel₀ hw.ne' hx
      have hθ := Real.injOn_cos ⟨ha0, by linarith [Real.pi_pos]⟩
        ⟨hb0, by linarith [Real.pi_pos]⟩ hc
      refine ⟨hθ, ?_⟩
      rw [hθ] at hy'
      linarith
    obtain ⟨hs, hrest⟩ := hrr
    have hse : z.im = w.im := by
      by_contra hne
      have hlt : z.im < w.im := lt_of_le_of_ne hs hne
      have h1 : (R + z.im / 20) * Real.sin (archAngle z.re) ≤
          (R + w.im / 20) * Real.sin (archAngle w.re) :=
        mul_le_mul (by linarith) hsa (Real.sin_nonneg_of_nonneg_of_le_pi ha0
          (by linarith [Real.pi_pos])) hw.le
      have h2 : (R + z.im / 20) * Real.sin (archAngle w.re) ≤
          (R + w.im / 20) * Real.sin (archAngle w.re) := by nlinarith
      have h3 : (R + z.im / 20) * Real.sin (archAngle z.re) ≤
          (R + z.im / 20) * Real.sin (archAngle w.re) := mul_le_mul_of_nonneg_left hsa hz.le
      have h4 : (R + w.im / 20) * Real.sin (archAngle w.re) =
          (R + z.im / 20) * Real.sin (archAngle w.re) := by linarith
      have h5 : Real.sin (archAngle w.re) = 0 := by
        rcases hsb.eq_or_lt with e | e
        · exact e.symm
        · nlinarith
      have h6 : Real.cos (archAngle w.re) = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (archAngle w.re)]
      rw [h6, mul_one] at hx
      nlinarith [Real.cos_le_one (archAngle z.re)]
    obtain ⟨hθ, hL⟩ := hrest hse
    refine Complex.ext ?_ hse
    rcases lt_or_ge z.re (3 / 16) with ht | ht
    · by_contra hne
      have hlt : z.re < w.re := lt_of_le_of_ne hle hne
      have hm : legHeight y₀ η K z.re < legHeight y₀ η K (min w.re (3 / 16)) := by
        refine strictMonoOn_of_deriv_pos (convex_Iic (3 / 16))
          contDiff_legHeight.continuous.continuousOn (fun s hs => ?_) (mem_Iic.2 ht.le)
          (mem_Iic.2 (min_le_right _ _)) (lt_min hlt ht)
        rw [interior_Iic] at hs
        exact (legHeight_deriv hη hK hb s).2 hs
      linarith [monotone_legHeight hη hK hb (min_le_left w.re (3 / 16))]
    · exact strictMonoOn_archAngle.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ
  intro z hz w hw h
  simp only [mem_ofPred_eq] at hz hw
  have hm : ∀ u : ℂ, (⟨1 - (⟨1 - u.re, u.im⟩ : ℂ).re, (⟨1 - u.re, u.im⟩ : ℂ).im⟩ : ℂ) = u :=
    fun u => Complex.ext (by simp) rfl
  have hsign : ∀ u : ℂ, 0 < R + u.im / 20 →
      (u.re ≤ 1 / 2 → (archMap R y₀ η K u).re ≤ 0) ∧
      (1 / 2 < u.re → 0 ≤ (archMap R y₀ η K u).re) ∧
      ((archMap R y₀ η K u).re = 0 → archAngle u.re = π / 2) := fun u hu => by
    rw [archMap_apply]
    refine ⟨fun ht => ?_, fun ht => ?_, fun h0 => ?_⟩
    · obtain ⟨h0, h1⟩ := archAngle_mem ht
      simp only [neg_nonpos]
      exact mul_nonneg hu.le
        (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1)
    · obtain ⟨h0, h1⟩ := archAngle_mem (t := 1 - u.re) (by linarith)
      simp only [neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos hu.le ?_
      rw [show archAngle u.re = π - archAngle (1 - u.re) by rw [archAngle_one_sub]; ring,
        Real.cos_pi_sub]
      linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [Real.pi_pos] : -(π / 2) ≤ archAngle (1 - u.re)) h1]
    · have hc : Real.cos (archAngle u.re) = 0 :=
        (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hu.ne'
      have hmem : archAngle u.re ∈ Icc 0 π :=
        ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
          mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)⟩
      exact Real.injOn_cos hmem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by rw [hc, Real.cos_pi_div_two])
  rcases le_or_gt z.re (1 / 2) with hz2 | hz2 <;> rcases le_or_gt w.re (1 / 2) with hw2 | hw2
  · exact key z w hz hw hz2 hw2 h
  · exfalso
    have h1 := (hsign z hz).1 hz2
    have h2 := (hsign w hw).2.1 hw2
    rw [h] at h1
    have e := (hsign w hw).2.2 (le_antisymm h1 h2)
    have e' := archAngle_one_sub w.re
    have hwb : w.re ≤ 27 / 32 := by
      by_contra hc
      rw [e, archAngle_eq_zero (by linarith)] at e'
      linarith [Real.pi_pos]
    have := strictMonoOn_archAngle.injOn (x₁ := w.re) (x₂ := 1 / 2)
      ⟨by linarith, hwb⟩ ⟨by norm_num, by norm_num⟩ (by rw [e, archAngle_half])
    linarith
  · exfalso
    have h1 := (hsign w hw).1 hw2
    have h2 := (hsign z hz).2.1 hz2
    rw [← h] at h1
    have e := (hsign z hz).2.2 (le_antisymm h1 h2)
    have e' := archAngle_one_sub z.re
    have hzb : z.re ≤ 27 / 32 := by
      by_contra hc
      rw [e, archAngle_eq_zero (by linarith)] at e'
      linarith [Real.pi_pos]
    have := strictMonoOn_archAngle.injOn (x₁ := z.re) (x₂ := 1 / 2)
      ⟨by linarith, hzb⟩ ⟨by norm_num, by norm_num⟩ (by rw [e, archAngle_half])
    linarith
  · have h' : archMap R y₀ η K ⟨1 - z.re, z.im⟩ = archMap R y₀ η K ⟨1 - w.re, w.im⟩ := by
      rw [archMap_one_sub, archMap_one_sub, h]
    have e := key _ _ (by simpa using hz) (by simpa using hw) (by simp; linarith)
      (by simp; linarith) h'
    rw [← hm z, ← hm w, e]

omit hη hK hb in
/-- Near its beginning a loop goes straight up. -/
theorem archMap_start {z : ℂ} (h : z.re ≤ 1 / 32) :
    archMap R y₀ η K z = ⟨-(R + z.im / 20), y₀ + η * z.re⟩ := by
  rw [archMap_apply, archAngle_eq_zero (by linarith), legHeight_eq_zero (t := 1 - z.re)
    (by linarith), legHeight, legShare, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

omit hη hK hb in
/-- Near its end a loop goes straight down. -/
theorem archMap_end {z : ℂ} (h : 31 / 32 ≤ z.re) :
    archMap R y₀ η K z = ⟨R + z.im / 20, y₀ + η * (1 - z.re)⟩ := by
  have h1 := archMap_one_sub (R := R) (y₀ := y₀) (η := η) (K := K) ⟨1 - z.re, z.im⟩
  simp only [sub_sub_cancel, Complex.eta] at h1
  rw [h1, archMap_start (z := ⟨1 - z.re, z.im⟩) (show 1 - z.re ≤ 1 / 32 by linarith)]
  simp

omit hη hK hb in
/-- At the part `1 / 8` a loop has climbed by `η / 8 + K`. -/
theorem legHeight_eighth : legHeight y₀ η K (1 / 8) = y₀ + η / 8 + K := by
  rw [legHeight, legShare, Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- The straight part rises strictly. -/
theorem strictMonoOn_legHeight : StrictMonoOn (legHeight y₀ η K) (Iic (3 / 16)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_legHeight.continuous.continuousOn
    fun s hs => ?_
  rw [interior_Iic] at hs
  exact (legHeight_deriv hη hK hb s).2 hs

/-- The height of a loop on its first half. -/
theorem height_bounds {t s : ℝ} (hR : 0 < R + s / 20) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (archMap R y₀ η K ⟨t, s⟩).im ∈ Icc y₀ (R + s / 20) ∧
    ((archMap R y₀ η K ⟨t, s⟩).im = y₀ → t = 0) ∧
    (t ≤ 1 / 8 → archMap R y₀ η K ⟨t, s⟩ = ⟨-(R + s / 20), legHeight y₀ η K t⟩ ∧
      (archMap R y₀ η K ⟨t, s⟩).im ≤ y₀ + η / 8 + K ∧
      ((archMap R y₀ η K ⟨t, s⟩).im = y₀ + η / 8 + K → t = 1 / 8)) ∧
    (1 / 8 ≤ t → y₀ + η / 8 + K ≤ (archMap R y₀ η K ⟨t, s⟩).im ∧
      ((archMap R y₀ η K ⟨t, s⟩).im = y₀ + η / 8 + K → t = 1 / 8)) := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨ha, ha'⟩ := archAngle_mem ht1
  have hsin : 0 ≤ (R + s / 20) * Real.sin (archAngle t) :=
    mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]))
  have hsin1 : (R + s / 20) * Real.sin (archAngle t) ≤ R + s / 20 :=
    mul_le_of_le_one_right hR.le (Real.sin_le_one _)
  have him : (archMap R y₀ η K ⟨t, s⟩).im =
      legHeight y₀ η K t + (R + s / 20) * Real.sin (archAngle t) := by
    rw [archMap_apply, legHeight_eq_zero (t := 1 - t) (by linarith), add_zero]
  have h0 : legHeight y₀ η K 0 = y₀ := by
    rw [legHeight, legShare, Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  have hm := monotone_legHeight hη hK hb
  have hsm := strictMonoOn_legHeight hη hK hb
  have heq : ∀ u, u < 3 / 16 → u ≤ t → legHeight y₀ η K t = legHeight y₀ η K u → t = u := by
    intro u hu hut e
    by_contra hne
    have := hsm hu.le (mem_Iic.2 (min_le_right t _))
      (lt_min (lt_of_le_of_ne hut (Ne.symm hne)) hu)
    linarith [hm (min_le_left t (3 / 16))]
  rw [him]
  refine ⟨⟨?_, ?_⟩, fun e => heq 0 (by norm_num) ht0 ?_, fun h8 => ?_, fun h8 => ⟨?_, fun e => ?_⟩⟩
  · linarith [hm ht0]
  · linarith [legHeight_nonpos hη hK hb t]
  · linarith [hm ht0]
  · have hθ := archAngle_eq_zero (t := t) (by linarith)
    have hz : archMap R y₀ η K ⟨t, s⟩ = ⟨-(R + s / 20), legHeight y₀ η K t⟩ := by
      apply Complex.ext
      · rw [archMap_apply]
        simp [hθ]
      · rw [him, hθ]
        simp
    refine ⟨hz, ?_, fun e => ?_⟩ <;> rw [hθ, Real.sin_zero, mul_zero, add_zero] at *
    · exact legHeight_eighth (y₀ := y₀) (η := η) (K := K) ▸ hm h8
    · rw [← legHeight_eighth (y₀ := y₀) (η := η) (K := K)] at e
      by_contra hne
      linarith [hsm (mem_Iic.2 (h8.trans (by norm_num))) (mem_Iic.2 (by norm_num))
        (lt_of_le_of_ne h8 hne)]
  · linarith [hm h8, legHeight_eighth (y₀ := y₀) (η := η) (K := K)]
  · refine heq (1 / 8) (by norm_num) h8 ?_
    linarith [hm h8, legHeight_eighth (y₀ := y₀) (η := η) (K := K)]

/-- **Where a loop lies.** -/
theorem archMap_bounds {z : ℂ} (hR : 0 < R + z.im / 20) (ht : z.re ∈ Icc (0 : ℝ) 1) :
    |(archMap R y₀ η K z).re| ≤ R + z.im / 20 ∧
    (archMap R y₀ η K z).im ∈ Icc y₀ (R + z.im / 20) ∧
    ((archMap R y₀ η K z).im = y₀ → z.re = 0 ∨ z.re = 1) := by
  refine ⟨?_, ?_⟩
  · rw [archMap_apply, abs_neg, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (Real.abs_cos_le_one _)
  obtain ⟨h0, h1⟩ := ht
  rcases le_or_gt z.re (1 / 2) with h | h
  · obtain ⟨a, b, -⟩ := height_bounds hη hK hb hR (t := z.re) ⟨h0, h⟩
    exact ⟨a, fun e => .inl (b e)⟩
  · obtain ⟨a, b, -⟩ := height_bounds hη hK hb hR (t := 1 - z.re) ⟨by linarith, by linarith⟩
    rw [archMap_one_sub] at a b
    exact ⟨a, fun e => .inr (by linarith [b e])⟩

/-- **The legs of a loop.** -/
theorem archMap_leg {z : ℂ} (hR : 0 < R + z.im / 20) (ht : z.re ∈ Icc (0 : ℝ) 1)
    (h8 : z.re ≤ 1 / 8 ∨ 7 / 8 ≤ z.re) :
    (archMap R y₀ η K z).im ∈ Icc y₀ (y₀ + η / 8 + K) ∧
    (z.re ≤ 1 / 8 → (archMap R y₀ η K z).re = -(R + z.im / 20)) ∧
    (7 / 8 ≤ z.re → (archMap R y₀ η K z).re = R + z.im / 20) ∧
    ((archMap R y₀ η K z).im = y₀ + η / 8 + K → z.re = 1 / 8 ∨ z.re = 7 / 8) := by
  obtain ⟨h0, h1⟩ := ht
  rcases h8 with h | h
  · obtain ⟨a, -, c, -⟩ := height_bounds hη hK hb hR (t := z.re) ⟨h0, by linarith⟩
    obtain ⟨e1, e2, e3⟩ := c h
    exact ⟨⟨a.1, e2⟩, fun _ => congrArg Complex.re e1, fun h' => by linarith,
      fun e => .inl (e3 e)⟩
  · obtain ⟨a, -, c, -⟩ := height_bounds hη hK hb hR (t := 1 - z.re) ⟨by linarith, by linarith⟩
    obtain ⟨e1, e2, e3⟩ := c (by linarith)
    have e1' := congrArg Complex.re e1
    rw [archMap_one_sub] at a e1' e2 e3
    simp only [neg_inj] at e1'
    exact ⟨⟨a.1, e2⟩, fun h' => by linarith, fun _ => e1', fun e => .inr (by linarith [e3 e])⟩

/-- **Over the top of a loop.** -/
theorem archMap_top {z : ℂ} (hR : 107 / 100 ≤ R + z.im / 20)
    (h8 : z.re ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    y₀ + η / 8 + K ≤ (archMap R y₀ η K z).im ∧
    ((archMap R y₀ η K z).im = y₀ + η / 8 + K → z.re = 1 / 8 ∨ z.re = 7 / 8) ∧
    1 < (archMap R y₀ η K z).re ^ 2 + max (archMap R y₀ η K z).im 0 ^ 2 := by
  have key : ∀ u : ℂ, 107 / 100 ≤ R + u.im / 20 → u.re ∈ Icc (1 / 8 : ℝ) (1 / 2) →
      1 < (archMap R y₀ η K u).re ^ 2 + max (archMap R y₀ η K u).im 0 ^ 2 := fun u hu hut => by
    rw [archMap_apply, legHeight_eq_zero (t := 1 - u.re) (by linarith [hut.2]), add_zero]
    rcases le_or_gt u.re (3 / 16) with h | h
    · have hc := cos_archAngle_ge h
      have : 1 < ((R + u.im / 20) * Real.cos (archAngle u.re)) ^ 2 := by
        have : 101 / 100 ≤ (R + u.im / 20) * Real.cos (archAngle u.re) := by nlinarith
        nlinarith
      simp only [neg_sq]
      nlinarith [sq_nonneg (max (legHeight y₀ η K u.re +
        (R + u.im / 20) * Real.sin (archAngle u.re)) 0)]
    · obtain ⟨ha, ha'⟩ := archAngle_mem hut.2
      rw [legHeight_eq_zero h.le, zero_add, max_eq_left (mul_nonneg (by linarith)
        (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])))]
      simp only [neg_sq, mul_pow]
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      nlinarith
  rcases le_or_gt z.re (1 / 2) with h | h
  · obtain ⟨-, -, -, d⟩ := height_bounds hη hK hb (s := z.im) (t := z.re) (R := R)
      (by linarith) ⟨by linarith [h8.1], h⟩
    exact ⟨(d h8.1).1, fun e => .inl ((d h8.1).2 e), key z hR ⟨h8.1, h⟩⟩
  · obtain ⟨-, -, -, d⟩ := height_bounds hη hK hb (s := z.im) (t := 1 - z.re) (R := R)
      (by linarith) ⟨by linarith [h8.2], by linarith⟩
    have k := key ⟨1 - z.re, z.im⟩ hR ⟨by linarith [h8.2], by linarith⟩
    obtain ⟨d1, d2⟩ := d (by linarith [h8.2])
    rw [archMap_one_sub] at d1 d2 k
    exact ⟨d1, fun e => .inr (by linarith [d2 e]), by simpa using k⟩

omit hη hK hb in
/-- **A loop crosses the vertical through its middle only at its top.** -/
theorem archMap_apex {z : ℂ} (hR : 0 < R + z.im / 20) (h : (archMap R y₀ η K z).re = 0) :
    (archMap R y₀ η K z).im = R + z.im / 20 := by
  rw [archMap_apply] at h ⊢
  have hc : Real.cos (archAngle z.re) = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left hR.ne'
  have hmem : archAngle z.re ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)⟩
  have hθ : archAngle z.re = π / 2 := Real.injOn_cos hmem
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hc, Real.cos_pi_div_two])
  have h1 : 3 / 16 ≤ z.re := le_of_not_gt fun ht => by linarith [cos_archAngle_ge ht.le]
  have h2 : 3 / 16 ≤ 1 - z.re := le_of_not_gt fun ht => by
    have := cos_archAngle_ge ht.le
    rw [archAngle_one_sub, Real.cos_pi_sub] at this
    linarith
  rw [legHeight_eq_zero h1, legHeight_eq_zero h2, hθ, Real.sin_pi_div_two]
  ring

end Canon.BHMVPlanar

end
