/-
A polar chart of a half plane, round circles of the plane and circles with a radial bump.
-/
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Models of circles in the plane

The chart `halfPlaneChart` of the half plane `x > 0` sends a point to the negative of its slope and
the logarithm to base `2` of its distance from the origin.  In it the circle of radius `1` is the
line `y = 0`, the circle of radius `2` the line `y = 1`, and the circle of radius `1` with a radial
bump is the graph of the bump.

## Main definitions

* `Export.PlaneModel.planeCircle R`: the circle of radius `R` about the origin.
* `Export.PlaneModel.halfPlaneChart`: the polar chart of the half plane `x > 0`.
* `Export.PlaneModel.bentChart`: that chart followed by a homeomorphism that is no diffeomorphism.
* `Export.PlaneModel.bumpCircle h`: the circle of radius `1` with the bump `h` in that chart.
* `Export.PlaneModel.leftCircle a`: the circle of radius `1` about `(a, 0)`.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Export.PlaneModel

/-- The circle of radius `R` about the origin of the plane. -/
def planeCircle (R : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * (u : ℂ).re, R * (u : ℂ).im]

theorem planeCircle_zero_apply (R : ℝ) (u : Circle) : planeCircle R u 0 = R * (u : ℂ).re := rfl

theorem planeCircle_one_apply (R : ℝ) (u : Circle) : planeCircle R u 1 = R * (u : ℂ).im := rfl

theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  linarith

theorem sq_planeCircle (R : ℝ) (u : Circle) :
    planeCircle R u 0 ^ 2 + planeCircle R u 1 ^ 2 = R ^ 2 := by
  rw [planeCircle_zero_apply, planeCircle_one_apply, mul_pow, mul_pow, ← mul_add,
    re_sq_add_im_sq, mul_one]

/-- The direction of a point of the plane, `1` at the origin. -/
def direction (p : EuclideanSpace ℝ (Fin 2)) : Circle :=
  Circle.exp (Complex.arg ⟨p 0, p 1⟩)

theorem planeCircle_direction {R : ℝ} (hR : 0 < R) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 ^ 2 + p 1 ^ 2 = R ^ 2) : planeCircle R (direction p) = p := by
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hp, Real.sqrt_sq hR.le]
  ext i
  fin_cases i
  · have h := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at h
    simpa [planeCircle, direction, Complex.exp_ofReal_mul_I_re] using h
  · have h := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    rw [hn] at h
    simpa [planeCircle, direction, Complex.exp_ofReal_mul_I_im] using h

theorem mem_range_planeCircle_iff {R : ℝ} (hR : 0 < R) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ range (planeCircle R) ↔ p 0 ^ 2 + p 1 ^ 2 = R ^ 2 :=
  ⟨fun ⟨u, hu⟩ => hu ▸ sq_planeCircle R u, fun h => ⟨_, planeCircle_direction hR h⟩⟩

theorem circleSet_const {X : Type*} (γ : Circle → X) :
    circleSet (fun _ : Fin 1 => γ) = range γ :=
  iUnion_const _

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- The polar chart of the half plane `x > 0`: minus the slope, and the logarithm to base `2` of
the distance from the origin. -/
def halfPlaneChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun p := !₂[-(p 1 / p 0), Real.log (p 0 ^ 2 + p 1 ^ 2) / (2 * Real.log 2)]
  invFun q := !₂[Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2),
    -(q 0) * (Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2))]
  source := {p | 0 < p 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := by
    show 0 < Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2)
    positivity
  left_inv' p hp := by
    have hp' : 0 < p 0 := hp
    have hq : 0 < p 0 ^ 2 + p 1 ^ 2 := by positivity
    have hs : √(1 + (-(p 1 / p 0)) ^ 2) = √(p 0 ^ 2 + p 1 ^ 2) / p 0 := by
      rw [show 1 + (-(p 1 / p 0)) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / p 0 ^ 2 by field_simp,
        Real.sqrt_div hq.le, Real.sqrt_sq hp'.le]
    have he : Real.exp (Real.log (p 0 ^ 2 + p 1 ^ 2) / (2 * Real.log 2) * Real.log 2) =
        √(p 0 ^ 2 + p 1 ^ 2) := by
      rw [← Real.exp_log (Real.sqrt_pos.2 hq), Real.log_sqrt hq.le]
      congr 1
      field_simp [log_two_pos.ne']
    have hne : √(p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    ext i
    fin_cases i
    · show Real.exp (Real.log (p 0 ^ 2 + p 1 ^ 2) / (2 * Real.log 2) * Real.log 2) /
        √(1 + (-(p 1 / p 0)) ^ 2) = p 0
      rw [hs, he]
      field_simp
    · show -(-(p 1 / p 0)) *
        (Real.exp (Real.log (p 0 ^ 2 + p 1 ^ 2) / (2 * Real.log 2) * Real.log 2) /
          √(1 + (-(p 1 / p 0)) ^ 2)) = p 1
      rw [hs, he]
      field_simp
  right_inv' q _ := by
    have hs : √(1 + q 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hq : (Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2)) ^ 2 +
        (-(q 0) * (Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2))) ^ 2 =
          Real.exp (q 1 * Real.log 2) ^ 2 := by
      rw [mul_pow, neg_sq, ← one_add_mul, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    ext i
    fin_cases i
    · simp
      field_simp
    · show Real.log ((Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2)) ^ 2 +
        (-(q 0) * (Real.exp (q 1 * Real.log 2) / √(1 + q 0 ^ 2))) ^ 2) / (2 * Real.log 2) = q 1
      rw [hq, Real.log_pow, Real.log_exp]
      push_cast
      field_simp [log_two_pos.ne']
  open_source := isOpen_lt continuous_const
    (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    have hp' : 0 < p 0 := hp
    have : 0 < p 0 ^ 2 + p 1 ^ 2 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := positivity)
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    fun_prop (disch := intro; positivity)

theorem mem_source_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ halfPlaneChart.source ↔ 0 < p 0 := Iff.rfl

theorem halfPlaneChart_zero_apply (p : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneChart p 0 = -(p 1 / p 0) := rfl

theorem halfPlaneChart_one_apply (p : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneChart p 1 = Real.log (p 0 ^ 2 + p 1 ^ 2) / (2 * Real.log 2) := rfl

theorem halfPlaneChart_one_eq_iff {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) (y : ℝ) :
    halfPlaneChart p 1 = y ↔ p 0 ^ 2 + p 1 ^ 2 = Real.exp (y * Real.log 2) ^ 2 := by
  have hq : 0 < p 0 ^ 2 + p 1 ^ 2 := by positivity
  rw [halfPlaneChart_one_apply, div_eq_iff (by positivity : (2 : ℝ) * Real.log 2 ≠ 0),
    ← Real.exp_nat_mul]
  constructor
  · intro h
    rw [← Real.exp_log hq, h]
    congr 1
    push_cast
    ring
  · intro h
    rw [h, Real.log_exp]
    push_cast
    ring

/-- The chart is smooth. -/
theorem halfPlaneChart_mem_maximalAtlas :
    halfPlaneChart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) := by
  refine halfPlaneChart.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn, contDiffOn_euclidean]
    intro i p hp
    have hp' : 0 < p 0 := hp
    have : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
    have h0 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) p :=
      contDiffAt_euclidean.1 contDiffAt_id 0
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) p :=
      contDiffAt_euclidean.1 contDiffAt_id 1
    refine ContDiffAt.contDiffWithinAt ?_
    fin_cases i
    · exact (h1.div h0 hp'.ne').neg
    · exact (((h0.pow 2).add (h1.pow 2)).log this).div_const _
  · rw [contMDiffOn_iff_contDiffOn, contDiffOn_euclidean]
    intro i q _
    have h0 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) q :=
      contDiffAt_euclidean.1 contDiffAt_id 0
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) q :=
      contDiffAt_euclidean.1 contDiffAt_id 1
    have hr := (h1.mul (contDiffAt_const (c := Real.log 2))).exp.div
      ((contDiffAt_const (c := (1 : ℝ)).add (h0.pow 2)).sqrt (by positivity))
      (by positivity : √(1 + q 0 ^ 2) ≠ 0)
    refine ContDiffAt.contDiffWithinAt ?_
    fin_cases i
    · exact hr
    · exact h0.neg.mul hr

/-- The chart is positive. -/
theorem halfPlaneChart_preservesAt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ halfPlaneChart.source) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      halfPlaneChart p := by
  have hp' : 0 < p 0 := hp
  have hq : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  have hL := log_two_pos.ne'
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hproj : ∀ k : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hd : DifferentiableAt ℝ halfPlaneChart p :=
    (((IsManifold.mem_maximalAtlas_iff_contMDiffOn _).1 halfPlaneChart_mem_maximalAtlas).1
      |>.contMDiffAt (halfPlaneChart.open_source.mem_nhds hp)).contDiffAt
      |>.differentiableAt (by simp)
  have hk : ∀ k : Fin 2, ∀ v, fderiv ℝ halfPlaneChart p v k =
      fderiv ℝ (fun y => halfPlaneChart y k) p v := fun k v => by
    have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
      hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
    rw [h1.fderiv]
    rfl
  have e0 := ((hproj 1).fun_mul ((hasFDerivAt_inv hp'.ne').comp p (hproj 0))).fun_neg
  simp only [Function.comp_def] at e0
  have e1 := ((((hproj 0).pow 2).fun_add ((hproj 1).pow 2)).log hq).const_mul
    ((2 * Real.log 2)⁻¹)
  have f0 : (fun y => halfPlaneChart y 0) = fun y => -(y 1 * (y 0)⁻¹) :=
    funext fun y => by rw [halfPlaneChart_zero_apply, div_eq_mul_inv]
  have f1 : (fun y => halfPlaneChart y 1) =
      fun y => (2 * Real.log 2)⁻¹ * Real.log (y 0 ^ 2 + y 1 ^ 2) :=
    funext fun y => by rw [halfPlaneChart_one_apply, div_eq_inv_mul]
  have d0 : fderiv ℝ (fun y => halfPlaneChart y 0) p = _ := f0 ▸ e0.fderiv
  have d1 : fderiv ℝ (fun y => halfPlaneChart y 1) p = _ := f1 ▸ e1.fderiv
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hk, d0, d1]
  simp
  field_simp
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), log_two_pos, mul_pos hp' hp']

/-- The function `t ↦ t + t |t|`, once but not twice differentiable, has derivative `1 + 2 |t|`. -/
theorem hasDerivAt_bend (t : ℝ) : HasDerivAt (fun s : ℝ => s + s * |s|) (1 + 2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((hasDerivAt_id t).fun_add
      ((hasDerivAt_id t).fun_mul (hasDerivAt_abs_neg ht))).congr_deriv ?_
    simp [abs_of_neg ht]
    ring
  · rw [hasDerivAt_iff_tendsto_slope, abs_zero, mul_zero, add_zero]
    refine tendsto_nhdsWithin_congr (f := fun s : ℝ => 1 + |s|) (fun s hs => ?_) ?_
    · have hs' : s ≠ 0 := hs
      rw [slope_def_field]
      field_simp
      ring
    · exact ((continuous_const.add continuous_abs).tendsto' 0 1 (by simp)).mono_left inf_le_left
  · refine ((hasDerivAt_id t).fun_add
      ((hasDerivAt_id t).fun_mul (hasDerivAt_abs_pos ht))).congr_deriv ?_
    simp [abs_of_pos ht]
    ring

/-- The homeomorphism `(x, y) ↦ (x + x |x|, y)` of the plane. -/
def bend : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun q := !₂[q 0 + q 0 * |q 0|, q 1]
  invFun q := !₂[2 * q 0 / (1 + √(1 + 4 * |q 0|)), q 1]
  left_inv q := by
    have h1 : |q 0 + q 0 * (|q 0|)| = |q 0| + |q 0| * |q 0| := by
      rw [← mul_one_add, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + |q 0|)]
      ring
    have hs : √(1 + 4 * |q 0 + q 0 * (|q 0|)|) = 1 + 2 * |q 0| := by
      rw [h1, show 1 + 4 * (|q 0| + |q 0| * |q 0|) = (1 + 2 * |q 0|) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    ext i
    fin_cases i
    · show 2 * (q 0 + q 0 * |q 0|) / (1 + √(1 + 4 * |q 0 + q 0 * (|q 0|)|)) = q 0
      rw [hs]
      field_simp
      ring
    · rfl
  right_inv q := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * |q 0|)
    have hp : 0 < 1 + √(1 + 4 * |q 0|) := by positivity
    have ha : |2 * q 0 / (1 + √(1 + 4 * |q 0|))| = (√(1 + 4 * |q 0|) - 1) / 2 := by
      rw [abs_div, abs_of_pos hp, abs_mul, abs_of_pos (two_pos (α := ℝ)), div_eq_iff hp.ne']
      nlinarith
    ext i
    fin_cases i
    · show 2 * q 0 / (1 + √(1 + 4 * |q 0|)) + 2 * q 0 / (1 + √(1 + 4 * |q 0|)) *
        |2 * q 0 / (1 + √(1 + 4 * |q 0|))| = q 0
      rw [ha]
      field_simp
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Continuous.div₀ (by fun_prop) (by fun_prop) fun q => by positivity
    · show Continuous fun q : EuclideanSpace ℝ (Fin 2) => q 1
      fun_prop

theorem bend_zero_apply (q : EuclideanSpace ℝ (Fin 2)) : bend q 0 = q 0 + q 0 * |q 0| := rfl

theorem bend_one_apply (q : EuclideanSpace ℝ (Fin 2)) : bend q 1 = q 1 := rfl

/-- The bend is differentiable. -/
theorem bend_differentiableAt (q : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ bend q :=
  differentiableAt_euclidean.2 fun i => by
    have hproj : ∀ k : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := fun k =>
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · exact ((hasDerivAt_bend (q 0)).comp_hasFDerivAt
        (f := fun y : EuclideanSpace ℝ (Fin 2) => y 0) q (hproj 0)).differentiableAt
    · exact (hproj 1).differentiableAt

/-- The bend preserves orientation. -/
theorem bend_preservesAt (q : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) bend q := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hproj : ∀ k : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h0 : HasFDerivAt (fun y => bend y 0) ((1 + 2 * |q 0|) •
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q :=
    (hasDerivAt_bend (q 0)).comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 2) => y 0) q
      (hproj 0)
  have h1 : HasFDerivAt (fun y => bend y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := hproj 1
  have hd : DifferentiableAt ℝ bend q := bend_differentiableAt q
  have hk : ∀ k : Fin 2, ∀ v, fderiv ℝ bend q v k = fderiv ℝ (fun y => bend y k) q v :=
    fun k v => by
    have h := ((hasFDerivWithinAt_euclidean (t := univ)).1
      hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
    rw [h.fderiv]
    rfl
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hk, h0.fderiv, h1.fderiv]
  simp
  positivity

/-- The polar chart followed by the bend: a chart of the topological plane only. -/
def bentChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  halfPlaneChart.trans bend.toOpenPartialHomeomorph

theorem bentChart_source : bentChart.source = halfPlaneChart.source := by
  simp [bentChart]

theorem bentChart_target : bentChart.target = univ := by
  simp [bentChart, halfPlaneChart]

theorem bentChart_one_apply (p : EuclideanSpace ℝ (Fin 2)) :
    bentChart p 1 = halfPlaneChart p 1 := rfl

/-- The bent chart is positive. -/
theorem bentChart_preservesAt {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ bentChart.source) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      bentChart p := by
  rw [bentChart_source] at hp
  exact Manifold.Orientation.PreservesAt.comp (f := halfPlaneChart) (g := bend) (bend_preservesAt _) (halfPlaneChart_preservesAt hp)
    (bend_differentiableAt _).mdifferentiableAt
    ((((IsManifold.mem_maximalAtlas_iff_contMDiffOn _).1 halfPlaneChart_mem_maximalAtlas).1
      |>.contMDiffAt (halfPlaneChart.open_source.mem_nhds hp)).mdifferentiableAt (by simp))

/-- The bent chart is not smooth. -/
theorem bentChart_notMem_maximalAtlas :
    bentChart ∉ IsManifold.maximalAtlas (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) := fun h => by
  have hb := ((IsManifold.mem_maximalAtlas_iff_contMDiffOn _).1 h).1
  have hs := ((IsManifold.mem_maximalAtlas_iff_contMDiffOn _).1 halfPlaneChart_mem_maximalAtlas).2
  rw [contMDiffOn_iff_contDiffOn] at hb hs
  rw [bentChart_source] at hb
  have hc : ContDiff ℝ ∞ bend := by
    rw [← contDiffOn_univ]
    refine (hb.comp hs fun q hq => halfPlaneChart.map_target hq).congr fun q hq => ?_
    show bend q = bend (halfPlaneChart (halfPlaneChart.symm q))
    rw [halfPlaneChart.right_inv (mem_univ q)]
  have hg : ContDiff ℝ ∞ fun t : ℝ => t + t * |t| :=
    ((contDiff_euclidean.1 hc 0).comp (contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ fun t : ℝ => !₂[t, 0]))
  have hd : Differentiable ℝ (deriv fun t : ℝ => t + t * |t|) :=
    (contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)
  refine not_differentiableAt_abs_zero (((hd 0).const_mul (2⁻¹ : ℝ)).sub_const 2⁻¹
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  show |t| = 2⁻¹ * deriv (fun s : ℝ => s + s * |s|) t - 2⁻¹
  rw [(hasDerivAt_bend t).deriv]
  ring

/-- The circle of radius `1` with the bump `h` in the half plane chart. -/
def bumpCircle (h : ℝ → ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < (u : ℂ).re then
    planeCircle (Real.exp (h (-((u : ℂ).im / (u : ℂ).re)) * Real.log 2)) u
  else planeCircle 1 u

theorem mem_range_bumpCircle_iff (h : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    p ∈ range (bumpCircle h) ↔ halfPlaneChart p 1 = h (halfPlaneChart p 0) := by
  rw [halfPlaneChart_one_eq_iff hp, halfPlaneChart_zero_apply]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : 0 < (u : ℂ).re
    · have : bumpCircle h u =
          planeCircle (Real.exp (h (-((u : ℂ).im / (u : ℂ).re)) * Real.log 2)) u := if_pos hu
      rw [this, sq_planeCircle, planeCircle_zero_apply, planeCircle_one_apply,
        mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    · exfalso
      rw [bumpCircle, if_neg hu, planeCircle_zero_apply, one_mul] at hp
      exact hu hp
  · intro hc
    set R := Real.exp (h (-(p 1 / p 0)) * Real.log 2) with hR
    have hp' := planeCircle_direction (Real.exp_pos _) hc
    refine ⟨direction p, ?_⟩
    have h0 : R * ((direction p : Circle) : ℂ).re = p 0 := congrArg (fun v => v 0) hp'
    have h1 : R * ((direction p : Circle) : ℂ).im = p 1 := congrArg (fun v => v 1) hp'
    have hu : 0 < ((direction p : Circle) : ℂ).re :=
      pos_of_mul_pos_right (h0.symm ▸ hp) (Real.exp_pos _).le
    have hs : ((direction p : Circle) : ℂ).im / ((direction p : Circle) : ℂ).re = p 1 / p 0 := by
      rw [← h0, ← h1, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    rw [bumpCircle, if_pos hu, hs]
    exact hp'

theorem mem_range_bumpCircle_iff_of_nonpos (h : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 ≤ 0) : p ∈ range (bumpCircle h) ↔ p ∈ range (planeCircle 1) := by
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : 0 < (u : ℂ).re
    · exfalso
      rw [bumpCircle, if_pos hu, planeCircle_zero_apply] at hp
      exact (mul_pos (Real.exp_pos _) hu).not_ge hp
    · exact ⟨u, (if_neg hu).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u, if_neg ?_⟩
    rw [planeCircle_zero_apply, one_mul] at hp
    exact hp.not_gt

/-- Off the half plane a bump that vanishes for slopes of absolute value at least `7/5` and is
nowhere negative leaves the unit circle unchanged. -/
theorem eventually_mem_range_bumpCircle_iff {h : ℝ → ℝ}
    (h0 : ∀ x, 49 / 25 ≤ x ^ 2 → h x = 0) (hn : ∀ x, 0 ≤ h x)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ≤ 0) :
    ∀ᶠ y in 𝓝 p, y ∈ range (bumpCircle h) ↔ y ∈ range (planeCircle 1) := by
  rcases hp.lt_or_eq with hp | hp
  · filter_upwards [(isOpen_lt (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _))
      continuous_const).mem_nhds hp] with y hy
    exact mem_range_bumpCircle_iff_of_nonpos h (le_of_lt hy)
  · by_cases hp1 : p 1 = 0
    · have hmem : p 0 ^ 2 + p 1 ^ 2 < 1 := by rw [hp, hp1]; norm_num
      filter_upwards [(isOpen_lt (by fun_prop :
          Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 ^ 2 + y 1 ^ 2)
          continuous_const).mem_nhds hmem] with y hy
      have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
      have hc : y ∉ range (planeCircle 1) := fun hc => by
        rw [mem_range_planeCircle_iff one_pos] at hc
        linarith
      refine iff_of_false ?_ hc
      intro hb
      rcases le_or_gt (y 0) 0 with hy0 | hy0
      · exact hc ((mem_range_bumpCircle_iff_of_nonpos h hy0).1 hb)
      · rw [mem_range_bumpCircle_iff h hy0, halfPlaneChart_one_eq_iff hy0] at hb
        have h1 : 1 ≤ Real.exp (h (halfPlaneChart y 0) * Real.log 2) :=
          Real.one_le_exp (mul_nonneg (hn _) log_two_pos.le)
        nlinarith
    · have hmem : 49 / 25 * p 0 ^ 2 < p 1 ^ 2 := by rw [hp]; simp; positivity
      filter_upwards [(isOpen_lt (by fun_prop :
          Continuous fun y : EuclideanSpace ℝ (Fin 2) => 49 / 25 * y 0 ^ 2)
          (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1 ^ 2)).mem_nhds hmem]
        with y hy
      have hy' : 49 / 25 * y 0 ^ 2 < y 1 ^ 2 := hy
      rcases le_or_gt (y 0) 0 with hy0 | hy0
      · exact mem_range_bumpCircle_iff_of_nonpos h hy0
      · have hx : 49 / 25 ≤ halfPlaneChart y 0 ^ 2 := by
          rw [halfPlaneChart_zero_apply, neg_sq, div_pow, le_div_iff₀ (by positivity)]
          exact hy'.le
        rw [mem_range_bumpCircle_iff h hy0, h0 _ hx, halfPlaneChart_one_eq_iff hy0,
          mem_range_planeCircle_iff one_pos, zero_mul, Real.exp_zero]

/-- The circle of radius `1` about the point `(a, 0)`. -/
def leftCircle (a : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 2) :=
  planeCircle 1 u + !₂[a, 0]

/-- A circle of radius `1` about `(a, 0)` with `a ≤ -1` misses the half plane. -/
theorem leftCircle_notMem {a : ℝ} (ha : a ≤ -1) (u : Circle) :
    leftCircle a u ∉ halfPlaneChart.source := by
  rw [mem_source_iff]
  show ¬ 0 < 1 * (u : ℂ).re + a
  nlinarith [re_sq_add_im_sq u, sq_nonneg (u : ℂ).im]

end Export.PlaneModel
