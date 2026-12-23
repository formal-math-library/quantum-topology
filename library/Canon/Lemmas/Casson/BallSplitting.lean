/-
Two splittings of genus zero: Euclidean 3-space into the closed unit ball and its exterior, and
the 3-sphere into two closed hemispheres.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.SU2Rep.TraceCharts
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The closed unit ball and its exterior in `ℝ³`

The closed unit ball `H₁` of `ℝ³` and the exterior `H₂ = {v | 1 ≤ ‖v‖}` meet in the unit sphere.
This file collects what is needed to treat the pair `(H₁, H₂)` as a splitting of genus zero.

The chart is `ψ (x, y, z) = exp z • s (x, y)`, where `s` is the inverse of the stereographic
projection from the south pole `(0, 0, -1)`:
`s (x, y) = (2 x, 2 y, 1 - x² - y²) / (1 + x² + y²)`.  It maps the plane `z = 0` onto the unit
sphere minus the south pole, the lower half space into the ball and the upper half space into the
exterior, and the open unit disc of the plane onto the open upper hemisphere.

## Main definitions

* `Casson.ballChart`: the chart `ψ`.
* `Casson.ballChartInv`: its inverse `w ↦ (w 0 / (‖w‖ + w 2), w 1 / (‖w‖ + w 2), log ‖w‖)` on the
  open set `0 < ‖w‖ + w 2`, the complement of the closed ray through the south pole.

## Main results

* `Casson.isOpenEmbedding_ballChart`: `ψ` is a homeomorphism onto an open subset of `ℝ³`.
* `Casson.norm_ballChart`: `‖ψ v‖ = exp (v 2)`.
* `Casson.contDiff_ballChart`, `Casson.preserves_ballChart`: `ψ` is smooth and preserves the
  standard orientation; its Jacobian determinant is `4 exp (3 z) / (1 + x² + y²)²`.
* `Casson.sphere_diff_image_ballChart`: the unit sphere minus the image of the open unit disc of
  the plane `z = 0` is the closed lower hemisphere.
* `Casson.simplyConnectedSpace_closedBall`, `Casson.simplyConnectedSpace_setOf_one_le_norm`,
  `Casson.simplyConnectedSpace_sphere_diff`: the ball, its exterior and the closed lower
  hemisphere are simply connected.
* `SU2Rep.isEmpty_irreducibleLocus_of_subsingleton`, `SU2Rep.hasTraceCharts_of_subsingleton`: the
  trivial group has no irreducible representation in `SU(2)`.
* `FundamentalGroup.representsLoop_of_simplyConnectedSpace`: in a simply connected space every
  element of the fundamental group represents every free loop.

# The two hemispheres of the 3-sphere

The unit sphere of `ℝ⁴` is the union of the closed hemispheres `x 3 ≤ 0` and `0 ≤ x 3`, which
meet in the equator `x 3 = 0`, a 2-sphere.  The chart is the inverse of the stereographic
projection from the point `(-1, 0, 0, 0)` of the equator,
`ψ v = (1 - ‖v‖², 2 v) / (1 + ‖v‖²)`.  It maps the plane `v 2 = 0` onto the equator minus that
point, the lower half space into the first hemisphere and the upper half space into the second,
and the open unit disc of the plane onto the open half `0 < x 0` of the equator.

## Main definitions

* `Casson.sphereChart`: the chart `ψ`, with `Casson.sphereChartVec` its composite with the
  inclusion of the sphere into `ℝ⁴`.
* `Casson.sphereChartInv`: the stereographic projection `x ↦ (x 1, x 2, x 3) / (1 + x 0)`.
* `Casson.spherePole`: the point `(-1, 0, 0, 0)`, the one point of the sphere that the chart
  misses.

## Main results

* `Casson.isOpenEmbedding_sphereChart`: `ψ` is a homeomorphism onto an open subset of the sphere.
* `Casson.contMDiff_sphereChart`, `Casson.preserves_sphereChart`: `ψ` is smooth and preserves
  orientation, from the standard orientation of `ℝ³` to the standard orientation of the sphere;
  the determinant of `ψ v` and the three partial derivatives at `v` is `8 / (1 + ‖v‖²)³`.
* `Casson.equator_diff_image_sphereChart`: the equator minus the image of the open unit disc of
  the plane `v 2 = 0` is the closed half `x 0 ≤ 0` of the equator.
* `Casson.contractibleSpace_of_radial_segment`: a subset of a unit sphere that is star-shaped
  along great circle arcs from one of its points is contractible.
* `Casson.simplyConnectedSpace_lowerHemisphere_three`,
  `Casson.simplyConnectedSpace_upperHemisphere_three`, `Casson.simplyConnectedSpace_equator`,
  `Casson.simplyConnectedSpace_equator_diff`: the two hemispheres, the equator and the closed
  half of the equator are simply connected.
-/

open Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Casson

/-- The squared norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_fin_three (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-! ### The chart -/

/-- The chart `ψ (x, y, z) = exp z • s (x, y)` of `ℝ³` adapted to the unit sphere, `s` being the
inverse of the stereographic projection from the south pole. -/
def ballChart (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2)) • !₂[2 * v 0, 2 * v 1, 1 - v 0 ^ 2 - v 1 ^ 2]

/-- The inverse of the chart `ψ` on the open set `0 < ‖w‖ + w 2`. -/
def ballChartInv (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w 0 / (‖w‖ + w 2), w 1 / (‖w‖ + w 2), Real.log ‖w‖]

/-- The first coordinate of `ψ v`. -/
theorem ballChart_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    ballChart v 0 = Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) * (2 * v 0) := by
  simp [ballChart]

/-- The second coordinate of `ψ v`. -/
theorem ballChart_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    ballChart v 1 = Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) * (2 * v 1) := by
  simp [ballChart]

/-- The third coordinate of `ψ v`. -/
theorem ballChart_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    ballChart v 2 = Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) * (1 - v 0 ^ 2 - v 1 ^ 2) := by
  simp [ballChart]

/-- The chart maps the plane `z = c` into the sphere of radius `exp c`. -/
theorem norm_ballChart (v : EuclideanSpace ℝ (Fin 3)) : ‖ballChart v‖ = Real.exp (v 2) := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have h1 : ‖ballChart v‖ ^ 2 = Real.exp (v 2) ^ 2 := by
    rw [norm_sq_fin_three, ballChart_apply_zero, ballChart_apply_one, ballChart_apply_two]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 h1

/-- The image of the chart lies in the open set `0 < ‖w‖ + w 2`. -/
theorem norm_add_ballChart_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < ‖ballChart v‖ + ballChart v 2 := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have he : 0 < Real.exp (v 2) := Real.exp_pos _
  have hd : ‖ballChart v‖ + ballChart v 2 = 2 * Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) := by
    rw [norm_ballChart, ballChart_apply_two]
    field_simp
    ring
  rw [hd]
  positivity

/-- `ballChartInv` is a left inverse of the chart. -/
theorem ballChartInv_ballChart (v : EuclideanSpace ℝ (Fin 3)) :
    ballChartInv (ballChart v) = v := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have he : 0 < Real.exp (v 2) := Real.exp_pos _
  have hd : ‖ballChart v‖ + ballChart v 2 = 2 * Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) := by
    rw [norm_ballChart, ballChart_apply_two]
    field_simp
    ring
  ext i
  fin_cases i
  · simp only [ballChartInv, hd, ballChart_apply_zero]
    simp
    field_simp
  · simp only [ballChartInv, hd, ballChart_apply_one]
    simp
    field_simp
  · simp [ballChartInv, norm_ballChart]

/-- `ballChartInv` is a right inverse of the chart on the open set `0 < ‖w‖ + w 2`. -/
theorem ballChart_ballChartInv {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < ‖w‖ + w 2) :
    ballChart (ballChartInv w) = w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hρ : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsq := norm_sq_fin_three w
  have h0 : ballChartInv w 0 = w 0 / (‖w‖ + w 2) := by simp [ballChartInv]
  have h1 : ballChartInv w 1 = w 1 / (‖w‖ + w 2) := by simp [ballChartInv]
  have h2 : ballChartInv w 2 = Real.log ‖w‖ := by simp [ballChartInv]
  have hn : 1 + (w 0 / (‖w‖ + w 2)) ^ 2 + (w 1 / (‖w‖ + w 2)) ^ 2 = 2 * ‖w‖ / (‖w‖ + w 2) := by
    field_simp
    nlinarith [hsq]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, ballChart_apply_zero, h0, h1, h2, hn, Real.exp_log hρ]
    field_simp
  · simp only [Fin.mk_one, ballChart_apply_one, h0, h1, h2, hn, Real.exp_log hρ]
    field_simp
  · simp only [Fin.reduceFinMk, ballChart_apply_two, h0, h1, h2, Real.exp_log hρ]
    have h3 : 1 - (w 0 / (‖w‖ + w 2)) ^ 2 - (w 1 / (‖w‖ + w 2)) ^ 2 =
        2 * w 2 / (‖w‖ + w 2) := by
      field_simp
      nlinarith [hsq]
    rw [h3, hn]
    field_simp

/-- The chart is continuous. -/
theorem continuous_ballChart : Continuous ballChart := by
  unfold ballChart
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v => by positivity
  fun_prop (disch := exact hn _)

/-- The inverse of the chart is continuous on the open set `0 < ‖w‖ + w 2`. -/
theorem continuousOn_ballChartInv : ContinuousOn ballChartInv {w | 0 < ‖w‖ + w 2} := by
  unfold ballChartInv
  have h1 : ∀ w ∈ {w : EuclideanSpace ℝ (Fin 3) | 0 < ‖w‖ + w 2}, ‖w‖ + w 2 ≠ 0 :=
    fun w hw => ne_of_gt hw
  have h2 : ∀ w ∈ {w : EuclideanSpace ℝ (Fin 3) | 0 < ‖w‖ + w 2}, ‖w‖ ≠ 0 := by
    intro w hw h0
    have hw' : (0 : ℝ) < ‖w‖ + w 2 := hw
    rw [norm_eq_zero] at h0
    subst h0
    simp at hw'
  fun_prop (disch := assumption)

/-- The chart is a homeomorphism of `ℝ³` onto an open subset of `ℝ³`, the complement of the
closed ray from the origin through the south pole. -/
theorem isOpenEmbedding_ballChart : Topology.IsOpenEmbedding ballChart := by
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := ballChart
      invFun := ballChartInv
      source := Set.univ
      target := {w | 0 < ‖w‖ + w 2}
      map_source' := fun v _ => norm_add_ballChart_pos v
      map_target' := fun w _ => Set.mem_univ _
      left_inv' := fun v _ => ballChartInv_ballChart v
      right_inv' := fun w hw => ballChart_ballChartInv hw
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := continuous_ballChart.continuousOn
      continuousOn_invFun := continuousOn_ballChartInv }
  exact e.isOpenEmbedding rfl

/-- The chart maps exactly the closed lower half space into the closed unit ball. -/
theorem ballChart_mem_closedBall_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ballChart v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v 2 ≤ 0 := by
  rw [mem_closedBall_zero_iff, norm_ballChart, Real.exp_le_one_iff]

/-- The chart maps exactly the closed upper half space into the exterior of the open unit
ball. -/
theorem one_le_norm_ballChart_iff (v : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ ‖ballChart v‖ ↔ 0 ≤ v 2 := by
  rw [norm_ballChart, Real.one_le_exp_iff]

/-! ### Smoothness and orientation -/

/-- The chart is smooth. -/
theorem contDiff_ballChart : ContDiff ℝ ∞ ballChart := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v => by positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ballChart_apply_zero]
    fun_prop (disch := exact hn _)
  · simp only [Fin.mk_one, ballChart_apply_one]
    fun_prop (disch := exact hn _)
  · simp only [Fin.reduceFinMk, ballChart_apply_two]
    fun_prop (disch := exact hn _)

/-- The Jacobian matrix of the chart. -/
def ballJacobian (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.exp (v 2) / (1 + v 0 ^ 2 + v 1 ^ 2) ^ 2) •
    !![2 * (1 + v 0 ^ 2 + v 1 ^ 2) - 4 * v 0 ^ 2, -4 * v 0 * v 1,
        2 * v 0 * (1 + v 0 ^ 2 + v 1 ^ 2);
      -4 * v 0 * v 1, 2 * (1 + v 0 ^ 2 + v 1 ^ 2) - 4 * v 1 ^ 2,
        2 * v 1 * (1 + v 0 ^ 2 + v 1 ^ 2);
      -4 * v 0, -4 * v 1, (1 - v 0 ^ 2 - v 1 ^ 2) * (1 + v 0 ^ 2 + v 1 ^ 2)]

/-- The Jacobian determinant of the chart is `4 exp (3 z) / (1 + x² + y²)²`, a positive
number. -/
theorem det_ballJacobian_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < (ballJacobian v).det := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  have he : 0 < Real.exp (v 2) := Real.exp_pos _
  have h : (ballJacobian v).det =
      4 * Real.exp (v 2) ^ 3 / (1 + v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
    simp only [ballJacobian, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    field_simp
    ring
  rw [h]
  positivity

/-- The derivative of the chart. -/
theorem hasFDerivAt_ballChart (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt ballChart (Matrix.toLpLin 2 2 (ballJacobian p)).toContinuousLinearMap p := by
  have hn : (1 : ℝ) + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hE := h2.exp
  have hN := ((h0.pow 2).const_add 1).fun_add (h1.pow 2)
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt p hN
  have hC := hE.mul hI
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, ballChart_apply_zero, div_eq_mul_inv]
    refine (hC.mul (h0.const_mul 2)).congr_fderiv ?_
    ext w
    simp [ballJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp only [Fin.mk_one, ballChart_apply_one, div_eq_mul_inv]
    refine (hC.mul (h1.const_mul 2)).congr_fderiv ?_
    ext w
    simp [ballJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, ballChart_apply_two, div_eq_mul_inv]
    refine (hC.mul (((h0.pow 2).const_sub 1).fun_sub (h1.pow 2))).congr_fderiv ?_
    ext w
    simp [ballJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring

/-- The determinant of the derivative of the chart is positive. -/
theorem det_fderiv_ballChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ ballChart p).det := by
  rw [(hasFDerivAt_ballChart p).fderiv, ContinuousLinearMap.det]
  have h : ((Matrix.toLpLin 2 2 (ballJacobian p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (ballJacobian p) := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_ballJacobian_pos p

/-- The chart preserves the standard orientation of `ℝ³`: with the first two coordinates along
the sphere, the third coordinate vector points out of the ball. -/
theorem preserves_ballChart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ballChart :=
  fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_ballChart_pos p)

/-! ### The sphere, the hemisphere, the ball and its exterior -/

/-- The unit sphere minus the image of the open unit disc of the plane `v 2 = 0` under the chart
is the closed lower hemisphere. -/
theorem sphere_diff_image_ballChart :
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {v | 1 ≤ ‖v‖}) \
        ballChart '' {v | v 2 = 0 ∧ ‖v‖ < 1} = {w | ‖w‖ = 1 ∧ w 2 ≤ 0} := by
  ext w
  simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_closedBall_zero_iff, Set.mem_ofPred_eq,
    Set.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hn : ‖w‖ = 1 := le_antisymm h1 h2
    refine ⟨hn, ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hpos : 0 < ‖w‖ + w 2 := by rw [hn]; linarith
    refine h3 (ballChartInv w) ⟨?_, ?_⟩ (ballChart_ballChartInv hpos)
    · simp [ballChartInv, hn]
    · have hsq := norm_sq_fin_three w
      rw [hn] at hsq
      have h4 : ‖ballChartInv w‖ ^ 2 < 1 ^ 2 := by
        rw [norm_sq_fin_three]
        simp only [ballChartInv, hn, Real.log_one]
        simp
        rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h4
  · rintro ⟨hn, h2⟩
    refine ⟨⟨hn.le, hn.ge⟩, ?_⟩
    rintro v ⟨hv2, hv⟩ rfl
    have hsq := norm_sq_fin_three v
    rw [hv2] at hsq
    have hlt : ‖v‖ ^ 2 < 1 := by
      have h3 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
      simpa using h3
    rw [ballChart_apply_two, hv2, Real.exp_zero] at h2
    have hpos : 0 < 1 / (1 + v 0 ^ 2 + v 1 ^ 2) * (1 - v 0 ^ 2 - v 1 ^ 2) := by
      apply mul_pos (by positivity)
      nlinarith
    linarith

/-- The closed unit ball of `ℝ³` is simply connected. -/
theorem simplyConnectedSpace_closedBall :
    SimplyConnectedSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- The exterior of the open unit ball of `ℝ³` is simply connected: it retracts by deformation
onto the unit sphere, along the rays from the origin. -/
theorem simplyConnectedSpace_setOf_one_le_norm :
    SimplyConnectedSpace ↥{v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖} := by
  have hS : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have hpos : ∀ v : ↥{v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖},
      0 < ‖(v : EuclideanSpace ℝ (Fin 3))‖ := fun v => lt_of_lt_of_le zero_lt_one v.2
  let r : C(↥{v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖},
      ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨fun v => ⟨‖(v : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 3)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos v).ne']⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (Continuous.inv₀ (by fun_prop) fun v => (hpos v).ne').smul (by fun_prop)⟩
  let i : C(↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ↥{v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖}) :=
    ⟨fun w => ⟨(w : EuclideanSpace ℝ (Fin 3)), (mem_sphere_zero_iff_norm.1 w.2).ge⟩,
      by fun_prop⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext1 w
    apply Subtype.ext
    change ‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3)) = w
    rw [mem_sphere_zero_iff_norm.1 w.2, inv_one, one_smul]
  have hir : (i.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun p => ⟨((1 - (p.1 : ℝ)) * ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖⁻¹ + (p.1 : ℝ)) •
      (p.2 : EuclideanSpace ℝ (Fin 3)), ?_⟩, ?_⟩, fun v => ?_, fun v => ?_⟩⟩
    · have h1 := hpos p.2
      have h2 : (1 : ℝ) ≤ ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ := p.2.2
      have h3 := p.1.2.1
      have h4 := p.1.2.2
      change 1 ≤ ‖_ • _‖
      rw [norm_smul, Real.norm_of_nonneg (by
        have h5 := sub_nonneg.2 h4
        positivity), add_mul, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
      nlinarith
    · refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun p : I × ↥{v : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖v‖} =>
          ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun p => (hpos p.2).ne'
      fun_prop
    · apply Subtype.ext
      simp [r, i]
    · apply Subtype.ext
      simp
  exact (⟨r, i, hir, hri ▸ ContinuousMap.Homotopic.refl _⟩ :
    ContinuousMap.HomotopyEquiv _ _).simplyConnectedSpace

/-- The closed lower hemisphere of the unit sphere of `ℝ³` is contractible: it is contracted to
the south pole along great circles. -/
theorem contractibleSpace_lowerHemisphere :
    ContractibleSpace ↥{w : EuclideanSpace ℝ (Fin 3) | ‖w‖ = 1 ∧ w 2 ≤ 0} := by
  have hne : ∀ (t : I) (w : ↥{w : EuclideanSpace ℝ (Fin 3) | ‖w‖ = 1 ∧ w 2 ≤ 0}),
      (1 - (t : ℝ)) • (w : EuclideanSpace ℝ (Fin 3)) + (t : ℝ) • !₂[(0 : ℝ), 0, -1] ≠ 0 := by
    intro t w h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    simp at h0 h1 h2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hw2 := w.2.2
    have hsq := norm_sq_fin_three (w : EuclideanSpace ℝ (Fin 3))
    rw [w.2.1] at hsq
    have ht : (t : ℝ) = 0 := by nlinarith
    rw [ht] at h0 h1 h2
    simp at h0 h1 h2
    rw [h0, h1, h2] at hsq
    norm_num at hsq
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨!₂[(0 : ℝ), 0, -1], ?_, ?_⟩,
    ⟨⟨⟨fun p => ⟨‖(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 3)) +
      (p.1 : ℝ) • !₂[(0 : ℝ), 0, -1]‖⁻¹ • ((1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 3)) +
      (p.1 : ℝ) • !₂[(0 : ℝ), 0, -1]), ?_, ?_⟩, ?_⟩, fun w => ?_, fun w => ?_⟩⟩⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_three]
    simp
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p.1 p.2))]
  · have ht0 := p.1.2.1
    have ht1 := p.1.2.2
    have hw2 := p.2.2.2
    have hinv : 0 ≤ ‖(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 3)) +
      (p.1 : ℝ) • !₂[(0 : ℝ), 0, -1]‖⁻¹ := by positivity
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    simp
    apply mul_nonpos_of_nonneg_of_nonpos hinv
    nlinarith
  · refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : I × ↥{w : EuclideanSpace ℝ (Fin 3) | ‖w‖ = 1 ∧ w 2 ≤ 0} =>
        ‖(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin 3)) +
          (p.1 : ℝ) • !₂[(0 : ℝ), 0, -1]‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => norm_ne_zero_iff.2 (hne p.1 p.2)
    fun_prop
  · apply Subtype.ext
    simp [w.2.1]
  · apply Subtype.ext
    have h1 : ‖(!₂[(0 : ℝ), 0, -1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_three]
      simp
    simp [h1]

/-- The unit sphere of `ℝ³` minus the image of the open unit disc of the plane `v 2 = 0` under
the chart, which is the closed lower hemisphere, is simply connected. -/
theorem simplyConnectedSpace_sphere_diff :
    SimplyConnectedSpace ↥((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {v | 1 ≤ ‖v‖}) \
      ballChart '' {v | v 2 = 0 ∧ ‖v‖ < 1}) := by
  rw [sphere_diff_image_ballChart]
  have := contractibleSpace_lowerHemisphere
  infer_instance

/-! ## The two hemispheres of the 3-sphere -/

/-! ### The chart of the sphere -/

/-- The squared norm of a vector of `ℝ⁴` in coordinates. -/
theorem norm_sq_fin_four (w : EuclideanSpace ℝ (Fin 4)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The inverse of the stereographic projection of the unit sphere of `ℝ⁴` from the point
`(-1, 0, 0, 0)`, as a map into `ℝ⁴`: `v ↦ (1 - ‖v‖², 2 v) / (1 + ‖v‖²)`. -/
def sphereChartVec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) •
    !₂[1 - v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2, 2 * v 0, 2 * v 1, 2 * v 2]

/-- The coordinate `0` of `sphereChartVec v`. -/
theorem sphereChartVec_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    sphereChartVec v 0 =
      1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (1 - v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) := by
  simp [sphereChartVec]

/-- The coordinate `1` of `sphereChartVec v`. -/
theorem sphereChartVec_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    sphereChartVec v 1 = 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (2 * v 0) := by
  simp [sphereChartVec]

/-- The coordinate `2` of `sphereChartVec v`. -/
theorem sphereChartVec_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    sphereChartVec v 2 = 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (2 * v 1) := by
  simp [sphereChartVec]

/-- The coordinate `3` of `sphereChartVec v`. -/
theorem sphereChartVec_apply_three (v : EuclideanSpace ℝ (Fin 3)) :
    sphereChartVec v 3 = 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (2 * v 2) := by
  simp [sphereChartVec]

/-- The values of `sphereChartVec` are unit vectors. -/
theorem norm_sphereChartVec (v : EuclideanSpace ℝ (Fin 3)) : ‖sphereChartVec v‖ = 1 := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  have h1 : ‖sphereChartVec v‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin_four, sphereChartVec_apply_zero, sphereChartVec_apply_one,
      sphereChartVec_apply_two, sphereChartVec_apply_three]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1

/-- The chart of the unit sphere of `ℝ⁴` given by the inverse of the stereographic projection
from the point `(-1, 0, 0, 0)`: `ψ v = (1 - ‖v‖², 2 v) / (1 + ‖v‖²)`. -/
def sphereChart (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨sphereChartVec v, mem_sphere_zero_iff_norm.2 (norm_sphereChartVec v)⟩

/-- The point `(-1, 0, 0, 0)` of the unit sphere of `ℝ⁴`, from which the chart projects. -/
def spherePole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[-1, 0, 0, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_four]
    simp⟩

/-- The stereographic projection from the point `(-1, 0, 0, 0)`, in coordinates. -/
def sphereChartInv (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 / (1 + x 0), x 2 / (1 + x 0), x 3 / (1 + x 0)]

/-- One plus the coordinate `0` of `sphereChartVec v`. -/
theorem one_add_sphereChartVec_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    1 + sphereChartVec v 0 = 2 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  rw [sphereChartVec_apply_zero]
  field_simp
  ring

/-- The stereographic projection is a left inverse of the chart. -/
theorem sphereChartInv_sphereChartVec (v : EuclideanSpace ℝ (Fin 3)) :
    sphereChartInv (sphereChartVec v) = v := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  ext i
  fin_cases i
  · simp only [sphereChartInv, one_add_sphereChartVec_apply_zero, sphereChartVec_apply_one]
    simp
    field_simp
  · simp only [sphereChartInv, one_add_sphereChartVec_apply_zero, sphereChartVec_apply_two]
    simp
    field_simp
  · simp only [sphereChartInv, one_add_sphereChartVec_apply_zero, sphereChartVec_apply_three]
    simp
    field_simp

/-- The stereographic projection is a right inverse of the chart away from the point
`(-1, 0, 0, 0)`. -/
theorem sphereChartVec_sphereChartInv {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h0 : 0 < 1 + x 0) : sphereChartVec (sphereChartInv x) = x := by
  have hsq := norm_sq_fin_four x
  rw [hx] at hsq
  have e0 : sphereChartInv x 0 = x 1 / (1 + x 0) := by simp [sphereChartInv]
  have e1 : sphereChartInv x 1 = x 2 / (1 + x 0) := by simp [sphereChartInv]
  have e2 : sphereChartInv x 2 = x 3 / (1 + x 0) := by simp [sphereChartInv]
  have hn : 1 + (x 1 / (1 + x 0)) ^ 2 + (x 2 / (1 + x 0)) ^ 2 + (x 3 / (1 + x 0)) ^ 2 =
      2 / (1 + x 0) := by
    field_simp
    nlinarith [hsq]
  have hm : 1 - (x 1 / (1 + x 0)) ^ 2 - (x 2 / (1 + x 0)) ^ 2 - (x 3 / (1 + x 0)) ^ 2 =
      2 * x 0 / (1 + x 0) := by
    field_simp
    nlinarith [hsq]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, sphereChartVec_apply_zero, e0, e1, e2, hn, hm]
    field_simp
  · simp only [Fin.mk_one, sphereChartVec_apply_one, e0, e1, e2, hn]
    field_simp
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_two, e0, e1, e2, hn]
    field_simp
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_three, e0, e1, e2, hn]
    field_simp

/-- The map `sphereChartVec` is continuous. -/
theorem continuous_sphereChartVec : Continuous sphereChartVec := by
  unfold sphereChartVec
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 :=
    fun v => by positivity
  fun_prop (disch := exact hn _)

/-- The chart is continuous. -/
theorem continuous_sphereChart : Continuous sphereChart :=
  continuous_sphereChartVec.subtype_mk _

/-- The chart is a homeomorphism of `ℝ³` onto an open subset of the sphere, the complement of
the point `(-1, 0, 0, 0)`. -/
theorem isOpenEmbedding_sphereChart : Topology.IsOpenEmbedding sphereChart := by
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { toFun := sphereChart
      invFun := fun x => sphereChartInv (x : EuclideanSpace ℝ (Fin 4))
      source := Set.univ
      target := {x | 0 < 1 + (x : EuclideanSpace ℝ (Fin 4)) 0}
      map_source' := fun v _ => by
        change 0 < 1 + sphereChartVec v 0
        rw [one_add_sphereChartVec_apply_zero]
        positivity
      map_target' := fun w _ => Set.mem_univ _
      left_inv' := fun v _ => sphereChartInv_sphereChartVec v
      right_inv' := fun x hx => Subtype.ext
        (sphereChartVec_sphereChartInv (mem_sphere_zero_iff_norm.1 x.2) hx)
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := continuous_sphereChart.continuousOn
      continuousOn_invFun := by
        unfold sphereChartInv
        have h1 : ∀ x ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            0 < 1 + (x : EuclideanSpace ℝ (Fin 4)) 0},
            1 + (x : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0 := fun x hx => ne_of_gt hx
        fun_prop (disch := assumption) }
  exact e.isOpenEmbedding rfl

/-- The chart maps exactly the closed lower half space into the hemisphere `x 3 ≤ 0`. -/
theorem sphereChart_apply_three_nonpos_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (sphereChart v : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 ↔ v 2 ≤ 0 := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  change sphereChartVec v 3 ≤ 0 ↔ _
  rw [sphereChartVec_apply_three]
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have : 0 < 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (2 * v 2) := by positivity
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The chart maps exactly the closed upper half space into the hemisphere `0 ≤ x 3`. -/
theorem sphereChart_apply_three_nonneg_iff (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ (sphereChart v : EuclideanSpace ℝ (Fin 4)) 3 ↔ 0 ≤ v 2 := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  change 0 ≤ sphereChartVec v 3 ↔ _
  rw [sphereChartVec_apply_three]
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    have : 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (2 * v 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  · intro h
    positivity


/-! ### Smoothness and orientation of the chart of the sphere -/

/-- The map `sphereChartVec` is smooth. -/
theorem contDiff_sphereChartVec : ContDiff ℝ ∞ sphereChartVec := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 :=
    fun v => by positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, sphereChartVec_apply_zero]
    fun_prop (disch := exact hn _)
  · simp only [Fin.mk_one, sphereChartVec_apply_one]
    fun_prop (disch := exact hn _)
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_two]
    fun_prop (disch := exact hn _)
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_three]
    fun_prop (disch := exact hn _)

/-- The chart of the sphere is smooth. -/
theorem contMDiff_sphereChart : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereChart := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere contDiff_sphereChartVec.contMDiff _

/-- The Jacobian matrix of `sphereChartVec`. -/
def sphereJacobian (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 3) ℝ :=
  (1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2) •
    !![-4 * v 0, -4 * v 1, -4 * v 2;
      2 * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * v 0 ^ 2, -4 * v 0 * v 1, -4 * v 0 * v 2;
      -4 * v 0 * v 1, 2 * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * v 1 ^ 2, -4 * v 1 * v 2;
      -4 * v 0 * v 2, -4 * v 1 * v 2, 2 * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 4 * v 2 ^ 2]

/-- The derivative of `sphereChartVec`. -/
theorem hasFDerivAt_sphereChartVec (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt sphereChartVec (Matrix.toLpLin 2 2 (sphereJacobian p)).toContinuousLinearMap p := by
  have hn : (1 : ℝ) + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := by positivity
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hN := (((h0.pow 2).const_add 1).fun_add (h1.pow 2)).fun_add (h2.pow 2)
  have hI := (hasDerivAt_inv hn).comp_hasFDerivAt p hN
  have hM := (((h0.pow 2).const_sub 1).fun_sub (h1.pow 2)).fun_sub (h2.pow 2)
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, sphereChartVec_apply_zero, one_div]
    refine (hI.mul hM).congr_fderiv ?_
    ext w
    simp [sphereJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp only [Fin.mk_one, sphereChartVec_apply_one, one_div]
    refine (hI.mul (h0.const_mul 2)).congr_fderiv ?_
    ext w
    simp [sphereJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_two, one_div]
    refine (hI.mul (h1.const_mul 2)).congr_fderiv ?_
    ext w
    simp [sphereJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, sphereChartVec_apply_three, one_div]
    refine (hI.mul (h2.const_mul 2)).congr_fderiv ?_
    ext w
    simp [sphereJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    field_simp
    ring

/-- The determinant of a matrix with four rows and four columns, expanded along the first
row. -/
theorem det_fin_four_of (a b c d e f g h i j k l m n o p : ℝ) :
    Matrix.det !![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] =
      a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n))
      - b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m))
      + c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m))
      - d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- The position vector `ψ v` followed by the three partial derivatives of the chart at `v` is
a positively oriented basis of `ℝ⁴`: the determinant is `8 / (1 + ‖v‖²)³`. -/
theorem det_sphereChartVec_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (sphereChartVec v) fun j : Fin 3 =>
        fderiv ℝ sphereChartVec v (EuclideanSpace.single j (1 : ℝ))) := by
  have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  rw [(hasFDerivAt_sphereChartVec v).fderiv, Module.Basis.det_apply]
  have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (Fin.cons (sphereChartVec v) fun j : Fin 3 =>
        (Matrix.toLpLin 2 2 (sphereJacobian v)).toContinuousLinearMap
          (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.of fun i j => (Fin.cons (sphereChartVec v i) (fun k => sphereJacobian v i k) :
        Fin 4 → ℝ) j := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [Matrix.toLpLin_apply]
  have hM' : (Matrix.of fun i j => (Fin.cons (sphereChartVec v i)
      (fun k => sphereJacobian v i k) : Fin 4 → ℝ) j) =
      !![sphereChartVec v 0, sphereJacobian v 0 0, sphereJacobian v 0 1, sphereJacobian v 0 2;
        sphereChartVec v 1, sphereJacobian v 1 0, sphereJacobian v 1 1, sphereJacobian v 1 2;
        sphereChartVec v 2, sphereJacobian v 2 0, sphereJacobian v 2 1, sphereJacobian v 2 2;
        sphereChartVec v 3, sphereJacobian v 3 0, sphereJacobian v 3 1, sphereJacobian v 3 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hM, hM', det_fin_four_of, sphereChartVec_apply_zero, sphereChartVec_apply_one,
    sphereChartVec_apply_two, sphereChartVec_apply_three]
  have h8 : ∀ x : ℝ, x = 8 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 3 → 0 < x := by
    rintro x rfl
    positivity
  apply h8
  simp only [sphereJacobian, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    smul_eq_mul]
  simp
  field_simp
  ring

/-- The chart of the sphere is differentiable. -/
theorem mdifferentiableAt_sphereChart (v : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt (𝓡 3) (𝓡 3) sphereChart v :=
  (contMDiff_sphereChart v).mdifferentiableAt (by simp)

/-- The chart of the sphere preserves orientation, from the standard orientation of `ℝ³` to the
standard orientation of the sphere. -/
theorem preserves_sphereChart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) sphereChart :=
  fun v => (Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    (mdifferentiableAt_sphereChart v)).2 (det_sphereChartVec_pos v)


/-! ### The hemispheres, the equator and the punctured equator of the 3-sphere -/

/-- The equator `x 3 = 0` of the unit sphere of `ℝ⁴` minus the image of the open unit disc of
the plane `v 2 = 0` under the chart is the closed half `x 0 ≤ 0` of the equator. -/
theorem equator_diff_image_sphereChart :
    ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∩
        {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}) \
        sphereChart '' {v | v 2 = 0 ∧ ‖v‖ < 1} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, not_exists,
    not_and]
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hsq := norm_sq_fin_four (x : EuclideanSpace ℝ (Fin 4))
  rw [hx] at hsq
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h30 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := le_antisymm h1 h2
    refine ⟨h30, ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hpos : 0 < 1 + (x : EuclideanSpace ℝ (Fin 4)) 0 := by linarith
    refine h3 (sphereChartInv (x : EuclideanSpace ℝ (Fin 4))) ⟨?_, ?_⟩
      (Subtype.ext (sphereChartVec_sphereChartInv hx hpos))
    · simp [sphereChartInv, h30]
    · have h4 : ‖sphereChartInv (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 1 ^ 2 := by
        rw [norm_sq_fin_three]
        simp only [sphereChartInv]
        simp
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_lt_one (by positivity)]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h4
  · rintro ⟨h30, h0⟩
    refine ⟨⟨h30.le, h30.ge⟩, ?_⟩
    rintro v ⟨hv2, hv⟩ rfl
    have hn : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
    have hsqv := norm_sq_fin_three v
    have hlt : ‖v‖ ^ 2 < 1 := by
      have h3 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
      simpa using h3
    have h0' : sphereChartVec v 0 ≤ 0 := h0
    rw [sphereChartVec_apply_zero] at h0'
    have hpos : 0 < 1 / (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (1 - v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) := by
      apply mul_pos (by positivity)
      nlinarith
    linarith

/-- A subset of the unit sphere of a real normed space is contractible if it contains a point
`p` such that, for every point `x` of the subset, the segment from `x` to `p` misses the origin
and its radial projection to the sphere stays in the subset. -/
theorem contractibleSpace_of_radial_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (sphere (0 : E) 1)) (p : sphere (0 : E) 1) (hp : p ∈ S)
    (hne : ∀ x ∈ S, ∀ t : I, (1 - (t : ℝ)) • (x : E) + (t : ℝ) • (p : E) ≠ 0)
    (hmem : ∀ x ∈ S, ∀ (t : I) (y : sphere (0 : E) 1),
      (y : E) = ‖(1 - (t : ℝ)) • (x : E) + (t : ℝ) • (p : E)‖⁻¹ •
        ((1 - (t : ℝ)) • (x : E) + (t : ℝ) • (p : E)) → y ∈ S) :
    ContractibleSpace ↥S := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨p, hp⟩,
    ⟨⟨⟨fun q => ⟨⟨‖(1 - (q.1 : ℝ)) • ((q.2 : sphere (0 : E) 1) : E) + (q.1 : ℝ) • (p : E)‖⁻¹ •
      ((1 - (q.1 : ℝ)) • ((q.2 : sphere (0 : E) 1) : E) + (q.1 : ℝ) • (p : E)), ?_⟩, ?_⟩, ?_⟩,
      fun w => ?_, fun w => ?_⟩⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q.2.1 q.2.2 q.1))]
  · exact hmem q.2.1 q.2.2 q.1 _ rfl
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : Continuous fun q : I × ↥S =>
        ‖(1 - (q.1 : ℝ)) • ((q.2 : sphere (0 : E) 1) : E) + (q.1 : ℝ) • (p : E)‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun q => norm_ne_zero_iff.2 (hne q.2.1 q.2.2 q.1)
    fun_prop
  · apply Subtype.ext
    apply Subtype.ext
    simp [mem_sphere_zero_iff_norm.1 w.1.2]
  · apply Subtype.ext
    apply Subtype.ext
    simp [mem_sphere_zero_iff_norm.1 p.2]

/-- The closed hemisphere `x 3 ≤ 0` of the unit sphere of `ℝ⁴` is simply connected. -/
theorem simplyConnectedSpace_lowerHemisphere_three :
    SimplyConnectedSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} := by
  have hp : ‖(!₂[(0 : ℝ), 0, 0, -1] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_four]
    simp
  have : ContractibleSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} := by
    refine contractibleSpace_of_radial_segment _ ⟨!₂[(0 : ℝ), 0, 0, -1],
      mem_sphere_zero_iff_norm.2 hp⟩ (by simp) (fun x hx t h => ?_) (fun x hx t y hy => ?_)
    · have hx3 : (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 := hx
      have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 3) h
      simp at h3
      have ht0 := t.2.1
      have ht1 := t.2.2
      have ht : (t : ℝ) = 0 := by nlinarith
      rw [ht] at h
      simp at h
      have hx1 := mem_sphere_zero_iff_norm.1 x.2
      rw [h] at hx1
      simp at hx1
    · have hx3 : (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0 := hx
      have ht0 := t.2.1
      have ht1 := t.2.2
      change (y : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0
      rw [hy]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      simp
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith
  infer_instance

/-- The closed hemisphere `0 ≤ x 3` of the unit sphere of `ℝ⁴` is simply connected. -/
theorem simplyConnectedSpace_upperHemisphere_three :
    SimplyConnectedSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := by
  have hp : ‖(!₂[(0 : ℝ), 0, 0, 1] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_four]
    simp
  have : ContractibleSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3} := by
    refine contractibleSpace_of_radial_segment _ ⟨!₂[(0 : ℝ), 0, 0, 1],
      mem_sphere_zero_iff_norm.2 hp⟩ (by simp) (fun x hx t h => ?_) (fun x hx t y hy => ?_)
    · have hx3 : 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3 := hx
      have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 3) h
      simp at h3
      have ht0 := t.2.1
      have ht1 := t.2.2
      have ht : (t : ℝ) = 0 := by nlinarith
      rw [ht] at h
      simp at h
      have hx1 := mem_sphere_zero_iff_norm.1 x.2
      rw [h] at hx1
      simp at hx1
    · have hx3 : 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3 := hx
      have ht0 := t.2.1
      have ht1 := t.2.2
      change 0 ≤ (y : EuclideanSpace ℝ (Fin 4)) 3
      rw [hy]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      simp
      apply mul_nonneg (by positivity)
      nlinarith
  infer_instance

/-- The closed half `x 0 ≤ 0` of the equator `x 3 = 0` of the unit sphere of `ℝ⁴`, a closed
disc, is simply connected. -/
theorem simplyConnectedSpace_halfEquator :
    SimplyConnectedSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} := by
  have hp : ‖(!₂[(-1 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin_four]
    simp
  have : ContractibleSpace ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} := by
    refine contractibleSpace_of_radial_segment _ ⟨!₂[(-1 : ℝ), 0, 0, 0],
      mem_sphere_zero_iff_norm.2 hp⟩ (by simp) (fun x hx t h => ?_) (fun x hx t y hy => ?_)
    · have hx0 : (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := hx.2
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u 0) h
      simp at h0
      have ht0 := t.2.1
      have ht1 := t.2.2
      have ht : (t : ℝ) = 0 := by nlinarith
      rw [ht] at h
      simp at h
      have hx1 := mem_sphere_zero_iff_norm.1 x.2
      rw [h] at hx1
      simp at hx1
    · have hx3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := hx.1
      have hx0 : (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := hx.2
      have ht0 := t.2.1
      have ht1 := t.2.2
      change (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ (y : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0
      rw [hy]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      simp [hx3]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith
  infer_instance

/-- The equator of the unit sphere of `ℝ⁴` minus the image of the open unit disc of the plane
`v 2 = 0` under the chart is simply connected. -/
theorem simplyConnectedSpace_equator_diff :
    SimplyConnectedSpace ↥(({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∩ {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}) \
      sphereChart '' {v | v 2 = 0 ∧ ‖v‖ < 1}) := by
  rw [equator_diff_image_sphereChart]
  exact simplyConnectedSpace_halfEquator

/-- The equator `x 3 = 0` of the unit sphere of `ℝ⁴`, the intersection of the two closed
hemispheres, is simply connected: it is a 2-sphere. -/
theorem simplyConnectedSpace_equator :
    SimplyConnectedSpace ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∩ {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}) := by
  have hS : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have h3 : ∀ x : ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∩ {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}),
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 = 0 :=
    fun x => le_antisymm x.2.1 x.2.2
  let e : ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 0} ∩ {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 3}) ≃ₜ
      ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { toFun := fun x => ⟨!₂[((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) 0,
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1,
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 2], by
          have hx := mem_sphere_zero_iff_norm.1 x.1.2
          have hsq := norm_sq_fin_four ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))
          rw [hx, h3 x] at hsq
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            norm_sq_fin_three]
          simp
          linarith⟩
      invFun := fun w => ⟨⟨!₂[(w : EuclideanSpace ℝ (Fin 3)) 0, (w : EuclideanSpace ℝ (Fin 3)) 1,
        (w : EuclideanSpace ℝ (Fin 3)) 2, 0], by
          have hw := mem_sphere_zero_iff_norm.1 w.2
          have hsq := norm_sq_fin_three (w : EuclideanSpace ℝ (Fin 3))
          rw [hw] at hsq
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            norm_sq_fin_four]
          simp
          linarith⟩, by simp⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        ext i
        fin_cases i
        · simp
        · simp
        · simp
        · simpa using (h3 x).symm
      right_inv := fun w => by
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Casson

/-! ### Trivial groups -/

namespace SU2Rep

/-- The trivial group has no irreducible representation in `SU(2)`: its irreducible locus is
empty. -/
theorem isEmpty_irreducibleLocus_of_subsingleton (Γ : Type*) [Group Γ] [Subsingleton Γ] :
    IsEmpty (irreducibleLocus Γ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ρ, -, hirr⟩ := x.2
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 hirr
  exact hne (by rw [Subsingleton.elim γ δ])

/-- The irreducible locus of the trivial group, being empty, is a manifold of every dimension in
trace coordinates. -/
theorem hasTraceCharts_of_subsingleton (Γ : Type*) [Group Γ] [Subsingleton Γ] (n : ℕ) :
    HasTraceCharts Γ n :=
  ⟨fun x => ((isEmpty_irreducibleLocus_of_subsingleton Γ).false x).elim⟩

end SU2Rep

namespace FreeGroupBasis

/-- The trivial group is free on the empty set of generators. -/
def ofSubsingleton (G : Type*) [Group G] [Subsingleton G] : FreeGroupBasis (Fin 0) G :=
  haveI : Unique G := uniqueOfSubsingleton 1
  FreeGroupBasis.ofRepr MulEquiv.ofUnique

end FreeGroupBasis

namespace FundamentalGroup

/-- In a simply connected space every element of the fundamental group represents every free
loop. -/
theorem representsLoop_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {x₀ : X} (g : FundamentalGroup X x₀) (γ : C(Circle, X)) :
    RepresentsLoop g γ :=
  ⟨PathConnectedSpace.somePath x₀ (γ 1), Subsingleton.elim _ _⟩

end FundamentalGroup
