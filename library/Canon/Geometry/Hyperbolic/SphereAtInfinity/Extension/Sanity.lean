import Canon.Geometry.Hyperbolic.SphereAtInfinity.Extension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Module

noncomputable section

open MeasureTheory Metric PoincareBall
open scoped RealInnerProductSpace Manifold Pointwise

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The visual direction from `x ∈ Dⁿ` to `y ∈ S_∞` has hyperbolic length one. -/
theorem visualDirection_hyperbolic_norm {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ = 1) : 2 / (1 - ‖x‖ ^ 2) * ‖visualDirection x y‖ = 1 := by
  have ha : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxy : x - y ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, hy] at hx; exact lt_irrefl _ hx
  have hd : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1 := by rw [norm_sub_sq_real, hy]; ring
  have hdpos : 0 < ‖x - y‖ ^ 2 := by positivity
  have hw : ‖(‖x - y‖ ^ 2)⁻¹ • (x - y) + (1 - ‖x‖ ^ 2)⁻¹ • x‖ ^ 2 = ((1 - ‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm x y]
    rw [hd] at hdpos ⊢
    have h1 := hdpos.ne'
    have h2 := ha.ne'
    field_simp
    ring
  have hw' : ‖(‖x - y‖ ^ 2)⁻¹ • (x - y) + (1 - ‖x‖ ^ 2)⁻¹ • x‖ = (1 - ‖x‖ ^ 2)⁻¹ := by
    have h := congrArg Real.sqrt hw
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, Real.sqrt_sq ha.le] at h
  rw [visualDirection, norm_smul, norm_neg, hw', Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 := ha.ne'
  field_simp
  try ring

/-- The unit vector of the line `ℝ¹`. -/
def e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

theorem inner_e₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₁]; norm_num

/-- On the line `D¹ = (-1, 1)`: the ray from `1/2` with initial velocity the visual direction of
`-1` ends at `-1` (the direction is `-3/8`, of hyperbolic length `(8/3) · (3/8) = 1`). -/
theorem visualEndpoint_visualDirection_line :
    visualEndpoint ((1 / 2 : ℝ) • e₁) (visualDirection ((1 / 2 : ℝ) • e₁) ((-1 : ℝ) • e₁)) =
      (-1 : ℝ) • e₁ := by
  have hD : visualDirection ((1 / 2 : ℝ) • e₁) ((-1 : ℝ) • e₁) = (-3 / 8 : ℝ) • e₁ := by
    rw [visualDirection, ← sub_smul]
    simp only [norm_smul, norm_e₁, Real.norm_eq_abs, smul_smul, ← add_smul]
    congr 1
    norm_num
  rw [hD, visualEndpoint, moebiusTranslation]
  simp only [norm_smul, norm_e₁, Real.norm_eq_abs, smul_smul, ← add_smul, real_inner_smul_left,
    real_inner_smul_right, inner_e₁]
  congr 1
  norm_num

theorem moebiusTranslation_zero {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    moebiusTranslation 0 z = z := by
  simp [moebiusTranslation]

theorem visualDirection_zero {n : ℕ} :
    visualDirection (0 : EuclideanSpace ℝ (Fin n)) = fun z => (2 * ‖z‖ ^ 2)⁻¹ • z := by
  funext z
  simp only [visualDirection, norm_zero, zero_sub, norm_neg, smul_zero, add_zero, smul_neg,
    smul_smul]
  module

theorem visualEndpoint_zero {n : ℕ} :
    visualEndpoint (0 : EuclideanSpace ℝ (Fin n)) = fun w => (√(‖w‖ ^ 2))⁻¹ • w := by
  funext w
  rw [visualEndpoint, moebiusTranslation_zero, Real.sqrt_sq (norm_nonneg w)]

/-- At the centre of the ball, `i : T_y S_∞ → T_0 Dⁿ` is `Y ↦ Y / 2` (hyperbolic unit vectors at `0`
have Euclidean length `1/2`). -/
theorem visualInclusion_zero {n : ℕ} {y Y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    (hY : ⟪y, Y⟫ = 0) : visualInclusion 0 y Y = (1 / 2 : ℝ) • Y := by
  have hproj : (ℝ ∙ y)ᗮ.starProjection Y = Y :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hY)
  have hq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 : ℝ)
  have hne : 2 * ‖y‖ ^ 2 ≠ 0 := by rw [hy]; norm_num
  have hc := (hasFDerivAt_inv hne).comp y hq
  have hD := hc.smul (hasFDerivAt_id y)
  have hfun : visualDirection (0 : EuclideanSpace ℝ (Fin n)) =
      ((fun t : ℝ => t⁻¹) ∘ fun z : EuclideanSpace ℝ (Fin n) => 2 * ‖z‖ ^ 2) • id := by
    rw [visualDirection_zero]; rfl
  rw [visualInclusion, ContinuousLinearMap.comp_apply, hproj, hfun, hD.fderiv]
  simp [hY, hy]

/-- At the centre of the ball, `p : T_0 Dⁿ → T_y S_∞` is `e ↦ 2 (e - ⟪y, e⟫ y)`. -/
theorem visualProjection_zero {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    (e : EuclideanSpace ℝ (Fin n)) : visualProjection 0 y e = (2 : ℝ) • (e - ⟪y, e⟫ • y) := by
  have hv : visualDirection (0 : EuclideanSpace ℝ (Fin n)) y = (1 / 2 : ℝ) • y := by
    rw [visualDirection_zero]; simp only [hy]; norm_num
  have hnorm : ‖(1 / 2 : ℝ) • y‖ = 1 / 2 := by rw [norm_smul, hy]; norm_num
  have hv1 : ‖(1 / 2 : ℝ) • y‖ ^ 2 ≠ 0 := by rw [hnorm]; norm_num
  have hs := (hasStrictFDerivAt_norm_sq ((1 / 2 : ℝ) • y)).hasFDerivAt.sqrt hv1
  have hsne : √(‖(1 / 2 : ℝ) • y‖ ^ 2) ≠ 0 := by
    rw [Real.sqrt_sq (norm_nonneg _), hnorm]; norm_num
  have hc := (hasFDerivAt_inv hsne).comp ((1 / 2 : ℝ) • y) hs
  have hN := hc.smul (hasFDerivAt_id ((1 / 2 : ℝ) • y))
  have hfun : visualEndpoint (0 : EuclideanSpace ℝ (Fin n)) =
      ((fun t : ℝ => t⁻¹) ∘ fun w : EuclideanSpace ℝ (Fin n) => √(‖w‖ ^ 2)) • id := by
    rw [visualEndpoint_zero]; rfl
  rw [visualProjection, hv, hfun, hN.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, hnorm, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  module

/-- From the centre, a pushed-out `(0, k)`-tensor is `2⁻ᵏ T` on tangent vectors of `S_∞`; for the
hyperbolic metric `4 ⟪·, ·⟫` at `0` this is the round metric of the unit sphere. -/
theorem pushOutForm_zero {n k : ℕ} (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) (m : Fin k → EuclideanSpace ℝ (Fin n))
    (hm : ∀ i, ⟪y, m i⟫ = 0) : pushOutForm 0 T y m = (1 / 2 : ℝ) ^ k * T m := by
  simp only [pushOutForm, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [show (fun i => visualInclusion 0 y (m i)) = fun i => (1 / 2 : ℝ) • m i from
    funext fun i => visualInclusion_zero hy (hm i), T.map_smul_univ]
  simp [Finset.prod_const, smul_eq_mul]

/-- From the centre, a vector `e` pushes out to `e_∞(y) = 2 (e - ⟪y, e⟫ y)`, the conformal field
vanishing at `± e / ‖e‖`. -/
theorem pushOut_zero_vector {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    (e : EuclideanSpace ℝ (Fin n)) :
    pushOut 0 (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => _) e) y 0 =
      (2 : ℝ) • (e - ⟪y, e⟫ • y) := by
  simp only [pushOut, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply]
  exact visualProjection_zero hy e

theorem visualMeasure_zero {n : ℕ} :
    visualMeasure (0 : EuclideanSpace ℝ (Fin n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val := by
  rw [visualMeasure]
  congr 1
  funext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [visualEndpoint, moebiusTranslation_zero, hu, inv_one, one_smul]

/-- The visual average of a constant function (a `(0, 0)`-tensor field) is that constant: `av`
divides by the visual mass `4π`. -/
theorem visualAverageForm_const (c : E3 [×0]→L[ℝ] ℝ) : visualAverageForm (fun _ => c) 0 = c := by
  have : IsFiniteMeasure (visualMeasure (0 : E3)) := by rw [visualMeasure_zero]; infer_instance
  have : NeZero (visualMeasure (0 : E3)) := ⟨by
    rw [visualMeasure_zero, Ne, Measure.map_eq_zero_iff measurable_subtype_coe.aemeasurable]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure E3))⟩
  have hc : ∀ y, c.compContinuousLinearMap (fun _ => visualProjection (0 : E3) y) = c := by
    intro y; ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext i; exact i.elim0
  simp only [visualAverageForm, hc]
  exact average_const _ c

theorem average_visualMeasure_zero (g : E3 → E3) :
    ⨍ y, g y ∂visualMeasure (0 : E3) = ⨍ u, g u ∂(volume : Measure E3).toSphere := by
  rw [visualMeasure_zero, average_eq, average_eq,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
    measureReal_def, measureReal_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ]

theorem visualExtension_zero_eq (X : E3 → E3) :
    visualExtension X 0 =
      (3 / 2 : ℝ) • ⨍ u, visualInclusion 0 (u : E3) (X u) ∂(volume : Measure E3).toSphere := by
  have h := LinearIsometry.integral_comp_comm
    (μ := ((visualMeasure (0 : E3)) Set.univ)⁻¹ • visualMeasure (0 : E3))
    (continuousMultilinearCurryFin0 ℝ E3 E3).toLinearIsometry
    (fun y => (visualInclusion 0 y).compContinuousMultilinearMap
      ((ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E3)
        (X y)).compContinuousLinearMap fun _ => visualProjection 0 y))
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, continuousMultilinearCurryFin0_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply] at h
  have hav : visualAverage (fun y => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => E3) (X y)) 0 0 =
        ⨍ y, visualInclusion 0 y (X y) ∂visualMeasure (0 : E3) := by
    rw [visualAverage, average_eq', average_eq']
    exact h.symm
  rw [visualExtension, if_pos (show ‖(0 : E3)‖ < 1 by simp), hav, average_visualMeasure_zero]

/-- The infinitesimal hyperbolic translation of the ball in the direction `b`:
`X_b(z) = (1 + ‖z‖²) b - 2 ⟪b, z⟫ z`, with `X_b(0) = b` (the derivative at `t = 0` of `τ_{t b}`). -/
def killingTranslation (b z : E3) : E3 := (1 + ‖z‖ ^ 2) • b - (2 * ⟪b, z⟫) • z

theorem inner_visualExtension_killingTranslation (b : E3) :
    ⟪b, visualExtension (killingTranslation b) 0⟫ =
      3 / 2 * ⨍ u, (‖b‖ ^ 2 - ⟪b, (u : E3)⟫ * ⟪b, (u : E3)⟫) ∂(volume : Measure E3).toSphere := by
  rw [visualExtension_zero_eq]
  have hpt : ∀ u : sphere (0 : E3) 1,
      visualInclusion 0 (u : E3) (killingTranslation b u) = b - ⟪b, (u : E3)⟫ • (u : E3) := by
    intro u
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have horth : ⟪(u : E3), killingTranslation b u⟫ = 0 := by
      simp only [killingTranslation, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, real_inner_comm (u : E3) b]
      ring
    rw [visualInclusion_zero hu horth, killingTranslation, hu]
    module
  simp_rw [hpt]
  have hint : Integrable (fun u : sphere (0 : E3) 1 => b - ⟪b, (u : E3)⟫ • (u : E3))
      (volume : Measure E3).toSphere :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have h := (innerSL ℝ b).integral_comp_comm hint
  simp only [innerSL_apply_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [average_eq, average_eq, real_inner_smul_right, real_inner_smul_right, ← h, smul_eq_mul]

theorem norm_single_one (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp

/-- Calibration of `3/2`: for the infinitesimal hyperbolic
translations `X_{eᵢ}` along the coordinate axes, `∑ᵢ ⟪eᵢ, ex(X_{eᵢ})(0)⟫ = 3 = ∑ᵢ ⟪eᵢ, X_{eᵢ}(0)⟫`,
as `ex(X_b)(0) = X_b(0) = b`. -/
theorem sum_inner_visualExtension_killingTranslation :
    ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      visualExtension (killingTranslation (EuclideanSpace.single i 1)) 0⟫ = 3 := by
  have : NeZero (volume : Measure E3).toSphere :=
    ⟨Measure.toSphere_ne_zero (μ := (volume : Measure E3))⟩
  have hint : ∀ i : Fin 3, Integrable (fun u : sphere (0 : E3) 1 =>
      ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 - ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫ *
        ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫) (volume : Measure E3).toSphere :=
    fun i => Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∀ u : sphere (0 : E3) 1, ∑ i : Fin 3, (‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 -
      ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫ * ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫) =
        2 := by
    intro u
    have hu : ‖(u : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 u.2]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hu
    simp only [norm_single_one, EuclideanSpace.inner_single_left, Fin.sum_univ_three,
      map_one, one_mul]
    linear_combination (-1 : ℝ) * hu
  simp only [inner_visualExtension_killingTranslation]
  rw [← Finset.mul_sum]
  simp only [average_eq, ← Finset.smul_sum]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  simp only [hsum]
  rw [← average_eq, average_const]
  norm_num

/-- `ex X = X` on `S²_∞` (the visual average alone has other boundary values). -/
theorem visualExtension_of_norm_eq_one (X : E3 → E3) {y : E3} (hy : ‖y‖ = 1) :
    visualExtension X y = X y := by
  simp [visualExtension, hy]

theorem integralCurve_zero_const {t : ℝ} {γ : ℝ → ℝ}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun _ => (0 : ℝ)) (Set.uIcc 0 t)) :
    γ t = γ 0 := by
  have hd : ∀ s ∈ Set.uIcc 0 t,
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ)) (Set.uIcc 0 t) s :=
    fun s hs => hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hγ s hs)
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun _ _ => (by simp : ‖(1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ)‖ ≤ 0))
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h2 : ‖γ t - γ 0‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- The zero vector field (flow the identity) is `k`-quasi-isometric for every `k ≥ 0`,
in both time directions. -/
theorem isQuasiIsometric_zero {k : ℝ} (hk : 0 ≤ k) :
    VectorField.IsQuasiIsometric 𝓘(ℝ, ℝ) k (fun _ : ℝ => (0 : ℝ)) := by
  intro γ δ t hγ hδ
  rw [integralCurve_zero_const hγ, integralCurve_zero_const hδ]
  have hkt : 0 ≤ k * |t| := mul_nonneg hk (abs_nonneg t)
  exact ⟨mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.2 (by linarith)),
    le_mul_of_one_le_left dist_nonneg (Real.one_le_exp hkt)⟩

theorem smulRight_one_zero : (1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ) = 0 := by ext; simp

/-- The field `x ↦ x` on `ℝ` (flow `x ↦ eᵗ x`) is not `0`-quasi-isometric. -/
theorem not_isQuasiIsometric_id : ¬ VectorField.IsQuasiIsometric 𝓘(ℝ, ℝ) 0 (fun x : ℝ => x) := by
  intro h
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) Real.exp (fun x : ℝ => x) (Set.uIcc 0 1) :=
    fun s _ => hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (hasDerivAt_iff_hasFDerivAt.1 (Real.hasDerivAt_exp s)).hasFDerivWithinAt
  have hδ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) (fun _ => (0 : ℝ)) (fun x : ℝ => x)
      (Set.uIcc 0 1) :=
    fun s _ => hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) s (Set.uIcc (0 : ℝ) 1)).congr_fderiv
        smulRight_one_zero.symm)
  have := (h Real.exp (fun _ => 0) 1 hγ hδ).2
  norm_num [Real.dist_eq] at this

section OffCentre

variable {n k : ℕ}

theorem moebiusTranslation_denom_pos {x z : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hz : ‖z‖ = 1) : 0 < 1 + 2 * ⟪x, z⟫ + ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
  have hp : |⟪x, z⟫| ≤ ‖x‖ := by simpa [hz] using abs_real_inner_le_norm x z
  rw [hz]; nlinarith [abs_le.mp hp, norm_nonneg x]

/-- The Möbius translation maps the unit sphere to itself. -/
theorem norm_moebiusTranslation {x z : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hz : ‖z‖ = 1) :
    ‖moebiusTranslation x z‖ = 1 := by
  have hD := moebiusTranslation_denom_pos hx hz
  unfold moebiusTranslation
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD, inv_mul_eq_one₀ hD.ne',
    ← sq_eq_sq₀ hD.le (norm_nonneg _),
    ← real_inner_self_eq_norm_sq ((1 - ‖x‖ ^ 2) • z + (1 + 2 * ⟪x, z⟫ + ‖z‖ ^ 2) • x)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, hz, real_inner_comm x z]
  ring

theorem norm_visualEndpoint {x w : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hw : w ≠ 0) :
    ‖visualEndpoint x w‖ = 1 :=
  norm_moebiusTranslation hx (norm_smul_inv_norm hw)

/-- The visual endpoint of the visual direction of `y` is `y`, at every point of the ball. -/
theorem visualEndpoint_visualDirection {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ = 1) : visualEndpoint x (visualDirection x y) = y := by
  have hs : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxy : x - y ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, hy] at hx; exact lt_irrefl _ hx
  have hd : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1 := by rw [norm_sub_sq_real, hy]; ring
  have hdpos : 0 < ‖x - y‖ ^ 2 := by positivity
  have hN := visualDirection_hyperbolic_norm hx hy
  have hnorm : ‖visualDirection x y‖ = (1 - ‖x‖ ^ 2) / 2 := by
    field_simp at hN ⊢; linarith
  have hdne : ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1 ≠ 0 := by rw [← hd]; exact hdpos.ne'
  have hsne := hs.ne'
  have hv : ‖visualDirection x y‖⁻¹ • visualDirection x y =
      (-(1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1) - 1) • x +
        ((1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1)) • y := by
    rw [hnorm, visualDirection, hd]
    match_scalars <;> field_simp <;> ring
  have hvn : ‖(-(1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1) - 1) • x +
        ((1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1)) • y‖ = 1 := by
    rw [← hv]; exact norm_smul_inv_norm (by rw [← norm_ne_zero_iff, hnorm]; positivity)
  have hpos := moebiusTranslation_denom_pos hx hvn
  rw [hvn] at hpos
  rw [visualEndpoint, hv, moebiusTranslation, hvn, inv_smul_eq_iff₀ hpos.ne']
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  match_scalars <;> field_simp <;> ring

theorem differentiableAt_visualDirection {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    DifferentiableAt ℝ (visualDirection x) y := by
  have h : ‖x - y‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hxy
  have hq : DifferentiableAt ℝ (fun z => ‖x - z‖ ^ 2) y :=
    (differentiableAt_id.const_sub x).norm_sq ℝ
  exact (((hq.inv h).smul (differentiableAt_id.const_sub x)).add_const _).const_smul
    (-((1 - ‖x‖ ^ 2) ^ 2 / 2) : ℝ)

theorem differentiableAt_moebiusTranslation {x z : EuclideanSpace ℝ (Fin n)}
    (hD : 1 + 2 * ⟪x, z⟫ + ‖x‖ ^ 2 * ‖z‖ ^ 2 ≠ 0) :
    DifferentiableAt ℝ (moebiusTranslation x) z := by
  have hsq : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2) z :=
    differentiableAt_id.norm_sq ℝ
  have hin : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) => ⟪x, z⟫) z :=
    (differentiableAt_const x).inner ℝ differentiableAt_id
  have hden := ((differentiableAt_const (1 : ℝ)).add ((differentiableAt_const (2 : ℝ)).mul hin)).add
    ((differentiableAt_const (‖x‖ ^ 2)).mul hsq)
  have hnum := ((differentiableAt_const (1 - ‖x‖ ^ 2 : ℝ)).smul differentiableAt_id).add
    ((((differentiableAt_const (1 : ℝ)).add ((differentiableAt_const (2 : ℝ)).mul hin)).add
      hsq).smul (differentiableAt_const x))
  exact (hden.inv hD).smul hnum

theorem differentiableAt_visualEndpoint {x w : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hw : w ≠ 0) : DifferentiableAt ℝ (visualEndpoint x) w := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw']
  have hD := (moebiusTranslation_denom_pos hx hu).ne'
  have hN : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖⁻¹ • w) w :=
    ((differentiableAt_id.norm ℝ hw).inv hw').smul differentiableAt_id
  show DifferentiableAt ℝ (moebiusTranslation x ∘ fun w => ‖w‖⁻¹ • w) w
  exact (differentiableAt_moebiusTranslation hD).comp (f := fun w => ‖w‖⁻¹ • w) w hN

theorem ne_of_norm_lt_one_of_norm_eq_one {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ = 1) : x ≠ y := by rintro rfl; rw [hy] at hx; exact lt_irrefl _ hx

theorem visualDirection_ne_zero {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) :
    visualDirection x y ≠ 0 := by
  have h := visualDirection_hyperbolic_norm hx hy
  intro h0; rw [h0, norm_zero, mul_zero] at h; exact zero_ne_one h

/-- `p ∘ i = id` on `T_y S_∞ = y^⊥`, at every point `x` of the ball. -/
theorem visualProjection_visualInclusion {x y Y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ = 1) (hY : ⟪y, Y⟫ = 0) : visualProjection x y (visualInclusion x y Y) = Y := by
  have key : ∀ Z : EuclideanSpace ℝ (Fin n), ‖Z‖ = 1 → ⟪y, Z⟫ = 0 →
      fderiv ℝ (visualEndpoint x) (visualDirection x y) (fderiv ℝ (visualDirection x) y Z) = Z := by
    intro Z hZ hyZ
    set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => Real.cos t • y + Real.sin t • Z
    have hγ0 : γ 0 = y := by simp [γ]
    have hγn : ∀ t, ‖γ t‖ = 1 := fun t => by
      have h2 : ‖γ t‖ ^ 2 = 1 := by
        simp only [γ, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hy, hZ, hyZ]
        nlinarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (γ t)]
    have hγd : HasDerivAt γ Z 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.cos t • y + Real.sin t • Z)
          ((-Real.sin 0) • y + Real.cos 0 • Z) 0 :=
        ((Real.hasDerivAt_cos 0).smul_const y).add ((Real.hasDerivAt_sin 0).smul_const Z)
      have h2 : (-Real.sin 0) • y + Real.cos 0 • Z = Z := by simp
      rw [h2] at h1; exact h1
    have hD :=
      (differentiableAt_visualDirection (ne_of_norm_lt_one_of_norm_eq_one hx hy)).hasFDerivAt
    have hE := (differentiableAt_visualEndpoint hx (visualDirection_ne_zero hx hy)).hasFDerivAt
    rw [← hγ0] at hD hE
    have hc := hE.comp_hasDerivAt (0 : ℝ) (hD.comp_hasDerivAt (0 : ℝ) hγd)
    have hfun : (visualEndpoint x ∘ visualDirection x ∘ γ) = γ := by
      funext t; exact visualEndpoint_visualDirection hx (hγn t)
    rw [hfun, hγ0] at hc
    exact hc.unique hγd
  have hproj : (ℝ ∙ y)ᗮ.starProjection Y = Y :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hY)
  rw [visualInclusion, ContinuousLinearMap.comp_apply, hproj, visualProjection]
  rcases eq_or_ne Y 0 with rfl | hY0
  · simp
  have hn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.2 hY0
  have h := key (‖Y‖⁻¹ • Y) (norm_smul_inv_norm hY0) (by rw [real_inner_smul_right, hY, mul_zero])
  rw [map_smul, map_smul] at h
  calc _ = ‖Y‖ • (‖Y‖⁻¹ • fderiv ℝ (visualEndpoint x) (visualDirection x y)
        (fderiv ℝ (visualDirection x) y Y)) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = Y := by rw [h, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- `p` takes values in `T_y S_∞ = y^⊥`, at every point `x` of the ball. -/
theorem inner_visualProjection {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪y, visualProjection x y v⟫ = 0 := by
  have hD0 := visualDirection_ne_zero hx hy
  have hE := (differentiableAt_visualEndpoint hx hD0).hasFDerivAt
  have h1 := hE.norm_sq
  have h0 : HasFDerivAt (fun w => ‖visualEndpoint x w‖ ^ 2) (0 : _ →L[ℝ] ℝ)
      (visualDirection x y) := by
    refine (hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hD0] with w hw
    rw [norm_visualEndpoint hx hw, one_pow]
  have h := congrArg (fun L => L v) (h1.unique h0)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, visualEndpoint_visualDirection hx hy] at h
  rw [visualProjection]
  simpa using h

/-- The pushed-out `(1, k)`-tensor takes values in `T_y S_∞ = y^⊥`, at every point of the ball. -/
theorem inner_pushOut {k : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1)
    (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n))
    (m : Fin k → EuclideanSpace ℝ (Fin n)) : ⟪y, pushOut x T y m⟫ = 0 := by
  simp only [pushOut, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  exact inner_visualProjection hx hy _

/-- Off the centre, `i` on `T_y S_∞ = y^⊥`: with `d = ‖x - y‖²`,
`i Y = -((1 - ‖x‖²)² / 2) (2 ⟪x, Y⟫ / d² · (x - y) - Y / d)`. -/
theorem visualInclusion_apply {x y Y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y)
    (hY : ⟪y, Y⟫ = 0) :
    visualInclusion x y Y = (-((1 - ‖x‖ ^ 2) ^ 2 / 2)) •
      ((2 * ⟪x, Y⟫ / (‖x - y‖ ^ 2) ^ 2) • (x - y) - (‖x - y‖ ^ 2)⁻¹ • Y) := by
  have h : ‖x - y‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hxy
  have hq := ((hasFDerivAt_id y).const_sub x).norm_sq
  have hi := (hasFDerivAt_inv h).comp y hq
  have hf := ((hi.smul ((hasFDerivAt_id y).const_sub x)).add_const
    ((1 - ‖x‖ ^ 2)⁻¹ • x)).const_smul (-((1 - ‖x‖ ^ 2) ^ 2 / 2) : ℝ)
  have hD : HasFDerivAt (visualDirection x) _ y := hf
  have hproj : (ℝ ∙ y)ᗮ.starProjection Y = Y :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hY)
  rw [visualInclusion, ContinuousLinearMap.comp_apply, hproj, hD.fderiv]
  have hYy : ⟪Y, y⟫ = 0 := by rw [real_inner_comm]; exact hY
  simp only [Function.comp_def]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, inner_neg_right,
    ContinuousLinearMap.toSpanSingleton_apply, inner_sub_left, hY, sub_zero, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, real_inner_comm Y x]
  module

/-- The Poincaré metric of the ball at `x`, `(2 / (1 - ‖x‖²))² ⟪·, ·⟫`, as a bilinear form. -/
def poincareMetric (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ :=
  (2 / (1 - ‖x‖ ^ 2)) ^ 2 • ContinuousLinearMap.uncurryLeft
    ((continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.comp (innerSL ℝ))

theorem poincareMetric_apply (x : EuclideanSpace ℝ (Fin n)) (m : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    poincareMetric x m = (2 / (1 - ‖x‖ ^ 2)) ^ 2 * ⟪m 0, m 1⟫ := by
  simp [poincareMetric, ContinuousLinearMap.uncurryLeft_apply]
  left; rfl

/-- The Poincaré metric at `x` pushes out to `((1 - ‖x‖²) / ‖x - y‖²)² ⟪·, ·⟫` on `T_y S_∞ = y^⊥`
(the ball form of the source's `4 (h + r²/h)⁻² |dz|²`). -/
theorem pushOutForm_poincareMetric {x y Y Y' : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ = 1) (hY : ⟪y, Y⟫ = 0) (hY' : ⟪y, Y'⟫ = 0) :
    pushOutForm x (poincareMetric x) y ![Y, Y'] =
      ((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) ^ 2 * ⟪Y, Y'⟫ := by
  have hxy : x ≠ y := by rintro rfl; rw [hy] at hx; exact lt_irrefl _ hx
  have hs : 1 - ‖x‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
  have hd : ‖x - y‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using hxy
  simp only [pushOutForm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    poincareMetric_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [visualInclusion_apply hxy hY, visualInclusion_apply hxy hY']
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hY, hY', real_inner_comm y Y,
    real_inner_comm Y x, real_inner_comm Y' x]
  have hd2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1 := by rw [norm_sub_sq_real, hy]; ring
  have hd' : ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + 1 ≠ 0 := hd2 ▸ hd
  rw [hy, real_inner_comm x y, hd2]
  field_simp
  ring

theorem visualMeasure_dim_zero (x : EuclideanSpace ℝ (Fin 0)) : visualMeasure x = 0 := by
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun u => by
    have h := u.2
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) 0,
      norm_zero] at h
    exact zero_ne_one h⟩
  rw [visualMeasure, Measure.eq_zero_of_isEmpty (volume.toSphere), Measure.map_zero]

theorem visualAverage_dim_zero {k : ℕ}
    (T : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) [×k]→L[ℝ] EuclideanSpace ℝ (Fin 0))
    (x : EuclideanSpace ℝ (Fin 0)) : visualAverage T x = 0 := by
  rw [visualAverage, visualMeasure_dim_zero, average_zero_measure]

theorem visualAverageForm_dim_zero {k : ℕ}
    (ω : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) [×k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) : visualAverageForm ω x = 0 := by
  rw [visualAverageForm, visualMeasure_dim_zero, average_zero_measure]

theorem visualAverageTensor_dim_zero {l k : ℕ}
    (T : EuclideanSpace ℝ (Fin 0) →
      (EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ) [×l]→L[ℝ] EuclideanSpace ℝ (Fin 0) [×k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) : visualAverageTensor T x = 0 := by
  rw [visualAverageTensor, visualMeasure_dim_zero, average_zero_measure]

/-- A `(1, k)`-tensor in vector-valued form `T : E [×k]→L E`, as the curried `(1, k)`-tensor
`(β; Y₁, …, Y_k) ↦ β (T(Y₁, …, Y_k))`. -/
def vectorTensorL :
    (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) [×1]→L[ℝ] EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℝ).flip

theorem vectorTensorL_apply (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n))
    (β : Fin 1 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) (m : Fin k → EuclideanSpace ℝ (Fin n)) :
    vectorTensorL T β m = β 0 (T m) := by
  simp [vectorTensorL]

/-- `pushOutTensor` on type `(0, k)` is `pushOutForm`. -/
theorem pushOutTensor_constOfIsEmpty (x : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    pushOutTensor x (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) T) y =
      ContinuousMultilinearMap.constOfIsEmpty ℝ _ (pushOutForm x T y) := by
  ext β m; simp [pushOutTensor, pushOutForm]

/-- `pushOutTensor` on type `(1, k)` is `pushOut`: `T_∞(β; Y) = β (pushOut x T y Y)`. -/
theorem pushOutTensor_vectorTensorL (x : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pushOutTensor x (vectorTensorL T) y = vectorTensorL (pushOut x T y) := by
  ext β m; simp [pushOutTensor, pushOut, vectorTensorL_apply]

/-- `visualAverageTensor` on type `(0, k)` is `visualAverageForm`. -/
theorem visualAverageTensor_constOfIsEmpty
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    visualAverageTensor (fun y => ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ω y)) x =
      ContinuousMultilinearMap.constOfIsEmpty ℝ _ (visualAverageForm ω x) := by
  have hpt : ∀ y, (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
      fun _ => visualProjection x y).compContinuousMultilinearMap
      ((ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (ω y)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.precomp ℝ (visualInclusion x y)) =
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) _).symm
        ((ω y).compContinuousLinearMap fun _ => visualProjection x y) := fun y => by
    ext β m; simp
  rw [visualAverageTensor, visualAverageForm]
  simp_rw [hpt]
  rw [average_eq, average_eq]
  have h := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)).symm.toLinearIsometry.integral_comp_comm
    (μ := visualMeasure x) (fun y => (ω y).compContinuousLinearMap fun _ => visualProjection x y)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h
  rw [h]
  ext β m
  simp

end OffCentre

/-- A linear isometry of `ℝⁿ` restricted to the unit sphere. -/
def sphereIsometry {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨L u, by simp⟩

theorem continuous_sphereIsometry {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (sphereIsometry L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

/-- The solid-angle measure of the unit sphere is invariant under linear isometries. -/
theorem measurePreserving_sphereIsometry {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (sphereIsometry L) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hm := (continuous_sphereIsometry L).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (hm hs)]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereIsometry L ⁻¹' s) :
      Set (EuclideanSpace ℝ (Fin n))) = L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨t, ht, L u, ⟨_, hu, rfl⟩, by simp⟩
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, hx⟩
      refine ⟨t, ht, L.symm v, ⟨⟨L.symm v, by simp⟩, ?_, rfl⟩, ?_⟩
      · simpa [sphereIsometry] using hv
      · rw [← L.symm.map_smul, hx]; simp
  rw [hset]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

theorem injective_sphereIsometry {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Function.Injective (sphereIsometry L) := fun u v h =>
  Subtype.ext (L.injective (congrArg Subtype.val h))

theorem integral_comp_sphereIsometry {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → F) :
    ∫ u, g (sphereIsometry L u) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  (measurePreserving_sphereIsometry L).integral_comp
    ((continuous_sphereIsometry L).isClosedEmbedding
      (injective_sphereIsometry L)).measurableEmbedding g

theorem integrable_toSphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : E3) 1 → F} (hg : Continuous g) :
    Integrable g (volume : Measure E3).toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Odd functions average to zero: `∫ ⟪c, u⟫ dσ = 0`. -/
theorem integral_inner_toSphere (c : E3) :
    ∫ u : sphere (0 : E3) 1, ⟪c, (u : E3)⟫ ∂(volume : Measure E3).toSphere = 0 := by
  have h := integral_comp_sphereIsometry (LinearIsometryEquiv.neg ℝ)
    (fun u : sphere (0 : E3) 1 => ⟪c, (u : E3)⟫)
  simp only [sphereIsometry, LinearIsometryEquiv.coe_neg, inner_neg_right,
    integral_neg] at h
  linarith

theorem integral_inner_sq_of_norm_eq {v w : E3} (h : ‖v‖ = ‖w‖) :
    ∫ u : sphere (0 : E3) 1, ⟪w, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere =
      ∫ u : sphere (0 : E3) 1, ⟪v, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere := by
  set R := (ℝ ∙ (v - w))ᗮ.reflection
  have hR : ∀ u : E3, ⟪w, u⟫ = ⟪v, R u⟫ := fun u => by
    rw [← Submodule.reflection_sub h, ← R.inner_map_map, Submodule.reflection_reflection]
  simp_rw [hR]
  exact integral_comp_sphereIsometry R (fun u : sphere (0 : E3) 1 => ⟪v, (u : E3)⟫ ^ 2)

theorem sum_integral_inner_single_sq :
    ∑ i : Fin 3, ∫ u : sphere (0 : E3) 1, ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫ ^ 2
      ∂(volume : Measure E3).toSphere = (volume : Measure E3).toSphere.real Set.univ := by
  rw [← integral_finsetSum _ fun i _ => integrable_toSphere (by fun_prop)]
  have hs : ∀ u : sphere (0 : E3) 1,
      ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ), (u : E3)⟫ ^ 2 = 1 := by
    intro u
    have hu : ‖(u : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 u.2]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hu
    simpa [EuclideanSpace.inner_single_left] using hu
  simp_rw [hs]
  simp

/-- `∫ ⟪b, u⟫² dσ = ‖b‖² σ(S²) / 3`. -/
theorem integral_inner_sq_toSphere (b : E3) :
    ∫ u : sphere (0 : E3) 1, ⟪b, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere =
      ‖b‖ ^ 2 * (volume : Measure E3).toSphere.real Set.univ / 3 := by
  set e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  have he : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have h0 : ∀ i, ∫ u : sphere (0 : E3) 1, ⟪e i, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere =
      ∫ u : sphere (0 : E3) 1, ⟪e 0, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere :=
    fun i => integral_inner_sq_of_norm_eq (by rw [he, he])
  have hsum := sum_integral_inner_single_sq
  simp only [Fin.sum_univ_three] at hsum
  rw [show EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = e 1 from rfl,
    show EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = e 2 from rfl,
    show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = e 0 from rfl, h0 1, h0 2] at hsum
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hv : ‖(‖b‖⁻¹ • b)‖ = ‖e 0‖ := by
    rw [norm_smul, he, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := integral_inner_sq_of_norm_eq hv
  have hpt : ∀ u : sphere (0 : E3) 1, ⟪b, (u : E3)⟫ ^ 2 = ‖b‖ ^ 2 * ⟪‖b‖⁻¹ • b, (u : E3)⟫ ^ 2 :=
    fun u => by rw [real_inner_smul_left]; field_simp
  simp_rw [hpt]
  have h3 : ∫ u : sphere (0 : E3) 1, ⟪e 0, (u : E3)⟫ ^ 2 ∂(volume : Measure E3).toSphere =
      (volume : Measure E3).toSphere.real Set.univ / 3 := by linarith
  rw [integral_const_mul, ← h1, h3]; ring

/-- `∫ ⟪b, u⟫ ⟪c, u⟫ dσ = ⟪b, c⟫ σ(S²) / 3`, by polarisation. -/
theorem integral_inner_mul_inner_toSphere (b c : E3) :
    ∫ u : sphere (0 : E3) 1, ⟪b, (u : E3)⟫ * ⟪c, (u : E3)⟫ ∂(volume : Measure E3).toSphere =
      ⟪b, c⟫ * (volume : Measure E3).toSphere.real Set.univ / 3 := by
  have hpol : ∀ u : sphere (0 : E3) 1, ⟪b, (u : E3)⟫ * ⟪c, (u : E3)⟫ =
      (⟪b + c, (u : E3)⟫ ^ 2 - ⟪b - c, (u : E3)⟫ ^ 2) / 4 := fun u => by
    rw [inner_add_left, inner_sub_left]; ring
  simp_rw [hpol]
  rw [integral_div, integral_sub (integrable_toSphere (by fun_prop))
    (integrable_toSphere (by fun_prop)), integral_inner_sq_toSphere, integral_inner_sq_toSphere]
  have h1 := norm_add_sq_real b c
  have h2 := norm_sub_sq_real b c
  rw [h1, h2]; ring

/-- `∫ ⟪b, u⟫ u dσ = (σ(S²) / 3) b`. -/
theorem integral_inner_smul_toSphere (b : E3) :
    ∫ u : sphere (0 : E3) 1, ⟪b, (u : E3)⟫ • (u : E3) ∂(volume : Measure E3).toSphere =
      ((volume : Measure E3).toSphere.real Set.univ / 3) • b := by
  refine ext_inner_left ℝ fun c => ?_
  rw [← integral_inner (integrable_toSphere (by fun_prop))]
  simp_rw [real_inner_smul_right]
  rw [integral_inner_mul_inner_toSphere b c, real_inner_comm]; ring

theorem integral_sub_inner_smul_toSphere (b : E3) :
    ∫ u : sphere (0 : E3) 1, (b - ⟪b, (u : E3)⟫ • (u : E3)) ∂(volume : Measure E3).toSphere =
      (2 * (volume : Measure E3).toSphere.real Set.univ / 3) • b := by
  rw [integral_sub (integrable_const b) (integrable_toSphere (by fun_prop)),
    integral_inner_smul_toSphere, integral_const, ← sub_smul]
  congr 1; ring

theorem toSphere_real_univ_pos : 0 < (volume : Measure E3).toSphere.real Set.univ := by
  have : NeZero (volume : Measure E3).toSphere :=
    ⟨Measure.toSphere_ne_zero (μ := (volume : Measure E3))⟩
  exact measureReal_univ_pos

/-- The value at the centre, in full: `ex(X_b)(0) = X_b(0) = b` for the infinitesimal hyperbolic
translation `X_b`. -/
theorem visualExtension_killingTranslation_zero (b : E3) :
    visualExtension (killingTranslation b) 0 = b := by
  rw [visualExtension_zero_eq]
  have hpt : ∀ u : sphere (0 : E3) 1,
      visualInclusion 0 (u : E3) (killingTranslation b u) = b - ⟪b, (u : E3)⟫ • (u : E3) := by
    intro u
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have horth : ⟪(u : E3), killingTranslation b u⟫ = 0 := by
      simp only [killingTranslation, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, real_inner_comm (u : E3) b]
      ring
    rw [visualInclusion_zero hu horth, killingTranslation, hu]
    module
  simp_rw [hpt]
  rw [average_eq, integral_sub_inner_smul_toSphere, smul_smul, smul_smul]
  have := toSphere_real_univ_pos
  convert one_smul ℝ b using 2
  field_simp

/-- The parabolic Killing field of the ball fixing `e ∈ S²` and translating along `b ⊥ e`:
`P_{e,b}(z) = (1 + ‖z‖²) b - 2⟪b, z⟫ z - 2⟪e, z⟫ b + 2⟪b, z⟫ e`, the hyperbolic translation
field `X_b` plus the rotation field `z ↦ 2(⟪b, z⟫ e - ⟪e, z⟫ b)`; the ball form of an
infinitesimal translation of `C` (for `‖e‖ = 1`, `⟪e, b⟫ = 0`). -/
def parabolicField (e b z : E3) : E3 :=
  (1 + ‖z‖ ^ 2) • b - (2 * ⟪b, z⟫) • z - (2 * ⟪e, z⟫) • b + (2 * ⟪b, z⟫) • e

/-- At the centre: `ex(P_{e,b})(0) = P_{e,b}(0) = b` (the rotation part averages
to zero; this holds for every `e`, `b`). -/
theorem visualExtension_parabolicField_zero (e b : E3) :
    visualExtension (parabolicField e b) 0 = b := by
  rw [visualExtension_zero_eq]
  have hpt : ∀ u : sphere (0 : E3) 1,
      visualInclusion 0 (u : E3) (parabolicField e b u) =
        (b - ⟪b, (u : E3)⟫ • (u : E3)) + (⟪b, (u : E3)⟫ • e - ⟪e, (u : E3)⟫ • b) := by
    intro u
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have horth : ⟪(u : E3), parabolicField e b u⟫ = 0 := by
      simp only [parabolicField, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, real_inner_comm (u : E3) b, real_inner_comm (u : E3) e]
      ring
    rw [visualInclusion_zero hu horth, parabolicField, hu]
    module
  simp_rw [hpt]
  rw [average_eq, integral_add (integrable_toSphere (by fun_prop))
    (integrable_toSphere (by fun_prop)), integral_sub_inner_smul_toSphere,
    integral_sub (integrable_toSphere (by fun_prop)) (integrable_toSphere (by fun_prop)),
    integral_smul_const, integral_smul_const, integral_inner_toSphere, integral_inner_toSphere,
    zero_smul, zero_smul, sub_zero, add_zero, smul_smul, smul_smul]
  have := toSphere_real_univ_pos
  convert one_smul ℝ b using 2
  field_simp

/-- The point `x₀ = e₀ / 2` of the ball `D³`. -/
def halfE₀ : E3 := (1 / 2 : ℝ) • EuclideanSpace.single 0 1

/-- Off the centre the visual measure is not the round one: seen from `x₀ = e₀ / 2`, the sphere
is weighted towards `x₀`, `∫ ⟪x₀, y⟫ dV_{x₀}(y) > 0` (for the round measure it is `0`). -/
theorem integral_inner_visualMeasure_halfE₀_pos :
    0 < ∫ y, ⟪halfE₀, y⟫ ∂visualMeasure halfE₀ := by
  set x := halfE₀
  have hx2 : ‖x‖ ^ 2 = 1 / 4 := by
    simp only [x, halfE₀, norm_smul, EuclideanSpace.norm_single, norm_one]; norm_num
  have hm : Measurable (visualEndpoint x) := by unfold visualEndpoint moebiusTranslation; fun_prop
  have hm' : Measurable fun u : sphere (0 : E3) 1 => visualEndpoint x u :=
    hm.comp measurable_subtype_coe
  rw [visualMeasure, integral_map hm'.aemeasurable
    (by fun_prop : Continuous fun y : E3 => ⟪x, y⟫).aestronglyMeasurable]
  set φ : ℝ → ℝ := fun a => (5 / 4 * a + 1 / 2) / (5 / 4 + 2 * a)
  have ha : ∀ u : sphere (0 : E3) 1, |⟪x, (u : E3)⟫| ≤ 1 / 2 := fun u => by
    have h := abs_real_inner_le_norm x u
    rw [mem_sphere_zero_iff_norm.1 u.2, mul_one] at h
    have : ‖x‖ = 1 / 2 := by nlinarith [norm_nonneg x]
    linarith
  have hpt : ∀ u : sphere (0 : E3) 1, ⟪x, visualEndpoint x u⟫ = φ ⟪x, (u : E3)⟫ := fun u => by
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have hden : 5 / 4 + 2 * ⟪x, (u : E3)⟫ ≠ 0 := by
      have := abs_le.1 (ha u); linarith
    rw [visualEndpoint, hu, inv_one, one_smul, moebiusTranslation]
    simp only [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu, hx2, φ]
    field_simp
    ring
  simp_rw [hpt]
  have hden : ∀ u : sphere (0 : E3) 1, 5 / 4 + 2 * ⟪x, (u : E3)⟫ ≠ 0 := fun u => by
    have := abs_le.1 (ha u); linarith
  have hcont : Continuous fun u : sphere (0 : E3) 1 => φ ⟪x, (u : E3)⟫ :=
    (by fun_prop : Continuous fun u : sphere (0 : E3) 1 => 5 / 4 * ⟪x, (u : E3)⟫ + 1 / 2).div
      (by fun_prop) hden
  have hsym := integral_comp_sphereIsometry (LinearIsometryEquiv.neg ℝ)
    (fun u : sphere (0 : E3) 1 => φ ⟪x, (u : E3)⟫)
  simp only [sphereIsometry, LinearIsometryEquiv.coe_neg, inner_neg_right] at hsym
  have hcont' : Continuous fun u : sphere (0 : E3) 1 => φ (-⟪x, (u : E3)⟫) := by
    have := hcont.comp (continuous_sphereIsometry (LinearIsometryEquiv.neg ℝ))
    simpa [Function.comp_def, sphereIsometry] using this
  have hg : ∀ u : sphere (0 : E3) 1, φ ⟪x, (u : E3)⟫ + φ (-⟪x, (u : E3)⟫) =
      (20 - 80 * ⟪x, (u : E3)⟫ ^ 2) / (25 - 64 * ⟪x, (u : E3)⟫ ^ 2) := fun u => by
    have h1 := hden u
    have h2 : 5 / 4 + 2 * -⟪x, (u : E3)⟫ ≠ 0 := by have := abs_le.1 (ha u); linarith
    have h3 : 25 - 64 * ⟪x, (u : E3)⟫ ^ 2 ≠ 0 := by have := abs_le.1 (ha u); nlinarith
    simp only [φ]
    rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    ring
  have hsum : 0 < ∫ u : sphere (0 : E3) 1, (φ ⟪x, (u : E3)⟫ + φ (-⟪x, (u : E3)⟫))
      ∂(volume : Measure E3).toSphere := by
    have hnn : 0 ≤ fun u : sphere (0 : E3) 1 => φ ⟪x, (u : E3)⟫ + φ (-⟪x, (u : E3)⟫) :=
      fun u => by
        show 0 ≤ φ _ + φ _
        rw [hg]
        have := abs_le.1 (ha u)
        apply div_nonneg <;> nlinarith
    rw [integral_pos_iff_support_of_nonneg hnn (integrable_toSphere (hcont.add hcont'))]
    refine (hcont.add hcont').isOpen_support.measure_pos _
      ⟨⟨EuclideanSpace.single 1 1, by simp⟩, ?_⟩
    rw [Function.mem_support, Pi.add_apply, hg]
    simp [x, halfE₀, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [integral_add (integrable_toSphere hcont) (integrable_toSphere hcont'), hsym] at hsum
  linarith

