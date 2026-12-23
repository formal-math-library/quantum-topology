/-
Connections with known curvature, and the trace of the exterior square of a two-form.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ConnectionCurvature
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.Pontryagin.EmptyFilling
import Canon.Lemmas.Manifold.Pontryagin.PlaneData
import Canon.Lemmas.Manifold.WedgeAt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Connections with known curvature

* The connection `d + x dy` of the plane has the curvature `dx ∧ dy`.
* The Levi-Civita connection of the round sphere, in stereographic coordinates, has the curvature
  `R(u, v) w = g(v, w) u - g(u, w) v`.
* A connection on the complex projective plane has the Pontryagin integral three.

## Main results

* `ComparisonTheorems.FramingNumber.spaceCurvature_planeForm`
* `ComparisonTheorems.FramingNumber.spaceCurvature_stereographicForm`
* `ComparisonTheorems.FramingNumber.exists_integral_pontryaginForm_eq_three`
* `ComparisonTheorems.FramingNumber.clmTrace_wedgeAt_four`: the trace of the exterior square of a
  two-form.
-/

open Set Filter Manifold VectorField
open scoped Manifold ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The values of the curvature `dA + A ∧ A`. -/
theorem spaceCurvature_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E →L[ℝ] E →L[ℝ] E) (x u v w : E) :
    (show E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) from spaceCurvature A x) ![u, v] w =
      fderiv ℝ A x u v w - fderiv ℝ A x v u w + (A x u (A x v w) - A x v (A x u w)) :=
  congrArg (fun L : E →L[ℝ] E => L w) (curvatureTwoForm_apply _ _ u v)

/-- The curvature of `d + L` for a linear one-form `L`. -/
theorem spaceCurvature_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (x u v w : E) :
    (show E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) from spaceCurvature (fun y => L y) x) ![u, v] w =
      L u v w - L v u w + (L x u (L x v w) - L x v (L x u w)) := by
  rw [spaceCurvature_apply, ContinuousLinearMap.fderiv]

/-- The connection `d + A` is smooth only if `A` is. -/
theorem contDiff_of_contMDiffCovariantDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E →L[ℝ] E}
    (h : CovariantDerivative.ContMDiffCovariantDerivative (spaceConnection A) ∞) :
    ContDiff ℝ ∞ A := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w =>
    contDiff_iff_contDiffAt.2 fun x => ?_
  have h1 := contMDiffOn_univ.1 (h.contMDiff.contMDiff (σ := fun _ => w)
    (contMDiffOn_univ.2 (Bundle.Trivial.contMDiff_vectorField_iff.2 contDiff_const)))
  have h2 := ((contMDiffAt_hom_bundle _).1 (h1 x)).2.contDiffAt
  refine (h2.clm_apply (contDiffAt_const (c := v))).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space]
  refine Eq.trans ?_ (spaceConnection_apply A _ y v).symm
  simp

/-- The one-form `x dy` on the plane, as a multiple of the identity. -/
def planeForm : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (Complex.imCLM.smulRight (ContinuousLinearMap.id ℝ ℂ))

/-- The connection `d + x dy` of the plane has the curvature `dx ∧ dy`. -/
theorem spaceCurvature_planeForm (z u v w : ℂ) :
    (show ℂ [⋀^Fin 2]→L[ℝ] (ℂ →L[ℝ] ℂ) from spaceCurvature (fun q => planeForm q) z) ![u, v] w =
      (u.re * v.im - v.re * u.im) • w := by
  refine (spaceCurvature_linear _ z u v w).trans ?_
  show u.re • v.im • w - v.re • u.im • w +
    (z.re • u.im • z.re • v.im • w - z.re • v.im • z.re • u.im • w) = _
  module

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The inner product as a bilinear map. -/
def innerMap : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerₗ E).mkContinuous₂ 1 fun x y => by simpa using! norm_inner_le_norm (𝕜 := ℝ) x y

/-- The value of the bilinear map `innerMap` on two vectors is their inner product. -/
theorem innerMap_apply (x y : E) : innerMap E x y = ⟪x, y⟫_ℝ := rfl

/-- The trilinear map `(x, u, v) ↦ ⟪u, v⟫ x - ⟪x, u⟫ v - ⟪x, v⟫ u`. -/
def stereographicMap : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.smulRightL ℝ E E).comp (innerMap E)).flip -
    ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E)).flip (ContinuousLinearMap.id ℝ E)).comp
      (innerMap E) - (ContinuousLinearMap.smulRightL ℝ E E).comp (innerMap E)

/-- The value of `stereographicMap` on three vectors. -/
theorem stereographicMap_apply (x u v : E) :
    stereographicMap x u v = ⟪u, v⟫_ℝ • x - ⟪x, u⟫_ℝ • v - ⟪x, v⟫_ℝ • u := rfl

/-- The connection form of the round metric `4 |dx|² / (1 + |x|²)²`, the metric of the unit sphere
in stereographic coordinates. -/
def stereographicForm (x : E) : E →L[ℝ] E →L[ℝ] E := (2 / (1 + ‖x‖ ^ 2)) • stereographicMap x

/-- The derivative of the conformal factor. -/
theorem hasFDerivAt_stereographicFactor (x : E) :
    HasFDerivAt (fun y : E => 2 / (1 + ‖y‖ ^ 2)) (-((2 / (1 + ‖x‖ ^ 2)) ^ 2 • innerMap E x)) x := by
  have hx : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h := ((hasDerivAt_inv hx).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).const_mul 2
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => div_eq_mul_inv _ _)
  ext v
  simp [innerMap]
  field_simp

/-- The connection form is smooth. -/
theorem contDiff_stereographicForm : ContDiff ℝ ∞ (stereographicForm (E := E)) :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun x => by positivity).smul
    (stereographicMap (E := E)).contDiff

/-- The derivative of the connection form. -/
theorem hasFDerivAt_stereographicForm (x : E) :
    HasFDerivAt stereographicForm ((2 / (1 + ‖x‖ ^ 2)) • stereographicMap -
      ((2 / (1 + ‖x‖ ^ 2)) ^ 2 • (innerMap E x).smulRight (stereographicMap x))) x := by
  have h := HasFDerivAt.smul (F := E →L[ℝ] E →L[ℝ] E) (hasFDerivAt_stereographicFactor x)
    (ContinuousLinearMap.hasFDerivAt (stereographicMap (E := E)))
  refine h.congr_fderiv ?_
  ext v
  simp [smul_smul]
  abel

/-- The connection has no torsion. -/
theorem stereographicForm_symm (x u v : E) : stereographicForm x u v = stereographicForm x v u := by
  simp only [stereographicForm, smul_apply, stereographicMap_apply, real_inner_comm u v]
  module

/-- The connection respects the round metric. -/
theorem fderiv_roundMetric (x u v w : E) :
    fderiv ℝ (fun y : E => (2 / (1 + ‖y‖ ^ 2)) ^ 2 * ⟪v, w⟫_ℝ) x u =
      (2 / (1 + ‖x‖ ^ 2)) ^ 2 *
        (⟪stereographicForm x u v, w⟫_ℝ + ⟪v, stereographicForm x u w⟫_ℝ) := by
  rw [(((hasFDerivAt_stereographicFactor x).pow 2).mul_const _).fderiv]
  simp only [stereographicForm, smul_apply, stereographicMap_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v, real_inner_comm x v]
  simp [innerMap_apply]
  ring

/-- **The curvature of the round sphere** is `R(u, v) w = g(v, w) u - g(u, w) v`. -/
theorem spaceCurvature_stereographicForm (x u v w : E) :
    (show E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E) from spaceCurvature stereographicForm x) ![u, v] w =
      (2 / (1 + ‖x‖ ^ 2)) ^ 2 • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  have hn : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hl : 2 / (1 + ‖x‖ ^ 2) * (1 + ⟪x, x⟫_ℝ) = 2 := by
    have hx : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
    rw [hn]
    field_simp
  rw [spaceCurvature_apply, (hasFDerivAt_stereographicForm x).fderiv]
  simp only [stereographicForm]
  generalize 2 / (1 + ‖x‖ ^ 2) = l at *
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerMap_apply,
    stereographicMap_apply, inner_sub_right, real_inner_smul_right, smul_sub]
  rw [real_inner_comm u v, real_inner_comm x u, real_inner_comm x v]
  generalize ⟪x, x⟫_ℝ = n at *
  match_scalars
  · linear_combination (-(l * ⟪v, w⟫_ℝ)) * hl
  · ring
  · linear_combination (l * ⟪u, w⟫_ℝ) * hl
  · ring

end Sphere

/-- The signed sum over the permutations of four letters, for a function with the symmetries of the
products of the values of a two-form. -/
theorem altSum_four (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i j k l, f j i k l = -f i j k l) (h2 : ∀ i j k l, f i j l k = -f i j k l)
    (h3 : ∀ i j k l, f k l i j = f i j k l) :
    altSum (fun σ => f (σ 0) (σ 1) (σ 2) (σ 3)) = 8 * (f 0 1 2 3 - f 0 2 1 3 + f 0 3 1 2) := by
  have h := sum_perm_four fun t => (f (t 0) (t 1) (t 2) (t 3) : ℂ)
  simp only [Matrix.cons_val] at h
  norm_cast at h
  refine h.trans ?_
  linarith [h1 0 1 2 3, h1 0 1 3 2, h2 0 1 2 3, h3 0 1 2 3, h1 2 3 0 1, h2 2 3 0 1, h1 2 3 1 0,
    h1 0 2 1 3, h1 0 2 3 1, h2 0 2 1 3, h3 0 2 1 3, h1 1 3 0 2, h2 1 3 0 2, h1 1 3 2 0,
    h1 0 3 1 2, h1 0 3 2 1, h2 0 3 1 2, h3 0 3 1 2, h1 1 2 0 3, h2 1 2 0 3, h1 1 2 3 0]

/-- **The trace of the exterior square of a two-form** with values in the endomorphisms. -/
theorem clmTrace_wedgeAt_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) (a b c d : E) :
    clmTrace E (wedgeAt r r ![a, b, c, d]) = 2 * (clmTrace E (r ![a, b] * r ![c, d]) -
      clmTrace E (r ![a, c] * r ![b, d]) + clmTrace E (r ![a, d] * r ![b, c])) := by
  have hs : ∀ u v, r ![v, u] = -r ![u, v] := fun u v => by
    have h := r.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide)
    rwa [show (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] from by
      funext i; fin_cases i <;> rfl] at h
  have hc : ∀ p q : E →L[ℝ] E, clmTrace E (p * q) = clmTrace E (q * p) := fun p q =>
    LinearMap.trace_mul_comm ℝ (p : E →ₗ[ℝ] E) q
  have h := altSum_four (fun i j k l => clmTrace E
    (r ![![a, b, c, d] i, ![a, b, c, d] j] * r ![![a, b, c, d] k, ![a, b, c, d] l]))
    (fun i j k l => by rw [hs, neg_mul, map_neg]) (fun i j k l => by rw [hs (![a, b, c, d] k),
      mul_neg, map_neg]) fun i j k l => hc _ _
  rw [clmTrace_wedgeAt, h]
  simp only [Matrix.cons_val]
  ring

/-- **The complex projective plane** as a filling of the manifold without points: its signature is
one, and it has a smooth connection of Pontryagin integral three. -/
theorem exists_integral_pontryaginForm_eq_three [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (o : Manifold.Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    ∃ (W : BordismB.Bounding (𝓡 3) M o)
      (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x)),
      IsSignature 1 W.orientation 1 ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        IsParallelNearBoundary W τ cov ∧
        Manifold.integral boundingCorners W.orientation (Manifold.pontryaginForm cov) = 3 := by
  obtain ⟨W, cov, hs, hc, hp, hi⟩ := exists_bounding_of_isEmpty o τ
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation }
    PlaneProjection.tangentData Kirby.ProjectivePlane.isSignature_orientation
  exact ⟨W, cov, hs, hc, hp, hi.trans PlaneProjection.integral_tangentData_form⟩

end ComparisonTheorems.FramingNumber
