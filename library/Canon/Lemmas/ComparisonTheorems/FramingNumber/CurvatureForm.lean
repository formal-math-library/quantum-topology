/-
The curvature of a smooth connection on a bounding four-manifold and its first Pontryagin form.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ConnectionCurvature
import Canon.FurtherNotions.FramingNumber.Curvature
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The curvature form of a smooth connection on a bounding four-manifold

A smooth connection on the tangent bundle of a four-manifold with boundary has exactly one
curvature, which is computed from the connection form in the chart at each point.  Its first
Pontryagin form is the form `Manifold.pontryaginForm`, which is written in coordinates.

## Main results

* `ComparisonTheorems.FramingNumber.IsCurvature.unique`: a connection has at most one curvature.
* `ComparisonTheorems.FramingNumber.isCurvature_iff`: a smooth connection has exactly one.
* `ComparisonTheorems.FramingNumber.isCurvature_spaceConnection_iff`: the curvature of `d + A` is
  `dA + A ∧ A`.
* `ComparisonTheorems.FramingNumber.pontryaginForm_apply_sum`: the values of the first Pontryagin form.
* `ComparisonTheorems.FramingNumber.pontryaginForm_curvatureForm`
-/

open FiberBundle Set Filter Manifold VectorField
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- **A connection has at most one curvature**, as there are smooth fields through all tangent
vectors. -/
theorem IsCurvature.unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    {R R' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)}
    (h : IsCurvature cov R) (h' : IsCurvature cov R') : R = R' := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have e := h.2 x (extend E (v 0)) (extend E (v 1)) (extend E w) (contMDiffAt_extend I E _)
    (contMDiffAt_extend I E _) (contMDiffAt_extend I E _)
  have e' := h'.2 x (extend E (v 0)) (extend E (v 1)) (extend E w) (contMDiffAt_extend I E _)
    (contMDiffAt_extend I E _) (contMDiffAt_extend I E _)
  rw [extend_apply_self, extend_apply_self, extend_apply_self] at e e'
  exact e.trans e'.symm

section Curvature

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {cov : CovariantDerivative boundingCorners BoundingModel (fun x : W => TangentSpace
    boundingCorners x)}

/-- **The curvature form of a smooth connection is its curvature.** -/
theorem isCurvature_curvatureForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    IsCurvature cov (curvatureForm cov) :=
  ⟨hcov, fun _ _ _ _ hX hY hZ => curvatureForm_fields hcov hX hY hZ⟩

/-- **A smooth connection has exactly one curvature**, its curvature form. -/
theorem isCurvature_iff (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {R : (x : W) → TangentSpace boundingCorners x [⋀^Fin 2]→L[ℝ]
      (TangentSpace boundingCorners x →L[ℝ] TangentSpace boundingCorners x)} :
    IsCurvature cov R ↔ R = curvatureForm cov :=
  ⟨fun h => h.unique (isCurvature_curvatureForm hcov),
    fun h => h ▸ isCurvature_curvatureForm hcov⟩

end Curvature

/-- **The curvature of the connection `d + A`** of a normed space is `dA + A ∧ A`, for a smooth
one-form `A`. -/
theorem isCurvature_spaceConnection_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E →L[ℝ] E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    {R : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)} :
    IsCurvature (spaceConnection A) R ↔ R = spaceCurvature A := by
  have h : IsCurvature (spaceConnection A) (spaceCurvature A) :=
    ⟨contMDiffCovariantDerivative_spaceConnection hA, fun x _ _ _ hX hY hZ =>
      spaceConnection_fields (hA.differentiable (by simp) x) hX hY hZ⟩
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- The first Pontryagin form at a point of a normed space. -/
theorem pontryaginForm_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ]
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)} {x : E}
    {r : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)} (hr : R x = r) (v : Fin 4 → E) :
    pontryaginForm R x v = -(1 / (8 * Real.pi ^ 2)) * clmTrace E (wedgeAt r r v) := by
  subst hr
  rfl

/-- The values of the first Pontryagin form, as a sum over all permutations. -/
theorem pontryaginForm_apply_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (v : Fin 4 → TangentSpace I x) :
    pontryaginForm R x v = -(1 / (32 * Real.pi ^ 2)) * altSum fun σ =>
      LinearMap.trace ℝ (TangentSpace I x)
        ((R x ![v (σ 0), v (σ 1)] * R x ![v (σ 2), v (σ 3)] :
          TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
  refine (congrArg (-(1 / (8 * Real.pi ^ 2)) * ·) (clmTrace_wedgeAt (E := E) (R x) v)).trans ?_
  rw [← mul_assoc]
  congr 1
  ring

/-- **The first Pontryagin form of a smooth connection** is the form written in coordinates. -/
theorem pontryaginForm_curvatureForm {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
    [IsManifold boundingCorners ∞ W]
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ComparisonTheorems.FramingNumber.pontryaginForm (curvatureForm cov) =
      Manifold.pontryaginForm cov := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine Eq.trans ?_ (Manifold.pontryaginForm_apply hcov x v).symm
  rw [pontryaginForm_apply_sum]
  exact congrArg (fun f => -(1 / (32 * Real.pi ^ 2)) * altSum f) (funext fun σ =>
    congrArg₂ (fun a b : BoundingModel →L[ℝ] BoundingModel => clmTrace BoundingModel (a * b))
      (curvatureForm_apply cov x _ _) (curvatureForm_apply cov x _ _))

end ComparisonTheorems.FramingNumber
