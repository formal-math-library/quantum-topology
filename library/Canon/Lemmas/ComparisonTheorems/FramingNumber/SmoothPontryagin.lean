/-
The Pontryagin form of a smooth connection is smooth.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChartForm
import Canon.Manifold.DifferentialForm

/-!
# The Pontryagin form is smooth

The Pontryagin form of a connection on the tangent bundle of a four-manifold with boundary is a
smooth differential form if the connection is smooth.

## Main results

* `ComparisonTheorems.FramingNumber.isSmoothForm_pontryaginForm`.
-/

open Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

/-- The Pontryagin integrand of a smooth one-form is smooth. -/
theorem contDiffOn_pontryaginDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (T : R →L[ℝ] ℝ) {S t : Set E}
    (hS : UniqueDiffOn ℝ S) (htS : t ⊆ S) (ht : ∀ z ∈ t, t ∈ 𝓝[S] z) {A : E → E →L[ℝ] R}
    (hA : ContDiffOn ℝ ∞ A t) (b : Fin 4 → E) : ContDiffOn ℝ ∞ (pontryaginDensity T A S b) t := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ A S) t := fun z hz =>
    (((hA z hz).mono_of_mem_nhdsWithin (ht z hz)).fderivWithin_right hS (m := ∞) (by simp)
      (htS hz)).mono htS
  have hF : ∀ a c, ContDiffOn ℝ ∞ (fun z => localCurvature A S z a c) t := fun a c =>
    (((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).add
      (((hA.clm_apply contDiffOn_const).mul (hA.clm_apply contDiffOn_const)).sub
        ((hA.clm_apply contDiffOn_const).mul (hA.clm_apply contDiffOn_const)))
  unfold pontryaginDensity altSum
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (T.contDiff.comp_contDiffOn ((hF _ _).mul (hF _ _)))

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}

/-- **The Pontryagin form of a smooth connection is smooth.** -/
theorem isSmoothForm_pontryaginForm
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    IsSmoothForm boundingCorners (pontryaginForm cov) := by
  intro c
  have hP := contDiffOn_pontryaginDensity (clmTrace BoundingModel) boundingCorners.uniqueDiffOn
    (extChartAt_target_subset_range c) (fun z hz => extChartAt_target_mem_nhdsWithin_of_mem hz)
    (contDiffOn_connectionForm hcov c) boundingBasis
  refine ((contDiffOn_const (c := -(1 / (32 * Real.pi ^ 2)))).mul hP).smul
    (contDiffOn_const (c := boundingVolume)) |>.congr fun z hz => ?_
  have hx := (extChartAt boundingCorners c).map_target hz
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := DFunLike.congr_fun ((formInChartB boundingCorners c
    (pontryaginForm cov) z).toAlternatingMap.eq_smul_basis_det boundingBasis) v
  have h1 := pontryaginForm_apply_chart hcov hx boundingBasis
  rw [(extChartAt boundingCorners c).right_inv hz] at h1
  exact h.trans (congrArg₂ (· * ·) h1 (boundingVolume_apply v).symm)

end ComparisonTheorems.FramingNumber
