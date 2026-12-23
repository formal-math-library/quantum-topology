/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives

/-!
# The geometric inputs of the small energy bound, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter HeegaardFloer
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

variable {D : BasedDiagram} (A : AnalyticData D)

/-- Multiplication by `i` is an isometry of the metric of analytic data. -/
theorem AnalyticData.isInvariantI_metric : IsInvariantI A.metric := by
  obtain ⟨J, ⟨-, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact hg

/-- **Primitives for a diagram.**  Let the open set `N` meet the region of every basepoint.  Off
`N` the Kähler form has primitives bounded by the metric, one killing the tangent vectors of the
lower circles and one those of the upper circles. -/
theorem AnalyticData.exists_primitives {N : Set D.Surface} (hN : IsOpen N)
    (hwN : ∀ i, (connectedComponentIn ((⋃ j, range (D.lower j)) ∪ ⋃ j, range (D.upper j))ᶜ (D.w i) ∩
      N).Nonempty) :
    ∃ (O : Set D.Surface) (lamA lamB : D.Surface → ℂ →L[ℝ] ℝ) (C : ℝ), 0 < C ∧
      IsAreaPrimitive A.metric O lamA ∧ IsAreaPrimitive A.metric O lamB ∧
      (∀ p ∈ O, ∀ τ, lamA p τ ^ 2 ≤ C * metricAt A.metric p τ τ) ∧
      (∀ p ∈ O, ∀ τ, lamB p τ ^ 2 ≤ C * metricAt A.metric p τ τ) ∧
      (∀ i, ∀ (p : D.Surface) (τ : ℂ), IsTangentVector (range (D.lower i)) p τ → lamA p τ = 0) ∧
      (∀ i, ∀ (p : D.Surface) (τ : ℂ), IsTangentVector (range (D.upper i)) p τ → lamB p τ = 0) ∧
      ∀ p ∉ N, p ∈ O := by
  choose q hqC hqN using hwN
  obtain ⟨U, hUo, hqU, hUN⟩ := normal_exists_closure_subset (finite_range q).isClosed hN
    (range_subset_iff.2 hqN)
  have hg := A.isInvariantI_metric
  have hsm : ∀ {a : Fin D.d → Circle → D.Surface},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) →
        ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ) :=
    fun ha k => (ha k).contMDiff.comp contMDiff_circleExp
  have hcomp : ∀ {T : Set D.Surface},
      T ⊆ (⋃ j, range (D.lower j)) ∪ (⋃ j, range (D.upper j)) →
      (∀ p ∉ T, ∃! m, D.w m ∈ connectedComponentIn Tᶜ p) →
        ∀ p ∉ T, (connectedComponentIn Tᶜ p ∩ U).Nonempty := fun hT h p hp => by
    obtain ⟨m, hm, -⟩ := h p hp
    exact ⟨q m, (connectedComponentIn_eq hm).symm ▸
      connectedComponentIn_mono _ (compl_subset_compl.2 hT) (hqC m), hqU (mem_range_self m)⟩
  obtain ⟨lamA, hA, hAv, hAc, -⟩ := CPT.exists_areaPrimitive hg D.isCurveFamily_lower
    (hsm D.lower_isSmoothEmbedding) hUo (hcomp subset_union_left D.lower_component)
  obtain ⟨lamB, hB, hBv, hBc, -⟩ := CPT.exists_areaPrimitive hg D.isCurveFamily_upper
    (hsm D.upper_isSmoothEmbedding) hUo (hcomp subset_union_right D.upper_component)
  obtain ⟨CA, hCA0, hCA⟩ := CPT.exists_sq_le_metricAt (g := A.metric) hA
  obtain ⟨CB, hCB0, hCB⟩ := CPT.exists_sq_le_metricAt (g := A.metric) hB
  have hprim : ∀ {lam : D.Surface → ℂ →L[ℝ] ℝ}, CPT.IsSmoothForm lam →
      (∀ (c : D.Surface), ∀ y ∈ (chartAt ℂ c).target, (chartAt ℂ c).symm y ∉ U →
        CPT.planarCurl (CPT.formPullback lam (chartAt ℂ c).symm) y = chartArea A.metric c y) →
      IsAreaPrimitive A.metric (closure U)ᶜ lam := fun hl hc =>
    ⟨isClosed_closure.isOpen_compl,
      fun c => (hl _ (IsManifold.chart_mem_maximalAtlas c)).mono inter_subset_left,
      fun c y hy => hc c y hy.1 fun h => hy.2 (subset_closure h)⟩
  refine ⟨(closure U)ᶜ, lamA, lamB, max CA CB, lt_max_of_lt_left hCA0, hprim hA hAc,
    hprim hB hBc, fun p _ τ => (hCA p τ).trans ?_, fun p _ τ => (hCB p τ).trans ?_,
    fun i p τ h => hAv.apply_eq_zero h, fun i p τ h => hBv.apply_eq_zero h,
    fun p hp h => hp (hUN h)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inner_self_nonneg_of_metric _ p τ)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inner_self_nonneg_of_metric _ p τ)

end FarFloer.Based
