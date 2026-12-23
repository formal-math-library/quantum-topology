/-
The primitives and the constants of the small energy bound for a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CPT.AreaPrimitive
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.CPT.SmallEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# The geometric inputs of the small energy bound

For a pointed diagram with analytic data and an open set `N` that meets the region of every
basepoint, an open set of
the surface contains all points off `N`, and on it the Kähler form has two primitives, one killing
the tangent vectors of the lower circles and one those of the upper ones, both bounded by the
metric.

## Main results

* `FloerAnalysis.CPT.exists_sq_le_metricAt`: a smooth one-form is bounded by the metric.
* `FloerAnalysis.CPT.exists_sq_norm_embedDeriv_le`: so is the derivative of a map of `Sym^d`.
* `FloerAnalysis.AnalyticData.exists_primitives`: the open set and the two primitives.
-/

open Set Filter HeegaardFloer
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace CPT

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- On a compact surface the square of a smooth one-form is at most a multiple of the metric. -/
theorem exists_sq_le_metricAt [CompactSpace S] {lam : S → ℂ →L[ℝ] ℝ} (hlam : IsSmoothForm lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ p τ, lam p τ ^ 2 ≤ C * metricAt g p τ τ := by
  have hloc : ∀ c : S, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 c, ∀ τ, lam p τ ^ 2 ≤ C * metricAt g p τ τ := by
    intro c
    set φ := chartAt ℂ c
    have hy₀ : φ c ∈ φ.target := φ.map_source (mem_chart_source ℂ c)
    have hlamc : ContinuousAt (formPullback lam φ.symm) (φ c) :=
      (hlam φ (IsManifold.chart_mem_maximalAtlas c)).continuousOn.continuousAt
        (φ.open_target.mem_nhds hy₀)
    have hgc : ContinuousAt (chartMetric g.inner φ) (φ c) :=
      (Riemannian.contDiffOn_chartMetric g (chart_mem_atlas ℂ c)).continuousOn.continuousAt
        (φ.open_target.mem_nhds hy₀)
    obtain ⟨C, hC0, hC⟩ := exists_eventually_forall_le_mul (x₀ := φ c) (F := ℂ)
      (φ.open_target.mem_nhds hy₀)
      (f := fun b => formPullback lam φ.symm b.1 b.2 ^ 2)
      (h := fun b => chartMetric g.inner φ b.1 b.2 b.2) (R := univ)
      (fun v => ((hlamc.comp' (x := (φ c, v)) continuousAt_fst).clm_apply continuousAt_snd).pow 2)
      (fun v => ((hgc.comp' (x := (φ c, v)) continuousAt_fst).clm_apply continuousAt_snd).clm_apply
        continuousAt_snd)
      (fun v hv => absurd (mem_univ _) hv) (fun _ _ _ _ h => h)
      (fun y _ v a => by simp only [map_smul, smul_eq_mul]; ring)
      (fun y _ v a => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
      (fun v hv _ => (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas ℂ c)).pos _ hy₀ v hv)
    refine ⟨C, hC0, ?_⟩
    filter_upwards [(φ.continuousAt (mem_chart_source ℂ c)).eventually hC,
      φ.open_source.mem_nhds (mem_chart_source ℂ c)] with p hp hps τ
    have hmd : φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) := mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c
    set ξ : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p τ with hξ
    have hT : mapJac φ.symm (φ p) ξ = τ := DFunLike.congr_fun (hmd.symm_comp_deriv hps) τ
    have hpp : φ.symm (φ p) = p := φ.left_inv hps
    have h := hp ξ (mem_univ _)
    change formPullback lam φ.symm (φ p) ξ ^ 2 ≤ C * metricAt g (φ.symm (φ p))
      (mapJac φ.symm (φ p) ξ) (mapJac φ.symm (φ p) ξ) at h
    rw [formPullback, ContinuousLinearMap.comp_apply, hT, hpp] at h
    exact h
  choose C hC0 hC using hloc
  obtain ⟨s, -, hcov⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hC c
  refine ⟨1 + ∑ c ∈ s, C c,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun c _ => (hC0 c).le), fun p τ => ?_⟩
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hcov (mem_univ p))
  refine (hpc τ).trans (mul_le_mul_of_nonneg_right ?_ (inner_self_nonneg_of_metric g p τ))
  linarith [Finset.single_le_sum (fun j _ => (hC0 j).le) hc]

variable [Nonempty S] [CompactSpace S] {d : ℕ} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivative of a smooth map of the symmetric product is bounded, on the images of tangent
vectors of the product, by the lengths of their components. -/
theorem exists_sq_norm_embedDeriv_le {e : SymmetricProductSpace S d → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin d → S) (x : Fin d → ℂ),
      ‖embedDeriv e (SymmetricProductSpace.mk p) (mkDeriv p x)‖ ^ 2 ≤
        C * ∑ k, metricAt g (p k) (x k) (x k) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨C₁, h₁, hC₁⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨C₂, h₂, hC₂⟩ := exists_forall_inner_mfderiv_mk_le g G
  refine ⟨C₁ * C₂ + 1, by positivity, fun p x =>
    (hC₁ _ (mem_univ _) (mkDeriv p x)).trans
      ((mul_le_mul_of_nonneg_left (hC₂ p x) h₁).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Finset.sum_nonneg fun k _ => inner_self_nonneg_of_metric g (p k) (x k))

end CPT

variable {D : PointedDiagram} (A : AnalyticData D)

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

end FloerAnalysis
