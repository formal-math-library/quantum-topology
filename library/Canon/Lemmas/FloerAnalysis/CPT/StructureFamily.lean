/-
A compact family of paths of almost complex structures is a family for compactness.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Compact families of paths of structures

A continuous family of paths `P i`, indexed by a compact space and each smooth in `s` and the
point together, is for the `C^∞` topology a family of structures in the sense of compactness:
in every chart its coefficients have bounded derivatives, and a subspace that is totally real for
each member at each point is uniformly so.  In particular this holds for a convergent sequence of
paths with its limit.

## Main definitions

* `FloerAnalysis.pathFamily P`: the paths read as families that depend on the point of the strip.

## Main results

* `FloerAnalysis.chartCoeff_change`: the coefficients in two charts.
* `FloerAnalysis.continuousOn_chartCoeff_pathFamily`: joint continuity of the coefficients.
* `FloerAnalysis.isStructureFamily_pathFamily`: the hypotheses of compactness.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The paths `P i` as families that depend on the point `(s, t)` of the strip, through `s`. -/
def pathFamily {ι : Type*} (P : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) :
    ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun i z => P i z.1

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The domain of the change of coordinates from the chart `φ` to the chart `ψ`. -/
def chartOverlap (φ ψ : OpenPartialHomeomorph X E) : Set E :=
  φ.target ∩ φ.symm ⁻¹' ψ.source

/-- The conjugation by the derivatives of the changes of coordinates between two charts. -/
def chartConjugation (φ ψ : OpenPartialHomeomorph X E) (y : E) :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (φ ∘ ψ.symm) (ψ (φ.symm y)))).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (ψ ∘ φ.symm) y))

variable {φ ψ : OpenPartialHomeomorph X E}

omit [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The overlap is open. -/
theorem isOpen_chartOverlap (φ ψ : OpenPartialHomeomorph X E) : IsOpen (chartOverlap φ ψ) :=
  φ.isOpen_inter_preimage_symm ψ.open_source

omit [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The change of coordinates maps the overlap into the opposite one. -/
theorem change_mem_chartOverlap {y : E} (hy : y ∈ chartOverlap φ ψ) :
    ψ (φ.symm y) ∈ chartOverlap ψ φ := by
  refine ⟨ψ.map_source hy.2, ?_⟩
  rw [mem_preimage, ψ.left_inv hy.2]
  exact φ.map_target hy.1

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The change of coordinates is smooth. -/
theorem contDiffOn_chartChange (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (ψ ∘ φ.symm) (chartOverlap φ ψ) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hψ).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left) fun _ hy => hy.2)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The conjugation depends smoothly on the point. -/
theorem contDiffOn_chartConjugation (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContDiffOn ℝ ∞ (chartConjugation φ ψ) (chartOverlap φ ψ) := by
  have h1 := (contDiffOn_chartChange hφ hψ).fderiv_of_isOpen (isOpen_chartOverlap φ ψ)
    (m := ∞) (by simp)
  have h2 := (contDiffOn_chartChange hψ hφ).fderiv_of_isOpen (isOpen_chartOverlap ψ φ)
    (m := ∞) (by simp)
  exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn
      (h2.comp (contDiffOn_chartChange hφ hψ) fun y hy => change_mem_chartOverlap hy)).clm_comp
    ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn h1)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients in the chart `φ` are conjugate to those in the chart `ψ`. -/
theorem chartCoeff_change (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (z : ℝ × ℝ)
    {y : E} (hy : y ∈ chartOverlap φ ψ) :
    chartCoeff φ J (z, y) =
      chartConjugation φ ψ y (chartCoeff ψ J (z, ψ (φ.symm y))) := by
  set x := φ.symm y with hx
  have hxφ : x ∈ φ.source := φ.map_target hy.1
  have hxψ : x ∈ ψ.source := hy.2
  have hψx : ψ.symm (ψ x) = x := ψ.left_inv hxψ
  have mφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
    (contMDiffAt_of_mem_maximalAtlas hφ hxφ).mdifferentiableAt (by simp)
  have mψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x :=
    (contMDiffAt_of_mem_maximalAtlas hψ hxψ).mdifferentiableAt (by simp)
  have mφ' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have mψ' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hxψ))).mdifferentiableAt (by simp)
  have h1 : ∀ v, fderiv ℝ (ψ ∘ φ.symm) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v) := fun v => by
    have h := mfderiv_comp y mψ mφ'
    rw [mfderiv_eq_fderiv] at h
    exact ContinuousLinearMap.ext_iff.1 h v
  have h2 : ∀ v, fderiv ℝ (φ ∘ ψ.symm) (ψ x) v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ x) v) := fun v => by
    have h := mfderiv_comp (ψ x) (I' := 𝓘(ℝ, E)) (g := φ) (by rw [hψx]; exact mφ) mψ'
    rw [mfderiv_eq_fderiv, hψx] at h
    exact ContinuousLinearMap.ext_iff.1 h v
  have h3 : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x v) = v := fun v => by
    have h := mfderiv_comp x mψ' mψ
    have he : (ψ.symm ∘ ψ) =ᶠ[𝓝 x] id :=
      (ψ.eventually_left_inverse hxψ).mono fun _ hz => hz
    rw [he.mfderiv_eq, mfderiv_id] at h
    exact (ContinuousLinearMap.ext_iff.1 h v).symm
  refine ContinuousLinearMap.ext fun v => ?_
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (J z x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v)) =
    fderiv ℝ (φ ∘ ψ.symm) (ψ x) (chartCoeff ψ J (z, ψ x) (fderiv ℝ (ψ ∘ φ.symm) y v))
  rw [h1, h2]
  simp only [chartCoeff]
  rw [hψx]
  show _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x (J z x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y v))))))
  rw [h3, h3]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients in a preferred chart are those of the `C^∞` topology on paths. -/
theorem chartCoeff_chartAt {ι : Type*} (P : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) (i : ι)
    (x₀ : X) (z : ℝ × ℝ) (y : E) :
    chartCoeff (chartAt E x₀) (pathFamily P i) (z, y) =
      HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀ (z.1, y) := by
  rw [pathInChart_eq_coefficients]
  simp [chartCoeff, pathFamily, HeegaardFloer.PathCoefficients.coefficients]
  rfl

variable [FiniteDimensional ℝ E] {ι : Type*} [TopologicalSpace ι]
  {P : ι → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}

/-- The coefficients of an almost complex path are smooth on `[0, 1]` times a preferred chart. -/
theorem contDiffOn_pathInChart {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J) (x₀ : X) :
    ContDiffOn ℝ ∞ (HeegaardFloer.pathInChart 𝓘(ℝ, E) J x₀)
      (Icc (0 : ℝ) 1 ×ˢ (chartAt E x₀).target) := by
  have h := HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.2 x₀
  rw [← pathInChart_eq_coefficients] at h
  simpa using h

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- In a continuous family each derivative of the coefficients depends continuously on the index,
uniformly on compact sets. -/
theorem tendstoUniformlyOn_pathInChart (hP : Continuous P) (x₀ : X) (k : ℕ) {K : Set (ℝ × E)}
    (hK : IsCompact K) (hKT : K ⊆ Icc (0 : ℝ) 1 ×ˢ (chartAt E x₀).target) (i₀ : ι) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k (HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀)
        (Icc (0 : ℝ) 1 ×ˢ (chartAt E x₀).target))
      (iteratedFDerivWithin ℝ k (HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i₀) x₀)
        (Icc (0 : ℝ) 1 ×ˢ (chartAt E x₀).target)) (𝓝 i₀) K := by
  have h := hP.tendsto i₀
  simp only [nhds_iInf, Filter.tendsto_iInf, nhds_induced,
    Filter.tendsto_comap_iff] at h
  have hk := h x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hk
  have h' := hk K ⟨hK, by simpa using hKT⟩
  simp only [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id, Set.range_id,
    modelWithCornersSelf_coe, Set.inter_univ] at h'
  exact h'

/-- In a continuous family of almost complex paths the coefficients in a chart are jointly
continuous in the index and the point. -/
theorem continuousOn_chartCoeff_pathFamily (hP : Continuous P)
    (hac : ∀ i, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (P i))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (t : ℝ) :
    ContinuousOn (fun a : ι × (ℝ × E) => chartCoeff φ (pathFamily P a.1) ((a.2.1, t), a.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) := by
  rintro ⟨i₀, s₀, y₀⟩ ⟨-, hs₀, hy₀⟩
  set x₀ := φ.symm y₀ with hx₀
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hy₀' : y₀ ∈ chartOverlap φ ψ := ⟨hy₀, mem_chart_source E x₀⟩
  set g : E → E := ψ ∘ φ.symm with hg
  have hgc : ContinuousAt g y₀ :=
    ((contDiffOn_chartChange hφ hψa).continuousOn).continuousAt
      ((isOpen_chartOverlap φ ψ).mem_nhds hy₀')
  have hgy : g y₀ ∈ ψ.target := ψ.map_source hy₀'.2
  obtain ⟨σ, hσ, hσs⟩ := nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds hgy)
  set T : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall (g y₀) σ with hT
  have hTc : IsCompact T :=
    isCompact_Icc.prod (FiniteDimensional.proper_real E |>.isCompact_closedBall _ _)
  have hTsub : T ⊆ Icc (0 : ℝ) 1 ×ˢ ψ.target := prod_mono Subset.rfl hσs
  set F : ι → ℝ × E → E →L[ℝ] E := fun i => HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀ with hF
  have hu : TendstoUniformlyOn F (F i₀) (𝓝 i₀) T := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_pathInChart hP x₀ 0 hTc hTsub i₀) ε hε] with i hi p hp
    have := hi p hp
    rw [dist_eq_norm] at this ⊢
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] at this
    exact this
  -- the coefficients in the preferred chart
  have hFc : ContinuousWithinAt (fun a : ι × (ℝ × E) => F a.1 a.2) (univ ×ˢ T)
      (i₀, (s₀, g y₀)) := by
    have hp : (s₀, g y₀) ∈ T := ⟨hs₀, mem_closedBall_self hσ.le⟩
    have hc0 : ContinuousWithinAt (F i₀) T (s₀, g y₀) :=
      ((contDiffOn_pathInChart (hac i₀) x₀).continuousOn.mono hTsub) _ hp
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)).prod_mk
      ((Metric.tendsto_nhds.1 hc0 (ε / 2) (half_pos hε)).and self_mem_nhdsWithin)] with a ha
    calc dist (F a.1 a.2) (F i₀ (s₀, g y₀))
        ≤ dist (F i₀ a.2) (F a.1 a.2) + dist (F i₀ a.2) (F i₀ (s₀, g y₀)) :=
          dist_triangle_left _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (ha.1 _ ha.2.2) ha.2.1
      _ = ε := add_halves ε
  set ρ : ι × (ℝ × E) → ι × (ℝ × E) := fun a => (a.1, (a.2.1, g a.2.2)) with hρ
  have hρc : ContinuousAt ρ (i₀, (s₀, y₀)) :=
    continuousAt_fst.prodMk ((continuous_fst.comp continuous_snd).continuousAt.prodMk
      (ContinuousAt.comp (f := fun a : ι × (ℝ × E) => a.2.2) (x := (i₀, (s₀, y₀))) hgc
        (continuous_snd.comp continuous_snd).continuousAt))
  set N : Set (ι × (ℝ × E)) :=
    (fun a => a.2.2) ⁻¹' (chartOverlap φ ψ ∩ g ⁻¹' closedBall (g y₀) σ) with hN
  have hNmem : N ∈ 𝓝 ((i₀, (s₀, y₀)) : ι × (ℝ × E)) :=
    (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Filter.inter_mem ((isOpen_chartOverlap φ ψ).mem_nhds hy₀')
        (hgc.preimage_mem_nhds (closedBall_mem_nhds _ hσ)))
  refine (continuousWithinAt_inter hNmem).1 ?_
  have h1 : ContinuousWithinAt (fun a : ι × (ℝ × E) => chartConjugation φ ψ a.2.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target) ∩ N) (i₀, (s₀, y₀)) :=
    (ContinuousAt.comp (f := fun a : ι × (ℝ × E) => a.2.2) (x := (i₀, (s₀, y₀)))
      ((contDiffOn_chartConjugation hφ hψa).continuousOn.continuousAt
        ((isOpen_chartOverlap φ ψ).mem_nhds hy₀'))
      (continuous_snd.comp continuous_snd).continuousAt).continuousWithinAt
  have h2 : ContinuousWithinAt (fun a : ι × (ℝ × E) => F a.1 (a.2.1, g a.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target) ∩ N) (i₀, (s₀, y₀)) :=
    ContinuousWithinAt.comp (f := ρ) (g := fun a : ι × (ℝ × E) => F a.1 a.2) (t := univ ×ˢ T)
      hFc hρc.continuousWithinAt
      (show MapsTo ρ _ (univ ×ˢ T) from fun a ha => ⟨mem_univ _, ha.1.2.1, ha.2.2⟩)
  refine (h1.clm_apply h2).congr (fun a ha => ?_) ?_
  · rw [chartCoeff_change hφ hψa _ _ ha.2.1, chartCoeff_chartAt]
    rfl
  · rw [chartCoeff_change hφ hψa _ _ hy₀', chartCoeff_chartAt]
    rfl

/-- On a small piece of a chart the coefficients of a compact family have bounded derivatives. -/
theorem exists_bounds_piece [CompactSpace ι] (hP : Continuous P)
    (hac : ∀ i, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (P i))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {y p : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall y r ⊆ φ.target) (hp : p ∈ closedBall y r) :
    ∃ ρ > 0, HasUniformDerivBounds ⊤ (fun i => chartCoeff φ (pathFamily P i))
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (closedBall y r ∩ closedBall p ρ)) := by
  set x₀ := φ.symm p with hx₀
  set ψ := chartAt E x₀ with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hp' : p ∈ chartOverlap φ ψ := ⟨hsub hp, mem_chart_source E x₀⟩
  set g : E → E := ψ ∘ φ.symm with hg
  have hgc : ContinuousAt g p :=
    ((contDiffOn_chartChange hφ hψa).continuousOn).continuousAt
      ((isOpen_chartOverlap φ ψ).mem_nhds hp')
  have hgp : g p ∈ ψ.target := ψ.map_source hp'.2
  obtain ⟨σ, hσ, hσs⟩ := nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds hgp)
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem ((isOpen_chartOverlap φ ψ).mem_nhds hp')
      (hgc.preimage_mem_nhds (closedBall_mem_nhds _ hσ)))
  refine ⟨ρ, hρ, ?_⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  set B : Set E := closedBall y r ∩ closedBall p ρ with hB
  have hBc : IsCompact B := (isCompact_closedBall y r).inter_right isClosed_closedBall
  have hBint : (interior B).Nonempty := by
    have hcl : p ∈ closure (ball y r) := by rw [closure_ball y hr.ne']; exact hp
    obtain ⟨q, hq, hqy⟩ :=
      mem_closure_iff_nhds.1 hcl (ball p ρ) (ball_mem_nhds p hρ)
    exact ⟨q, interior_maximal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.inter isOpen_ball) ⟨hqy, hq⟩⟩
  have hBu : UniqueDiffOn ℝ B :=
    uniqueDiffOn_convex ((convex_closedBall y r).inter (convex_closedBall p ρ)) hBint
  have hBs : B ⊆ chartOverlap φ ψ := fun q hq => (hρs hq.2).1
  set T : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall (g p) σ with hT
  have hTsub : T ⊆ Icc (0 : ℝ) 1 ×ˢ ψ.target := prod_mono Subset.rfl hσs
  have hTu : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨g p, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hσ)⟩)
  have hUu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ ψ.target) :=
    (uniqueDiffOn_Icc zero_lt_one).prod ψ.open_target.uniqueDiffOn
  -- the coefficients in the preferred chart
  have hF : HasUniformDerivBounds ⊤
      (fun i => HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀) T := by
    refine ⟨fun i => (contDiffOn_pathInChart (hac i) x₀).mono hTsub, fun k _ => ?_⟩
    have hTc : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hloc : ∀ i₀, ∃ U ∈ 𝓝 i₀, ∃ C, ∀ i ∈ U, ∀ q ∈ T,
        ‖iteratedFDerivWithin ℝ k (HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀) T q‖ ≤ C := by
      intro i₀
      obtain ⟨C, hC⟩ := hTc.exists_bound_of_continuousOn
        (((contDiffOn_pathInChart (hac i₀) x₀).continuousOn_iteratedFDerivWithin
          (m := k) (by exact_mod_cast le_top) hUu).mono hTsub)
      refine ⟨_, Metric.tendstoUniformlyOn_iff.1
        (tendstoUniformlyOn_pathInChart hP x₀ k hTc hTsub i₀) 1 one_pos, C + 1,
        fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_subset hTsub hTu hUu
        ((contDiffOn_pathInChart (hac i) x₀).of_le (by exact_mod_cast le_top)) hq]
      have h1 := hi q hq
      rw [dist_comm, dist_eq_norm] at h1
      exact (norm_le_insert' _ _).trans (add_le_add (hC q hq) h1.le)
    choose U hU C hC using hloc
    obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U fun i _ => hU i
    refine ⟨∑ i ∈ s, |C i|, fun i q hq => ?_⟩
    obtain ⟨i₀, hi₀, hi⟩ := mem_iUnion₂.1 (hs (mem_univ i))
    exact (hC i₀ i hi q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hi₀))
  -- change the chart, then forget the time
  have hIB : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ B) := (uniqueDiffOn_Icc zero_lt_one).prod hBu
  have hbdd : Bornology.IsBounded (Icc (0 : ℝ) 1 ×ˢ B) :=
    (isCompact_Icc.prod hBc).isBounded
  have hg' : HasUniformDerivBounds ⊤ (fun _ : ι => fun q : ℝ × E => g q.2)
      (Icc (0 : ℝ) 1 ×ˢ B) :=
    HasUniformDerivBounds.of_contDiffOn_isCompact
      (t := univ ×ˢ chartOverlap φ ψ) ((contDiffOn_chartChange hφ hψa).comp contDiffOn_snd
        fun q hq => hq.2) (uniqueDiffOn_univ.prod (isOpen_chartOverlap φ ψ).uniqueDiffOn)
      (isCompact_Icc.prod hBc) (fun q hq => ⟨mem_univ _, hBs hq.2⟩) Subset.rfl hIB
  have hpair : HasUniformDerivBounds ⊤ (fun _ : ι => fun q : ℝ × E => (q.1, g q.2))
      (Icc (0 : ℝ) 1 ×ˢ B) :=
    (HasUniformDerivBounds.of_clm (ContinuousLinearMap.fst ℝ ℝ E) hbdd hIB).prodMk hg' hIB
  have hc : HasUniformDerivBounds ⊤ (fun _ : ι => fun q : ℝ × E => chartConjugation φ ψ q.2)
      (Icc (0 : ℝ) 1 ×ˢ B) :=
    HasUniformDerivBounds.of_contDiffOn_isCompact
      (t := univ ×ˢ chartOverlap φ ψ) ((contDiffOn_chartConjugation hφ hψa).comp contDiffOn_snd
        fun q hq => hq.2) (uniqueDiffOn_univ.prod (isOpen_chartOverlap φ ψ).uniqueDiffOn)
      (isCompact_Icc.prod hBc) (fun q hq => ⟨mem_univ _, hBs hq.2⟩) Subset.rfl hIB
  set G : ι → ℝ × E → E →L[ℝ] E := fun i q =>
    chartConjugation φ ψ q.2 (HeegaardFloer.pathInChart 𝓘(ℝ, E) (P i) x₀ (q.1, g q.2)) with hG
  have hGb : HasUniformDerivBounds ⊤ G (Icc (0 : ℝ) 1 ×ˢ B) :=
    hc.clm_apply (hF.comp hpair hTu hIB fun _ q hq => ⟨hq.1, (hρs hq.2.2).2⟩) hIB
  set L : (ℝ × ℝ) × E →L[ℝ] ℝ × E :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E) with hL
  have hpre : L ⁻¹' (Icc (0 : ℝ) 1 ×ˢ B) = (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ B := by
    ext q
    simp [L]
  have hQu : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ B) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod hBu
  have hlift : HasUniformDerivBounds ⊤ (fun i => G i ∘ L)
      ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ B) := by
    refine ⟨fun i => (hGb.1 i).comp L.contDiff.contDiffOn fun q hq => by rw [← hpre] at hq; exact hq,
      fun k hk => ?_⟩
    obtain ⟨C, hC⟩ := hGb.2 k hk
    refine ⟨max C 0 * ‖L‖ ^ k, fun i q hq => ?_⟩
    rw [← hpre] at hq hQu ⊢
    rw [L.iteratedFDerivWithin_comp_right (hGb.1 i) hIB hQu hq (by exact_mod_cast hk)]
    refine ((iteratedFDerivWithin ℝ k (G i) _ (L q)).norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hC i _ hq).trans (le_max_left _ _)) (by positivity)
  refine hlift.congr fun i q hq => ?_
  rw [show q = (q.1, q.2) from rfl, chartCoeff_change hφ hψa _ _ (hBs hq.2), chartCoeff_chartAt]
  rfl

/-- A continuous family of almost complex paths over a compact space, for which the subspaces
that straighten the two sets are totally real at each point, is a family for compactness. -/
theorem isStructureFamily_pathFamily [CompactSpace ι] (hP : Continuous P)
    (hac : ∀ i, HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) (P i)) {T₀ T₁ : Set X}
    (h₀ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₀ →
      ∀ (i : ι), ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily P i) ((0, 0), y) v ∈ L → v = 0)
    (h₁ : ∀ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), IsStraightened φ L T₁ →
      ∀ (i : ι), ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily P i) ((1, 0), y) v ∈ L → v = 0) :
    IsStructureFamily T₀ T₁ (pathFamily P) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- uniform total reality on a line `s = σ`
  have key : ∀ (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 → ∀ (φ : OpenPartialHomeomorph X E)
      (L : Submodule ℝ E), φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X →
      (∀ (i : ι), ∀ y ∈ φ.target, y ∈ L → ∀ v ∈ L,
        chartCoeff φ (pathFamily P i) ((σ, 0), y) v ∈ L → v = 0) →
      ∀ K ⊆ φ.target, IsCompact K → ∃ c : ℝ, ∀ (i : ι) (t : ℝ), ∀ y ∈ K, y ∈ L → ∀ v ∈ L,
        ∀ w ∈ L, ‖v‖ ≤ c * ‖chartCoeff φ (pathFamily P i) ((σ, t), y) v - w‖ := by
    intro σ hσ φ L hφ htr K hK hKc
    have hLc : IsClosed (L : Set E) := L.closed_of_finiteDimensional
    set C : Set (ι × E × E) :=
      univ ×ˢ ((K ∩ L) ×ˢ ((L : Set E) ∩ Metric.sphere 0 1)) with hC
    have hCc : IsCompact C := isCompact_univ.prod
      ((hKc.inter_right hLc).prod ((isCompact_sphere 0 1).inter_left hLc))
    set h : ι × E × E → ℝ := fun a =>
      infDist (chartCoeff φ (pathFamily P a.1) ((σ, 0), a.2.1) a.2.2) (L : Set E) with hh
    have hhc : ContinuousOn h C := by
      refine (continuous_infDist_pt _).comp_continuousOn (ContinuousOn.clm_apply ?_ ?_)
      · exact (continuousOn_chartCoeff_pathFamily hP hac hφ 0).comp
          (f := fun a : ι × E × E => (a.1, (σ, a.2.1))) (by fun_prop)
          fun a ha => ⟨mem_univ _, hσ, hK ha.2.1.1⟩
      · fun_prop
    have hpos : ∀ a ∈ C, 0 < h a := fun a ha => by
      refine (hLc.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).1 fun hmem => ?_
      have hv := htr a.1 _ (hK ha.2.1.1) ha.2.1.2 _ ha.2.2.1 hmem
      simpa [hv] using ha.2.2.2
    obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ a ∈ C, c ≤ h a := by
      rcases C.eq_empty_or_nonempty with hCe | hCn
      · exact ⟨1, one_pos, fun a ha => absurd ha (hCe ▸ notMem_empty a)⟩
      · obtain ⟨a, ha, hmin⟩ := hCc.exists_isMinOn hCn hhc
        exact ⟨h a, hpos a ha, fun b hb => hmin hb⟩
    refine ⟨1 / c, fun i t y hy hyL v hv w hw => ?_⟩
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    set A := chartCoeff φ (pathFamily P i) ((σ, t), y) with hA
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hm : (i, y, ‖v‖⁻¹ • v) ∈ C := ⟨mem_univ _, ⟨hy, hyL⟩, L.smul_mem _ hv, by
      simp [norm_smul, hn.ne']⟩
    have hle : c ≤ ‖A (‖v‖⁻¹ • v) - ‖v‖⁻¹ • w‖ := by
      refine (hcle _ hm).trans ?_
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (L.smul_mem _ hw)
    rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      le_div_iff₀ hn] at hle
    linarith [mul_comm c ‖v‖]
  refine ⟨fun i z hz x v => (hac i).1 z.1 hz.1 x v, fun φ hφ y r hr hsub => ?_,
    fun φ L h K hK hKc => key 0 ⟨le_rfl, zero_le_one⟩ φ L h.1 (h₀ φ L h) K hK hKc,
    fun φ L h K hK hKc => key 1 ⟨zero_le_one, le_rfl⟩ φ L h.1 (h₁ φ L h) K hK hKc⟩
  choose ρ hρ hb using fun p : E => fun hp : p ∈ closedBall y r =>
    exists_bounds_piece hP hac hφ hr hsub hp
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hloc : ∀ (p : E) (hp : p ∈ closedBall y r),
      (S ×ˢ closedBall y r) ∩ (univ ×ˢ ball p (ρ p hp)) =
        (S ×ˢ (closedBall y r ∩ closedBall p (ρ p hp))) ∩ (univ ×ˢ ball p (ρ p hp)) := fun p hp => by
    ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2, ball_subset_closedBall h.2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall y r).elim_finite_subcover
    (fun p : closedBall y r => ball (p : E) (ρ p p.2)) (fun _ => isOpen_ball)
    fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hρ _ _)⟩
  refine ⟨fun i => contDiffOn_of_locally_contDiffOn fun q hq =>
    ⟨univ ×ˢ ball q.2 (ρ q.2 hq.2), isOpen_univ.prod isOpen_ball,
      ⟨mem_univ _, mem_ball_self (hρ _ _)⟩, ?_⟩, fun k hk => ?_⟩
  · rw [hloc]
    exact ((hb q.2 hq.2).1 i).mono inter_subset_left
  · choose C hC using fun p : closedBall y r => (hb p p.2).2 k hk
    refine ⟨∑ p ∈ s, |C p|, fun i q hq => ?_⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs hq.2)
    have ho : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2)) :=
      isOpen_univ.prod isOpen_ball
    have hmem : q ∈ (univ : Set (ℝ × ℝ)) ×ˢ ball (p : E) (ρ p p.2) := ⟨mem_univ _, hqp⟩
    rw [← iteratedFDerivWithin_inter_open ho hmem, hloc p p.2,
      iteratedFDerivWithin_inter_open ho hmem]
    exact (hC p i q ⟨hq.1, hq.2, ball_subset_closedBall hqp⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hp))

end FloerAnalysis
