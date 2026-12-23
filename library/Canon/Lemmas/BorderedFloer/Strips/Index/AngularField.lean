/-
The zeros of an angular field along a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DomainOrders
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.OrderMap
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularValue
import Canon.Lemmas.BorderedFloer.Strips.Index.PushRatio

/-!
# An angular field as a field of the line

For an angular field there is a turn that is continuous off east infinity and undoes there the
profile of the field.  If the centre of the model is the curve near the points at which the field
vanishes along one of them, the values of the field so turned vanish exactly at the preimages of
its zeros, with orders that sum to the sum of the field over the domain.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_turn`: the turn.
* `BorderedFloer.Strips.CurveModel.hasOrder_fieldValue`: the order at a zero.
* `BorderedFloer.Strips.CurveModel.exists_fieldZeros`: the zeros and their orders.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis StripCover
open FloerAnalysis.TransverseField (component IsContinuousField)
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {F : H.Surface → ℂ}

/-- **The turn.**  It is continuous off east infinity and zero off the chart at the puncture, and
near east infinity the values of the field turned by it are one. -/
theorem exists_turn [CompactSpace X] [BorderedRiemannSurface X] (hEc : IsClosed E)
    (hF : IsAngularField H F) :
    ∃ ϑ : X → ℝ, ContinuousOn ϑ Eᶜ ∧ (∀ q, M.centre q ∉ H.endChart.source → ϑ q = 0) ∧
      (∃ f, IsEndProfile H f ∧ ∀ e ∈ E, ∀ᶠ q in 𝓝 e, q ∉ E →
        ϑ q = -(π / 2 * f (H.endChart (M.centre q)))) ∧
      ∀ e ∈ E, ∀ᶠ q in 𝓝 e, q ∉ E → ∀ i, q ∈ (M.cover.chart i).source → e ∈ M.cover.nbhd i →
        M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 1 := by
  obtain ⟨r, hr, f, hf, hcomp⟩ := hF.near_puncture
  set A : X → ℂ := fun q => H.endChart (M.centre q)
  set O : Set X := M.centre ⁻¹' (H.endChart.source ∩ H.endChart ⁻¹' ball 0 r)
  have hO : IsOpen O :=
    (H.endChart.isOpen_inter_preimage isOpen_ball).preimage M.isCentre.continuous
  have hEO : E ⊆ O := fun e he => by
    rw [mem_preimage, (M.isCentre.eq_puncture_iff e).2 he]
    exact ⟨H.endChart_spec.1, by simp [H.endChart_spec.2.1, hr]⟩
  obtain ⟨W, hW, hEW, hWO⟩ := normal_exists_closure_subset hEc hO hEO
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.2 hWO)
  refine ⟨fun q => -(π / 2 * (β q * f (A q))), fun q hq => ?_, fun q hq => ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.neg (continuousAt_const.mul ?_))
    by_cases hqO : q ∈ O
    · have hA : ContinuousAt A q := (H.endChart.continuousAt hqO.1).comp
        M.isCentre.continuous.continuousAt
      have hne : A q ≠ 0 := FlatSystem.endChart_ne_zero hqO.1
        fun h => hq ((M.isCentre.eq_puncture_iff q).1 h)
      exact β.continuous.continuousAt.mul
        ((hf.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hne)).comp hA)
    · have h0 : β q = 0 := hβ0 hqO
      rw [ContinuousAt, h0, zero_mul]
      refine squeeze_zero_norm (a := fun p => ‖β p‖) (fun p => ?_) (by
        simpa [h0] using (β.continuous.tendsto q).norm)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hf.abs_le _)
  · simp [show β q = 0 from hβ0 fun hO' : q ∈ O => hq hO'.1]
  have hnear : ∀ e ∈ E, ∀ᶠ q in 𝓝 e, q ∈ W := fun e he => hW.mem_nhds (hEW he)
  refine ⟨⟨f, hf, fun e he => (hnear e he).mono fun q hq _ => ?_⟩,
    fun e he => (hnear e he).mono fun q hq hqE i hqi hei => ?_⟩
  · simp [A, hβ1 (subset_closure hq)]
  · have hi : ¬ Disjoint (M.cover.nbhd i) E := not_disjoint_iff.2 ⟨e, hei, he⟩
    obtain ⟨hs, hlt⟩ := hWO (subset_closure hq)
    rw [fieldValue_east hi hqi hqE (hcomp _ hs (mem_ball_zero_iff.1 hlt)), spin, ← Complex.exp_add,
      show β q = 1 from hβ1 (subset_closure hq)]
    simp [A]

variable {ϑ : X → ℝ}

/-- **The order at a zero.**  Where the centre is the curve the values have the degree of the
field times the order of the surface projection. -/
theorem hasOrder_fieldValue (hF : IsContinuousField F) (hϑ : ContinuousOn ϑ Eᶜ) (hEc : IsClosed E)
    {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) (hE : q ∉ E)
    (hnhds : (M.cover.chart i).target ∈ 𝓝 ((M.cover.chart i).toFun q))
    (hcu : M.centre =ᶠ[𝓝 q] u) (hiso : ∀ᶠ p in 𝓝[≠] u q, F p ≠ 0)
    (hcont : ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target) {l : ℤ}
    (hl : Adjunction.HasOrder (fun z => chartAt ℂ (u q) (u ((M.cover.chart i).invFun z)) -
      chartAt ℂ (u q) (u q)) ((M.cover.chart i).toFun q) l) :
    Adjunction.HasOrder (M.fieldValue F ϑ i) ((M.cover.chart i).toFun q)
      (Adjunction.fieldDegree F (u q) * l) := by
  set c := M.cover.chart i
  set z₀ := c.toFun q
  set χ := chartAt ℂ (u q)
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface := IsManifold.chart_mem_maximalAtlas _
  have hz₀ : z₀ ∈ c.target := c.map_source' hq
  have hinv : c.invFun z₀ = q := c.left_inv' hq
  have hsymm : ContinuousAt c.invFun z₀ := c.continuousOn_invFun.continuousAt hnhds
  have hcu' : ∀ᶠ z in 𝓝 z₀, M.centre (c.invFun z) = u (c.invFun z) :=
    hsymm.eventually (show ∀ᶠ p in 𝓝 (c.invFun z₀), M.centre p = u p by rwa [hinv])
  have hcq : M.centre q = u q := hcu.self_of_nhds
  have hU : ContinuousAt (fun z => M.centre (c.invFun z)) z₀ :=
    M.isCentre.continuous.continuousAt.comp hsymm
  have hG := Adjunction.hasOrder_component_comp hF hiso hχ (mem_chart_source ℂ (u q))
    (U := fun z => M.centre (c.invFun z)) hU (by simp only [hinv, hcq]) (hl.congr (by
      filter_upwards [nhdsWithin_le_nhds hcu'] with z hz
      rw [hz]))
  refine hG.clm_map ((continuousWithinAt_fieldMap hϑ hEc hχ hz₀ (by rwa [hinv])
    (by rw [hinv, hcq]; exact mem_chart_source ℂ (u q))).continuousAt hnhds) ?_ ?_ ?_
  · obtain ⟨hi₀, hne₀⟩ := centre_mem hq
    simp only [fieldMap, show (M.cover.chart i).invFun z₀ = q from hinv]
    rw [HeegaardFloer.ModelDisk.clm_det_smul]
    refine mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _)) ?_
    show 0 < LinearMap.det ((Index.lineCoordMap _ : ℂ →ₗ[ℝ] ℂ).comp
      ((M.cover.readingFactor M.centre i q)⁻¹ •
        fderiv ℝ (M.cover.readingChart i ∘ χ.symm) (χ (M.centre q)) : ℂ →L[ℝ] ℂ).toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos (Index.det_lineCoordMap_pos
      (M.rawLead_facts (M.coord_mem hq) (mem_ball_self M.radius_pos)).2) ?_
    show 0 < ((M.cover.readingFactor M.centre i q)⁻¹ •
      fderiv ℝ (M.cover.readingChart i ∘ χ.symm) (χ (M.centre q)) : ℂ →L[ℝ] ℂ).det
    rw [HeegaardFloer.ModelDisk.clm_det_smul]
    refine mul_pos (Complex.normSq_pos.2
      (inv_ne_zero (SourceCover.readingFactor_ne_zero hi₀ (hne₀ hE)))) ?_
    rw [hcq]
    rw [hcq] at hi₀
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · have h := M.cover.oriented_readingChart hi (u q) hi₀
      have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q) :=
        ((M.cover.contMDiffOn_readingChart i).1.contMDiffAt
          ((M.cover.readingChart i).open_source.mem_nhds hi₀)).mdifferentiableAt (by simp)
      rw [hm.mfderiv] at h
      simp only [writtenInExtChartAt, extChartAt, mfld_simps, chartAt_self_eq,
        fderivWithin_univ] at h
      rw [DomainCount.det_eq_im]
      simp only [CPT.planeDet] at h
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linarith
    · rw [M.cover.readingChart_east hi] at hi₀ ⊢
      obtain ⟨hd, hd'⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hχ
        (Adjunction.endChart_mem (H := H)) (mem_chart_source ℂ (u q)) hi₀
      rw [hd.hasDerivAt.complexToReal_fderiv.fderiv, HeegaardFloer.ModelDisk.clm_det_smul]
      exact mul_pos (Complex.normSq_pos.2 hd') (by simp [ContinuousLinearMap.det])
  · filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2
      (eventually_mem_set.2 hnhds))] with z hz
    exact hcont.continuousAt hz
  · filter_upwards [nhdsWithin_le_nhds (eventually_mem_set.2 hnhds),
      nhdsWithin_le_nhds (hsymm.eventually_mem (hEc.isOpen_compl.mem_nhds
        (show c.invFun z₀ ∈ Eᶜ by rwa [hinv]))),
      nhdsWithin_le_nhds (hU.eventually_mem (χ.open_source.mem_nhds
        (show M.centre (c.invFun z₀) ∈ χ.source by rw [hinv, hcq]; exact mem_chart_source ℂ _)))]
      with z hz hzE hzχ
    exact fieldValue_eq_fieldMap hχ hz hzE hzχ

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}

/-- The reading in a chart takes its values with positive order. -/
theorem exists_hasOrder_read (k : Fin M.cover.size) (z₀ : ℂ) :
    ∃ m : ℤ, 0 < m ∧ Adjunction.HasOrder
      (fun z => B.toBranchedCharts.read k z - B.toBranchedCharts.read k z₀) z₀ m := by
  by_cases hk : k ∈ B.branched ∧ z₀ = B.center k
  · obtain ⟨hk, rfl⟩ := hk
    obtain ⟨hm, hs⟩ := B.nondegenerate k hk
    refine ⟨B.order k, by omega, ((Adjunction.hasOrder_sub_pow (B.center k) (B.order k)).const_mul
      hs).congr (Eventually.of_forall fun z => ?_)⟩
    simp [Index.BranchedCharts.read, if_pos hk, Index.powerMap, zero_pow (by omega : B.order k ≠ 0)]
  · refine ⟨1, one_pos, Adjunction.hasOrder_of_hasFDerivAt
      (((B.toBranchedCharts.differentiable_read k) z₀).hasDerivAt.complexToReal_fderiv.sub_const _)
      (sub_self _) ?_ (Eventually.of_forall fun z =>
        ((B.toBranchedCharts.differentiable_read k) z).continuousAt.sub continuousAt_const)⟩
    rw [HeegaardFloer.ModelDisk.clm_det_smul]
    exact mul_pos (Complex.normSq_pos.2 (B.toBranchedCharts.deriv_read_ne_zero
      fun hk' h => hk ⟨hk', h⟩)) (by simp [ContinuousLinearMap.det])

/-- **The zeros and their orders.**  The values vanish exactly at finitely many inner points, with
orders that sum to the sum of the field over the domain. -/
theorem exists_fieldZeros {Jc : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set H.Surface}
    (h : IsSimpleCurve H Jc x y ρs Pm Pp E u v)
    (hJ : (Jc : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    {n : H.Surface → ℤ} (hn : H.IsDomain u n) (hF : IsAngularField H F)
    (hϑ : ContinuousOn ϑ Eᶜ)
    (hcont : ∀ i, ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target)
    (hchart : ∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv)
    (hproj : B.proj = v)
    (hcentre : ∀ p, M.centre =ᶠ[𝓝 p] u ∨ F (u p) ≠ 0 ∧ F (M.centre p) ≠ 0) :
    ∃ (zeros : Finset X) (order : X → ℤ),
      (∀ q ∈ zeros, q ∉ Pm ∪ Pp ∧ (v q).re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, ∀ q ∈ (B.chart i).source, q ∉ zeros →
        M.fieldValue F ϑ i ((B.chart i).toFun q) ≠ 0) ∧
      (∀ q ∈ zeros, ∀ i, q ∈ (B.chart i).source →
        Adjunction.HasOrder (M.fieldValue F ϑ i) ((B.chart i).toFun q) (order q)) ∧
      ∑ q ∈ zeros, order q = Adjunction.fieldSum H F n := by
  classical
  have := h.source.1
  obtain ⟨w, hw, -⟩ := h.exists_isTautological
  have hEc : IsClosed E := (h.punctures.1.subset subset_union_right).isClosed
  have hZf : {a : H.Surface | F a = 0 ∧ a ≠ H.puncture}.Finite :=
    hF.finite_zeros.subset fun a ha => ha.1
  have hoff : ∀ a ∈ hZf.toFinset, a ∉ H.alphaSet ∪ H.betaSet := fun a ha hm =>
    hF.ne_zero hm (hZf.mem_toFinset.1 ha).2 (hZf.mem_toFinset.1 ha).1
  choose! ord hordn hord using fun a (ha : a ∈ hZf.toFinset) =>
    Adjunction.exists_preimage_orders h hw hJ hn (hoff a ha)
  have hfin : (u ⁻¹' (hZf.toFinset : Set H.Surface)).Finite :=
    hZf.toFinset.finite_toSet.preimage' fun a ha => h.finite_fibre hJ (hoff a ha)
  have hmem : ∀ q, q ∈ hfin.toFinset ↔ F (u q) = 0 ∧ q ∉ E := fun q => by
    simp [h.eq_puncture_iff]
  have hfun : ∀ i, (B.chart i).toFun = (M.cover.chart i).toFun := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.toFun) (hchart i)
  have hinvf : ∀ i, (B.chart i).invFun = (M.cover.chart i).invFun := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.invFun) (hchart i)
  have hsrc : ∀ i, (B.chart i).source = (M.cover.chart i).source := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.source) (hchart i)
  have htgt : ∀ i, (B.chart i).target = (M.cover.chart i).target := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.target) (hchart i)
  have hin : ∀ q ∈ hfin.toFinset, q ∉ Pm ∪ Pp ∧ (v q).re ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    have hnb := h.notMem_boundary (q := q) (hoff _ (hfin.mem_toFinset.1 hq))
    exact ⟨fun hP => hnb (h.punctures.2.1 (Or.inl hP)), h.isStripMap.re_mem_Ioo hnb⟩
  refine ⟨hfin.toFinset, fun q => Adjunction.fieldDegree F (u q) * ord (u q) q, hin,
    fun i q hq hqz h0 => ?_, fun q hq i hi => ?_, ?_⟩
  · rw [hfun, fieldValue_eq_zero_iff (hsrc i ▸ hq)] at h0
    refine hqz ((hmem q).2 ⟨?_, h0.1⟩)
    rcases hcentre q with hc | ⟨-, hc⟩
    · rw [← hc.self_of_nhds]
      exact h0.2
    · exact absurd h0.2 hc
  · obtain ⟨hF0, hqE⟩ := (hmem q).1 hq
    have hcu := (hcentre q).resolve_right fun hc => hc.1 hF0
    have hnhds := B.toBranchedCharts.target_mem_nhds hi (by rw [hproj]; exact (hin q hq).2)
    rw [htgt, hfun] at hnhds
    rw [hfun]
    have hi' : q ∈ (M.cover.chart i).source := hsrc i ▸ hi
    have hiso : ∀ᶠ p in 𝓝[≠] u q, F p ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds ((hF.finite_zeros.subset
        (sdiff_subset (t := {u q}))).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl),
        self_mem_nhdsWithin] with p hp hne h0
      exact hp ⟨h0, hne⟩
    set c := M.cover.chart i
    obtain ⟨m, hm, hread⟩ := exists_hasOrder_read (B := B) i (c.toFun q)
    refine hasOrder_fieldValue hF.continuous hϑ hEc hi' hqE hnhds hcu hiso (hcont i)
      (hord (u q) (hfin.mem_toFinset.1 hq) q rfl c.invFun c.toFun (c.toFun q) (c.left_inv' hi')
        ?_ ?_ m hm ?_ (chartAt ℂ (u q)) (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source ℂ (u q)))
    · filter_upwards [eventually_eventually_nhds.2 (eventually_mem_set.2 hnhds)] with z hz
      exact ⟨c.continuousOn_invFun.continuousAt hz, c.right_inv' hz.self_of_nhds⟩
    · filter_upwards [c.open_source.mem_nhds hi'] with p hp
      exact ⟨c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hp), c.left_inv' hp⟩
    · refine hread.congr ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_mem_set.2 hnhds)] with z hz
      have hz' : (M.cover.chart i).invFun z ∈ (B.chart i).source :=
        hsrc i ▸ c.map_target' hz
      have h1 := B.toBranchedCharts.proj_eq_read hz'
      have h2 := B.toBranchedCharts.proj_eq_read hi
      rw [hfun, c.right_inv' hz] at h1
      rw [hfun] at h2
      rw [← h1, ← h2, hproj]
  · rw [Adjunction.fieldSum, finsum_mem_eq_finite_toFinset_sum _ hZf,
      ← Finset.sum_fiberwise_of_maps_to (s := hfin.toFinset) (t := hZf.toFinset) (g := u)
        fun q hq => Finset.mem_coe.1 (hfin.mem_toFinset.1 hq)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfa := h.finite_fibre hJ (hoff a ha)
    rw [hordn a ha, finsum_mem_eq_finite_toFinset_sum _ hfa, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun q hq => by rw [show u q = a from hfa.mem_toFinset.1 hq]
    ext q
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, Finset.mem_coe,
      mem_singleton_iff]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hZf.mem_toFinset.1 ha, e⟩⟩

end CurveModel

end BorderedFloer.Strips
