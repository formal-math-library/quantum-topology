/-
Changes of parameters that carry the points of one map near those of another.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.BareCurves.Unique.Charts
import Canon.Lemmas.BareCurves.Unique.HalfPlane
import Canon.Lemmas.DiscEmbedding.BoundaryPush
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Changes of parameters of near maps

Two maps near an immersion of a compact bordered surface have the same tangent parts after a change
of parameters of one of them. The change of parameters is smooth, near the identity, and carries the
boundary to the boundary.

## Main results

* `BareCurves.eventually_forall_of_compactSpace`: properties of near points hold everywhere.
* `BareCurves.exists_reparametrisation`: the change of parameters.
-/

open Filter Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A property that holds near each point of a compact space holds everywhere. -/
theorem eventually_forall_of_compactSpace {T S : Type*} [TopologicalSpace S] [CompactSpace S]
    {l : Filter T} {P : T → S → Prop} (h : ∀ p, ∀ᶠ q in l ×ˢ 𝓝 p, P q.1 q.2) :
    ∀ᶠ t in l, ∀ p, P t p := by
  have h1 := isCompact_univ.mem_prod_nhdsSet_of_forall (l := l) fun p _ => h p
  rw [nhdsSet_univ] at h1
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h1
  obtain rfl := mem_top.1 ht
  filter_upwards [hs] with t ht p
  exact hst (mk_mem_prod ht (mem_univ p))

/-- Properties of near points hold near them. -/
theorem eventually_nhds_prod {T Y : Type*} [TopologicalSpace Y] {l : Filter T} {y₀ : Y}
    {P : T → Y → Prop} (h : ∀ᶠ q in l ×ˢ 𝓝 y₀, P q.1 q.2) :
    ∀ᶠ q in l ×ˢ 𝓝 y₀, ∀ᶠ y in 𝓝 q.2, P q.1 y := by
  rw [← nhdsWithin_univ] at h ⊢
  exact (eventually_eventually_prod h).mono fun q hq => nhdsWithin_univ q.2 ▸ hq

/-- **Near solutions.** If a closed relation has solutions near each point of a compact space, then
they can be chosen such that they tend to the point. -/
theorem exists_tendsto_of_eventually {T S : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace.MetrizableSpace S] {l : Filter T} {P : T → S → S → Prop}
    (hP : ∀ᶠ t in l, ∀ p, IsClosed {z | P t p z})
    (h : ∀ p, ∀ O ∈ 𝓝 p, ∀ᶠ q in l ×ˢ 𝓝 p, ∃ z ∈ O, P q.1 q.2 z) :
    ∃ θ : T → S → S, (∀ᶠ t in l, ∀ p, P t p (θ t p)) ∧
      ∀ p, Tendsto (fun q : T × S => θ q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 p) := by
  let := TopologicalSpace.metrizableSpaceMetric S
  have h1 (t p) : ∃ z, IsClosed {z | P t p z} → (∃ z', P t p z') →
      P t p z ∧ ∀ z', P t p z' → dist z p ≤ dist z' p := by
    by_cases h2 : IsClosed {z | P t p z} ∧ ∃ z', P t p z'
    · obtain ⟨z, hz, hz'⟩ := h2.1.isCompact.exists_isMinOn h2.2
        (continuous_id.dist continuous_const).continuousOn (f := fun z => dist z p)
      exact ⟨z, fun _ _ => ⟨hz, fun z' h3 => hz' h3⟩⟩
    · exact ⟨p, fun h3 h4 => absurd ⟨h3, h4⟩ h2⟩
  choose θ hθ using h1
  refine ⟨θ, ?_, fun p => Metric.tendsto_nhds.2 fun r hr => ?_⟩
  · filter_upwards [hP, eventually_forall_of_compactSpace (P := fun t p => ∃ z, P t p z) fun p =>
      (h p univ univ_mem).mono fun q ⟨z, _, hz⟩ => ⟨z, hz⟩] with t h2 h3 p
    exact (hθ t p (h2 p) (h3 p)).1
  · filter_upwards [hP.prod_inl _, h p _ (Metric.ball_mem_nhds p (show 0 < r / 4 by positivity)),
      (show ∀ᶠ z in 𝓝 p, dist z p < r / 4 from
        Metric.ball_mem_nhds p (by positivity)).prod_inr _] with q h2 ⟨z, hz, hz'⟩ h3
    have h4 := (hθ q.1 q.2 (h2 _) ⟨z, hz'⟩).2 z hz'
    have h5 := dist_triangle (θ q.1 q.2) q.2 p
    have h6 := dist_triangle_right z q.2 p
    have h7 : dist z p < r / 4 := hz
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {h : S → F} {D : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] F}
  {b : S → F →L[ℝ] EuclideanSpace ℝ (Fin 2)} {T : Type*} {l : Filter T} {f f' : T → S → F}
  (hb : ∀ z, ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
    fun p => (⟨p, b p z⟩ : TangentBundle (𝓡∂ 2) S))
  (hbD : ∀ p v, b p (D p v) = v)
  (hf : ∀ p, TendstoDeriv l (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p)
    (fun t y => f t ((extChartAt (𝓡∂ 2) p).symm y)) (h p) (D p))
  (hf' : ∀ p, TendstoDeriv l (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p)
    (fun t y => f' t ((extChartAt (𝓡∂ 2) p).symm y)) (h p) (D p))

include hb hbD hf hf'

/-- The equation in a chart. -/
private theorem tendstoDeriv_equation (p : S) :
    TendstoDeriv l (range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p, extChartAt (𝓡∂ 2) p p)
      (fun t q =>
        let r := (extChartAt (𝓡∂ 2) p).symm q.1
        tangentCoordChange (𝓡∂ 2) r p r (b r (f' t ((extChartAt (𝓡∂ 2) p).symm q.2) - f t r)))
      0 (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _) := by
  set φ := extChartAt (𝓡∂ 2) p
  let P := EuclideanSpace ℝ (Fin 2)
  let B (y : P) : F →L[ℝ] P := (tangentCoordChange (𝓡∂ 2) (φ.symm y) p (φ.symm y)).comp
    (b (φ.symm y))
  have hy : φ p ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (mem_extChartAt_target p)
  have hU := (𝓡∂ 2).uniqueDiffOn
  have h1 : ContDiffOn ℝ ∞ B φ.target := by
    refine contDiffOn_clm_apply.2 fun z => ?_
    have h2 := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (trivializationAt P (TangentSpace (𝓡∂ 2)) p)).1 (hb z).contMDiffOn
    exact contMDiffOn_iff_contDiffOn.1 (h2.comp (contMDiffOn_extChartAt_symm p) fun y hy => by
      have h3 := φ.map_target hy
      rwa [extChartAt_source] at h3)
  have h2 : TendstoDeriv l (range (𝓡∂ 2)) (φ p) (fun _ => B) (B (φ p)) _ :=
    tendstoDeriv_const hU hy (by
      filter_upwards [extChartAt_target_mem_nhdsWithin p] with y hy
      exact (h1 y hy).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hy))
  have h3 : B (φ p) = b p := by
    refine ContinuousLinearMap.ext fun z => ?_
    have h4 : φ.symm (φ p) = p := extChartAt_to_inv p
    change tangentCoordChange (𝓡∂ 2) (φ.symm (φ p)) p (φ.symm (φ p)) (b (φ.symm (φ p)) z) = b p z
    rw [h4]
    exact tangentCoordChange_self (mem_extChartAt_source p)
  rw [h3] at h2
  have hyy : (φ p, φ p) ∈ range (𝓡∂ 2) ×ˢ range (𝓡∂ 2) := mk_mem_prod hy hy
  have hUU := hU.prod hU
  have h5 := tendstoDeriv_clm (l := l) (ContinuousLinearMap.fst ℝ P P) hUU hyy
  have h6 := tendstoDeriv_clm (l := l) (ContinuousLinearMap.snd ℝ P P) hUU hyy
  have h7 : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (φ p, φ p),
      q.2 ∈ range (𝓡∂ 2) ×ˢ range (𝓡∂ 2) := tendsto_snd.eventually self_mem_nhdsWithin
  have h8 := ((h2.comp h5 hUU (h7.mono fun q hq => hq.1)).prodMk
    (((hf' p).comp h6 hUU (h7.mono fun q hq => hq.2)).prodMk
      ((hf p).comp h5 hUU (h7.mono fun q hq => hq.1)) hUU) hUU).comp_contDiffAt
        (g := fun q : (F →L[ℝ] P) × F × F => q.1 (q.2.1 - q.2.2)) hUU (.of_forall fun q =>
          (contDiff_fst.clm_apply (contDiff_snd.fst.sub contDiff_snd.snd)).contDiffAt)
  have h9 : HasFDerivAt (fun q : (F →L[ℝ] P) × F × F => q.1 (q.2.1 - q.2.2)) _ (b p, h p, h p) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (b p, h p, h p))).clm_apply
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (b p, h p, h p))).fst.sub
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (b p, h p, h p))).snd)
  rw [h9.fderiv] at h8
  refine (show _ = ContinuousLinearMap.snd ℝ P P - ContinuousLinearMap.fst ℝ P P from ?_) ▸
    (show b p (h p - h p) = 0 by rw [sub_self, map_zero]) ▸ h8
  refine ContinuousLinearMap.ext fun q => ?_
  simp [hbD]

/-- **Changes of parameters.** Maps `f t` and `f' t` near an immersion have the same tangent parts
after a change of the parameters of `f' t`. -/
theorem exists_reparametrisation [CompactSpace S] [T2Space S] (hf's : ∀ᶠ t in l, Continuous (f' t))
    (hbd : ∀ p, ∀ᶠ q in l ×ˢ 𝓝 (p, p), q.2.1 ∈ (𝓡∂ 2).boundary S → q.2.2 ∈ (𝓡∂ 2).boundary S →
      b q.2.1 (f' q.1 q.2.2 - f q.1 q.2.1) 0 = 0) :
    ∃ θ : T → S → S, TendsC1 (𝓡∂ 2) (𝓡∂ 2) l θ id univ ∧ ∀ᶠ t in l,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (θ t) ∧ ∀ p, Function.Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p) ∧
        (p ∈ (𝓡∂ 2).boundary S → θ t p ∈ (𝓡∂ 2).boundary S) ∧ b p (f' t (θ t p) - f t p) = 0 := by
  have := Manifold.metrizableSpace (𝓡∂ 2) S
  -- the equation in charts
  let P := EuclideanSpace ℝ (Fin 2)
  let φ (p : S) := extChartAt (𝓡∂ 2) p
  let Φ (p : S) (t : T) (q : P × P) : P := tangentCoordChange (𝓡∂ 2) ((φ p).symm q.1) p
    ((φ p).symm q.1) (b ((φ p).symm q.1) (f' t ((φ p).symm q.2) - f t ((φ p).symm q.1)))
  have hΦ (p : S) : TendstoDeriv l (range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)) (φ p p, φ p p) (Φ p) 0
    (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _) :=
      tendstoDeriv_equation hb hbD hf hf' p
  have hΦ0 {p : S} {t : T} {r z : S} (hr : r ∈ (φ p).source) (hz : z ∈ (φ p).source) :
      Φ p t (φ p r, φ p z) = 0 ↔ b r (f' t z - f t r) = 0 := by
    simp only [Φ, (φ p).left_inv hr, (φ p).left_inv hz]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have h1 := congrArg (tangentCoordChange (𝓡∂ 2) p r r) h
    have h2 := mem_extChartAt_source (I := 𝓡∂ 2) r
    rw [map_zero] at h1
    exact (tangentCoordChange_self h2).symm.trans
      ((tangentCoordChange_comp ⟨⟨h2, hr⟩, h2⟩).symm.trans h1)
  have hφ (p : S) : Tendsto (φ p).symm (𝓝[range (𝓡∂ 2)] (φ p p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto
    rw [extChartAt_to_inv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hφ' (p : S) : Tendsto (φ p) (𝓝 p) (𝓝[range (𝓡∂ 2)] (φ p p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p).tendsto,
      .of_forall fun q => mem_range_self _⟩
  have hs (p : S) : ∀ᶠ q in 𝓝 p, q ∈ (φ p).source := extChartAt_source_mem_nhds p
  have ht (p : S) : ∀ᶠ y in 𝓝[range (𝓡∂ 2)] (φ p p), y ∈ (φ p).target :=
    extChartAt_target_mem_nhdsWithin p
  have hedge (p : S) : ∀ᶠ q in l ×ˢ 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (φ p p, φ p p), q.2.1 0 = 0 →
      q.2.2 0 = 0 → Φ p q.1 q.2 0 = 0 := by
    have h1 : Tendsto (fun q : P × P => ((φ p).symm q.1, (φ p).symm q.2))
        (𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (φ p p, φ p p)) (𝓝 (p, p)) := by
      rw [nhdsWithin_prod_eq, nhds_prod_eq]
      exact (hφ p).prodMap (hφ p)
    have h2 : ∀ᶠ q in 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (φ p p, φ p p), q.1 ∈ (φ p).target ∧
        q.2 ∈ (φ p).target := by
      rw [nhdsWithin_prod_eq]
      exact (ht p).prod_mk (ht p)
    filter_upwards [(tendsto_fst.prodMk (h1.comp tendsto_snd)).eventually (hbd p), h2.prod_inr _]
      with q h3 h4 h5 h6
    have h7 {y : P} (hy : y ∈ (φ p).target) (hy0 : y 0 = 0) :
        (φ p).symm y ∈ (𝓡∂ 2).boundary S := by
      rw [DiscEmbedding.mem_boundary_iff_extChartAt_eq_zero ((φ p).map_target hy),
        (φ p).right_inv hy, hy0]
    have h8 := (φ p).map_target h4.1
    rw [extChartAt_source] at h8
    exact Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero (n := 2)
      (mem_chart_source _ _) h8 (h7 h4.1 h5) (h3 (h7 h4.1 h5) (h7 h4.2 h6))
  obtain ⟨θ, h1, h2⟩ := exists_tendsto_of_eventually (l := l)
    (P := fun t p z => b p (f' t z - f t p) = 0) (by
      filter_upwards [hf's] with t ht p
      exact isClosed_eq ((b p).continuous.comp (ht.sub continuous_const)) continuous_const)
    fun p O hO => by
      filter_upwards [(hs p).prod_inr _, (tendsto_fst.prodMk ((hφ' p).comp tendsto_snd)).eventually
        (eventually_exists_eq_zero (hΦ p) (hedge p) (inter_mem (hφ p hO) (ht p)))]
        with q hq ⟨z, ⟨hz, hz'⟩, _, h0⟩
      refine ⟨(φ p).symm z, hz, (hΦ0 hq ((φ p).map_target hz')).1 ?_⟩
      rw [(φ p).right_inv hz']
      exact h0
  have h3 (p : S) : TendstoDeriv l (range (𝓡∂ 2)) (φ p p) (fun t y => φ p (θ t ((φ p).symm y)))
      (φ p p) (.id ℝ _) := by
    have h4 : Tendsto (fun q : T × P => θ q.1 ((φ p).symm q.2)) (l ×ˢ 𝓝[range (𝓡∂ 2)] (φ p p))
      (𝓝 p) := (h2 p).comp (tendsto_fst.prodMk ((hφ p).comp tendsto_snd))
    refine tendstoDeriv_of_eq_zero (hΦ p) (mem_range_self _)
      ((continuousAt_extChartAt p).tendsto.comp h4) (.of_forall fun q => mem_range_self _) ?_
    filter_upwards [h1.prod_inl _, (ht p).prod_inr _, h4.eventually (hs p)] with q h5 h6 h7
    have h8 := (hΦ0 (t := q.1) ((φ p).map_target h6) h7).2 (h5 _)
    rwa [(φ p).right_inv h6] at h8
  have h4 : ∀ᶠ t in l, ∀ p, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (θ t) p ∧
      (p ∈ (𝓡∂ 2).boundary S → θ t p ∈ (𝓡∂ 2).boundary S) :=
    eventually_forall_of_compactSpace (P := fun t p => ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (θ t) p ∧
      (p ∈ (𝓡∂ 2).boundary S → θ t p ∈ (𝓡∂ 2).boundary S)) fun p => by
    have h5 : Tendsto (fun q : T × S => (q.1, φ p q.2)) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝[range (𝓡∂ 2)] (φ p p)) := tendsto_fst.prodMk ((hφ' p).comp tendsto_snd)
    have h6 : Tendsto (fun q : T × S => (q.1, φ p q.2, φ p (θ q.1 q.2))) (l ×ˢ 𝓝 p)
        (l ×ˢ 𝓝[range (𝓡∂ 2) ×ˢ range (𝓡∂ 2)] (φ p p, φ p p)) := by
      rw [nhdsWithin_prod_eq]
      exact tendsto_fst.prodMk (((hφ' p).comp tendsto_snd).prodMk ((hφ' p).comp (h2 p)))
    filter_upwards [h5.eventually (h3 p).contDiffWithinAt, (hs p).prod_inr _,
      eventually_nhds_prod (P := fun t z => θ t z ∈ (φ p).source) ((h2 p).eventually (hs p)),
      h1.prod_inl _,
      h6.eventually (eventually_apply_eq_zero (hΦ p) (hedge p))] with q h7 h8 h9 h10 h11
    constructor
    · have h12 : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, P) ∞ (φ p) univ q.2 := by
        rw [extChartAt_source] at h8
        exact contMDiffWithinAt_univ.2 (contMDiffAt_extChartAt' h8)
      refine ((((contMDiffWithinAt_extChartAt_symm_range p ((φ p).map_source
        h9.self_of_nhds)).comp_of_eq h7.contMDiffWithinAt (fun y _ => mem_range_self _) (by
          simp only [(φ p).left_inv h8])).comp q.2 h12 fun y _ => mem_range_self _).contMDiffAt
            univ_mem).congr_of_eventuallyEq ?_
      filter_upwards [h9, (isOpen_extChartAt_source p).mem_nhds h8] with z hz hz'
      change θ q.1 z = (φ p).symm (φ p (θ q.1 ((φ p).symm (φ p z))))
      rw [(φ p).left_inv hz', (φ p).left_inv hz]
    · rw [DiscEmbedding.mem_boundary_iff_extChartAt_eq_zero h8,
        DiscEmbedding.mem_boundary_iff_extChartAt_eq_zero h9.self_of_nhds]
      exact h11 ((hΦ0 h8 h9.self_of_nhds).2 (h10 _))
  have h5 : ∀ᶠ t in l, MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (θ t) :=
    h4.mono fun t ht p => (ht p).1.mdifferentiableAt (by simp)
  have h6 : ∀ᶠ t in l, ∀ p, Function.Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p) :=
    eventually_forall_of_compactSpace
      (P := fun t p => Function.Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (θ t) p)) fun p => by
    have h6 : Tendsto (fun q : T × S => (q.1, φ p q.2)) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝[range (𝓡∂ 2)] (φ p p)) := tendsto_fst.prodMk ((hφ' p).comp tendsto_snd)
    filter_upwards [h5.prod_inl _, (hs p).prod_inr _, (h2 p).eventually (hs p),
      h6.eventually ((h3 p).tendsto_fderivWithin.eventually
        (ContinuousLinearEquiv.nhds (.refl ℝ P)))] with q h7 h8 h9 h10 v
    rw [fderivWithin_inCharts ((φ p).map_source h8) ((φ p).left_inv h8) (h7 _) h9] at h10
    obtain ⟨L, hL⟩ := h10
    have h11 := mem_extChartAt_source (I := 𝓡∂ 2) (θ q.1 q.2)
    let z := L.symm (tangentCoordChange (𝓡∂ 2) (θ q.1 q.2) p (θ q.1 q.2) v)
    refine ⟨tangentCoordChange (𝓡∂ 2) p q.2 q.2 z, ?_⟩
    have h12 := congrArg (fun M : P →L[ℝ] P => tangentCoordChange (𝓡∂ 2) p (θ q.1 q.2) (θ q.1 q.2)
      (M z)) hL
    refine Eq.trans ?_ (h12.symm.trans ((congrArg _ (L.apply_symm_apply _)).trans ?_))
    · exact ((tangentCoordChange_comp ⟨⟨h11, h9⟩, h11⟩).trans (tangentCoordChange_self h11)).symm
    · exact (tangentCoordChange_comp ⟨⟨h11, h9⟩, h11⟩).trans (tangentCoordChange_self h11)
  refine ⟨θ, fun ξ _ => tendsto_tangentMap h5 (h2 ξ.1) ?_ ξ.2, ?_⟩
  · rw [mfderiv_id]
    exact h3 ξ.1
  · filter_upwards [h1, h4, h6] with t h1 h4 h6
    exact ⟨fun p => (h4 p).1, fun p => ⟨h6 p, (h4 p).2, h1 p⟩⟩

end BareCurves
