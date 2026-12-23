/-
Smooth coordinates near a curve with boundary on a threefold.
-/
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinates near a curve

Finitely many charts along a compact curve, glued with a partition of unity of the curve, give
smooth functions `g` on the whole space and linear maps `a` such that the tangent vectors
`a p (g y - g x)` show the differences of points `x` and `y` near `u p`. The charts can be chosen
such that the differences of points of the threefold are tangent to it at the boundary.

## Main definitions

* `BareCurves.IsCoordinates`: such functions and linear maps.

## Main results

* `BareCurves.exists_isCoordinates`: they exist for compact curves.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smooth functions `g` on `X` and the linear maps `a` show the differences of points near the
curve `u` as tangent vectors, over the open set `O` of the surface. Differences of points of the
threefold near the boundary are tangent to the threefold. -/
structure IsCoordinates (i : M → X) (u : S → X) (g : X → F) (a : S → F →L[ℝ] E) (O : Set S) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g
  contMDiffAt : ∀ p ∈ O, ∀ z, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u q, a q z⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  apply_mfderiv : ∀ p ∈ O, ∀ e : E, a p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g (u p) e) = e
  eventually_mem : ∀ p ∈ O, ∀ᶠ q in 𝓝 (p, u p, u p), q.1 ∈ (𝓡∂ 2).boundary S →
    q.2.1 ∈ range i → q.2.2 ∈ range i → ∀ m, i m = u q.1 →
      ∃ v, a q.1 (g q.2.1 - g q.2.2) = threefoldDeriv i m v

/-- A chart, cut off. -/
private theorem exists_eq_chart [FiniteDimensional ℝ E] [T2Space X] {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x₀ : X} (hx₀ : x₀ ∈ c.source) :
    ∃ g : X → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g ∧ g =ᶠ[𝓝 x₀] c := by
  obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.1
    (c.open_source.mem_nhds hx₀)
  refine ⟨fun x => r x • c x, contMDiff_of_tsupport fun x hx => r.contMDiffAt.smul
    (contMDiffAt_of_mem_maximalAtlas hc (hr (tsupport_smul_subset_left (r : X → ℝ) c hx))), ?_⟩
  filter_upwards [r.eventuallyEq_one] with x hx
  simp [hx]

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The threefold is flat in a chart. -/
private theorem exists_flat_chart (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (m₀ : M) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, i m₀ ∈ c.source ∧ ∃ W ∈ 𝓝 (i m₀), ∀ m m' m'',
      i m ∈ W → i m' ∈ W → i m'' ∈ W →
        ∃ v, chartField c (c (i m') - c (i m'')) (i m) = threefoldDeriv i m v := by
  let h := hi.isImmersion.isImmersionAt m₀
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  refine ⟨h.codChart, h.codChart_mem_maximalAtlas, h.mem_codChart_source, O,
    hO.mem_nhds (hOφ.ge h.mem_domChart_source), fun m m' m'' hm hm' hm'' => ?_⟩
  have h1 (m) (hm : i m ∈ O) : h.codChart (i m) = h.equiv (h.domChart m, 0) := by
    have h2 := h.writtenInCharts (show h.domChart m ∈ (h.domChart.extend (𝓡 3)).target by
      simpa using h.domChart.map_source (hOφ.le hm))
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv (hOφ.le hm)] at h2
    exact h2
  obtain ⟨w, hw⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
    h.domChart_mem_maximalAtlas).mfderiv_surjective (hOφ.le hm) (h.domChart m' - h.domChart m'')
  refine ⟨w, ((threefoldDeriv_eq_chartField h (hOφ.le hm) w).trans
    (congrArg (fun v => chartField h.codChart v (i m)) ?_)).symm⟩
  rw [h1 m' hm', h1 m'' hm'', ← map_sub, Prod.mk_sub_mk, sub_self]
  exact congrArg (fun v => h.equiv (v, 0)) hw

/-- Coordinates near a point. -/
private theorem exists_isCoordinates_local [FiniteDimensional ℝ E] [T2Space X]
    (hu : IsBorderedCurve J i u) (p₀ : S) :
    ∃ (g : X → E) (a : S → E →L[ℝ] E) (O : Set S), IsOpen O ∧ p₀ ∈ O ∧ IsCoordinates i u g a O := by
  obtain ⟨c, hc, hpc, W, hW, O, hO, hpO, hWO⟩ : ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X,
      u p₀ ∈ c.source ∧ ∃ W ∈ 𝓝 (u p₀), ∃ O : Set S, IsOpen O ∧ p₀ ∈ O ∧
        ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → ∀ m m' m'', i m ∈ W → i m' ∈ W → i m'' ∈ W →
          ∃ v, chartField c (c (i m') - c (i m'')) (i m) = threefoldDeriv i m v := by
    by_cases hp₀ : p₀ ∈ (𝓡∂ 2).boundary S
    · obtain ⟨m₀, hm₀⟩ := hu.mapsTo hp₀
      obtain ⟨c, hc, hcm, W, hW, h⟩ := exists_flat_chart hu.isSmoothEmbedding m₀
      exact ⟨c, hc, hm₀ ▸ hcm, W, hm₀ ▸ hW, univ, isOpen_univ, mem_univ p₀, fun _ _ _ => h⟩
    · exact ⟨chartAt E (u p₀), IsManifold.chart_mem_maximalAtlas _, mem_chart_source E _, univ,
        univ_mem, _, ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isOpen_compl, hp₀,
        fun p hp hp' => absurd hp' hp⟩
  obtain ⟨g, hg, hgc⟩ := exists_eq_chart hc hpc
  let W' : Set X := {x | ∀ᶠ y in 𝓝 x, g y = c y ∧ y ∈ c.source ∧ y ∈ W}
  have hW' : IsOpen W' := isOpen_setOfPred_eventually_nhds
  have hpW : u p₀ ∈ W' := by
    filter_upwards [hgc, c.open_source.mem_nhds hpc, hW] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have huW : IsOpen (u ⁻¹' W') := hW'.preimage hu.contMDiff.continuous
  refine ⟨g, fun p => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c (u p)), O ∩ u ⁻¹' W',
    hO.inter huW, ⟨hpO, hpW⟩, hg, fun p hp z => ?_, fun p hp e => ?_, fun p hp => ?_⟩
  · exact contMDiffAt_chartField hc z hu.contMDiff.contMDiffAt hp.2.self_of_nhds.2.1
  · have h1 : u p ∈ c.source := hp.2.self_of_nhds.2.1
    have h2 := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc).symm_comp_deriv h1
    rw [EventuallyEq.mfderiv_eq (hp.2.mono fun y hy => hy.1),
      mfderivWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source h1))]
    exact congrArg (fun L : E →L[ℝ] E => L e) h2
  · have h1 : ∀ᶠ q in 𝓝 (p, u p, u p), q.1 ∈ O ∩ u ⁻¹' W' ∧ q.2.1 ∈ W' ∧ q.2.2 ∈ W' :=
      ((hO.inter huW).prod (hW'.prod hW')).mem_nhds ⟨hp, hp.2, hp.2⟩
    filter_upwards [h1]
    rintro ⟨q, _, _⟩ ⟨h2, h3, h4⟩ h5 ⟨m', rfl⟩ ⟨m'', rfl⟩ m hm
    have h6 := h2.2.self_of_nhds
    obtain ⟨v, hv⟩ := hWO q h2.1 h5 m m' m'' (hm ▸ h6.2.2) h3.self_of_nhds.2.2 h4.self_of_nhds.2.2
    refine ⟨v, ?_⟩
    rw [← hv, ← hm, h3.self_of_nhds.1, h4.self_of_nhds.1]
    rfl

/-- **Coordinates near a curve.** -/
theorem exists_isCoordinates [FiniteDimensional ℝ E] [T2Space X] [CompactSpace S] [T2Space S]
    (hu : IsBorderedCurve J i u) :
    ∃ (t : Finset S) (g : X → t → E) (a : S → (t → E) →L[ℝ] E), IsCoordinates i u g a univ := by
  choose g a O hO hp h using exists_isCoordinates_local hu
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover O fun p _ => (hO p).mem_nhds (hp p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun k : t => O k) (fun k => hO k) fun p hp => by simpa using ht hp
  have hρ0 (k : t) (p : S) (hk : p ∉ O k) : ∀ᶠ q in 𝓝 p, ρ k q = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun hp => hk (hρ k hp)
  let G (x : X) (k : t) : E := g k x
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, t → E) ∞ G := contMDiff_pi_space.2 fun k => (h k).contMDiff
  let A (p : S) : (t → E) →L[ℝ] E := ∑ k, ρ k p • (a k p).comp (.proj k)
  have hA (p : S) (z : t → E) : A p z = ∑ k, ρ k p • a k p (z k) := by
    simp [A, sum_apply]
  refine ⟨t, G, A, hG, fun p _ z => ?_, fun p _ e => ?_, fun p _ => ?_⟩
  · have h1 (k : t) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞
        (fun q => ρ k q • tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (a k q (z k))) p := by
      by_cases hk : p ∈ O k
      · exact (ρ k).contMDiff.contMDiffAt.smul
          (Bundle.contMDiffAt_totalSpace.1 ((h k).contMDiffAt p hk (z k))).2
      · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
        filter_upwards [hρ0 k p hk] with q hq
        rw [hq, zero_smul]
    refine Bundle.contMDiffAt_totalSpace.2 ⟨hu.contMDiff p, (contMDiffAt_finsetSum (t := .univ)
      fun k _ => h1 k).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
    refine (congrArg (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)) (hA q z)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  · have h1 (k : t) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, t → E) G (u p) e : t → E) k =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) (u p) e := by
      have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : t => E) k).hasMFDerivAt.comp
        (u p) (hG.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      exact (congrArg (fun L : E →L[ℝ] E => L e) h2).symm
    have h2 (k : t) : ρ k p • a k p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) (u p) e) = ρ k p • e := by
      by_cases hk : p ∈ O k
      · rw [(h k).apply_mfderiv p hk]
      · rw [(hρ0 k p hk).self_of_nhds, zero_smul, zero_smul]
    have h3 := ρ.sum_eq_one (mem_univ p)
    rw [finsum_eq_sum_of_fintype] at h3
    calc _ = ∑ k : t, ρ k p • a k p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g k) (u p) e) := (hA p _).trans
          (Finset.sum_congr rfl fun k _ => congrArg (fun z => ρ k p • a k p z) (h1 k))
      _ = e := by rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.sum_smul, h3, one_smul]
  · have h1 : ∀ᶠ q in 𝓝 (p, u p, u p), ∀ k : t, q.1 ∈ (𝓡∂ 2).boundary S → q.2.1 ∈ range i →
        q.2.2 ∈ range i → ∀ m, i m = u q.1 →
          ∃ v, ρ k q.1 • a k q.1 (g k q.2.1 - g k q.2.2) = threefoldDeriv i m v := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : p ∈ O k
      · filter_upwards [(h k).eventually_mem p hk] with q h1 h2 h3 h4 m hm
        obtain ⟨v, hv⟩ := h1 h2 h3 h4 m hm
        exact ⟨ρ k q.1 • v, by rw [hv, map_smul]⟩
      · filter_upwards [continuousAt_fst.eventually (hρ0 k p hk)] with q h1 h2 h3 h4 m hm
        exact ⟨0, by rw [h1, zero_smul, map_zero]⟩
    filter_upwards [h1] with q h1 h2 h3 h4 m hm
    choose v hv using fun k => h1 k h2 h3 h4 m hm
    exact ⟨∑ k, v k, (hA _ _).trans ((Finset.sum_congr rfl fun k _ => hv k).trans
      (map_sum _ _ _).symm)⟩

end BareCurves
