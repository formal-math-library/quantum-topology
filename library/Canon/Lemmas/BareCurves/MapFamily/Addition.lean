/-
Maps near a given one, given by small functions.
-/
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# Maps near a given one

The boundary of a surface is mapped to a submanifold that is flat in charts, and the tangent spaces
along the map are a summand of a trivial bundle. Then small functions give maps near the given one.

## Main result

* `BareCurves.IsTangentSummand.exists_isAddition`: **small functions give maps**.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {T : X → Set E}

/-- A set that is flat in charts has flat charts near the points of a map. -/
theorem IsFlatSet.exists_isFlatChartAt {S V : Type*} [TopologicalSpace S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : S → X} {b : S → V →L[ℝ] E} {A : Set S} {K : Set V} (hL : IsFlatSet L T)
    (hu : Continuous u) (hA : IsClosed A) (huA : MapsTo u A L)
    (hb : ∀ p ∈ A, ∀ v ∈ K, b p v ∈ T (u p)) (p : S) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ V, ∀ᶠ q in 𝓝 p, IsFlatChartAt u b L A K c V q := by
  by_cases hp : p ∈ A
  · obtain ⟨c, hc, hpc, V, hV⟩ := hL _ (huA hp)
    refine ⟨c, hc, V, ?_⟩
    filter_upwards [hu.continuousAt.eventually (c.open_source.mem_nhds hpc),
      hu.continuousAt.eventually (eventually_eventually_nhds.2 hV),
      eventually_eventually_nhds.2 (hu.continuousAt.eventually hV)] with q hqc hqV hq
    refine ⟨hqc, ?_, hq.mono fun p' hp' hpA v hv => (hp'.2 (huA hpA) _).1 (hb p' hpA v hv)⟩
    have h1 : ContinuousAt (fun x : X × E => c x.1 + x.2) (u q, 0) :=
      (ContinuousAt.comp (x := (u q, (0 : E))) (c.continuousAt hqc) continuousAt_fst).add
        continuousAt_snd
    have h2 : c (u q) + 0 ∈ c.target := by simpa using c.map_source hqc
    have h3 : Tendsto (fun x : X × E => c.symm (c x.1 + x.2)) (𝓝 (u q, 0)) (𝓝 (u q)) := by
      have h4 := (c.continuousAt_symm h2).tendsto.comp h1.tendsto
      rwa [add_zero, c.left_inv hqc] at h4
    filter_upwards [h1.eventually (c.open_target.mem_nhds h2), h3.eventually hqV,
      (continuous_fst.tendsto (u q, (0 : E))).eventually hqV] with x hx hxV hx' hxL hx2
    refine hxV.1.2 ?_
    rw [c.right_inv hx, add_sub_right_comm]
    exact V.add_mem (hx'.1.1 hxL) hx2
  · exact exists_isFlatChartAt_of_notMem hu hA hp

/-- **Small functions give maps** near a given one. -/
theorem IsTangentSummand.exists_isAddition {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] {u : S → X} {n : ℕ} {I : S → E →L[ℝ] E} {a : S → E →L[ℝ] (Fin n → ℂ)}
    {b : S → (Fin n → ℂ) →L[ℝ] E} (h : IsTangentSummand u I (fun p => T (u p)) a b)
    (hL : IsFlatSet L T) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) L) : ∃ F ρ, IsAddition L u a b F ρ :=
  exists_isAddition_of_isFlatChartAt (fun _ => h.isSmoothAlong _ contMDiff_const) h.contMDiff_comp
    h.apply_apply (fun p hp z hz => h.im_eq_zero p hp _ (h.mem p hp z hz)) hb
    (hL.exists_isFlatChartAt hu.continuous ((𝓡∂ 2).isClosed_boundary (n := 1) (by simp)) hb
      fun p hp z hz => h.mem p hp z hz)

end BareCurves
