/-
Proof that preservation of orientation is locally constant.
-/
import Canon.Export.Manifold.OrientationEventuallyIff.Statements
import Canon.Lemmas.Export.LocalDegreePreserves

/-!
# Local constancy of preservation of orientation: proof

Two locally consistent families agree on an open and closed set.
-/

universe u

namespace Export.Manifold

open Filter Topology

/-- Whether a local embedding preserves orientation does not change near a point.

Route: departs from the older theorem `Canon.IsTopologicallyOrientationPreservingAt.eventually_iff`,
which is about C¹ manifolds: here directly in local homology. By invariance of domain
(`Export.isOpenEmbedding_restrict_of_injOn`) both orientations pull back to the open set, and
agreement of locally consistent families is locally constant
(`Export.eventually_matches_iff`). -/
theorem preservesOrientationAt_eventually_iff_proved {n : ℕ} {M N : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N) {f : M → N}
    {U : Set M} (hU : IsOpen U) (hf : ContinuousOn f U) (hi : Set.InjOn f U) {x : M}
    (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, PreservesOrientationAt o o' f y ↔ PreservesOrientationAt o o' f x := by
  have hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hN : ∀ x : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have he := Export.isOpenEmbedding_restrict_of_injOn hM hN hU hf hi
  have key := hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
    (Export.eventually_matches_iff (j := (Subtype.val : U → M))
      (hj := hU.isOpenEmbedding_subtypeVal) (hg := he) hM hN (Export.isLocallyConsistent_toFun o)
      (Export.isLocallyConsistent_toFun o') ⟨x, hx⟩)
  filter_upwards [key] with y hy
  obtain ⟨⟨y, hyU⟩, hy', rfl⟩ := hy
  exact (Export.preservesOrientationAt_iff_matches hU he o o' hyU).trans
    (hy'.trans (Export.preservesOrientationAt_iff_matches hU he o o' hx).symm)

end Export.Manifold
