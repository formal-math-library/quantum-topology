/-
Proof that preservation of orientation spreads over connected manifolds.
-/
import Canon.Export.Manifold.OrientationOfAt.Statements
import Canon.Lemmas.Export.LocalDegreePreserves

/-!
# One point decides preservation of orientation: proof

The pulled-back orientations agree on an open and closed set.
-/

universe u

namespace Export.Manifold

open Topology Set

/-- An injective continuous map out of a connected manifold is an open embedding, and preserves
orientation everywhere if it does so at one point.

Route: departs from the theorem `Canon.isTopologicallyOrientationPreserving_of_at`, which is
about C¹ manifolds: here directly in local homology. Invariance of domain is
`Export.isOpenEmbedding_restrict_of_injOn`; a generator goes to a generator or its negative
(`Export.matches_or_neg`); the orientations pulled back along the open embedding agree on an open
and closed set (`Export.matches_of_preconnectedSpace`). -/
theorem preservesOrientationAt_of_at_proved {n : ℕ} {M N : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N) {f : M → N}
    (hf : Continuous f) (hi : Function.Injective f) :
    Topology.IsOpenEmbedding f ∧
      (∀ y, PreservesOrientationAt o o' f y ∨
        PreservesOrientationAt o (reverseOrientation o') f y) ∧
      ∀ x, PreservesOrientationAt o o' f x → ∀ y, PreservesOrientationAt o o' f y := by
  have hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hN : ∀ x : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have he := Export.isOpenEmbedding_restrict_of_injOn hM hN isOpen_univ hf.continuousOn hi.injOn
  refine ⟨?_, fun y => ?_, fun x hx y => ?_⟩
  · exact he.comp (Homeomorph.Set.univ M).symm.isOpenEmbedding
  · exact ((Export.matches_or_neg (j := (Subtype.val : ↥(univ : Set M) → M))
      (hj := isOpen_univ.isOpenEmbedding_subtypeVal) (hg := he)
      (μ := fun z => (o.toFun z).val) (μ' := fun z => (o'.toFun z).val) hN
      (fun z => (o.toFun z).span_eq_top) ⟨y, mem_univ y⟩ (o'.toFun (f y)) rfl).1).imp
      (Export.preservesOrientationAt_iff_matches isOpen_univ he o o' (mem_univ y)).2
      (Export.preservesOrientationAt_iff_matches isOpen_univ he o (reverseOrientation o')
        (mem_univ y)).2
  · have : PreconnectedSpace ↥(univ : Set M) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_univ
    exact (Export.preservesOrientationAt_iff_matches isOpen_univ he o o' (mem_univ y)).2
      (Export.matches_of_preconnectedSpace hM hN (Export.isLocallyConsistent_toFun o)
        (Export.isLocallyConsistent_toFun o')
        ((Export.preservesOrientationAt_iff_matches isOpen_univ he o o' (mem_univ x)).1 hx)
        ⟨y, mem_univ y⟩)

end Export.Manifold
