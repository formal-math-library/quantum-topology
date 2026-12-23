/-
Open second countable pieces of a manifold around compact subsets.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Bases
import Mathlib.Topology.LocalAtTarget

/-!
# Second countable pieces around compact sets

The other part of the library's manifolds with boundary are second countable, while a space charted over the
half-space need not be. A compact subset of such a space lies in an open subset which is a second
countable manifold with boundary.

## Main results

* `Canon.exists_opens_isTopologicalManifoldWithBoundary_of_isCompact`
-/

namespace Canon

open Set TopologicalSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A compact subset of a Hausdorff space charted over the half-space lies in an open subset which
is a second countable topological manifold with boundary. -/
theorem exists_opens_isTopologicalManifoldWithBoundary_of_isCompact [T2Space M]
    [ChartedSpace (EuclideanHalfSpace n) M] {K : Set M} (hK : IsCompact K) :
    ∃ U : Opens M, K ⊆ U ∧ IsTopologicalManifoldWithBoundary n U := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanHalfSpace n) x).source) (fun x => (chartAt _ x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩)
  let U : Opens M := ⟨⋃ x ∈ t, (chartAt (EuclideanHalfSpace n) x).source,
    isOpen_biUnion fun x _ => (chartAt (EuclideanHalfSpace n) x).open_source⟩
  have : SecondCountableTopology U := by
    let V : t → Set U := fun x => Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace n) (x : M)).source
    have hH : SecondCountableTopology (EuclideanHalfSpace n) :=
      inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0 })
    have : ∀ x : t, SecondCountableTopology (V x) := fun x => by
      have hc := (chartAt (EuclideanHalfSpace n) (x : M)).secondCountableTopology_source
      exact ((Topology.IsEmbedding.subtypeVal.restrictPreimage
        (chartAt (EuclideanHalfSpace n) (x : M)).source).isInducing).secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := V) (fun x =>
      (chartAt (EuclideanHalfSpace n) (x : M)).open_source.preimage continuous_subtype_val) ?_
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩
  exact ⟨U, ht, isTopologicalManifoldWithBoundary_of_chartedSpace⟩

end Canon
