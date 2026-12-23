/-
Essential surfaces whose boundary tori meet them in graphs.
-/
import Canon.Knot.StateSurface.Proofs.EssentialByDiscs
import Canon.Lemmas.SkeinStructure.StateSurface.BoundaryDiscs

/-!
# Surfaces meeting the boundary tori in longitudes

A connected surface of a compact 3-manifold that meets each boundary torus in the graph of a map
of the circle is incompressible and boundary-incompressible as soon as it is injective on
fundamental groups and boundary incompressible for paths: being connected it reaches the boundary,
so it is no sphere and no projective plane, and no disc of it can be pushed into the boundary.

## Main results

* `SkeinStructure.StateSurface.isEssentialByDiscs_of_graphs`
-/

noncomputable section

open Set Topology

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {S : Set M} {ι : Type*}
  [Finite ι] [Nonempty ι]

/-- A connected surface that meets each boundary torus in a graph, injective on fundamental groups
and boundary incompressible for paths, is essential by discs. -/
theorem isEssentialByDiscs_of_graphs (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, Manifold3.IsSideChart S e ∧ x ∈ e.source)
    (T : ι → C(Circle × Circle, M))
    (hT : Function.Injective fun q : ι × Circle × Circle => T q.1 q.2)
    (hB : TopManifold.boundary 3 M = ⋃ i, range (T i)) (u : ι → C(Circle, Circle))
    (hgraph : ∀ i, T i ⁻¹' S = {p | p.2 = u i p.1}) (hconn : IsPreconnected S)
    (hinj : Manifold3.IsPi1Injective S)
    (hbd : Manifold3.IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S) :
    Manifold3.IsEssentialByDiscs S := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : T i (1, u i 1) ∈ S := by
    show (1, u i 1) ∈ T i ⁻¹' S
    rw [hgraph]
    rfl
  exact isEssentialByDiscs_of_isPi1Injective hM hS ⟨_, hi⟩ hflat hinj hbd
    (fun x hx => ⟨_, hconn.subset_connectedComponentIn hx Subset.rfl hi,
      hB.superset (mem_iUnion.2 ⟨i, mem_range_self _⟩)⟩)
    fun _ hx => not_isIsotopicIntoBoundary_of_disc hM
      (Manifold3.isProperSubmanifold_of_sideCharts hS hflat) T hT hB u hgraph hx

end SkeinStructure.StateSurface

end
