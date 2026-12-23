/-
Sides with half-space charts are manifolds with boundary.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.HalfCharts
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus

/-!
# Sides with half-space charts are manifolds with boundary

A closed set of an orientable 3-manifold without boundary which is a half space in a chart about
each point of its frontier is an orientable manifold whose boundary is the frontier.

## Main results

* `CyclicSurgery.HasHalfCharts.isOrientableManifold`
* `CyclicSurgery.HasHalfCharts.boundary_eq`
-/

open Set Topology

namespace CyclicSurgery.HasHalfCharts

variable {W : Type} [TopologicalSpace W] {X : Set W} (h : HasHalfCharts X) (hX : IsClosed X)
  (hW : Canon.manifoldInterior 3 W = univ)
include h hX

theorem isFlatSideAt : ∀ x ∈ frontier X, TopManifold.IsFlatSideAt 2 X x := fun x hx => by
  obtain ⟨Φ, hxΦ, hΦ⟩ := h x hx
  exact ⟨Φ, hxΦ, (mem_frontier_iff_of_halfChart hΦ hxΦ hX).1 hx, fun y hy => (hΦ y hy).symm⟩

include hW

/-- The boundary is the frontier. -/
theorem boundary_eq : TopManifold.boundary 3 X = Subtype.val ⁻¹' frontier X :=
  TopManifold.boundary_of_flatSide (n := 2) (fun x => (hW ▸ mem_univ x : x ∈ _))
    (h.isFlatSideAt hX)

/-- The set is an orientable manifold. -/
theorem isOrientableManifold [T2Space W] [SecondCountableTopology W]
    (hor : Canon.IsOrientableManifold 3 W) : Canon.IsOrientableManifold 3 X := by
  have hM := TopManifold.isTopologicalManifold_of_flatSide (n := 2)
    (fun x => (hW ▸ mem_univ x : x ∈ _)) (h.isFlatSideAt hX)
  let U : Set X := Subtype.val ⁻¹' interior X
  have hint : ∀ x ∈ Canon.manifoldInterior 3 X, x ∈ U := fun x hx => by
    by_contra hU
    exact absurd hx (hM.boundary_eq_other.le (by
      rw [h.boundary_eq hX hW]
      exact ⟨subset_closure x.2, hU⟩))
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ⟨hM.toOther, ∅, fun x hx => (hU.false ⟨x, hint x hx⟩).elim, by simp⟩
  have he : IsOpenEmbedding fun u : U => (u.1 : W) := by
    refine ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal (p := (· ∈ U))), ?_⟩
    rw [show range (fun u : U => (u.1 : W)) = interior X from Subset.antisymm
      (range_subset_iff.2 fun u => u.2) fun x hx => ⟨⟨⟨x, interior_subset hx⟩, hx⟩, rfl⟩]
    exact isOpen_interior
  have : Nonempty W := ⟨(hU.some.1 : W)⟩
  let ι : OpenPartialHomeomorph X W := (he.toOpenPartialHomeomorph _).lift_openEmbedding
    (isOpen_interior.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  exact Canon.isOrientableManifold_of_partialHomeomorph hM.toOther hor ι fun x hx =>
    ⟨⟨x, hint x hx⟩, mem_univ _, rfl⟩

end CyclicSurgery.HasHalfCharts
