import Canon.Geometry.Manifold.GeometricStructure.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Equivalent deformations of a geometric structure

Let a group `G` act on a space `X`. When a `(G, X)`-structure on a manifold `M` is deformed,
structures that an isotopy of `M` carries to each other count as the same deformation, and so do
structures that differ only near the boundary of `M`.

## Main definition

* `GXStructure.EquivalentDeformations S₁ S₂`: the `(G, X)`-structures `S₁` and `S₂` on `M` are
  equivalent deformations.
-/

open Topology

/-- The `(G, X)`-structures `S₁` and `S₂` on `M` are **equivalent deformations** if they are related
by the equivalence relation that is generated as follows. Two structures are related when `M` has
submanifolds `M₁ = e₁(M)` and `M₂ = e₂(M)` with the following properties:

* `e₁` and `e₂` are embeddings of `M` onto closed subsets of `M`, isotopic to the identity through
  such embeddings;
* the homeomorphism `e₂ ∘ e₁⁻¹` from `M₁` to `M₂` is a `(G, X)`-map from the first structure to the
  second: near each point it is, in charts of the two structures, the action of an element of `G`.

If `M` is a manifold without boundary, then `M₁ = M₂ = M`, and `S₁` and `S₂` are equivalent exactly
when a homeomorphism of `M` isotopic to the identity carries `S₁` to `S₂`. If `M` has a boundary,
the embeddings may push it into the interior, so what a structure does near the boundary does not
matter.

The source compares structures near a given one. It asks for a homeomorphism near the identity,
between submanifolds that miss only a small part of `M` near its boundary, and sets no bounds for
this; with fixed bounds the relation would not be transitive. Here isotopies take the place of
nearness. They may move the points far. On a closed manifold, isotopies that stay near the identity,
however near, generate the same relation.

See more: thurston-gt3m-notes p.97
Convention: the source has maps near the identity that miss a small part of `M` at its boundary, with no bounds; here they are isotopic to it, may move points far and generate an equivalence relation on all structures, which near isotopies generate too for closed `M`; `M` and `X` are any spaces with any action. -/
def GXStructure.EquivalentDeformations {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] :
    GXStructure G X M → GXStructure G X M → Prop :=
  Relation.EqvGen fun S₁ S₂ => ∃ e₁ e₂ : C(M, M),
    (ContinuousMap.id M).HomotopicWith e₁ (fun h => IsClosedEmbedding h) ∧
    (ContinuousMap.id M).HomotopicWith e₂ (fun h => IsClosedEmbedding h) ∧
    ∀ x, ∀ φ ∈ S₁.atlas, ∀ ψ ∈ S₂.atlas, e₁ x ∈ φ.source → e₂ x ∈ ψ.source →
      ∃ g : G, ∀ᶠ y in 𝓝 x, ψ (e₂ y) = g • φ (e₁ y)
