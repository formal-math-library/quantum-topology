import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# `(G, X)`-manifolds

Let a group `G` act on a space `X`. A `(G, X)`-atlas on a space `M` is a set of charts, each a
homeomorphism from an open subset of `M` onto an open subset of `X`, whose domains cover `M` and
whose changes of coordinates agree near each point with the action of an element of `G`. Two
atlases define the same `(G, X)`-structure when their union is an atlas, so a structure is given
by a maximal atlas.

## Main definitions

* `GX.Structure G X M`: a `(G, X)`-structure on `M`, as a maximal `(G, X)`-atlas.
* `GX.IsAtlas G A`: the set `A` of charts is a `(G, X)`-atlas.
* `GX.Structure.ofAtlas hA`: the `(G, X)`-structure defined by an atlas.
-/

namespace GX

open Topology

/-- A `(G, X)`-structure on the space `M`, which makes `M` a `(G, X)`-manifold: a set `atlas` of
charts, each a homeomorphism from an open subset of `M` onto an open subset of `X`, such that

* every point of `M` lies in the domain of a chart;
* any two charts `φ` and `ψ` are compatible: near each point of the common part of their domains,
  `ψ` is `φ` followed by the action of an element `g` of `G` (the change of coordinates from `φ`
  to `ψ` agrees near each point with an element of `G`; the element may vary from point to point);
* the atlas is maximal: a chart that is compatible with all charts of the atlas belongs to it.

By maximality two `(G, X)`-atlases on `M` give the same structure exactly when their union is a
`(G, X)`-atlas.

See more: thurston-gt3m-notes p.37; thurston-gt3m-notes p.37
Convention: a structure is given by its maximal atlas; `X` and `M` may be any topological spaces and the action of `G` on `X` any action, where the source takes manifolds and an action by homeomorphisms. -/
structure Structure (G X M : Type*) [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] where
  /-- The charts of the structure. -/
  atlas : Set (OpenPartialHomeomorph M X)
  /-- Every point lies in the domain of a chart. -/
  exists_mem_atlas : ∀ x : M, ∃ φ ∈ atlas, x ∈ φ.source
  /-- Near each point of the overlap of their domains, two charts differ by an element of `G`. -/
  compatible : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source,
    ∃ g : G, ∀ᶠ y in 𝓝 x, ψ y = g • φ y
  /-- A chart that is compatible with all charts of the atlas belongs to the atlas. -/
  maximal : ∀ φ : OpenPartialHomeomorph M X,
    (∀ ψ ∈ atlas, ∀ x ∈ φ.source ∩ ψ.source, ∃ g : G, ∀ᶠ y in 𝓝 x, φ y = g • ψ y) → φ ∈ atlas

/-- A set `A` of charts of `M` into `X` is a `(G, X)`-atlas: the domains of its charts cover `M`,
and near each point of the overlap of their domains two of its charts differ by an element of
`G`. -/
def IsAtlas (G : Type*) {X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] (A : Set (OpenPartialHomeomorph M X)) : Prop :=
  (∀ x : M, ∃ φ ∈ A, x ∈ φ.source) ∧
    ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source, ∃ g : G, ∀ᶠ y in 𝓝 x, ψ y = g • φ y

/-- The `(G, X)`-structure defined by a `(G, X)`-atlas `A`: its charts are all the charts that
are compatible with the charts of `A`. -/
def Structure.ofAtlas {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] {A : Set (OpenPartialHomeomorph M X)} (hA : IsAtlas G A) :
    Structure G X M where
  atlas := {φ | ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source, ∃ g : G, ∀ᶠ y in 𝓝 x, φ y = g • ψ y}
  exists_mem_atlas x := by
    obtain ⟨φ, hφ, hx⟩ := hA.1 x
    exact ⟨φ, fun ψ hψ y hy => hA.2 ψ hψ φ hφ y ⟨hy.2, hy.1⟩, hx⟩
  compatible φ hφ ψ hψ x hx := by
    obtain ⟨χ, hχ, hxχ⟩ := hA.1 x
    obtain ⟨g, hg⟩ := hφ χ hχ x ⟨hx.1, hxχ⟩
    obtain ⟨h, hh⟩ := hψ χ hχ x ⟨hx.2, hxχ⟩
    refine ⟨h * g⁻¹, ?_⟩
    filter_upwards [hg, hh] with y hy hy'
    rw [hy, hy', mul_smul, inv_smul_smul]
  maximal φ hφ ψ hψ x hx :=
    hφ ψ (fun χ hχ y hy => hA.2 χ hχ ψ hψ y ⟨hy.2, hy.1⟩) x hx

end GX
