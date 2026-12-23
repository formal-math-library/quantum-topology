/-
The developing map of a `(G, X)`-manifold.
-/
import Canon.Geometry.GX.Structure
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic

/-!
# The developing map of a `(G, X)`-manifold

Let a group `G` act on a space `X` so that an element of `G` is determined by its action on any
nonempty open subset of `X`, as a real analytic diffeomorphism of a connected real analytic
manifold is. Let `M` be a connected `(G, X)`-manifold. A chart `φ₁` of `M` can be continued
along every path of `M` that starts in its domain, by charts of `M` followed by elements of `G`,
and the result depends only on the homotopy class of the path. The continuations fit together
to a map `D` from the universal cover of `M` to `X`, the developing map.

## Main definitions

* `GX.Structure.IsDevelopingMap S p φ₁ e₀ D`: the map `D : E → X` on the universal cover
  `p : E → M` is the developing map of the `(G, X)`-structure `S` on `M` that continues the
  chart `φ₁` from the base point `e₀`.
-/

namespace GX

open Topology

/-- The map `D : E → X` is the developing map of the `(G, X)`-structure `S` on `M` obtained by
continuing the chart `φ₁` of `S` from the base point `e₀` of the universal cover `p : E → M`:

* an element of `G` is determined by its action on any nonempty open subset of `X`;
* `p` is a covering map from the simply connected space `E` onto `M`, the universal cover of
  `M`; so `M` is connected;
* `φ₁` is a chart of `S`, and its domain contains the base point `p e₀` of `M`;
* near `e₀` the map `D` is `φ₁ ∘ p`;
* near each point `e` of `E`, for each chart `φ` of `S` whose domain contains `p e`, the map `D`
  is `φ ∘ p` followed by the action of an element of `G`.

For a path `a` of `E` from `e₀` to `e`, the map `D ∘ a` is thus the continuation of `φ₁` along
the path `p ∘ a` of `M`, which is a chart followed by an element of `G` on each piece of the
path in the domain of a chart, and `D e` is the value of this continuation at the end of the
path; the point `e` of the universal cover stands for the homotopy class of `p ∘ a`.

See more: thurston-gt3m-notes p.44
See more: thurston-gt3m-notes p.45; thurston-gt3m-notes p.44 ; thurston-gt3m-notes p.45
Convention: the universal cover of `M` is any covering map onto `M` from a simply connected space, with a base point over the base point of `M`, and need not be the space of homotopy classes of paths from the base point; `X` and `M` may be any topological spaces and the action of `G` any action that satisfies the first clause, which holds for a group of real analytic diffeomorphisms of a connected real analytic manifold. -/
structure Structure.IsDevelopingMap {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (S : Structure G X M) {E : Type*}
    [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → M) (φ₁ : OpenPartialHomeomorph M X)
    (e₀ : E) (D : E → X) : Prop where
  /-- Two elements of `G` that act in the same way on a nonempty open set are equal. -/
  rigid : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h
  /-- The projection of the universal cover is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- The projection of the universal cover is onto. -/
  surjective : Function.Surjective p
  /-- The chart that is continued is a chart of the structure. -/
  mem_atlas : φ₁ ∈ S.atlas
  /-- The base point lies in the domain of the chart that is continued. -/
  mem_source : p e₀ ∈ φ₁.source
  /-- Near the base point the developing map is the chart that is continued. -/
  eventually_eq : ∀ᶠ e in 𝓝 e₀, D e = φ₁ (p e)
  /-- Near each point the developing map is any chart followed by an element of `G`. -/
  exists_eventually_eq_smul : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source →
    ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e')

end GX
