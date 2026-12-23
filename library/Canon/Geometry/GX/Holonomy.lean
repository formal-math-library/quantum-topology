/-
The holonomy representation of a `(G, X)`-manifold.
-/
import Canon.Geometry.GX.DevelopingMap
import Mathlib.Topology.Covering.Quotient

/-!
# The holonomy representation of a `(G, X)`-manifold

Let `M` be a `(G, X)`-manifold with developing map `D`, defined on the universal cover of `M`.
Each covering transformation `γ` of the universal cover changes `D` by an element of `G`:
`D ∘ γ = g ∘ D` for a unique element `g`. These elements define a homomorphism to `G` from the
group of covering transformations, which stands for the fundamental group of `M`: the holonomy
representation.

## Main definitions

* `GX.Structure.IsHolonomy S p D H`: the homomorphism `H : Γ →* G` is the holonomy
  representation of the `(G, X)`-structure `S` on `M` for the developing map `D` on the
  universal cover `p : E → M`, whose group of covering transformations is `Γ`.
-/

namespace GX

open Topology

/-- The homomorphism `H : Γ →* G` is the holonomy representation of the `(G, X)`-structure `S`
on `M` for the developing map `D : E → X`, where `p : E → M` is the universal cover of `M` and
the group `Γ` acts on `E` as its group of covering transformations:

* `p` is a quotient covering map for the action of `Γ` on the simply connected space `E`: it is
  a quotient map whose fibres are the orbits of `Γ`, each element of `Γ` acts continuously, and
  each point of `E` has a neighbourhood that only the unit of `Γ` maps to a set meeting it; so
  `Γ` is the group of the covering transformations of `E` over `M`, which is identified with the
  fundamental group of `M`;
* `D` is a developing map of `S`: it continues some chart of `S` from some base point of `E`;
* `D (γ • e) = H γ • D e` for every covering transformation `γ` and every point `e` of `E`.

See more: thurston-gt3m-notes p.97; thurston-gt3m-notes p.97
Convention: the fundamental group of `M` enters as the group of covering transformations of a universal cover of `M`, any group acting on a simply connected space with quotient covering map onto `M`; the representation belongs to the developing map `D`, and another developing map `g ∘ D` has the representation conjugated by `g`; spaces and action are as general as for the developing map, so `M` need not be compact and nothing is asked at a boundary. -/
structure Structure.IsHolonomy {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] (S : Structure G X M) {E Γ : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] [Group Γ] [MulAction Γ E] (p : E → M) (D : E → X) (H : Γ →* G) :
    Prop where
  /-- The projection of the universal cover is a quotient covering map for the action of the
  group of covering transformations. -/
  isQuotientCoveringMap : IsQuotientCoveringMap p Γ
  /-- The map `D` is a developing map of the structure. -/
  exists_isDevelopingMap : ∃ (φ₁ : OpenPartialHomeomorph M X) (e₀ : E),
    S.IsDevelopingMap p φ₁ e₀ D
  /-- A covering transformation changes the developing map by its image in `G`. -/
  map_smul : ∀ (γ : Γ) (e : E), D (γ • e) = H γ • D e

end GX
