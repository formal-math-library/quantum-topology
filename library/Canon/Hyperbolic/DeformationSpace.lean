/-
The topology on the hyperbolic structures of a space.
-/
import Canon.Hyperbolic.DevelopingPair
import Mathlib.Topology.CompactOpen

/-!
# The space of hyperbolic structures

The hyperbolic structures with developing pairs on a space `X`, for a fixed universal covering of
`X`, form a topological space: two structures are close when their developing maps are uniformly
close on compact subsets of the universal cover. Neighbourhoods of a hyperbolic structure,
continuous families and paths of hyperbolic structures are meant in this topology.

## Main definitions

* `Hyperbolic.DevelopingPair.devMap P`: the developing map of `P` as a continuous map.
* `Hyperbolic.DevelopingPair.topology`: the topology of uniform convergence of the developing
  maps on compact sets, an instance on the developing pairs for a fixed universal covering.
-/

noncomputable section

namespace Hyperbolic

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing map of a developing pair as a continuous map. -/
def devMap (P : DevelopingPair e) : C(E, UpperHalfSpace) :=
  ⟨P.dev, P.continuous_dev⟩

/-- The topology on the hyperbolic structures with developing pairs on a space `X`, for a fixed
universal covering `E` of `X`: the topology of uniform convergence of the developing maps on
compact subsets of `E`. It is induced by `P ↦ P.dev` from the compact-open topology on the
continuous maps from `E` to hyperbolic 3-space `H³`. A set of structures is a neighbourhood of a
structure `P₀` exactly when, for some compact subset `K` of `E` and some `ε > 0`, it contains
every structure whose developing map is within `ε` of that of `P₀` at all points of `K`.

See more: standard textbooks
Convention: hyperbolic structures are close when their developing maps are uniformly close on compact subsets of the universal cover, with no condition on derivatives; developing pairs that differ by an isometry of `H³` are different points of the space, and pairs with the same developing map are not separated. -/
instance topology : TopologicalSpace (DevelopingPair e) :=
  TopologicalSpace.induced devMap ContinuousMap.compactOpen

end DevelopingPair

end Hyperbolic
