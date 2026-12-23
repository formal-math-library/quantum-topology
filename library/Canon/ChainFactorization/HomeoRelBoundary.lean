/-
Groups of homeomorphisms of a manifold fixing the boundary.
-/
import Canon.Lemmas.BlobComplex.Interior
import Canon.Surface.MappingClassGroup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CompactOpen

/-!
# Homeomorphisms that fix the boundary

For a compact manifold `X` the homeomorphisms of `X` that restrict to the identity on the boundary
form a topological monoid in the compact-open topology, and a group.

These are the self-map case `Homeo(X → X)`, with the identity as fixed homeomorphism of the
boundary, of the spaces `Homeo(X → Y)` of Morrison and Walker; homeomorphisms between two
manifolds are not treated here.

## Main definitions

* `ChainFactorization.homeoRelBoundary X`: the group `Homeo_∂(X)`.
-/

open Set Topology BlobComplex

noncomputable section

namespace ChainFactorization

variable {n : ℕ}

/-- The group **`Homeo_∂(X)`**: the self-homeomorphisms of a compact manifold `X` that restrict
to the identity on the boundary, as a subgroup of all of them; it has the compact-open topology
below.  With that topology it is the space `Homeo(X → X)` over the identity of the boundary; the
spaces `Homeo(X → Y)` in general are not defined here.

See more: clay-rolfsen-ordered-groups p.102
Convention: the closed set that is fixed is the boundary of a compact manifold `X`; in a product `g * h` the factor `h` acts first. -/
def homeoRelBoundary (X : Manifold (n + 1)) : Subgroup (X ≃ₜ X) :=
  Homeomorph.fixing X.boundarySet

namespace homeoRelBoundary

variable {X W : Manifold (n + 1)}

instance : FunLike (homeoRelBoundary X) X X where
  coe f := f.1
  coe_injective := fun _ _ h => Subtype.ext (Homeomorph.ext (congrFun h))

/-- Two elements with the same values are equal. -/
@[ext]
theorem ext {f g : homeoRelBoundary X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- An element as a continuous map. -/
def toContinuousMap (f : homeoRelBoundary X) : C(X, X) :=
  ⟨f.1, f.1.continuous⟩

instance : TopologicalSpace (homeoRelBoundary X) := .induced toContinuousMap inferInstance

/-- The topology is the compact-open one. -/
theorem isInducing_toContinuousMap : IsInducing (toContinuousMap (X := X)) := ⟨rfl⟩

/-- The product is continuous, as composition is in the compact-open topology. -/
private theorem continuous_product :
    Continuous fun p : homeoRelBoundary X × homeoRelBoundary X => p.1 * p.2 :=
  isInducing_toContinuousMap.continuous_iff.2
    (ContinuousMap.continuous_comp'.comp
      ((isInducing_toContinuousMap.continuous.comp continuous_snd).prodMk
        (isInducing_toContinuousMap.continuous.comp continuous_fst)))

instance : ContinuousMul (homeoRelBoundary X) :=
  ⟨continuous_product⟩

end homeoRelBoundary

end ChainFactorization

end
