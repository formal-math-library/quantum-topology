/-
The map from the cohomology of a pair to the cohomology of its space.
-/
import Canon.AlgebraicTopology.RelativePath

/-!
# From relative to absolute cohomology

The long exact sequence of a pair `(X, A)` contains the map `j^* : H^n(X, A; M) → H^n(X; M)`,
which forgets that a cocycle vanishes on `A`.  Its image consists of the classes of `X` that
restrict to zero on `A`, and its kernel comes from `H^(n-1)(A; M)`.

## Main definition

* `FurtherTheory.relativeToAbsolute R X M A n`: the map `j^*`.
-/

universe u v w

open AlgebraicTopology

namespace FurtherTheory

/-- The map `j^* : H^n(X, A; M) → H^n(X; M)` in the long exact sequence of the pair `(X, A)`: the
class of a cocycle that vanishes on the singular simplices of `A` goes to its class as a cocycle
of `X`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.30; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29.
See more: Miller, Lectures on Algebraic Topology, Definition 26.8
Convention: the cohomology of `X` is that of the pair `(X, ∅)`, and the map is the one that the inclusion of pairs `(X, ∅) ⊆ (X, A)` induces. -/
noncomputable def relativeToAbsolute (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] [Module R M] (A : Set X) (n : ℕ) :
    relativeCohomology R X M A n → relativeCohomology R X M (∅ : Set X) n :=
  relativeCohomology.map R M n (ContinuousMap.id X) (Set.mapsTo_empty _ _)

end FurtherTheory
