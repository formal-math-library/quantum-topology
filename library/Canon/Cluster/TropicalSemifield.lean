/-
Tropical semifields.
-/
import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finsupp.Order

/-!
# Tropical semifields

The tropical semifield on a family of generators is the free abelian group on them, written
multiplicatively, with the auxiliary addition taking the smaller exponent of each generator.

## Main definition

* `Cluster.IsTropicalSemifield gen`: the semifield is the tropical semifield on `gen`.
-/

namespace Cluster

open ClusterAlgebra

/-- The semifield `P` is the **tropical semifield** `Trop(gen)` on the family `gen`: as a group it
is free abelian on `gen`, and the auxiliary sum of two elements has as exponent of each generator
the smaller of their two exponents.

See more: msw-bases-cluster-algebras p.6
Convention: a property of a semifield with a chosen family of generators, the group isomorphism with exponent vectors of finite support being quantified. -/
def IsTropicalSemifield {J P : Type*} [CoefficientSemifield P] (gen : J → P) : Prop :=
  ∃ e : P ≃* Multiplicative (J →₀ ℤ),
    (∀ j, e (gen j) = Multiplicative.ofAdd (Finsupp.single j 1)) ∧
      ∀ a b : P, (e (a + b)).toAdd = (e a).toAdd ⊓ (e b).toAdd

end Cluster
