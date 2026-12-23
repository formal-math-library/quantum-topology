import Canon.Lemmas.DerivedGeometry.HomotopyGroups.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DiscreteColimit

/-!
# Commutative algebras are the `0`-truncated animated algebras

The embedding of commutative algebras as discrete animated algebras is an equivalence onto the
animated algebras without higher homotopy groups.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_isEquivalence_toTruncated`: the equivalence.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- **Commutative algebras are the `0`-truncated animated algebras.** -/
theorem exists_isEquivalence_toTruncated :
    ∃ F : nerve (CommAlgCat.{u} k) ⟶ (truncated (k := k) 0 : SSet.{u + 1}),
      F ≫ (truncated 0).ι = ofAlgebraFunctor k ∧ InfinityCat.IsEquivalence F :=
  have ⟨F, hF, h⟩ := exists_isEquivalence_vanishing k
  ⟨F, h, hF⟩

end DerivedGeometry.animatedAlgebras
