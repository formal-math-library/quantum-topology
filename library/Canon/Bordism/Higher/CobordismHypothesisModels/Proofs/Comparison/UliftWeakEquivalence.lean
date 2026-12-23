import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap

/-!
# Weak equivalences in a larger universe

## Main results

* `CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map`: a weak homotopy
  equivalence of small simplicial sets stays one in a larger universe.
-/

universe v

open CategoryTheory Simplicial HigherCat HigherCat.Bridge

namespace CobordismGeneral.Localisation

/-- A weak homotopy equivalence stays one in a larger universe. -/
theorem isWeakEquivalence_uliftFunctor_map {A B : SSet.{0}} {f : A ⟶ B}
    (hf : HigherCat.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence (SSet.uliftFunctor.{v, 0}.map f) :=
  (isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.uliftFunctor_map ((isWeakEquivalence_iff _).2 hf))

end CobordismGeneral.Localisation
