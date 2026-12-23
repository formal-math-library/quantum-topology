/-
The monad of free symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat.Monad.StrictMap
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The symmetric monoidal bicategory monad

A symmetric monoidal bicategory is an algebraic structure on a 2-globular set. The functor that
forgets this structure, on the category with the strict homomorphisms as maps, and the free symmetric
monoidal bicategories give a monad on 2-globular sets.

## Main definitions

* `CategoryTheory.Bicategory.SymmetricMonoidalBicategoryMonad`: the free symmetric monoidal
  bicategories.
* `CategoryTheory.Bicategory.SymmetricMonoidalBicategoryMonad.monad`: the monad on 2-globular sets.
-/

open CategoryTheory

namespace CategoryTheory.Bicategory

/-- The **symmetric monoidal bicategory monad**: the monad on 2-globular sets of the adjunction
between the free symmetric monoidal bicategories and the forgetful functor. The maps of symmetric
monoidal bicategories are here the strict homomorphisms, which keep every operation.

See more: standard textbooks
Convention: the free symmetric monoidal bicategories are a datum, unique up to isomorphism. -/
structure SymmetricMonoidalBicategoryMonad where
  /-- The free symmetric monoidal bicategory on a 2-globular set. -/
  free : GlobularSet 2 ⥤ ComplementaryLemmas.StrictSymBicat
  /-- It is left adjoint to the forgetful functor. -/
  adjunction : free ⊣ ComplementaryLemmas.StrictSymBicat.forget

/-- The monad on 2-globular sets. -/
def SymmetricMonoidalBicategoryMonad.monad (T : SymmetricMonoidalBicategoryMonad) :
    Monad (GlobularSet 2) :=
  T.adjunction.toMonad

end CategoryTheory.Bicategory
