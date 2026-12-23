/-
Tests for the symmetric monoidal bicategory monad.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat.Monad
import Canon.Lemmas.ComplementaryLemmas.MonadOfRightAdjoint

/-!
# Tests for the symmetric monoidal bicategory monad

* The monad is unique up to isomorphism.
* Every free symmetric monoidal bicategory has an object, the unit.
-/

namespace CategoryTheory.Bicategory.SymmetricMonoidalBicategoryMonad

open Opposite ComplementaryLemmas

variable (T : SymmetricMonoidalBicategoryMonad)

/-- The monad is unique up to isomorphism. -/
theorem nonempty_iso (T' : SymmetricMonoidalBicategoryMonad) : Nonempty (T.monad ≅ T'.monad) :=
  ⟨toMonadIso T.adjunction T'.adjunction⟩

/-- The monad adds a unit object to every 2-globular set. -/
theorem nonempty_zeroCells (X : GlobularSet 2) :
    Nonempty ((T.monad.obj X).obj (op ⟨0, by omega⟩)) :=
  ⟨(T.free.obj X).of.unit.unit⟩

end CategoryTheory.Bicategory.SymmetricMonoidalBicategoryMonad
