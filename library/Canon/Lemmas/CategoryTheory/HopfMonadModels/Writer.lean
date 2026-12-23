/-
The monad of a monoid on types, with the diagonal comultiplication.
-/
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The monad of a monoid on types

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and of its base modules, so nothing
here imports those modules.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory

variable (M : Type) [Monoid M]

/-- The monad `M × -` on types. -/
def writer : Monad (Type) where
  obj X := M × X
  map f := ↾fun p : M × _ => (p.1, f p.2)
  η := { app := fun X => ↾fun x : X => ((1 : M), x) }
  μ := { app := fun X => ↾fun p : M × (M × X) => (p.1 * p.2.1, p.2.2) }
  assoc X := by ext p <;> simp [mul_assoc]
  left_unit X := by ext p <;> simp
  right_unit X := by ext p <;> simp

/-- The diagonal comultiplication of `M × -`. -/
instance writerOplax : (writer M).toFunctor.OplaxMonoidal where
  η := ↾fun _ => PUnit.unit
  δ X Y := ↾fun p : M × (X × Y) => ((p.1, p.2.1), (p.1, p.2.2))
  δ_natural_left f X' := rfl
  δ_natural_right X' f := rfl
  oplax_associativity X Y Z := rfl
  oplax_left_unitality X := rfl
  oplax_right_unitality X := rfl

end CategoryTheory.Monad.HopfMonadSanity
