import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Rotate

namespace FreeMonoid

variable {α : Type*} [LinearOrder α]

/-- A Lyndon word: nonempty, lex-smaller than its nontrivial rotations (aperiodic necklace minimum).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-def-lyndon-word. -/
def IsLyndon (w : FreeMonoid α) : Prop :=
  w.toList ≠ [] ∧
    ∀ i < w.toList.length, 0 < i → List.Lex (· < ·) w.toList (w.toList.rotate i)

/-- Being a Lyndon word is decidable.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.2, p. 487.
Catalogue: qt-def-lyndon-word. -/
instance : DecidablePred (IsLyndon (α := α)) := fun _ => instDecidableAnd

end FreeMonoid
