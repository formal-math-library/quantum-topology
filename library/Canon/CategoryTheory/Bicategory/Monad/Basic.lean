import Canon.CategoryTheory.Basic
import Mathlib.CategoryTheory.Bicategory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

universe w v u

namespace CategoryTheory

namespace Bicategory

/-- A monad acting on an object `a` of a bicategory `B`: a 1-morphism `t : a ⟶ a` with a
monoid-object (associative algebra object) structure in the monoidal category `a ⟶ a` of
endomorphisms of `a` under composition, i.e. 2-cells `𝟙 a ⟶ t` and `t ≫ t ⟶ t` satisfying the
unit and associativity laws. This is the bicategorical truncation of Gaitsgory–Rozenblyum's notion
for an `(∞,2)`-category; the dual of Mathlib's `Bicategory.Comonad`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.1, unnumbered.
Catalogue: ht-def-monad-2. -/
abbrev Monad {B : Type u} [Bicategory.{w, v} B] {a : B} (t : a ⟶ a) :=
  MonObj t

end Bicategory

end CategoryTheory
