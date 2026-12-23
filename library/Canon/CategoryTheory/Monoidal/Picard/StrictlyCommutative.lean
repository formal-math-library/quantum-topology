import Canon.CategoryTheory.Monoidal.PicardCategory

/-!
# Strictly commutative Picard categories

A Picard category is strictly commutative when the symmetry of every object with itself is the
identity.

## Main definitions

* `CategoryTheory.IsStrictlyCommutativePicard P`
-/

namespace CategoryTheory

universe v u

open MonoidalCategory

/-- A *strictly commutative Picard category*: a Picard category `P` (`IsPicardCategory`: a
symmetric monoidal groupoid with every object invertible for `⊗`) in which the commutativity
constraint `β_ X X` is the identity of `X ⊗ X` for every object `X`.
See more: Beilinson–Drinfeld, §3.4.6, citing [Del73] Definition 1.4.2.
Catalogue: ht-def-picard-category. -/
def IsStrictlyCommutativePicard (P : Type u) [Category.{v} P] [MonoidalCategory P]
    [SymmetricCategory P] : Prop :=
  IsPicardCategory P ∧ ∀ X : P, (β_ X X).hom = 𝟙 (X ⊗ X)

end CategoryTheory
