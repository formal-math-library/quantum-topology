import Canon.CategoryTheory.Bicategory.Linear.Presemisimple

/-!
# The number of simple objects in a component

In a presemisimple 2-category two simple objects lie in one component when a non-zero 1-morphism
joins them. This file counts, up to equivalence, the simple objects of the component of a given
one.

## Main definition

* `CategoryTheory.Bicategory.numSimpleClassesInComponent A`: the number `n(A)`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- `n(A)`: the number of equivalence classes (under `Bicategory.Equivalence`) of simple objects
lying in the same component as the simple object `A`. It is a `Nat.card`, hence `0` if there are
infinitely many classes (never in a finite presemisimple 2-category).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Appendix B, p. 105, introductory paragraph.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object.
Convention: the value is `0` when the component of `A` holds infinitely many equivalence classes of simple objects, which can happen since the definition is stated for every bicategory; a spherical prefusion 2-category has finitely many simple objects up to equivalence, so there it is the number of classes. -/
noncomputable def numSimpleClassesInComponent (A : {X : B // IsSimple X}) : ℕ :=
  Nat.card (Quot fun X Y : {Y : {X : B // IsSimple X} //
      (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} =>
    Nonempty (Bicategory.Equivalence X.1.1 Y.1.1))

end CategoryTheory.Bicategory
