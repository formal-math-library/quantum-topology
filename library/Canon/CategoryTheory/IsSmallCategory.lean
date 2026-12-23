import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Small categories

A category is small when its objects form a set rather than a proper class.  In Lean the sets
are the types of a chosen universe `w`; a type of any universe that is in bijection with one of
them is `w`-small (Mathlib's `Small.{w}`), and the types that are not `w`-small play the part of
the proper classes.  `CategoryTheory.IsSmallCategory.{w} C` says that the objects of `C` form a
`w`-small type.  `Sanity.lean` shows that, for a category whose morphisms between any two
objects form a set, this is the same as being isomorphic to a category whose objects and
morphisms are types of the universe `w`.
-/

universe w v u

namespace CategoryTheory

/-- A category `C` is small, relative to the universe `w` of sets, when its objects form a set:
the type of objects of `C` is `w`-small, that is, in bijection with a type of the universe `w`.
Nothing is asked of the morphisms.

Convention: a set is a `w`-small type, and a proper class is a type that is not `w`-small.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.50.
See more: Sharifi, Abstract Algebra, Definition 9.1.2
Original citation: Poonen (2017), Rational points on varieties, p.307.
See more: Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), §5.3, before Definition
5.3.5; Perrone, Notes on Category Theory, arXiv:1912.10642, Definition 1.1.20; Shulman, Set theory
for category theory, arXiv:0810.1279
See more: baez-dolan-higher-dimensional-algebra-tqft p.10 -/
def IsSmallCategory (C : Type u) [Category.{v} C] : Prop :=
  Small.{w} C

end CategoryTheory
