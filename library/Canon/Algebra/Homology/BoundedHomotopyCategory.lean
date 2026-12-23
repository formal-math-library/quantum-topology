import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The homotopy category of bounded complexes

For a preadditive category `S`, the category `K(S)` has the bounded cochain complexes over `S`
as objects and the chain maps modulo null-homotopic ones as morphisms.  It is the full
subcategory of Mathlib's `HomotopyCategory S (ComplexShape.up ℤ)` on the bounded complexes, in
the same way as Mathlib's `HomotopyCategory.Plus` is the one on the complexes bounded below.

## Main definitions

* `HomologicalComplex.IsBounded M`: only finitely many of the objects of the `ℤ`-indexed
  complex `M` are non-zero.
* `BoundedHomotopyCategory S`: the homotopy category `K(S)` of bounded cochain complexes.
-/

universe v u

open CategoryTheory

/-- A complex indexed by the integers is *bounded* when only finitely many of its objects are
non-zero, that is, fail to be zero objects of the category. -/
def HomologicalComplex.IsBounded {S : Type u} [Category.{v} S] [Limits.HasZeroMorphisms S]
    {c : ComplexShape ℤ} (M : HomologicalComplex S c) : Prop :=
  {i : ℤ | ¬ Limits.IsZero (M.X i)}.Finite

/-- The homotopy category `K(S)` of bounded complexes over a preadditive category `S`.

Its objects are the bounded cochain complexes over `S`: families of objects `M.X i` indexed by
the integers `i`, only finitely many of them non-zero, with differentials from `M.X i` to
`M.X (i + 1)` whose successive composites vanish.  Its morphisms from `M` to `N` are the chain
maps from `M` to `N` modulo the null-homotopic ones, where a chain map `f` is null-homotopic
when there are morphisms `h i` from `M.X i` to `N.X (i - 1)` such that `f i` is the sum of the
differential of `M` followed by `h (i + 1)` and of `h i` followed by the differential of `N`.
Composition is induced by that of chain maps, and identities are the classes of the identity
chain maps.

It is the full subcategory of Mathlib's `HomotopyCategory S (ComplexShape.up ℤ)` on the bounded
complexes: an object `M` carries the complex `M.obj.as`, and a morphism `φ` the class `φ.hom`
of chain maps.  Only the addition of morphisms of `S` is used, so `S` may be any preadditive
category; additive categories are the special case with finite biproducts.

See more: khovanov-functor-valued-tangles p.20
See more: khovanov-rozansky-matrix-factorizations-i p.81 -/
abbrev BoundedHomotopyCategory (S : Type u) [Category.{v} S] [Preadditive S] : Type max u v :=
  ObjectProperty.FullSubcategory fun M : HomotopyCategory S (ComplexShape.up ℤ) =>
    M.as.IsBounded
