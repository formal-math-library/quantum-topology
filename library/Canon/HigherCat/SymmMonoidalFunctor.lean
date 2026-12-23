import Canon.HigherCat.MonoidalFun

/-!
# Symmetric monoidal functors between symmetric monoidal higher categories

A symmetric monoidal `(∞, n)`-category is presented by a functor from Segal's category `Γ` to
n-uple simplicial spaces, and these functors are the objects of an `(∞, 1)`-category whose
1-morphisms are the maps of `Γ`-objects in the derived sense. A symmetric monoidal functor is
such a 1-morphism between two symmetric monoidal `(∞, n)`-categories. Up to isomorphism these are
the homotopy coherent natural transformations, the objects of the n-uple simplicial space
`HigherCat.symmMonoidalFun A B` of symmetric monoidal functors
(`HigherCat.SymmMonoidalFunctor.exists_gammaFunctor`).

## Main definitions

* `HigherCat.SymmMonoidalFunctor A B`: the symmetric monoidal functors from `A` to `B`.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- The **symmetric monoidal functors** from `A` to `B`, for two functors `A` and `B` from Segal's
category `Γ` to n-uple simplicial spaces: the objects of the n-uple simplicial space
`symmMonoidalFun A B`. When `A` and `B` are symmetric monoidal complete n-fold Segal spaces these
are, up to isomorphism, the same as the 1-morphisms from `A` to `B` of the `(∞, 1)`-category of
functors from `Γ` to complete n-fold Segal spaces, and the spaces that they form are its mapping
spaces (`HigherCat.SymmMonoidalFunctor.exists_gammaFunctor`). Their equivalence classes are the
morphisms from `A` to `B` of the category of symmetric monoidal complete n-fold Segal spaces
localised at the levelwise weak equivalences
(`HigherCat.SymmMonoidalFunctor.exists_localizedHom`).

See more: standard textbooks
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: defined for all functors A, B from Γ, where the source takes symmetric monoidal complete n-fold Segal spaces; a 1-morphism of the (∞,1)-category of Γ-diagrams is given as a homotopy coherent natural transformation, which is a derived map when the levels of B are Kan complexes. 

An object of `symmMonoidalFun A B` is a homotopy coherent natural transformation from `A` to `B`,
both read as diagrams of simplicial sets on the product of `Γ` with the category of multi-indices:
it has a map `A⟨m⟩_l ⟶ B⟨m⟩_l` for every `m` and every multi-index `l`, a homotopy between the two
ways around the square of every arrow of the product category, and higher homotopies for the chains
of arrows. Up to equivalence they are the morphisms from `A` to `B` of the category obtained by
inverting the levelwise weak equivalences
(`HigherCat.symmMonoidalFun.exists_equiv_monoidalClasses`). -/
def SymmMonoidalFunctor (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Type u :=
  (symmMonoidalFun A B).Obj

end HigherCat
