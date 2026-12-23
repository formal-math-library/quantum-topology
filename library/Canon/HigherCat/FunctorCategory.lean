import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.InftyNCatProduct

/-!
# Functor (∞,n)-categories

For two (∞,n)-categories `C` and `D` there is an (∞,n)-category `Fun(C, D)` whose objects are
the functors from `C` to `D`.  It is determined, up to equivalence, by its evaluation functor
`Fun(C, D) × C ⟶ D`: composing with the evaluation turns the functors `E ⟶ Fun(C, D)` into the
functors `E × C ⟶ D`, bijectively on isomorphism classes, for every (∞,n)-category `E`.

## Main definitions

* `HigherCat.FunctorCategory C D`: an (∞,n)-category with an evaluation functor to `D` that has
  this universal property.
-/

universe u

open CategoryTheory

namespace HigherCat

variable {n : ℕ}

/-- A functor (∞,n)-category `Fun(C, D)` of two (∞,n)-categories `C` and `D`: an (∞,n)-category
`obj` together with an evaluation functor `ev` from the product `obj × C` to `D`, such that for
every (∞,n)-category `E` the assignment `F ↦ ev ∘ (F × 𝟙 C)` is a bijection from the isomorphism
classes of functors `E ⟶ obj` to the isomorphism classes of functors `E × C ⟶ D`.  The
(∞,n)-categories are the complete n-fold Segal spaces, the product is the levelwise product, and
the isomorphism classes of functors are the morphisms of the homotopy category, in which the
levelwise weak homotopy equivalences are inverted; the evaluation is such a class.  The
bijections are natural in `E`, and they determine `obj` up to an isomorphism of the homotopy
category that carries one evaluation to the other.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: an (∞,n)-category is a complete n-fold Segal space; E × C is their levelwise cartesian product; an isomorphism class of functors is a morphism of the homotopy category, inverting levelwise weak homotopy equivalences; ev is such a class; existence of Fun(C, D) is not part of the structure. -/
structure FunctorCategory (C D : InftyNCat.{u} n) where
  /-- The (∞,n)-category `Fun(C, D)`. -/
  obj : InftyNCat.{u} n
  /-- The evaluation functor `Fun(C, D) × C ⟶ D`, as an isomorphism class of functors. -/
  ev : (levelwiseWeakEquivalences.{u} n).Q.obj (C.prodRight.obj obj) ⟶
    (levelwiseWeakEquivalences.{u} n).Q.obj D
  /-- Composition with the evaluation is a bijection from the classes of functors
  `E ⟶ Fun(C, D)` to the classes of functors `E × C ⟶ D`. -/
  bijective : ∀ E : InftyNCat.{u} n, Function.Bijective
    fun F : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj obj => C.hoProdRight.map F ≫ ev

end HigherCat
