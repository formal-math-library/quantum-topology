/-
The bicategory of separable symmetric Frobenius algebras and compatible Morita contexts.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ElementCompatible
import Canon.Morita.Frob

/-!
# The bicategory of separable symmetric Frobenius algebras

The separable symmetric Frobenius algebras over a commutative ring `k`, the Morita contexts between
them that carry Frobenius element and form of the one to those of the other, and the isomorphisms
of Morita contexts form a bicategory, the same one as `Morita.Frob k`.

## Main definitions

* `FurtherTheorems.SeparableFrobenius.Frob k`: the objects of `Frob`.
* `FurtherTheorems.SeparableFrobenius.Frob.bicategory`: the bicategory `Frob`.
-/

universe u

open CategoryTheory Bicategory Morita

namespace FurtherTheorems.SeparableFrobenius

/-- An object of the bicategory `Frob`: a **separable symmetric Frobenius algebra** `(A, e, λ)` over
the commutative ring `k`.

See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
structure Frob (k : Type u) [CommRing k] extends Morita.Frob.{u} k

/-- The bicategory **`Frob`** over the commutative ring `k`.  Its objects are the separable
symmetric Frobenius algebras `(A, e_A, λ_A)` over `k`, its 1-morphisms from `A` to `B` the Morita
contexts `f` between `A` and `B` with `f_* e_A = e_B` and `f_* λ_A = λ_B`, and its 2-morphisms the
isomorphisms of Morita contexts.  The rest is as in `Morita.Frob k`: the identity of `A` is the
identity context, contexts are composed by the tensor products of their bimodules, and associator
and unitors are the canonical isomorphisms.

Convention: the notion is the bicategory of the page, for which Theorem 3.52 states an equivalence of bicategories; the symmetric monoidal structure that Definition 3.73 names besides is further structure and no part of this declaration.

See more: schommer-pries-thesis-2d-extended-tqft p.256 -/
instance Frob.bicategory {k : Type u} [CommRing k] : Bicategory.{u, u + 1} (Frob k) where
  Hom X Y := ObjectProperty.FullSubcategory fun F : X.toFrob ⟶ Y.toFrob =>
    IsFrobeniusCompatible F.f X.e X.form Y.e Y.form
  homCategory _ _ := ObjectProperty.FullSubcategory.category _
  id X := ⟨𝟙 X.toFrob, FrobeniusTheories.isFrobeniusCompatible_of_isCompatible X.frobenius
    X.frobenius (Context.isCompatible_refl X.frobenius.symmetric)⟩
  comp {X Y Z} F G := ⟨F.obj ≫ G.obj, FrobeniusTheories.isFrobeniusCompatible_of_isCompatible
    X.frobenius Z.frobenius
    (F.property.form.comp Y.frobenius.symmetric Z.frobenius.symmetric G.property.form)⟩
  whiskerLeft F _ _ β := ObjectProperty.homMk (F.obj ◁ β.hom)
  whiskerRight α G := ObjectProperty.homMk (α.hom ▷ G.obj)
  associator F G H := ObjectProperty.isoMk _ (α_ F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (λ_ F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (ρ_ F.obj)
  whisker_exchange α β := ObjectProperty.hom_ext _ (whisker_exchange α.hom β.hom)

end FurtherTheorems.SeparableFrobenius
