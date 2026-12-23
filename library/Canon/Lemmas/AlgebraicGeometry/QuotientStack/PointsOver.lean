import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Points
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Points of the base change of a quotient stack

Let a group scheme `G` act on a scheme `X` over `S`. A point of `X` over a scheme `T` and a map from
`T` to a scheme `Z` give a map from `T` to the base change of the quotient stack to `Z`.

## Main definitions

* `AlgebraicGeometry.ActionPoint.totalOver φ x s`: the map to the base change of the quotient stack.
* `AlgebraicGeometry.ActionPoint.mapTotalOver`: its image under a morphism `Z ⟶ Z'`.
-/

open CategoryTheory Bicategory
open Pseudofunctor.CoGrothendieck

noncomputable section

universe w u

namespace AlgebraicGeometry.ActionPoint

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w}}
  (φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) F) {T T' Z Z' : Over S}

/-- The map from `T` to the base change of the quotient stack to `Z` that is given by a point of the
space over `T` and a map from `T` to `Z`. -/
abbrev totalOver (x : T ⟶ X) (s : T ⟶ Z) : CostructuredArrow (forget F) Z :=
  .mk (Y := (map φ).obj (total x)) s

/-- A morphism between points of the space that is compatible with the maps to `Z`, as a morphism of
the base change of the quotient stack. -/
def totalOverMap {x : T ⟶ X} {s : T ⟶ Z} {x' : T' ⟶ X} {s' : T' ⟶ Z}
    (f : total.{w} (G := G) x ⟶ total x') (hf : f.base ≫ s' = s) :
    totalOver φ x s ⟶ totalOver φ x' s' :=
  CostructuredArrow.homMk ((map φ).map f) hf

/-- The functor between the base changes that a morphism `σ : Z ⟶ Z'` gives takes a map from `T` to
`Z` to its composite with `σ`. -/
def mapTotalOver (x : T ⟶ X) (s : T ⟶ Z) (σ : Z ⟶ Z') {t : T ⟶ Z'} (h : t = s ≫ σ) :
    (CostructuredArrow.map σ).obj (totalOver φ x s) ≅ totalOver φ x t :=
  CostructuredArrow.isoMk (Iso.refl _) ((Category.id_comp _).trans h)

end AlgebraicGeometry.ActionPoint
