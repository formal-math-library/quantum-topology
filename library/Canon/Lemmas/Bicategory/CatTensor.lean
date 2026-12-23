/-
The product of categories as a tensor homomorphism on the bicategory `Cat`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Products.Associator

/-!
# The cartesian product on the bicategory of categories

The bicategory `Cat` of categories, functors and natural transformations has the product of
categories as a tensor product.  Products of functors compose strictly and the reassociation
functors `(C × D) × E ⥤ C × (D × E)` are strictly natural, so every constraint 2-cell of this
structure is an identity; the 2-cells of `Cat` themselves, the natural transformations, are
far from commuting with each other.

## Main definitions

* `CategoryTheory.CatCartesian.tensor`: the product as a homomorphism `Cat × Cat ⥤ᵖ Cat`.
* `CategoryTheory.CatCartesian.assocHom`, `CategoryTheory.CatCartesian.assocInvHom`: the
  reassociation functors as 1-cells.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-- The product of two categories as an object of `Cat`. -/
abbrev prodObj (C D : Cat.{v, u}) : Cat.{v, u} := Cat.of (C × D)

/-- The product of two functors as a 1-cell of `Cat`. -/
abbrev prodMap {C C' D D' : Cat.{v, u}} (F : C ⟶ C') (G : D ⟶ D') :
    prodObj C D ⟶ prodObj C' D' :=
  (F.toFunctor.prod G.toFunctor).toCatHom

/-- The product of two natural transformations as a 2-cell of `Cat`. -/
abbrev prodMap₂ {C C' D D' : Cat.{v, u}} {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F')
    (θ : G ⟶ G') : prodMap F G ⟶ prodMap F' G' :=
  (NatTrans.prod η.toNatTrans θ.toNatTrans).toCatHom₂

/-- The product of categories as a homomorphism `Cat × Cat ⥤ᵖ Cat`.  It preserves identities
and composites of functors strictly: both constraints are identities. -/
@[reducible]
def tensor : Cat.{v, u} × Cat.{v, u} ⥤ᵖ Cat.{v, u} where
  obj X := prodObj X.1 X.2
  map f := prodMap f.1 f.2
  map₂ η := prodMap₂ η.1 η.2
  mapId X := Iso.refl _
  mapComp f g := Iso.refl _
  map₂_id := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_comp := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_whisker_left := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_whisker_right := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_associator := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_left_unitor := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp
  map₂_right_unitor := by
    intros; apply Cat.Hom₂.ext; ext ⟨x, y⟩; refine Prod.ext ?_ ?_ <;> simp

/-- The reassociation functor `(C × D) × E ⥤ C × (D × E)` as a 1-cell of `Cat`. -/
abbrev assocHom (C D E : Cat.{v, u}) : prodObj (prodObj C D) E ⟶ prodObj C (prodObj D E) :=
  (prod.associator C D E).toCatHom

/-- The inverse reassociation functor `C × (D × E) ⥤ (C × D) × E` as a 1-cell of `Cat`. -/
abbrev assocInvHom (C D E : Cat.{v, u}) : prodObj C (prodObj D E) ⟶ prodObj (prodObj C D) E :=
  (prod.inverseAssociator C D E).toCatHom

end CategoryTheory.CatCartesian
