/-
The image of a pseudomonoid of categories under the square homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.Bicategory.CatPseudomonoid
import Canon.Lemmas.Bicategory.CatSquareAxioms

/-!
# The image of a pseudomonoid of categories under the square

The square `C ↦ C × C` is a monoidal homomorphism of the cartesian monoidal bicategory `Cat`
(`CategoryTheory.CatCartesian.squareHom`).  The image of a pseudomonoid `P` of `Cat` under it
lives on the category `P × P`: its multiplication is the exchange of the middle factors
followed by the product of the multiplication with itself, and its associator and unitors are
pastings of the images of the cells of `P` with the identity cells `ω`, `γ`, `δ` and with the
naturality cells of the exchange.  Their components are the pairs of components of the cells of
`P`.

## Main statements

* `CategoryTheory.CatCartesian.mapAssoc_squareHom_app`,
  `CategoryTheory.CatCartesian.mapLeftUnit_squareHom_app`,
  `CategoryTheory.CatCartesian.mapRightUnit_squareHom_app`: the components of the three cells
  of the image of a pseudomonoid of `Cat` under the square.
* `CategoryTheory.CatCartesian.pentagonLaw_image_squareHom`,
  `CategoryTheory.CatCartesian.triangleLaw_image_squareHom`: the image satisfies the pentagon
  and the triangle equation; `CategoryTheory.CatCartesian.squareImage` is the image as a
  pseudomonoid.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

variable (P : Pseudomonoid monoidalBicategory.{v, u})

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the image of the associator of `P` are removed one after the other
/-- The components of the associator of the image of a pseudomonoid of categories under the
square are pairs of components of its associator. -/
theorem mapAssoc_squareHom_app (p : monoidalBicategory.tensorObj
    (monoidalBicategory.tensorObj (squareMonoidalHom.obj P.carrier) (squareMonoidalHom.obj P.carrier))
    (squareMonoidalHom.obj P.carrier)) :
    (squareMonoidalHom.mapAssoc P).hom.toNatTrans.app p =
      ((P.assoc.hom.toNatTrans.app ((p.1.1.1, p.1.2.1), p.2.1),
        P.assoc.hom.toNatTrans.app ((p.1.1.2, p.1.2.2), p.2.2)) :
        (_, _) ⟶ (_, _)) := by
  refine HasApp.app_eq (η := (squareMonoidalHom.mapAssoc P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
      (HasApp.prod ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
        ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩) ?_)))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the image of the left unitor of `P` are removed one after the other
/-- The components of the left unitor of the image of a pseudomonoid of categories under the
square are pairs of components of its left unitor. -/
theorem mapLeftUnit_squareHom_app (p : monoidalBicategory.tensorObj
    monoidalBicategory.tensorUnit.unit (squareMonoidalHom.obj P.carrier)) :
    (squareMonoidalHom.mapLeftUnit P).hom.toNatTrans.app p =
      ((P.leftUnit.hom.toNatTrans.app (unitPoint, p.2.1),
        P.leftUnit.hom.toNatTrans.app (unitPoint, p.2.2)) : (_, _) ⟶ (_, _)) := by
  refine HasApp.app_eq (η := (squareMonoidalHom.mapLeftUnit P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_
      (HasApp.prod ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
        ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the image of the right unitor of `P` are removed one after the other
/-- The components of the right unitor of the image of a pseudomonoid of categories under the
square are pairs of components of its right unitor. -/
theorem mapRightUnit_squareHom_app (p : monoidalBicategory.tensorObj (squareMonoidalHom.obj P.carrier)
    monoidalBicategory.tensorUnit.unit) :
    (squareMonoidalHom.mapRightUnit P).hom.toNatTrans.app p =
      ((P.rightUnit.hom.toNatTrans.app (p.1.1, unitPoint),
        P.rightUnit.hom.toNatTrans.app (p.1.2, unitPoint)) : (_, _) ⟶ (_, _)) := by
  refine HasApp.app_eq (η := (squareMonoidalHom.mapRightUnit P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_
      (HasApp.prod ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
        ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩)))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the pentagon equation is read in components on both sides
/-- The image of a pseudomonoid of categories under the square satisfies the pentagon equation:
in components it is the pentagon equation of the pseudomonoid in each of the two entries. -/
theorem pentagonLaw_image_squareHom :
    Pseudomonoid.PentagonLaw monoidalBicategory.pentagonator (squareMonoidalHom.mapMul P)
      (squareMonoidalHom.mapAssoc P) := by
  have hP := (pentagonLaw_iff (V := P.carrier) P.mul.toFunctor (Cat.Hom.toNatIso P.assoc)).1
    P.pentagon
  refine (pentagonLaw_iff (V := P.carrier × P.carrier) (squareMonoidalHom.mapMul P).toFunctor
    (Cat.Hom.toNatIso (squareMonoidalHom.mapAssoc P))).2 ?_
  intro w x y z
  have e : ∀ p, (Cat.Hom.toNatIso (squareMonoidalHom.mapAssoc P)).hom.app p = _ :=
    fun p => mapAssoc_squareHom_app P p
  rw [e, e, e, e, e]
  exact Prod.ext (hP w.1 x.1 y.1 z.1) (hP w.2 x.2 y.2 z.2)

set_option maxHeartbeats 4000000 in
-- the triangle equation is read in components on both sides
/-- The image of a pseudomonoid of categories under the square satisfies the triangle equation:
in components it is the triangle equation of the pseudomonoid in each of the two entries. -/
theorem triangleLaw_image_squareHom :
    Pseudomonoid.TriangleLaw monoidalBicategory.twoUnitors (squareMonoidalHom.mapMul P)
      (squareMonoidalHom.mapOne P) (squareMonoidalHom.mapAssoc P) (squareMonoidalHom.mapLeftUnit P)
      (squareMonoidalHom.mapRightUnit P) := by
  have hP := (triangleLaw_iff (V := P.carrier) P.mul.toFunctor P.one.toFunctor
    (Cat.Hom.toNatIso P.assoc) (Cat.Hom.toNatIso P.leftUnit)
    (Cat.Hom.toNatIso P.rightUnit)).1 P.triangle
  refine (triangleLaw_iff (V := P.carrier × P.carrier) (squareMonoidalHom.mapMul P).toFunctor
    (squareMonoidalHom.mapOne P).toFunctor (Cat.Hom.toNatIso (squareMonoidalHom.mapAssoc P))
    (Cat.Hom.toNatIso (squareMonoidalHom.mapLeftUnit P))
    (Cat.Hom.toNatIso (squareMonoidalHom.mapRightUnit P))).2 ?_
  intro x y
  have e : ∀ p, (Cat.Hom.toNatIso (squareMonoidalHom.mapAssoc P)).hom.app p = _ :=
    fun p => mapAssoc_squareHom_app P p
  have el : ∀ p, (Cat.Hom.toNatIso (squareMonoidalHom.mapLeftUnit P)).hom.app p = _ :=
    fun p => mapLeftUnit_squareHom_app P p
  have er : ∀ p, (Cat.Hom.toNatIso (squareMonoidalHom.mapRightUnit P)).hom.app p = _ :=
    fun p => mapRightUnit_squareHom_app P p
  rw [e, el, er]
  exact Prod.ext (hP x.1 y.1) (hP x.2 y.2)

/-- The image of a pseudomonoid of categories under the square, a pseudomonoid on the product
of its category with itself. -/
def squareImage : Pseudomonoid monoidalBicategory.{v, u} where
  carrier := squareMonoidalHom.obj P.carrier
  mul := squareMonoidalHom.mapMul P
  one := squareMonoidalHom.mapOne P
  assoc := squareMonoidalHom.mapAssoc P
  leftUnit := squareMonoidalHom.mapLeftUnit P
  rightUnit := squareMonoidalHom.mapRightUnit P
  pentagon := pentagonLaw_image_squareHom P
  triangle := triangleLaw_image_squareHom P

end CategoryTheory.CatCartesian
