/-
The image of a pseudomonoid of categories under the identity monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.Lemmas.Bicategory.CatPseudomonoid
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2

/-!
# The image of a pseudomonoid of categories under the identity homomorphism

The identity of the cartesian monoidal bicategory `Cat` is a monoidal homomorphism whose
constraint cells `χ`, `ι`, `ω`, `γ`, `δ` are pasted from unitors, so they have identity
components.  The associator and the unitors of the image of a pseudomonoid `P` of `Cat` under
it are pastings of these cells with the associator and the unitors of `P`: their components
are the components of the cells of `P`, and the image of `P` is `P`.  For a monoidal category
the image cells have the associators and the unitors of the category as components.

## Main statements

* `CategoryTheory.CatCartesian.mapAssoc_idHom`, `CategoryTheory.CatCartesian.mapLeftUnit_idHom`,
  `CategoryTheory.CatCartesian.mapRightUnit_idHom`: the three cells of the image of a
  pseudomonoid of `Cat` under the identity homomorphism are the cells of the pseudomonoid.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-- The identity monoidal homomorphism of the cartesian monoidal bicategory of categories. -/
abbrev idHom : MonoidalHomomorphism monoidalBicategory.{v, u} monoidalBicategory.{v, u} :=
  .ofData (SymBicatId.monoidalId monoidalBicategory.tensorUnit)
    (SymBicatId.monoidalId_hta1 _) (SymBicatId.monoidalId_hta2 _)

variable (P : Pseudomonoid monoidalBicategory.{v, u})

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the associator of `P` are removed one after the other
/-- The components of the associator of the image of a pseudomonoid of categories under the
identity homomorphism are the components of its associator. -/
theorem mapAssoc_idHom_app (p : monoidalBicategory.tensorObj
    (monoidalBicategory.tensorObj (idHom.obj P.carrier) (idHom.obj P.carrier))
    (idHom.obj P.carrier)) :
    (idHom.mapAssoc P).hom.toNatTrans.app p = P.assoc.hom.toNatTrans.app p := by
  refine HasApp.app_eq (η := (idHom.mapAssoc P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom
      ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩ ?_)))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the left unitor of `P` are removed one after the other
/-- The components of the left unitor of the image of a pseudomonoid of categories under the
identity homomorphism are the components of its left unitor. -/
theorem mapLeftUnit_idHom_app (p : monoidalBicategory.tensorObj
    monoidalBicategory.tensorUnit.unit (idHom.obj P.carrier)) :
    (idHom.mapLeftUnit P).hom.toNatTrans.app p = P.leftUnit.hom.toNatTrans.app p := by
  refine HasApp.app_eq (η := (idHom.mapLeftUnit P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_
      ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

set_option maxHeartbeats 4000000 in
-- the identity 2-cells around the right unitor of `P` are removed one after the other
/-- The components of the right unitor of the image of a pseudomonoid of categories under the
identity homomorphism are the components of its right unitor. -/
theorem mapRightUnit_idHom_app (p : monoidalBicategory.tensorObj (idHom.obj P.carrier)
    monoidalBicategory.tensorUnit.unit) :
    (idHom.mapRightUnit P).hom.toNatTrans.app p = P.rightUnit.hom.toNatTrans.app p := by
  refine HasApp.app_eq (η := (idHom.mapRightUnit P).hom) ?_
  refine HasApp.isEqToHom_comp ?_ (HasApp.comp_isEqToHom (HasApp.whiskerLeft _
    (HasApp.whiskerLeft _ (HasApp.isEqToHom_comp ?_
      ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩))) ?_)
  all_goals
    repeat' first
      | exact isEqToHom_id _
      | apply IsEqToHom.comp
      | apply IsEqToHom.whiskerLeft
      | apply IsEqToHom.whiskerRight

/-- The associator of the image of a pseudomonoid of categories under the identity homomorphism
is its associator. -/
theorem mapAssoc_idHom : idHom.mapAssoc P = P.assoc :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext (mapAssoc_idHom_app P))))

/-- The left unitor of the image of a pseudomonoid of categories under the identity
homomorphism is its left unitor. -/
theorem mapLeftUnit_idHom : idHom.mapLeftUnit P = P.leftUnit :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext (mapLeftUnit_idHom_app P))))

/-- The right unitor of the image of a pseudomonoid of categories under the identity
homomorphism is its right unitor. -/
theorem mapRightUnit_idHom : idHom.mapRightUnit P = P.rightUnit :=
  Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext (mapRightUnit_idHom_app P))))

end CategoryTheory.CatCartesian
