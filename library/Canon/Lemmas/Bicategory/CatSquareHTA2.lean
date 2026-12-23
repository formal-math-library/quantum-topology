/-
The two sides of the axiom (HTA2) for the square of a category.
-/
import Canon.Lemmas.Bicategory.CatSquare

/-!
# The square of a category: the two sides of (HTA2)

For the monoidal homomorphism data `CategoryTheory.CatCartesian.squareHom` on `C ↦ C × C`, the
pastings `hta2Left` and `hta2Right` of the axiom (HTA2) have identity components.

## Main results

* `CategoryTheory.CatCartesian.isEqToHom_squareHom_hta2Left`,
  `CategoryTheory.CatCartesian.isEqToHom_squareHom_hta2Right`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

set_option maxHeartbeats 8000000 in
-- a pasting of some thirty identity 2-cells
/-- The pasting `hta2Left` of the square has components `eqToHom`. -/
theorem isEqToHom_squareHom_hta2Left (A B : Cat.{v, u}) :
    IsEqToHom (squareHom.{v, u}.hta2Left monoidalBicategory.{v, u}.twoUnitors A B) := by
  repeat' first
    | exact isEqToHom_id _
    | apply IsEqToHom.comp
    | apply IsEqToHom.whiskerLeft
    | apply IsEqToHom.whiskerRight
    | apply IsEqToHom.prodMap₂

/-- The pasting `hta2Right` of the square has components `eqToHom`. -/
theorem isEqToHom_squareHom_hta2Right (A B : Cat.{v, u}) :
    IsEqToHom (squareHom.{v, u}.hta2Right monoidalBicategory.{v, u}.twoUnitors A B) := by
  repeat' first
    | exact isEqToHom_id _
    | apply IsEqToHom.comp
    | apply IsEqToHom.whiskerLeft
    | apply IsEqToHom.whiskerRight
    | apply IsEqToHom.prodMap₂

end CategoryTheory.CatCartesian
