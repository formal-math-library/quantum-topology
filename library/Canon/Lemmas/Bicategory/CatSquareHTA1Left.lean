/-
One side of the axiom (HTA1) for the square of a category.
-/
import Canon.Lemmas.Bicategory.CatSquare

/-!
# The square of a category: the side of (HTA1) with the pentagonator of the target

For the monoidal homomorphism data `CategoryTheory.CatCartesian.squareHom` on `C ↦ C × C`, the
pasting `hta1Left` of the axiom (HTA1), made of the pentagonator of the target and three cells
`ω`, has identity components.

## Main results

* `CategoryTheory.CatCartesian.isEqToHom_squareHom_hta1Left`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

set_option maxHeartbeats 8000000 in
-- a pasting of some forty identity 2-cells
/-- The pasting `hta1Left` of the square has components `eqToHom`. -/
theorem isEqToHom_squareHom_hta1Left (A B C D : Cat.{v, u}) :
    IsEqToHom (squareHom.{v, u}.hta1Left monoidalBicategory.{v, u}.pentagonator A B C D) := by
  repeat' first
    | exact isEqToHom_id _
    | apply IsEqToHom.comp
    | apply IsEqToHom.whiskerLeft
    | apply IsEqToHom.whiskerRight

end CategoryTheory.CatCartesian
