/-
The axioms of a monoidal homomorphism for the square of a category.
-/
import Canon.Lemmas.Bicategory.CatSquareHTA1Left
import Canon.Lemmas.Bicategory.CatSquareHTA1Right
import Canon.Lemmas.Bicategory.CatSquareHTA2

/-!
# The square of a category is a monoidal homomorphism

The monoidal homomorphism data `CategoryTheory.CatCartesian.squareHom` on the homomorphism
`C ↦ C × C` of the bicategory `Cat` satisfy the axioms (HTA1) and (HTA2): every 2-cell of the
two pastings of each axiom has identity components.

## Main results

* `CategoryTheory.CatCartesian.squareHom_hta1`, `CategoryTheory.CatCartesian.squareHom_hta2`:
  the two axioms.
* `CategoryTheory.CatCartesian.squareMonoidalHom`: the square as a monoidal homomorphism of the
  cartesian monoidal bicategory `Cat`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-- The square satisfies the axiom (HTA1): both pastings have identity components. -/
theorem squareHom_hta1 :
    squareHom.{v, u}.HTA1 monoidalBicategory.{v, u} monoidalBicategory.{v, u} :=
  fun A B C D =>
    (isEqToHom_squareHom_hta1Left A B C D).ext (isEqToHom_squareHom_hta1Right A B C D)

/-- The square satisfies the axiom (HTA2): both pastings have identity components. -/
theorem squareHom_hta2 :
    squareHom.{v, u}.HTA2 monoidalBicategory.{v, u} monoidalBicategory.{v, u} :=
  fun A B => (isEqToHom_squareHom_hta2Left A B).ext (isEqToHom_squareHom_hta2Right A B)

/-- The square as a monoidal homomorphism of the cartesian monoidal bicategory of categories to
itself. -/
def squareMonoidalHom :
    MonoidalHomomorphism monoidalBicategory.{v, u} monoidalBicategory.{v, u} where
  __ := squareHom
  hta1 := squareHom_hta1
  hta2 := squareHom_hta2

end CategoryTheory.CatCartesian
