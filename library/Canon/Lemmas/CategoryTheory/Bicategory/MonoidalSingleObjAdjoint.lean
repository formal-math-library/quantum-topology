/-
Duals in a monoidal category are adjoints in its one-object bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings are adjunctions in the one-object bicategory

A monoidal category `C` is a bicategory with one object, whose 1-morphisms are the objects of
`C` and whose composition is the tensor product.  An exact pairing between two objects of `C`
is then an adjunction between them: the coevaluation is the unit and the evaluation is the
counit.  So an object with a right dual is a left adjoint, and an object with a left dual is a
right adjoint.

## Main results

* `CategoryTheory.MonoidalSingleObj.adjunctionOfExactPairing`: the adjunction of an exact
  pairing.
* `CategoryTheory.MonoidalSingleObj.isLeftAdjoint_of_hasRightDual`,
  `CategoryTheory.MonoidalSingleObj.isRightAdjoint_of_hasLeftDual`: duals give adjoints.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of two objects of a monoidal category is an adjunction between them, seen
as 1-morphisms of the one-object bicategory: the unit is the coevaluation and the counit is the
evaluation. -/
def adjunctionOfExactPairing (X Y : C) [ExactPairing X Y] :
    Bicategory.Adjunction (B := MonoidalSingleObj C) (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) X Y where
  unit := η_ X Y
  counit := ε_ X Y
  left_triangle := by
    have h := ExactPairing.evaluation_coevaluation X Y
    simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
      Bicategory.id_whiskerRight]
    exact h
  right_triangle := by
    have h := ExactPairing.coevaluation_evaluation X Y
    simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Category.id_comp, Bicategory.id_whiskerRight]
    exact h

/-- An object with a right dual is a left adjoint in the one-object bicategory. -/
theorem isLeftAdjoint_of_hasRightDual (X : C) [HasRightDual X] :
    Bicategory.IsLeftAdjoint (B := MonoidalSingleObj C) (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) X :=
  Bicategory.IsLeftAdjoint.mk (adjunctionOfExactPairing X Xᘁ)

/-- An object with a left dual is a right adjoint in the one-object bicategory. -/
theorem isRightAdjoint_of_hasLeftDual (X : C) [HasLeftDual X] :
    Bicategory.IsRightAdjoint (B := MonoidalSingleObj C) (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) X :=
  Bicategory.IsRightAdjoint.mk (adjunctionOfExactPairing (ᘁX) X)

end CategoryTheory.MonoidalSingleObj
