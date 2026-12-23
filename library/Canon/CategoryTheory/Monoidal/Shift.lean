import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.Group.Int.Defs

namespace CategoryTheory

open MonoidalCategory

variable (C : Type*) [Category C] [MonoidalCategory C]

/-- The associator as a natural isomorphism `(X ⊗ -) ⊗ Z ≅ X ⊗ (- ⊗ Z)`, the middle variable
free.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, p. 16 (auxiliary; the
printed notion is the grading shift `B(1)` of graded bimodules).
Catalogue: rt-con-monoidal-shift. -/
@[simps!]
def MonoidalShift.associatorMid (X Z : C) :
    tensorLeft X ⋙ tensorRight Z ≅ tensorRight Z ⋙ tensorLeft X :=
  NatIso.ofComponents (fun Y => α_ X Y Z) (fun f => associator_naturality_middle X f Z)

/-- A shift by `ℤ` on a monoidal category compatible with the tensor product. Each
`tensorLeft X` and each `tensorRight Y` commutes with the shift (`Functor.CommShift ℤ`). These
structures are natural in the other variable. They are coherent with the associator (the shifted
variable on the right, in the middle, on the left) and with the two unitors. The two routes
`X⟦a⟧ ⊗ Y⟦b⟧ ⟶ (X ⊗ Y)⟦a + b⟧`, through the right variable first or through the left variable
first, agree with no sign.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, p. 16 (the shift
`B(1)^i = B^{i+1}` of graded bimodules; the axioms are ours).
Catalogue: rt-con-monoidal-shift. -/
class MonoidalShift [HasShift C ℤ] where
  /-- `X ⊗ -` commutes with the shift. -/
  [tensorLeftCommShift (X : C) : (tensorLeft X).CommShift ℤ]
  /-- `- ⊗ Y` commutes with the shift. -/
  [tensorRightCommShift (Y : C) : (tensorRight Y).CommShift ℤ]
  /-- Naturality of the left structures in the left variable. -/
  tensorLeft_natural {X X' : C} (f : X ⟶ X') : NatTrans.CommShift ((tensoringLeft C).map f) ℤ
  /-- Naturality of the right structures in the right variable. -/
  tensorRight_natural {Y Y' : C} (g : Y ⟶ Y') :
    NatTrans.CommShift ((tensoringRight C).map g) ℤ
  /-- Coherence with `α`, the shifted variable on the right. -/
  associator_left (X Y : C) : NatTrans.CommShift (tensorLeftTensor X Y).hom ℤ
  /-- Coherence with `α`, the shifted variable in the middle. -/
  associator_mid (X Z : C) : NatTrans.CommShift (MonoidalShift.associatorMid C X Z).hom ℤ
  /-- Coherence with `α`, the shifted variable on the left. -/
  associator_right (X Y : C) : NatTrans.CommShift (tensorRightTensor X Y).hom ℤ
  /-- Coherence with `λ`. -/
  leftUnitor : NatTrans.CommShift (leftUnitorNatIso C).hom ℤ
  /-- Coherence with `ρ`. -/
  rightUnitor : NatTrans.CommShift (rightUnitorNatIso C).hom ℤ
  /-- The two routes `X⟦a⟧ ⊗ Y⟦b⟧ ⟶ (X ⊗ Y)⟦a + b⟧` agree, with no sign. -/
  interchange (X Y : C) (a b : ℤ) :
    ((tensorLeft (X⟦a⟧)).commShiftIso b).hom.app Y ≫
        (((tensorRight Y).commShiftIso a).hom.app X)⟦b⟧' ≫
          (shiftFunctorAdd C a b).inv.app (X ⊗ Y) =
      ((tensorRight (Y⟦b⟧)).commShiftIso a).hom.app X ≫
        (((tensorLeft X).commShiftIso b).hom.app Y)⟦a⟧' ≫
          (shiftFunctorAdd' C b a (a + b) (add_comm b a)).inv.app (X ⊗ Y)

attribute [instance_reducible] MonoidalShift.tensorLeftCommShift MonoidalShift.tensorRightCommShift
attribute [instance] MonoidalShift.tensorLeftCommShift MonoidalShift.tensorRightCommShift

end CategoryTheory
