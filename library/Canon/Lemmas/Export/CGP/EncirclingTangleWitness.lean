/-
Values of the elementary tangle of a circle round strands.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.Export.CGP.OctalPointed

/-!
# Values of the encircling tangle

In the pointed braided category of the bicharacter `2 ^ (x * y)` on `ℤ/8` with values in
`(ℤ/17)ˣ`, with the ribbon twist `x ↦ 2 ^ (x ^ 2)`, every object has dimension `1`.  A circle of
degree `1` round no strand has that dimension as its value, so it carries no full twist, and round
an upward strand of degree `1` it has the value `4` when it runs counterclockwise and `13 = 4⁻¹`
when it runs clockwise: the double braiding, respectively its inverse.

## Main results

* `Export.scalar_eval_encirclingTangle_unit`: the value without strands.
* `Export.scalar_eval_encirclingTangle_strand`: the values round one strand, up or down.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

noncomputable section

namespace Export

/-- A circle round no strand has the dimension `1` as its value. -/
theorem scalar_eval_encirclingTangle_unit (o : Bool) :
    scalar (RibbonDiagramB.eval octalTwist
      (encirclingTangle o (octalObject 1) FreeMonoidalCategory.unit)) = 1 := by
  cases o <;> decide

/-- Round an upward strand a counterclockwise circle is the double braiding and a clockwise one
its inverse, and round a downward strand the other way. -/
theorem scalar_eval_encirclingTangle_strand (o up : Bool) :
    scalar (RibbonDiagramB.eval octalTwist
      (encirclingTangle o (octalObject 1) (FreeMonoidalCategory.of (octalObject 1, up)))) =
      if o = up then 4 else 13 := by
  cases o <;> cases up <;> decide

end Export

end
