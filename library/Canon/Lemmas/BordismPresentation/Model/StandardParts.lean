/-
The pseudomonoid part of the standard values of the built data.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleInputExists
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells

/-!
# The circle pseudomonoid of the built data

An input of the circle gives a balanced pseudomonoid which is the circle and whose cells are the
values in the built data.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.exists_isCirclePseudomonoid`: the balanced
  pseudomonoid of the built data, given the four equations.
* `BordismPresentation.Model.exists_isCircleInput_pseudomonoid`: inputs of the circle with their
  balanced pseudomonoid exist.
-/

open CategoryTheory Bicategory BordismB
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Model

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- **The built data carry a balanced pseudomonoid which is the circle**, once its four equations
hold for them. -/
theorem exists_isCirclePseudomonoid
    (hpent : Pseudomonoid.PentagonLaw (BordismBicat 1).monoidal.pentagonator I.mul I.assoc)
    (htri : Pseudomonoid.TriangleLaw (BordismBicat 1).monoidal.twoUnitors I.mul I.unit I.assoc
      I.leftUnit I.rightUnit)
    (hhex : BalancedPseudomonoid.HexagonLaw (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid)
    (hhex' : BalancedPseudomonoid.HexagonLaw' (BordismBicat 1).symmetric.hexagonators I.mul I.assoc
      I.braid) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = I.data.obj ∧
        HEq P.mul I.data.mul ∧ HEq P.one I.data.unit ∧ HEq P.assoc I.data.assoc ∧
        HEq (P.leftUnit : _ ≅ (BordismBicat 1).monoidal.tensorUnit.lApp P.carrier)
          I.data.leftUnit ∧
        HEq P.rightUnit I.data.rightUnit ∧ HEq P.braid I.data.braid ∧
        HEq P.twist I.data.twist := by
  let P : BalancedPseudomonoid (BordismBicat 1) :=
    { carrier := circleObj, mul := I.mul, one := I.unit, assoc := I.assoc, leftUnit := I.leftUnit,
      rightUnit := I.rightUnit, pentagon := hpent, triangle := htri, braid := I.braid,
      twist := I.twist, hexagon := hhex, hexagon' := hhex', balance := hI.balanceLaw,
      twist_one := hI.twistUnit }
  exact ⟨P, BordismBicat.isCirclePseudomonoid_iff_isCircleCells.2 ⟨rfl, hI.circleCells⟩, rfl,
    HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end BuildInput.IsCircleInput

/-- **Inputs of the circle with their balanced pseudomonoid exist.** -/
theorem exists_isCircleInput_pseudomonoid :
    ∃ I : BuildInput, I.IsCircleInput ∧ ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = I.data.obj ∧
        HEq P.mul I.data.mul ∧ HEq P.one I.data.unit ∧ HEq P.assoc I.data.assoc ∧
        HEq (P.leftUnit : _ ≅ (BordismBicat 1).monoidal.tensorUnit.lApp P.carrier)
          I.data.leftUnit ∧
        HEq P.rightUnit I.data.rightUnit ∧ HEq P.braid I.data.braid ∧
        HEq P.twist I.data.twist := by
  obtain ⟨I, hI⟩ := exists_isCircleInput
  exact ⟨I, hI, hI.exists_isCirclePseudomonoid hI.pentagon hI.triangle hI.hexagon hI.hexagon'⟩

end BordismPresentation.Model
