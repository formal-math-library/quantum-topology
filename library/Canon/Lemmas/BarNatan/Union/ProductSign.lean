/-
The signs of the product on the complexes of a union of two records.
-/
import Canon.BarNatan.LinkCode
import Canon.Diagram.Resolve
import Canon.Lemmas.BarNatan.Union.Symmetry

/-!
# The signs of the product of a union

The product of the state `s` of the first record and the state `t` of the second, in degree
`q = |t| - n₋`, is the state of the union with the sign `(-1) ^ (n₋ q)` times the sign that brings
the product order of the crossings to the numbering of the union, normalised to one at the
oriented states.  These signs carry the differential of the union to the Leibniz rule.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Union.productSign`;
* `BarNatan.OrientedTangleDiagram.Union.productSign_mul_cubeSign_left`, `_right`.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram.Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)

/-- The sign of the union at the oriented states. -/
def orientedSign : ℤ :=
  u.stateSign (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2)

/-- The sign of the product of two states. -/
def productSign (s : X.State) (t : Y.State) : ℤ :=
  (((X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative)).negOnePow : ℤ) *
    u.stateSign s t * u.orientedSign

theorem orientedSign_mul_self : u.orientedSign * u.orientedSign = 1 :=
  u.stateSign_mul_self _ _

/-- The sign of the product is a unit. -/
theorem productSign_mul_self (s : X.State) (t : Y.State) :
    u.productSign s t * u.productSign s t = 1 := by
  rw [productSign, mul_mul_mul_comm, mul_mul_mul_comm (_ : ℤ) (u.stateSign s t),
    u.stateSign_mul_self, u.orientedSign_mul_self, ← Units.val_mul, Int.units_mul_self]
  simp

/-- Along an edge of the first record. -/
theorem productSign_mul_cubeSign_left {s s' : X.State} (t : Y.State) (h : IsCubeEdge s s') :
    u.productSign s t * cubeSign Fin.instLinearOrder (u.state s t) (u.state s' t) =
      cubeSign Fin.instLinearOrder s s' * u.productSign s' t := by
  simp only [productSign]
  linear_combination ((((X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative)).negOnePow : ℤ) *
    u.orientedSign) * u.stateSign_mul_cubeSign_left t h

/-- Along an edge of the second record, at a state of the first in degree `p`. -/
theorem productSign_mul_cubeSign_right (s : X.State) {t t' : Y.State} (h : IsCubeEdge t t')
    (p : ℤ) (hp : (cubeHeight s : ℤ) = p + X.numNegative) :
    u.productSign s t * cubeSign Fin.instLinearOrder (u.state s t) (u.state s t') =
      (p.negOnePow : ℤ) * (cubeSign Fin.instLinearOrder t t' * u.productSign s t') := by
  have e : ((-1 : ℤ) ^ cubeHeight s) = (p.negOnePow : ℤ) *
      ((X.numNegative : ℤ).negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add, ← hp, Int.coe_negOnePow_natCast]
  have eh : (X.numNegative : ℤ) * ((cubeHeight t' : ℤ) - Y.numNegative) =
      (X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative) + X.numNegative := by
    rw [h.2]
    push_cast
    ring
  simp only [productSign, eh, Int.negOnePow_add, Units.val_mul]
  linear_combination ((((X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative)).negOnePow : ℤ) *
    u.orientedSign) * (u.stateSign_mul_cubeSign_right s h) +
    ((((X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative)).negOnePow : ℤ) *
    u.orientedSign * u.stateSign s t' * cubeSign Fin.instLinearOrder t t') * e

end BarNatan.OrientedTangleDiagram.Union
