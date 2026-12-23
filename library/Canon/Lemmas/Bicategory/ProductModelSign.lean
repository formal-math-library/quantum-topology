/-
A symmetric monoidal transformation of the model of integers with multiplied values whose
tensor constraint is a sign.
-/
import Canon.Lemmas.Bicategory.ProductModelCells
import Canon.Lemmas.Bicategory.ProductModelCocycle

/-!
# A sign as tensor constraint

`ProductModel.signTrans` is the symmetric monoidal transformation of the identity homomorphism
of `ProductModel.prodSym` on the identity transformation whose tensor constraint at `a`, `b`
has the value `(-1) ^ (a * b)` and whose unit constraint has the value `1`. The sign is a
normalised symmetric 2-cocycle on the integers, which is what the axioms ask of it. So the
unit constraint does not determine the tensor constraint.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ProductModel

/-- The sign `(-1) ^ (a * b)`. -/
def parity (a b : ℤ) : ℤ := if Even (a * b) then 1 else -1

/-- The sign squares to `1`. -/
theorem parity_mul_self (a b : ℤ) : parity a b * parity a b = 1 := by
  unfold parity; split_ifs <;> norm_num

/-- The sign is a 2-cocycle. -/
theorem parity_cocycle (a b c : ℤ) :
    parity a b * parity (a + b) c = parity b c * parity a (b + c) := by
  by_cases ha : Even a <;> by_cases hb : Even b <;> by_cases hc : Even c <;>
    simp [parity, Int.even_mul, Int.even_add, ha, hb, hc]

/-- The sign is symmetric. -/
theorem parity_comm (a b : ℤ) : parity a b = parity b a := by
  rw [parity, parity, mul_comm]

/-- The sign is `1` when the left argument is `0`. -/
theorem parity_zero_left (a : ℤ) : parity 0 a = 1 := by simp [parity]

/-- The sign is `1` when the right argument is `0`. -/
theorem parity_zero_right (a : ℤ) : parity a 0 = 1 := by simp [parity]

/-- The monoidal transformation data on the identity transformation with the sign as tensor
constraint. -/
def signData : MonoidalTransformationData idHom.toMonoidalHomomorphismData
    idHom.toMonoidalHomomorphismData :=
  cochainData parity parity_mul_self

/-- The sign data satisfy (MBTA1)–(MBTA3): (MBTA1) is the cocycle identity of the sign, and
(MBTA2), (MBTA3) are its normalisation. -/
theorem isMonoidalTransformation_signData : signData.IsMonoidalTransformation :=
  (isMonoidalTransformation_cochainData_iff parity parity_mul_self).2
    ⟨parity_cocycle, parity_zero_left, parity_zero_right⟩

/-- The symmetric monoidal transformation of the identity homomorphism of the model with the
sign as tensor constraint and unit constraint of value `1`. -/
def signTrans : SymmetricMonoidalTransformation idHom idHom where
  __ := signData
  bta1 := fun A B => hom₂_ext (by
    show 1 * (1 * (parity A.n B.n * (1 * 1))) =
      1 * (1 * (1 * (parity B.n A.n * (1 * (1 * 1)))))
    simp [parity_comm A.n B.n])
  mbta1 := isMonoidalTransformation_signData.mbta1
  mbta2 := isMonoidalTransformation_signData.mbta2
  mbta3 := isMonoidalTransformation_signData.mbta3

end CategoryTheory.Bicategory.ProductModel
