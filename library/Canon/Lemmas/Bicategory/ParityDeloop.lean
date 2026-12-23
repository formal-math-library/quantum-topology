import Canon.Lemmas.Bicategory.ActionDeloopFold
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.ZMod.Basic

/-!
# The delooping of the parity of integers

The tensor data on the integers, with trivial actions, whose 1-morphisms are the integers modulo
two and whose interchange 2-isomorphism of two 1-morphisms is `-1` when both are odd and `1`
otherwise.  The integers modulo two allow folds other than identities: the folds `i_n` and `e_n`
equal to the parity of `n` add up to `0` and are fixed by negation.

## Main definitions

* `ActionDeloop.paritySign`: the sign of a residue modulo two.
* `ActionDeloop.parityData`: the tensor data.
* `ActionDeloop.parityFold`: the parity of an integer, as a fold.
-/

namespace ActionDeloop

/-- The sign of a residue modulo two: `1` for `0` and `-1` for `1`. -/
def paritySign (a : ZMod 2) : ℚˣ :=
  if a = 0 then 1 else -1

/-- The sign of a sum is the product of the signs. -/
theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  fin_cases a <;> fin_cases b <;> simp [paritySign] <;> rfl

/-- The tensor data on the integers with trivial actions, 1-morphisms in the integers modulo two
and the interchange 2-isomorphism `(-1) ^ (a * b)` of `a` and `b`. -/
def parityData : TensorData (Multiplicative ℤ) (ZMod 2) ℚ where
  act _ := AddMonoidHom.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  twist _ := MonoidHom.id _
  twist_one _ := rfl
  twist_mul _ _ _ := rfl
  c a b := paritySign (a * b)
  c_add_left a a' b := by rw [add_mul, paritySign_add]
  c_add_right a b b' := by rw [mul_add, paritySign_add]
  c_act_left _ _ _ := rfl
  c_act_right _ _ _ := rfl
  twist_c _ _ _ := rfl

/-- The action on 1-morphisms in `parityData` is trivial. -/
@[simp]
theorem parityData_act (x : Multiplicative ℤ) (a : ZMod 2) : parityData.act x a = a :=
  rfl

/-- The action on 2-morphisms in `parityData` is trivial. -/
@[simp]
theorem parityData_twist (x : Multiplicative ℤ) (k : ℚ) : parityData.twist x k = k :=
  rfl

/-- The interchange 2-isomorphism in `parityData`. -/
@[simp]
theorem parityData_c (a b : ZMod 2) : parityData.c a b = paritySign (a * b) :=
  rfl

/-- The parity of an integer. -/
def parityFold (x : Multiplicative ℤ) : ZMod 2 :=
  (x.toAdd : ZMod 2)

/-- Twice the parity of an integer is `0`: the folds of an object add up to `0`. -/
theorem parityFold_add_self (x : Multiplicative ℤ) :
    parityData.act x (parityFold x) + parityFold x = 0 :=
  CharTwo.add_self_eq_zero _

/-- The parity of a product in `Multiplicative ℤ` is the sum of the parities. -/
@[simp]
theorem parityFold_mul (x y : Multiplicative ℤ) :
    parityFold (x * y) = parityFold x + parityFold y :=
  Int.cast_add x.toAdd y.toAdd

/-- The parity of the unit is `0`. -/
@[simp]
theorem parityFold_one : parityFold 1 = 0 :=
  Int.cast_zero

/-- An integer and its negative have the same parity. -/
@[simp]
theorem parityFold_inv (x : Multiplicative ℤ) : parityFold x⁻¹ = parityFold x := by
  rw [parityFold, toAdd_inv, Int.cast_neg]
  exact ZMod.neg_eq_self_mod_two _

/-- The sign of the parity of `n` is `(-1) ^ n`. -/
theorem paritySign_intCast (n : ℤ) :
    paritySign (n : ZMod 2) = Units.map (Int.castRingHom ℚ : ℤ →* ℚ) n.negOnePow := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : ((k + k : ℤ) : ZMod 2) = 0 := by rw [Int.cast_add, CharTwo.add_self_eq_zero]
    simp [h, paritySign, Int.negOnePow_even _ ⟨k, rfl⟩]
  · have h : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul,
        zero_add, Int.cast_one]
    simp [h, paritySign, Int.negOnePow_odd _ ⟨k, rfl⟩]

end ActionDeloop
