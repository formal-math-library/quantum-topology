import Canon.Lemmas.Bicategory.ActionDeloopAdjoint
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Units for planar pivotal structures on two models

The two models are the signs acting on the integers, `ActionDeloop.signMonoidal`, and the
delooping of the skeletal category of `ℤ/4`-graded complex lines, which has one object.

## Main definitions

* `ActionDeloop.twoPow`, `ActionDeloop.twistPow`: the units `2 ^ a` and `2 ^ (x * a)` of an
  integer `a` at a sign `x`.
* `ActionDeloop.fourPow`: the character `g ↦ i ^ g` of `ℤ/4`.
* `ActionDeloop.fourData`: the tensor data of `ℤ/4`-graded complex lines on one object, braided
  by the bicharacter `i ^ (g * h)`.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

/-- The unit `2 ^ a` of an integer `a`, as a non-zero rational number. -/
def twoPow (a : ℤ) : ℚˣ :=
  Units.mk0 (2 : ℚ) (by norm_num) ^ a

/-- The units `2 ^ a` are multiplicative. -/
theorem twoPow_add (a b : ℤ) : twoPow (a + b) = twoPow a * twoPow b :=
  zpow_add _ _ _

/-- The unit `2 ^ (x * a)` of an integer `a` at a sign `x`. -/
def twistPow (x : ℤˣ) (a : ℤ) : ℚˣ :=
  twoPow ((x : ℤ) * a)

/-- The units `2 ^ (x * a)` are multiplicative in `a`. -/
theorem twistPow_add (x : ℤˣ) (a b : ℤ) : twistPow x (a + b) = twistPow x a * twistPow x b := by
  rw [twistPow, mul_add, twoPow_add]
  rfl

/-- The units `2 ^ (x * a)` are invariant when a sign acts on the object and on the integer. -/
theorem twistPow_units_mul (u x : ℤˣ) (a : ℤ) : twistPow (u * x) ((u : ℤ) * a) = twistPow x a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [twistPow]

/-- The imaginary unit, as a non-zero complex number. -/
noncomputable def iUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- The fourth power of the imaginary unit is `1`. -/
theorem iUnit_pow_four : iUnit ^ 4 = 1 :=
  Units.ext (by simp [iUnit])

/-- The character `g ↦ i ^ g` of `ℤ/4`. -/
noncomputable def fourPow (g : ZMod 4) : ℂˣ :=
  iUnit ^ g.val

/-- The character `g ↦ i ^ g` is multiplicative. -/
theorem fourPow_add (g h : ZMod 4) : fourPow (g + h) = fourPow g * fourPow h := by
  rw [fourPow, fourPow, fourPow, ZMod.val_add, ← pow_eq_pow_mod _ iUnit_pow_four, pow_add]

/-- The tensor data of `ℤ/4`-graded complex lines: one object, acting trivially, and the
interchange `i ^ (g * h)` of two 1-morphisms `g` and `h`. -/
noncomputable def fourData : TensorData PUnit (ZMod 4) ℂ where
  act _ := AddMonoidHom.id (ZMod 4)
  act_one _ := rfl
  act_mul _ _ _ := rfl
  twist _ := MonoidHom.id ℂ
  twist_one _ := rfl
  twist_mul _ _ _ := rfl
  c g h := fourPow (g * h)
  c_add_left g g' h := by rw [add_mul, fourPow_add]
  c_add_right g h h' := by rw [mul_add, fourPow_add]
  c_act_left _ _ _ := rfl
  c_act_right _ _ _ := rfl
  twist_c _ _ _ := rfl

end ActionDeloop
