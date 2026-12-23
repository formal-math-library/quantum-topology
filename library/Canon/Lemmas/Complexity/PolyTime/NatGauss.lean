import Canon.Lemmas.Complexity.PolyTime.Nat
import Mathlib.Data.Complex.Basic

/-!
# Gaussian integers in polynomial time

A Gaussian integer is written with four natural numbers `(a, b, c, d)`, which stand for
`(a - c) + (b - d) i` (`Complexity.NatGauss`). The sum, the product, the opposite, the conjugate
and the fixed powers of Gaussian integers written in this way, and the test of the sign of
their real part, are computed in polynomial time (`Complexity.PolyTime`).

## Main declarations

* `Complexity.NatGauss`, `Complexity.NatGauss.val`: the quadruples and the complex numbers they
  stand for.
* `Complexity.NatGauss.add`, `Complexity.NatGauss.mul`, `Complexity.NatGauss.neg`,
  `Complexity.NatGauss.conj`, `Complexity.NatGauss.pow`: the operations, with their values
  `Complexity.NatGauss.val_add`, `Complexity.NatGauss.val_mul` and so on.
* `Complexity.PolyTime.natGaussAdd`, `Complexity.PolyTime.natGaussMul`,
  `Complexity.PolyTime.natGaussPow`, `Complexity.PolyTime.natGaussReNeg`: the operations are
  computed in polynomial time.
-/

namespace Complexity

open PCode

variable {α : Type} [PCode α]

/-- Four natural numbers `(a, b, c, d)` that stand for the Gaussian integer
`(a - c) + (b - d) i`. -/
abbrev NatGauss : Type :=
  ℕ × ℕ × ℕ × ℕ

namespace NatGauss

/-- The complex number `(a - c) + (b - d) i` that the four numbers `(a, b, c, d)` stand for. -/
def val (z : NatGauss) : ℂ :=
  ⟨(z.1 : ℝ) - z.2.2.1, (z.2.1 : ℝ) - z.2.2.2⟩

/-- The sum of two Gaussian integers written with four natural numbers. -/
def add (z w : NatGauss) : NatGauss :=
  (z.1 + w.1, z.2.1 + w.2.1, z.2.2.1 + w.2.2.1, z.2.2.2 + w.2.2.2)

/-- The product of two Gaussian integers written with four natural numbers. -/
def mul (z w : NatGauss) : NatGauss :=
  (z.1 * w.1 + z.2.2.1 * w.2.2.1 + z.2.1 * w.2.2.2 + z.2.2.2 * w.2.1,
    z.1 * w.2.1 + z.2.2.1 * w.2.2.2 + z.2.1 * w.1 + z.2.2.2 * w.2.2.1,
    z.1 * w.2.2.1 + z.2.2.1 * w.1 + z.2.1 * w.2.1 + z.2.2.2 * w.2.2.2,
    z.1 * w.2.2.2 + z.2.2.1 * w.2.1 + z.2.1 * w.2.2.1 + z.2.2.2 * w.1)

/-- The opposite of a Gaussian integer written with four natural numbers. -/
def neg (z : NatGauss) : NatGauss :=
  (z.2.2.1, z.2.2.2, z.1, z.2.1)

/-- The conjugate of a Gaussian integer written with four natural numbers. -/
def conj (z : NatGauss) : NatGauss :=
  (z.1, z.2.2.2, z.2.2.1, z.2.1)

/-- A natural number as a Gaussian integer written with four natural numbers. -/
def ofNat (n : ℕ) : NatGauss :=
  (n, 0, 0, 0)

/-- The imaginary unit written with four natural numbers. -/
def unitI : NatGauss :=
  (0, 1, 0, 0)

/-- The power, with a natural exponent, of a Gaussian integer written with four natural
numbers. -/
def pow (z : NatGauss) (k : ℕ) : NatGauss :=
  (mul z)^[k] (ofNat 1)

/-- Whether the real part of a Gaussian integer written with four natural numbers is
negative. -/
def reNeg (z : NatGauss) : Bool :=
  decide (z.1 < z.2.2.1)

/-- The real part of the value. -/
theorem re_val (z : NatGauss) : z.val.re = (z.1 : ℝ) - z.2.2.1 :=
  rfl

/-- The imaginary part of the value. -/
theorem im_val (z : NatGauss) : z.val.im = (z.2.1 : ℝ) - z.2.2.2 :=
  rfl

/-- The value of a sum. -/
theorem val_add (z w : NatGauss) : (z.add w).val = z.val + w.val := by
  apply Complex.ext <;> simp [val, add] <;> ring

/-- The value of a product. -/
theorem val_mul (z w : NatGauss) : (z.mul w).val = z.val * w.val := by
  apply Complex.ext <;> simp [val, mul] <;> ring

/-- The value of the opposite. -/
theorem val_neg (z : NatGauss) : z.neg.val = -z.val := by
  apply Complex.ext <;> simp [val, neg]

/-- The value of the conjugate. -/
theorem val_conj (z : NatGauss) : z.conj.val = (starRingEnd ℂ) z.val := by
  apply Complex.ext <;> simp [val, conj]

/-- The value of a natural number. -/
theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  apply Complex.ext <;> simp [val, ofNat]

/-- The value of the imaginary unit. -/
theorem val_unitI : unitI.val = Complex.I := by
  apply Complex.ext <;> simp [val, unitI]

/-- The power with exponent zero is one. -/
theorem pow_zero (z : NatGauss) : z.pow 0 = ofNat 1 :=
  rfl

/-- The power with the next exponent. -/
theorem pow_succ (z : NatGauss) (k : ℕ) : z.pow (k + 1) = z.mul (z.pow k) :=
  Function.iterate_succ_apply' _ _ _

/-- The value of a power. -/
theorem val_pow (z : NatGauss) (k : ℕ) : (z.pow k).val = z.val ^ k := by
  induction k with
  | zero => rw [pow_zero, val_ofNat, Nat.cast_one, _root_.pow_zero]
  | succ k ih => rw [pow_succ, val_mul, ih, _root_.pow_succ, mul_comm]

/-- The test of the sign of the real part. -/
theorem reNeg_eq_true_iff (z : NatGauss) : z.reNeg = true ↔ z.val.re < 0 := by
  rw [reNeg, decide_eq_true_iff, re_val, sub_neg, Nat.cast_lt]

end NatGauss

section Gaussian

/-- The sum of two Gaussian integers written with four natural numbers is computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.natGaussAdd {f g : α → NatGauss} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).add (g a) := by
  unfold NatGauss.add
  fun_prop

/-- The product of two Gaussian integers written with four natural numbers is computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussMul {f g : α → NatGauss} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).mul (g a) := by
  unfold NatGauss.mul
  fun_prop

/-- The opposite of a Gaussian integer written with four natural numbers is computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussNeg {f : α → NatGauss} (hf : PolyTime f) :
    PolyTime fun a => (f a).neg := by
  unfold NatGauss.neg
  fun_prop

/-- The conjugate of a Gaussian integer written with four natural numbers is computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussConj {f : α → NatGauss} (hf : PolyTime f) :
    PolyTime fun a => (f a).conj := by
  unfold NatGauss.conj
  fun_prop

/-- A natural number as a Gaussian integer is computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussOfNat {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => NatGauss.ofNat (f a) := by
  unfold NatGauss.ofNat
  fun_prop

/-- A fixed power of a Gaussian integer written with four natural numbers is computed in
polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussPow {f : α → NatGauss} (hf : PolyTime f) (k : ℕ) :
    PolyTime fun a => (f a).pow k := by
  induction k with
  | zero => exact polyTime_const _
  | succ k ih => exact (hf.natGaussMul ih).congr fun a => (NatGauss.pow_succ _ _).symm

/-- The sign test of the real part of a Gaussian integer written with four natural numbers is
computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natGaussReNeg {f : α → NatGauss} (hf : PolyTime f) :
    PolyTime fun a => (f a).reNeg := by
  unfold NatGauss.reNeg
  fun_prop

end Gaussian

end Complexity
