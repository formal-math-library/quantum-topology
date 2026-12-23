/-
Kashiwara's operators on the negative part of a quantum group.
-/
import Mathlib.Algebra.DirectSum.Module
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.LusztigAlgebra

/-!
# Kashiwara's operators on `U_q^-(𝔤)`

The negative part `U_q^-(𝔤)` of the quantum group of a Cartan datum `C` is taken in Lusztig's
form: it is the algebra `f = LusztigAlgebraB C` over `ℚ(q)`, with `f_i = θ_i`, and Kashiwara's
twisted derivation `e'_i` is `LusztigAlgebraB.der C i`.  For each index `i`, every element of `f`
is in exactly one way a finite sum `∑ n, θ_i^(n) u_n` with `e'_i (u_n) = 0`, where
`θ_i^(n) = θ_i^n / [n]_(q_i)!` and `q_i = q ^ d i`.  Kashiwara's operators move the terms of this
sum one step along their strings.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.stringShift C i d`: the shift by `d` along the `i`-strings.
* `QuantumGroup.LusztigAlgebraB.kashiwaraF C i`: the operator `f̃_i`, with
  `f̃_i (θ_i^(n) u) = θ_i^(n+1) u` for `e'_i (u) = 0`.
* `QuantumGroup.LusztigAlgebraB.kashiwaraE C i`: the operator `ẽ_i`, with
  `ẽ_i (θ_i^(n) u) = θ_i^(n-1) u` for `e'_i (u) = 0`, which is `0` when `n = 0`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Left multiplication by the divided power `θ_i^(m) = θ_i ^ m / [m]_(q_i)!` on `f`, for an
integer exponent `m`, where `q_i = q ^ d i`; it is zero when `m` is negative. -/
noncomputable def dividedTheta (i : I) (m : ℤ) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  if 0 ≤ m then
    (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m.toNat)⁻¹ •
      LinearMap.mulLeft (RatFunc ℚ) (theta C i) ^ m.toNat
  else 0

/-- The linear map `(u_n) ↦ ∑ n, θ_i^(n+d) u_n` from the direct sum of copies of the kernel of
`e'_i`, one for each `n ≥ 0`, to `f`.  For `d = 0` it is bijective: this is the string
decomposition of `f` along `θ_i`. -/
noncomputable def stringSum (i : I) (d : ℤ) :
    (DirectSum ℕ fun _ => LinearMap.ker (der C i)) →ₗ[RatFunc ℚ] LusztigAlgebraB C :=
  DirectSum.toModule (RatFunc ℚ) ℕ (LusztigAlgebraB C) fun n =>
    dividedTheta C i (n + d) ∘ₗ (LinearMap.ker (der C i)).subtype

/-- The shift by `d` along the `i`-strings of `f`: the operator sending `∑ n, θ_i^(n) u_n`, with
`e'_i (u_n) = 0`, to `∑ n, θ_i^(n+d) u_n`.  It is zero if the string decomposition is not
bijective. -/
noncomputable def stringShift (i : I) (d : ℤ) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) := by
  classical
  exact
    if h : Function.Bijective (stringSum C i 0) then
      stringSum C i d ∘ₗ (LinearEquiv.ofBijective (stringSum C i 0) h).symm.toLinearMap
    else 0

/-- Kashiwara's operator `f̃_i` on the negative part of the quantum group of a Cartan datum,
taken as Lusztig's algebra `f` with `f_i = θ_i` and `e'_i = LusztigAlgebraB.der C i`.  Write an
element `P` of `f` as the finite sum `P = ∑ n, θ_i^(n) P_n` with `e'_i (P_n) = 0`, where
`θ_i^(n) = θ_i^n / [n]_(q_i)!` and `q_i = q ^ d i`; then `f̃_i P = ∑ n, θ_i^(n+1) P_n`.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the negative part is Lusztig's algebra `f`; the value is `0` if the decomposition does not exist or is not unique, which never happens here. -/
noncomputable def kashiwaraF (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  stringShift C i 1

/-- Kashiwara's operator `ẽ_i` on the negative part of the quantum group of a Cartan datum,
taken as Lusztig's algebra `f` with `f_i = θ_i` and `e'_i = LusztigAlgebraB.der C i`.  Write an
element `P` of `f` as the finite sum `P = ∑ n, θ_i^(n) P_n` with `e'_i (P_n) = 0`, where
`θ_i^(n) = θ_i^n / [n]_(q_i)!` and `q_i = q ^ d i`; then `ẽ_i P = ∑ n, θ_i^(n-1) P_n`, the term
with `n = 0` being left out.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the negative part is Lusztig's algebra `f`; the value is `0` if the decomposition does not exist or is not unique, which never happens here. -/
noncomputable def kashiwaraE (i : I) : Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  stringShift C i (-1)

end LusztigAlgebraB

end QuantumGroup
