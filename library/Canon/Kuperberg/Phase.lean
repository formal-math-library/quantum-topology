/-
The phase elements, the twisted integrals and the tilt of a finite-dimensional Hopf algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.LarsonSweedler

/-!
# Phase elements, twisted integrals and the tilt of a Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with coproduct `Δ`, counit `ε` and
antipode `S`. Let `μ` be a right integral on `H` and `e` a right integral in `H` (a right
co-integral in Kuperberg's words), normalised by `μ e = 1`. Such a pair exists, and every other
one is `(c • μ, c⁻¹ • e)` for a non-zero scalar `c`. Kuperberg attaches to the pair:

* the *phase element* `a = (id ⊗ μ) (Δ e)` of `H` and the *dual phase element* `α`, the linear
  form with `α x = μ (x * e)`; both are group-like, and `q = α a`;
* for every integer `m` a *twisted integral* `x ↦ μ (x * a ^ m)` on `H` and a *twisted
  co-integral* `(id ⊗ α ^ m) (Δ e)` in `H`, where `α ^ m` is a power for the convolution product
  of linear forms; for `m = 0` these are `μ` and `e`, for `m = 1` a left integral on `H` and a
  left integral in `H`;
* the *tilt* `T = S⁻² ∘ Ad*_α`, where `Ad*_α x = ∑ α(x₁) x₂ α⁻¹(x₃)`; it is the identity exactly
  when `H` is balanced, that is, when `S²` is conjugation by `a`.

The phase elements and the tilt do not depend on the pair; the twisted integrals and
co-integrals are multiplied by `c` and by `c⁻¹`.

## Main definitions

* `Kuperberg.IntegralPair k H`: the pairs of a right integral on `H` and a right integral in
  `H`, normalised.
* `Kuperberg.phaseElement P`, `Kuperberg.dualPhase P`.
* `Kuperberg.twistedIntegral P m`, `Kuperberg.twistedCointegral P m`.
* `Kuperberg.antipodeEquiv k H`: the antipode as a linear automorphism.
* `Kuperberg.tilt P`, `Kuperberg.tiltPow P t`.
-/

open Coalgebra HopfAlgebra WithConv

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- The type of the *normalised pairs of right integrals* of a Hopf algebra `H` over `k`: the
pairs `(μ, e)` of a right integral `μ` on `H` and a right integral `e` in `H`, which Kuperberg
calls a right co-integral, with `μ e = 1`. These are Kuperberg's `μ_R` and `e_R`. -/
def IntegralPair : Type _ :=
  {p : (H →ₗ[k] k) × H //
    Hopf.IsRightIntegralOn k p.1 ∧ Hopf.IsRightIntegral k p.2 ∧ p.1 p.2 = 1}

/-- The right integral `μ` on the Hopf algebra of a normalised pair `(μ, e)`. -/
def IntegralPair.integral (P : IntegralPair k H) : H →ₗ[k] k := P.1.1

/-- The right integral `e` in the Hopf algebra of a normalised pair `(μ, e)`. -/
def IntegralPair.cointegral (P : IntegralPair k H) : H := P.1.2

/-- Kuperberg's *phase element* `a = (id ⊗ μ) (Δ e)` of a Hopf algebra `H` with a right integral
`μ` on `H` and a right integral `e` in `H` such that `μ e = 1`; in Sweedler notation
`a = ∑ e₁ μ(e₂)`. It is group-like.

See more: kuperberg-noninvolutory-hopf p.24
Convention: the integral is applied to the second factor of the coproduct; applied to the first it would give the unit. -/
noncomputable def phaseElement (P : IntegralPair k H) : H :=
  TensorProduct.rid k H (P.integral.lTensor H (comul P.cointegral))

/-- Kuperberg's *dual phase element* `α` of a Hopf algebra `H` with a right integral `μ` on `H`
and a right integral `e` in `H` such that `μ e = 1`: the linear form `α x = μ (x * e)`. Then
`x * e = α x • e` for all `x`, and `α` is an algebra homomorphism, that is, a group-like element
of the dual Hopf algebra.

See more: kuperberg-noninvolutory-hopf p.24
See more: kuperberg-noninvolutory-hopf p.29 -/
noncomputable def dualPhase (P : IntegralPair k H) : H →ₗ[k] k :=
  P.integral ∘ₗ LinearMap.mulRight k P.cointegral

/-- The integer powers of the phase element `a`: `a ^ m` for `m ≥ 0` and `(S a) ^ (-m)` for
`m < 0`; the antipode `S a` of the group-like element `a` is its inverse. -/
noncomputable def phaseElementPow (P : IntegralPair k H) (m : ℤ) : H :=
  if 0 ≤ m then phaseElement P ^ m.toNat else antipode k (phaseElement P) ^ (-m).toNat

/-- The integer powers of the dual phase element `α` for the convolution product of linear
forms, `(f * g) x = ∑ f(x₁) g(x₂)`: the `m`-fold product of `α` for `m ≥ 0` and the
`(-m)`-fold product of `α ∘ S` for `m < 0`; the form `α ∘ S` is the inverse of the algebra
homomorphism `α` for convolution. -/
noncomputable def dualPhasePow (P : IntegralPair k H) (m : ℤ) : H →ₗ[k] k :=
  if 0 ≤ m then (toConv (dualPhase P) ^ m.toNat).ofConv
  else (toConv (dualPhase P ∘ₗ antipode k) ^ (-m).toNat).ofConv

/-- Kuperberg's *twisted integrals* on a Hopf algebra `H` with a right integral `μ` on `H` and a
right integral `e` in `H` such that `μ e = 1`: for an integer `m`, the linear form
`x ↦ μ (x * a ^ m)`, where `a` is the phase element. In the source this form is written
`μ_{m - 1/2}`.

For `m = 0` it is `μ` itself, the source's `μ_R = μ_{-1/2}`; for `m = 1` it is the source's
left integral `μ_L = μ_{1/2}`.

See more: kuperberg-noninvolutory-hopf p.27
See more: kuperberg-noninvolutory-hopf p.24
Convention: indexed by the integer m, the source's half-integer index plus 1/2; the power of the phase element multiplies on the right, which is the side that makes the form of index 1 take the value 1 at e. -/
noncomputable def twistedIntegral (P : IntegralPair k H) (m : ℤ) : H →ₗ[k] k :=
  P.integral ∘ₗ LinearMap.mulRight k (phaseElementPow P m)

/-- Kuperberg's *twisted co-integrals* in a Hopf algebra `H` with a right integral `μ` on `H` and
a right integral `e` in `H` such that `μ e = 1`: for an integer `m`, the element
`(id ⊗ α ^ m) (Δ e)`, in Sweedler notation `∑ e₁ α^m(e₂)`, where `α` is the dual phase element
and the power is a convolution power. In the source this element is written `e_{m - 1/2}`.

For `m = 0` it is `e` itself, the source's `e_R = e_{-1/2}`; for `m = 1` it is the source's left
co-integral `e_L = e_{1/2}`.

See more: kuperberg-noninvolutory-hopf p.27
See more: kuperberg-noninvolutory-hopf p.24
Convention: indexed by the integer m, the source's half-integer index plus 1/2; the power of the dual phase element is applied to the second factor of the coproduct, which is the side that makes μ take the value 1 at the element of index 1. -/
noncomputable def twistedCointegral (P : IntegralPair k H) (m : ℤ) : H :=
  TensorProduct.rid k H ((dualPhasePow P m).lTensor H (comul P.cointegral))

/-- The map `x ↦ ∑ f(x₁) x₂ g(x₃)` of a Hopf algebra attached to two linear forms `f` and `g`.
For an algebra homomorphism `f` and its convolution inverse `g = f ∘ S` this is the coadjoint
action `Ad*_f` of the group-like element `f` of the dual. -/
noncomputable def coadjoint (f g : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.lid k H ∘ₗ f.rTensor H ∘ₗ comul) ∘ₗ
    (TensorProduct.rid k H ∘ₗ g.lTensor H ∘ₗ comul)

variable [Module.Finite k H]

variable (k H) in
/-- The antipode of a finite-dimensional Hopf algebra over a field as a linear automorphism; it
is bijective by the theorem of Larson and Sweedler. Its integer powers `S ^ n` are taken in the
group of linear automorphisms. -/
noncomputable def antipodeEquiv : H ≃ₗ[k] H :=
  LinearEquiv.ofBijective (antipode k) (Hopf.antipode_bijective k H)

/-- Kuperberg's *tilt* of a finite-dimensional Hopf algebra `H` with a right integral `μ` on `H`
and a right integral `e` in `H` such that `μ e = 1`: the linear map `T = S⁻² ∘ Ad*_α`, where `S`
is the antipode, `α` the dual phase element, and `Ad*_α x = ∑ α(x₁) x₂ α(S x₃)`. It is an
automorphism of the Hopf algebra which fixes the integrals, and it is the identity exactly when
`H` is balanced.

See more: kuperberg-noninvolutory-hopf p.28 -/
noncomputable def tilt (P : IntegralPair k H) : H →ₗ[k] H :=
  ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ
    coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)

/-- The map `S² ∘ Ad*_{α⁻¹}`, with `Ad*_{α⁻¹} x = ∑ α(S x₁) x₂ α(x₃)`: the inverse of the
tilt. -/
noncomputable def tiltInv (P : IntegralPair k H) : H →ₗ[k] H :=
  (antipode k ∘ₗ antipode k) ∘ₗ coadjoint (dualPhase P ∘ₗ antipode k) (dualPhase P)

/-- The integer powers of the tilt: the `t`-fold composite of `T` for `t ≥ 0` and the
`(-t)`-fold composite of `S² ∘ Ad*_{α⁻¹}` for `t < 0`. -/
noncomputable def tiltPow (P : IntegralPair k H) (t : ℤ) : H →ₗ[k] H :=
  if 0 ≤ t then tilt P ^ t.toNat else tiltInv P ^ (-t).toNat

end Kuperberg
