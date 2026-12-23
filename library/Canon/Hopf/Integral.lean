/-
Integrals in and on a bialgebra, unimodular bialgebras and involutory Hopf algebras, over
Mathlib's `Bialgebra` and `HopfAlgebra`.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Integrals of Hopf algebras

Let `A` be a bialgebra over a commutative (semi)ring `R`, with coproduct `Δ` and counit `ε`.

* `Hopf.IsLeftIntegral R Λ`, `Hopf.IsRightIntegral R Λ`: the element `Λ` of `A` satisfies
  `x * Λ = ε x • Λ`, respectively `Λ * x = ε x • Λ`, for all `x`. These are the integrals *in*
  `A`; some authors call them cointegrals.
* `Hopf.IsLeftIntegralOn R φ`, `Hopf.IsRightIntegralOn R φ`: the linear form `φ` on `A`
  satisfies `(id ⊗ φ) (Δ x) = φ x • 1`, respectively `(φ ⊗ id) (Δ x) = φ x • 1`, for all `x`.
  These are the integrals *on* `A`; when `A` is a projective module, they are the integrals in
  the dual algebra.
* `Hopf.IsUnimodular R A`: the left and the right integrals in `A` are the same elements.
* `Hopf.IsInvolutory R A`: the antipode of the Hopf algebra `A` squares to the identity.
-/

open Coalgebra

namespace Hopf

section Bialgebra

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- A *left integral in* a bialgebra `A` over `R` with counit `ε`: an element `Λ` of `A` with
`x * Λ = ε x • Λ` for every `x`. Zero is one. Kuperberg calls these left co-integrals.

See more: egno-tensor-categories p.144
See more: lyubashenko-invariants-mcg p.13
See more: kuperberg-noninvolutory-hopf p.20 -/
def IsLeftIntegral (Λ : A) : Prop :=
  ∀ x : A, x * Λ = counit (R := R) x • Λ

/-- A *right integral in* a bialgebra `A` over `R` with counit `ε`: an element `Λ` of `A` with
`Λ * x = ε x • Λ` for every `x`. Zero is one. Kuperberg calls these right co-integrals.

See more: egno-tensor-categories p.144
See more: kuperberg-noninvolutory-hopf p.20 -/
def IsRightIntegral (Λ : A) : Prop :=
  ∀ x : A, Λ * x = counit (R := R) x • Λ

/-- A *left integral on* a bialgebra `A` over `R` with coproduct `Δ`: a linear form `φ` on `A`
with `(id ⊗ φ) (Δ x) = φ x • 1` for every `x`; in Sweedler notation `∑ x₁ φ(x₂) = φ(x) 1`. When
`A` is a projective module, for instance over a field, this says that `φ` is a left integral in
the dual algebra, whose product is convolution: `ψ * φ = ψ 1 • φ` for every linear form `ψ`.
Zero is one.

See more: lyubashenko-invariants-mcg p.17
See more: habiro-bottom-tangles p.83
See more: kuperberg-noninvolutory-hopf p.20 -/
def IsLeftIntegralOn (φ : A →ₗ[R] R) : Prop :=
  ∀ x : A, TensorProduct.rid R A (φ.lTensor A (comul x)) = φ x • (1 : A)

/-- A *right integral on* a bialgebra `A` over `R` with coproduct `Δ`: a linear form `φ` on `A`
with `(φ ⊗ id) (Δ x) = φ x • 1` for every `x`; in Sweedler notation `∑ φ(x₁) x₂ = φ(x) 1`. When
`A` is a projective module, for instance over a field, this says that `φ` is a right integral in
the dual algebra, whose product is convolution: `φ * ψ = ψ 1 • φ` for every linear form `ψ`.
Zero is one.

See more: kuperberg-noninvolutory-hopf p.20
See more: habiro-bottom-tangles p.83 -/
def IsRightIntegralOn (φ : A →ₗ[R] R) : Prop :=
  ∀ x : A, TensorProduct.lid R A (φ.rTensor A (comul x)) = φ x • (1 : A)

variable (A) in
/-- A bialgebra `A` over `R` is *unimodular* when its left integrals and its right integrals
are the same elements of `A`.

See more: egno-tensor-categories p.145
See more: lyubashenko-invariants-mcg p.18 -/
def IsUnimodular : Prop :=
  ∀ Λ : A, IsLeftIntegral R Λ ↔ IsRightIntegral R Λ

end Bialgebra

section HopfAlgebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A Hopf algebra `A` over `R` with antipode `S` is *involutory* (or involutive) when
`S (S x) = x` for every `x`.

See more: muger-subfactors-categories-i p.54
See more: kuperberg-noninvolutory-hopf p.3
See more: barrett-westbury-pl-invariants p.24 -/
def IsInvolutory : Prop :=
  ∀ x : A, HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x

end HopfAlgebra

end Hopf
