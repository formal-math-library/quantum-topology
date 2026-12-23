/-
Nonsingular hermitian pairings of modules over the integral Laurent polynomials with values in
the rational functions modulo the Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Hermitian linking forms over the integral Laurent polynomials

Let `Λ = ℤ[T;T⁻¹]`, with the involution `T ↦ T⁻¹`, and let `Q` be its fraction field, the field
of rational functions in one variable over `ℚ`.  A hermitian linking form on a `Λ`-module `A` is
an abstract pairing with values in `Q ⧸ Λ` of the kind of the Blanchfield pairings of knots:
linear in the first variable, hermitian for the involution, and nonsingular, so that it identifies
`A` with the module of conjugate-linear maps from `A` to `Q ⧸ Λ`.

## Main definitions

* `Alexander.conjugation`: the involution of `Λ`, extended to `Q`.
* `Alexander.BlanchfieldTarget`: the `Λ`-module `Q ⧸ Λ` in which linking forms take their values.
* `Alexander.IsHermitianLinkingForm β`: the pairing `β` is hermitian and nonsingular.
-/

open scoped LaurentPolynomial

namespace Alexander

/-- The involution of `Λ = ℤ[T;T⁻¹]` that sends `T` to `T⁻¹`, on the field of fractions `Q` of `Λ`:
the ring automorphism of the rational functions in `T` that extends it.

See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: integral coefficients with trivial involution; the same map gives the conjugation of the values in `Q ⧸ Λ`. -/
noncomputable def conjugation : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] :=
  (IsFractionRing.ringEquivOfRingEquiv
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv).toRingHom

/-- The `Λ`-module `Q ⧸ Λ` of rational functions in `T` modulo the Laurent polynomials with integer
coefficients, in which linking pairings of Alexander modules take their values.

See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: `Q` is the field of fractions of `Λ = ℤ[T, T⁻¹]`, that is `ℚ(T)`, and `Λ` is its image in it. -/
abbrev BlanchfieldTarget : Type :=
  FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))

/-- The pairing `β : A × A → Q ⧸ Λ` on a module `A` over `Λ = ℤ[T;T⁻¹]`, with values in the
quotient of the field of fractions `Q` of `Λ` by the Laurent polynomials and `Λ`-linear in the
first argument, is a *hermitian linking form*, also called a nonsingular hermitian pairing of
Blanchfield type: `β b a` is the conjugate of `β a b`, conjugation being induced by `T ↦ T⁻¹`;
and `a ↦ β a` is a bijection from `A` onto the conjugate-linear maps `A → Q ⧸ Λ`, the additive
maps `f` with `f (r • b) = r̄ • f b`.  It is any abstract form with these properties; no knot is
part of it.

See more: borodzik-zarzycki-real-seifert-forms p.11
See more: borodzik-zarzycki-real-seifert-forms p.10
See more: friedl-powell-calculation-blanchfield-pairings p.5
Convention: an abstract linking form over `ℤ[T, T⁻¹]`, `T ↦ T⁻¹`; nonsingular (non-degenerate) means that the adjoint is an isomorphism onto the conjugate-linear maps to `Q ⧸ Λ`, over `ℤ` more than injective; linear in the first argument, so conjugate-linear in the second; torsion follows if finitely generated. -/
structure IsHermitianLinkingForm {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
    (β : A →ₗ[ℤ[T;T⁻¹]] A → BlanchfieldTarget) : Prop where
  /-- Exchanging the arguments conjugates the value. -/
  map_swap : ∀ a b (q : FractionRing ℤ[T;T⁻¹]), β a b = Submodule.Quotient.mk q →
    β b a = Submodule.Quotient.mk (conjugation q)
  /-- Different elements pair differently. -/
  injective : Function.Injective β
  /-- Every conjugate-linear map to `Q ⧸ Λ` is pairing with an element. -/
  surjective : ∀ f : A →ₛₗ[(LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom]
      BlanchfieldTarget,
    ∃ a, β a = ⇑f

end Alexander
