import Canon.Algebra.TwistedTensorSquare
import Canon.KLR.TensorProductGrading
import Canon.Lemmas.KLR.WeightGrading
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The twisted tensor square of the Grothendieck ring of the KLR algebras

For a Cartan datum `(I, ·)` and a choice `Q` of parameter polynomials of the datum,
the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the Khovanov–Lauda–Rouquier algebras is graded
by `ℕ[I]`. Its tensor square over `ℤ[q, q⁻¹]` carries the product twisted by the form of the
datum, which makes `[Res]` a homomorphism of algebras.

## Main definitions

* `KLRAlgebra.K0.tensorSquare C Q`: the algebra `K₀(R) ⊗ K₀(R)` over `ℤ[q, q⁻¹]` with the
  twisted product;
* `KLRAlgebra.K0.tensorSquareOf C Q`: the linear equivalence to it from the tensor product.
-/

universe u v

open scoped TensorProduct DirectSum

open LaurentPolynomial

namespace KLRAlgebra.K0

variable {I : Type u} [DecidableEq I] (C : QuantumGroup.CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLR.IsParameterPolynomials C Q)]

/-- The pairing `ν · ν'` on `ℕ[I]`: the biadditive extension of the pairing `i · j` of the
Cartan datum on the simple roots. -/
noncomputable def weightPairing : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
    (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (C.pairing i j))

attribute [local instance] KLRAlgebra.K0.gradedAlgebra

/-- The twisted tensor square of `K₀(R)`, for a Cartan datum `(I, ·)` and the family of
Khovanov–Lauda–Rouquier algebras `R(ν)` of the datum over a field, given by a choice `Q` of
parameter polynomials of the datum: the algebra on the tensor product `K₀(R) ⊗ K₀(R)` over `ℤ[q, q⁻¹]`, with `q`
acting by the shift of the grading, whose product is bilinear with

`(x₁ ⊗ x₂) (x₁' ⊗ x₂') = q ^ (-(ν · ν')) • (x₁ x₁') ⊗ (x₂ x₂')`

for `x₂` in `K₀(R(ν))` and `x₁'` in `K₀(R(ν'))`, the products in `K₀(R)` being induced by
induction, and whose unit is `1 ⊗ 1`.

See more: khovanov-lauda-i p.36
See more: khovanov-lauda-i p.37
See more: khovanov-lauda-i p.36
Convention: the KLR algebras of the datum are formed with any choice of parameter polynomials `Q` of the datum (`KLR.IsParameterPolynomials`); `ν` runs over the multisets of vertices, which are the elements of `ℕ[I]`. -/
noncomputable def tensorSquare : AlgCat (LaurentPolynomial ℤ) :=
  AlgCat.of (LaurentPolynomial ℤ)
    (TwistedBialgebra.TensorSquare (isUnit_T 1).unit (weightPairing C)
      fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
        (fun ν => K₀ C.pairing Q ν) (Finsupp.toMultiset ν)))

/-- The element of the twisted tensor square that an element of `K₀(R) ⊗ K₀(R)` is, as a linear
equivalence. -/
noncomputable def tensorSquareOf : ((⨁ ν, K₀ C.pairing Q ν) ⊗[ℤ[T;T⁻¹]] ⨁ ν, K₀ C.pairing Q ν)
    ≃ₗ[ℤ[T;T⁻¹]] tensorSquare C Q :=
  TwistedBialgebra.TensorSquare.of (isUnit_T 1).unit (weightPairing C)
    fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
      (fun ν => K₀ C.pairing Q ν) (Finsupp.toMultiset ν))

end KLRAlgebra.K0
