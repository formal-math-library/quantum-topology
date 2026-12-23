import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Prime

/-!
# Families of polynomials of unit content

A family of polynomials has unit content when no prime ideal contains all coefficients.

## Main definitions

* `MvPolynomial.HasUnitContent`.
-/

universe u v w

namespace MvPolynomial

variable {R : Type u} [CommRing R]

/-- A family of polynomials has unit content when no prime ideal contains all coefficients. -/
def HasUnitContent {σ : Type v} {ι : Type w} (b : ι → MvPolynomial σ R) : Prop :=
  ∀ 𝔭 : Ideal R, 𝔭.IsPrime → ∃ i m, coeff m (b i) ∉ 𝔭

end MvPolynomial
