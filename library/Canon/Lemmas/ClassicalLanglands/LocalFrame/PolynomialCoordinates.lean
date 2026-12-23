import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Coordinates of an algebra isomorphic to a polynomial ring

An isomorphism with a polynomial ring gives coordinates, the images of the variables.

## Main definitions

* `DerivedGeometry.CoordinateSystem.ofMvPolynomial`
-/

noncomputable section

namespace DerivedGeometry.CoordinateSystem

variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The coordinates given by an isomorphism with a polynomial ring. -/
def ofMvPolynomial (e : MvPolynomial σ k ≃ₐ[k] A) : CoordinateSystem k A σ :=
  letI : Algebra (MvPolynomial σ k) A := e.toAlgHom.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial σ k) A :=
    IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  haveI : IsLocalization (⊥ : Submonoid (MvPolynomial σ k)) A :=
    haveI := IsLocalization.self (R := MvPolynomial σ k) (M := ⊥) bot_le
    IsLocalization.isLocalization_of_algEquiv ⊥
      (AlgEquiv.ofBijective (Algebra.ofId (MvPolynomial σ k) A) e.bijective)
  localization ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis k σ, fun i => by simp⟩ ⊥ A

theorem ofMvPolynomial_coord (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) :
    (ofMvPolynomial e).coord i = e (MvPolynomial.X i) :=
  rfl

/-- These coordinates identify the algebra with the polynomials. -/
theorem bijective_aeval_ofMvPolynomial (e : MvPolynomial σ k ≃ₐ[k] A) :
    Function.Bijective (MvPolynomial.aeval (ofMvPolynomial e).coord : MvPolynomial σ k →ₐ[k] A) := by
  rw [show (MvPolynomial.aeval (ofMvPolynomial e).coord : MvPolynomial σ k →ₐ[k] A) = e.toAlgHom
    from MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i]
  exact e.bijective

end DerivedGeometry.CoordinateSystem
