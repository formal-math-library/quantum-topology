/-
Hodge integrals under homomorphisms of coefficients.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral

/-!
# Hodge integrals under homomorphisms of coefficients

A Hodge integral has rational coefficients in the coefficients of its polynomial.

## Main results

* `GromovWitten.map_dualHodgePolynomial`: the dual Hodge polynomials.
* `GromovWitten.map_hodgeIntegral`: the integrals.
-/

open MvPolynomial

namespace GromovWitten

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A homomorphism carries a dual Hodge polynomial to that of the image of the weight. -/
theorem map_dualHodgePolynomial (φ : R →+* S) (g : ℕ) (w : R) :
    MvPolynomial.map φ (dualHodgePolynomial g w) = dualHodgePolynomial g (φ w) := by
  simp [dualHodgePolynomial]

/-- **A homomorphism carries a Hodge integral to that of the image of the polynomial.** -/
theorem map_hodgeIntegral [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (g : ℕ) (d : Multiset ℕ)
    (P : MvPolynomial ℕ R) :
    φ (hodgeIntegral g d P) = hodgeIntegral g d (MvPolynomial.map φ P) := by
  classical
  rw [hodgeIntegral, hodgeIntegral, Finset.sum_subset (support_map_subset φ _) fun s _ hs => by
    rw [notMem_support_iff.1 hs, zero_mul], map_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_mul, coeff_map, ← RingHom.comp_apply, RingHom.ext_rat (φ.comp _) (algebraMap ℚ S)]

end GromovWitten
