/-
Hodge integrals that are the numbers of the recursions.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeNumber
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Integral

/-!
# Hodge integrals and the numbers of the recursions

The Hodge integrals are the numbers of the recursions of Witten, Kontsevich and Mumford in every
genus, by the theorem of Madsen and Weiss: `GromovWitten.hasHodgeNumbers` in
`Canon.Lemmas.GromovWitten.Proofs.HodgeValues`.  What follows from the recursions up to some genus is
stated from their equality up to this genus.

## Main definitions

* `GromovWitten.HasHodgeNumbers`: the equality up to a genus.

## Main results

* `GromovWitten.HasHodgeNumbers.hodgeIntegral_eq`: the equality for all rings of coefficients.
-/

noncomputable section

namespace GromovWitten

/-- Up to genus `g` **the Hodge integrals are the numbers of the recursions**. -/
def HasHodgeNumbers (g : ℕ) : Prop :=
  ∀ h ≤ g, ∀ (d : Multiset ℕ) (P : MvPolynomial ℕ ℚ), hodgeIntegral h d P = hodgeNumber h d P

/-- The equality up to a lower genus. -/
theorem HasHodgeNumbers.mono {g h : ℕ} (H : HasHodgeNumbers g) (hg : h ≤ g) : HasHodgeNumbers h :=
  fun _ hh => H _ (hh.trans hg)

/-- **The Hodge integrals are the numbers of the recursions** over every ring of coefficients. -/
theorem HasHodgeNumbers.hodgeIntegral_eq {R : Type*} [CommRing R] [Algebra ℚ R] {g h : ℕ}
    (H : HasHodgeNumbers g) (hg : h ≤ g) (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    hodgeIntegral h d P = hodgeNumber h d P := by
  rw [← hodgeIntegralLinear_apply, ← hodgeNumberLinear_apply]
  congr 1
  refine (MvPolynomial.basisMonomials ℕ R).ext fun s => ?_
  have hs : MvPolynomial.basisMonomials ℕ R s =
      MvPolynomial.map (algebraMap ℚ R) (MvPolynomial.monomial s 1) := by simp
  rw [hodgeIntegralLinear_apply, hodgeNumberLinear_apply, hs, ← map_hodgeNumber, ← H h hg d]
  rw [hodgeIntegral_monomial, MvPolynomial.map_monomial, hodgeIntegral_monomial, map_one, one_mul,
    one_mul]
  rfl

end GromovWitten

end
