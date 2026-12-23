/-
The generalised Alexander polynomial of virtual links up to powers of `s t`: proof.
-/
import Canon.Lemmas.StandardForms.VirtualAlexander.Invariance
import Canon.FurtherTheorems.VirtualAlexander.Statements

/-!
# The generalised Alexander polynomial up to powers of `s t`: proof

The determinant of `M - P` at any two units is compared, without a sign, for diagrams of one
virtual link, and this is used at `s`, `t` and at their inverses.
-/

namespace FurtherTheorems.VirtualAlexander

open Virtual Virtual.OrientedDiagram

/-- The generalised Alexander polynomial is invariant up to powers of `s t`.

Route: the page states the invariance without proof.  Here it is
`StandardForms.VirtualAlexander.exists_zpow_mul_of_equivalent`, which compares the polynomials of
two diagrams at any two units of a commutative ring: up to `-1` to the number of components they
are determinants of the classical Gauss code, compared move by move
(`Virtual.Alexander.codeAlexander_of_equivalent`), and the moves keep the number of components.
It is used at `s`, `t` and at `s⁻¹`, `t⁻¹`, where the sign is `1` too. -/
theorem generalizedAlexanderPolynomial_eq_zpow_mul_proved (X Y : OrientedDiagram)
    (h : X.Equivalent Y) :
    (∃ k : ℤ, Y.generalizedAlexanderPolynomial sUnit tUnit =
      (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
        X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    ∃ (ε : ℤˣ) (k : ℤ), Y.generalizedAlexanderPolynomial sUnit⁻¹ tUnit⁻¹ =
      (ε : ℤ) • (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
        X.generalizedAlexanderPolynomial sUnit⁻¹ tUnit⁻¹ := by
  refine ⟨StandardForms.VirtualAlexander.exists_zpow_mul_of_equivalent sUnit tUnit h, ?_⟩
  obtain ⟨k, hk⟩ :=
    StandardForms.VirtualAlexander.exists_zpow_mul_of_equivalent sUnit⁻¹ tUnit⁻¹ h
  refine ⟨1, -k, ?_⟩
  rw [hk, Units.val_one, one_smul, ← mul_inv, inv_zpow, zpow_neg]

end FurtherTheorems.VirtualAlexander
