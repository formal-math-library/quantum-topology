/-
The generalised Alexander polynomial of virtual links up to powers of `s t`: statement.
-/
import Canon.Virtual.GeneralizedAlexander

/-!
# The generalised Alexander polynomial up to powers of `s t`: statement

* `FurtherTheorems.VirtualAlexander.generalizedAlexanderPolynomial_eq_zpow_mul`: diagrams of one
  virtual link have polynomials that differ by a power of `s t`.
-/

namespace FurtherTheorems.VirtualAlexander

open Virtual Virtual.OrientedDiagram

/-- **The generalised Alexander polynomial is invariant up to powers of `s t`.**  Let `X` and `Y`
be diagrams of one virtual link.

1. The polynomials `Δ⁰ = det (M - P)` of `X` and `Y` in `ℤ[s, s⁻¹, t, t⁻¹]` differ by a factor
   `(s t)ᵏ`, `k` an integer.
2. The determinants `G` of the edge relations differ by a factor `± (s t)ᵏ`.  With `a`, `b` the
   edges that arrive under and over at a crossing and `a'`, `b'` those that leave it, the relations
   are `b' = s b` and `a' = t a + (1 - s t) b` if it is positive, and the same with arriving and
   leaving edges exchanged if it is negative.  Up to such a factor, `G` is `Δ⁰` at `s⁻¹`, `t⁻¹`.

Both are `0` when some component meets no classical crossing.

Catalogue: qt-thm-w-part-virtual-generalised-alexander-1

See more: boden-chrisman-virtual-concordance-generalized p.5 -/
theorem generalizedAlexanderPolynomial_eq_zpow_mul (X Y : OrientedDiagram)
    (h : X.Equivalent Y) :
    (∃ k : ℤ, Y.generalizedAlexanderPolynomial sUnit tUnit =
      (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
        X.generalizedAlexanderPolynomial sUnit tUnit) ∧
    ∃ (ε : ℤˣ) (k : ℤ), Y.generalizedAlexanderPolynomial sUnit⁻¹ tUnit⁻¹ =
      (ε : ℤ) • (((sUnit * tUnit) ^ k : AlexanderRingˣ) : AlexanderRing) *
        X.generalizedAlexanderPolynomial sUnit⁻¹ tUnit⁻¹ := sorry

end FurtherTheorems.VirtualAlexander
