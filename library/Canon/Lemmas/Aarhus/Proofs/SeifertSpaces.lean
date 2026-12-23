/-
The Århus integral of a Seifert fibred space over the sphere.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Final

/-!
# The value of a Seifert fibred space

The value of the Århus integral on a Seifert fibred space over the sphere, one space at a time.

## Main results

* `Aarhus.IsValue.eq_seifertPairing_mul`: it is a pairing of scaled wheels elements with the
  exponential of a strut, times an exponential of the theta graph.
-/

noncomputable section

namespace Aarhus

open Jacobi

/-- **The value of a Seifert fibred space** `S³(b; p₁/q₁, …)` over the sphere whose rational Euler
number `e` is not zero. -/
theorem IsValue.eq_seifertPairing_mul {M : BordismB.ClosedOrientedManifold 3}
    {z : Space.Completed ℂ} (hz : IsValue M z) {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    (hM : IsSeifertSurgery b p q M) {e : ℚ} (he : e = -((b : ℚ) + ∑ i, (q i : ℚ) / p i))
    (h0 : e ≠ 0) :
    z = seifertPairing p e * thetaExp ((-(e : ℂ) + 3 * (SignType.sign e : ℂ) -
      12 * ∑ i, (dedekindSum (q i) (p i) : ℂ)) / 48) := by
  subst he
  exact ((integral_rationalSurgery_proved.2.2.2.2.2 n b p q (fun i => (hM.1 i).1)
    (fun i => (hM.1 i).2) h0).2 M hM).2.2 z hz

end Aarhus

end
