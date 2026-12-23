/-
The Århus integral as a quotient.
-/
import Canon.Aarhus.Proofs.Assembly.Class

/-!
# The Århus integral as a quotient

The Århus integral divides the prenormalised integral by powers of the integrals of the two unknots
with framings `±1`.  These begin with the empty graph and are invertible, so that the quotient is
the only solution of the equation that it should solve.

## Main results

* `Aarhus.eq_integral_iff`
-/

open scoped Manifold

namespace Aarhus

open Jacobi

/-- **The Århus integral is the quotient of the prenormalised integral** by the powers of the
integrals of the two unknots: the series `z` is `Å` if and only if
`Å₀(U₊) ^ σ₊ · Å₀(U₋) ^ σ₋ · z = Å₀(T)`. -/
theorem eq_integral_iff {m : ℕ} {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {z : Space.Completed ℂ} :
    z = integral T L ↔
      unknotIntegral 1 ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        unknotIntegral (-1) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia * z =
        preIntegral T L := by
  obtain ⟨u, hu⟩ := isUnit_unknotIntegral 1
  obtain ⟨v, hv⟩ := isUnit_unknotIntegral (-1)
  rw [integral, ← hu, ← hv, Ring.inverse_unit, Ring.inverse_unit]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  rw [inv_pow, inv_pow, ← mul_inv, Units.eq_inv_mul_iff_mul_eq]

end Aarhus
