/-
The identities at an edge of the graph of primitive classes.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Identities

/-!
# The identities at an edge

With `J` the square of the rotation of the handle zero, `X` the push of the class `a 0` in genus
two, `A` its conjugate by the exchange (the class `a 1`) and `B` the conjugate of `A` by `beta 1`,
the conjugates by `J` and by the exchange of the pushes of the handle one are products of these
pushes, of twists of blocks and of the pushes.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.flip_conj_handlePushB`: the conjugate by `J`.
* `FiniteTypeFoundations.JohnsonKernel.exchange_inv_conj_gamma_pushes`: the twist along the join.
* `FiniteTypeFoundations.JohnsonKernel.exchange_inv_conj_handlePushB`: the degenerate triangle.
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

section GenusTwo

/-- The square of the rotation of the handle zero. -/
def flipFactors : List (wordStabilizer 2) :=
  [beta (0 : Fin 2), (alpha 0)⁻¹, beta 0, beta 0, (alpha 0)⁻¹, beta 0]

/-- The push of the class `a 1` in genus two. -/
def pushOneFactors : List (wordStabilizer 2) :=
  [exchange (0 : Fin 1), handlePush 1, alpha 0, (exchange (0 : Fin 1))⁻¹]

/-- The conjugate of that push by `beta 1`. -/
def pushTurnedFactors : List (wordStabilizer 2) :=
  [beta (1 : Fin 2)] ++ pushOneFactors ++ [(beta (1 : Fin 2))⁻¹]

/-- **The conjugate of the second push by the square of the rotation.** -/
theorem flip_conj_handlePushB :
    flipFactors.prod * handlePushB 0 * flipFactors.prod⁻¹ * handlePushB 0 =
      pushTurnedFactors.prod⁻¹ * pushOneFactors.prod * blockTwist 0 1 (Nat.le_succ 1) *
        (alpha 0 * alpha 0) := by
  have h := prod_eq_prod (l := flipFactors ++ factorsB 0 ++ invFactors flipFactors ++ factorsB 0)
      (r := invFactors pushTurnedFactors ++ pushOneFactors ++
        [blockTwist 0 1 (Nat.le_succ 1), alpha 0, alpha 0]) (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
  simpa [handlePushB, mul_assoc] using h

/-- **The twist along the join carried by the exchange.** -/
theorem exchange_inv_conj_gamma_pushes :
    (exchange (0 : Fin 1))⁻¹ * gamma 0 * exchange 0 =
      blockTwist 1 1 le_rfl * (handlePush 1 * alpha 0)⁻¹ * blockTwist 1 1 le_rfl *
        pushOneFactors.prod * (blockTwist 0 1 (Nat.le_succ 1))⁻¹ * gamma 0 *
        (blockTwist 1 1 le_rfl)⁻¹ := by
  have h := prod_eq_prod (l := [(exchange (0 : Fin 1))⁻¹, gamma 0, exchange 0])
      (r := [blockTwist 1 1 le_rfl, (alpha 0)⁻¹, (handlePush 1)⁻¹, blockTwist 1 1 le_rfl] ++
        pushOneFactors ++ [(blockTwist 0 1 (Nat.le_succ 1))⁻¹, gamma (0 : Fin 1),
        (blockTwist 1 1 le_rfl)⁻¹]) (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at h
  simpa [mul_assoc] using h

/-- **The second push carried by the exchange.** -/
theorem exchange_inv_conj_handlePushB :
    (exchange (0 : Fin 1))⁻¹ * handlePushB 0 * exchange 0 =
      blockTwist 1 1 le_rfl * pushOneFactors.prod⁻¹ * pushTurnedFactors.prod * handlePushB 0 *
        exchange 0 * flipFactors.prod⁻¹ * (blockTwist 0 2 le_rfl)⁻¹ *
        blockTwist 0 1 (Nat.le_succ 1) * (handlePush 1 * alpha 0) * (alpha 0)⁻¹ *
        (handlePushA 0)⁻¹ * handlePushB 0 * (blockTwist 1 1 le_rfl)⁻¹ := by
  have h := prod_eq_prod (l := [(exchange (0 : Fin 1))⁻¹] ++ factorsB 0 ++ [exchange (0 : Fin 1)])
      (r := [blockTwist 1 1 le_rfl] ++ invFactors pushOneFactors ++ pushTurnedFactors ++
        factorsB 0 ++ [exchange (0 : Fin 1)] ++ invFactors flipFactors ++
        [(blockTwist 0 2 le_rfl)⁻¹, blockTwist 0 1 (Nat.le_succ 1), handlePush 1, alpha 0,
        (alpha 0)⁻¹] ++ invFactors (factorsA 0) ++ factorsB 0 ++ [(blockTwist 1 1 le_rfl)⁻¹])
      (by decide +kernel)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, prod_invFactors] at h
  simpa [handlePushA, handlePushB, mul_assoc] using h

end GenusTwo

end FiniteTypeFoundations.JohnsonKernel
