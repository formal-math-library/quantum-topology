/-
The bounds on the number of encoded qubits of Haah's cubic code: proof.
-/
import Canon.Lemmas.FurtherTheorems.CubicCode.Proofs.Relations
import Canon.FurtherTheorems.CubicCode.Statements

/-!
# The number of encoded qubits of Haah's cubic code: proof of the bounds

The number of encoded qubits is twice the dimension of the quotient `R_L / I_L`. That dimension is
at least one, as the product of all generators of a type is the identity, and at most `2 L`, as the
generators outside a straight tunnel are independent.
-/

namespace FurtherTheorems.CubicCode

open Quantum.CubicCode Module

/-- The bounds on the number of encoded qubits of the cubic code on a torus, and the independent
generators outside a straight tunnel.

Route: the source counts the independent relations of the generators; here that number and the
number of encoded qubits are both twice the dimension of `R_L / I_L`
(`Quantum.CubicCode.finrank_codeSpace`, `FurtherTheorems.CubicCode.finrank_ker_linearCombination`), so
that it is even without the duality of the two types. The relation given by all generators of a type
is `FurtherTheorems.CubicCode.sum_pattern_eq_zero`. For the generators outside a tunnel the source
follows the action of a relation along lines; here the sites of a relation obey two recurrences that
determine them from those in the tunnel (`FurtherTheorems.CubicCode.linearIndepOn_zPattern`). -/
theorem encodedQubits_bounds_proved (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∃ k : ℕ, Module.finrank ℂ (codeSpace L) = 2 ^ k ∧ 2 ≤ k ∧ k ≤ 4 * L ∧ Even k ∧
      k = Module.finrank (ZMod 2) (LinearMap.ker (Fintype.linearCombination (ZMod 2)
        (Sum.elim (fun v => (xPattern v, 0)) (fun v => (0, zPattern v)) :
          (Fin 3 → ZMod L) ⊕ (Fin 3 → ZMod L) →
            (Qubit (ZMod L) →₀ ZMod 2) × (Qubit (ZMod L) →₀ ZMod 2))))) ∧
    ∑ v : Fin 3 → ZMod L, xPattern v = 0 ∧ ∑ v : Fin 3 → ZMod L, zPattern v = 0 ∧
    ∀ (p : Fin 3 → ZMod L) (d e : Fin 3), d ≠ e →
      let T := {v | ∃ t, v = p + Pi.single d t ∨ v = p + Pi.single d t + Pi.single e 1}
      Tᶜ.ncard = L ^ 3 - 2 * L ∧ LinearIndependent (ZMod 2) fun v : ↑Tᶜ => zPattern v.1 := by
  have h₁ := one_le_finrank_quotient_cubicIdeal (L := L)
  have h₂ := finrank_quotient_cubicIdeal_le (L := L)
  refine ⟨⟨2 * finrank (ZMod 2) (torusRing L ⧸ cubicIdeal L), finrank_codeSpace L, by omega,
    by omega, even_two_mul _, finrank_ker_linearCombination.symm⟩,
    sum_pattern_eq_zero xOffsets (by simp [xOffsets]),
    sum_pattern_eq_zero zOffsets (by simp [zOffsets]), fun p d e hde => ⟨?_, ?_⟩⟩
  · rw [Set.ncard_compl, ncard_tunnel hL p hde]
    simp
  · obtain ⟨i, hie, hid, hi⟩ : ∃ i : Fin 3, i ≠ e ∧ i ≠ d ∧ ∀ m, m = d ∨ m = e ∨ m = i := by
      revert d e; decide
    refine (linearIndepOn_zPattern hie p).mono fun v hv h => hv ⟨v d - p d, h.2.imp ?_ ?_⟩ <;>
    · intro h'
      funext m
      rcases hi m with rfl | rfl | rfl <;> simp [hde, hde.symm, hie, hid, h.1, h']

end FurtherTheorems.CubicCode
