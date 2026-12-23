import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Canon.Lemmas.UnitaryApprox.CommutatorBase

/-!
# The placed gates of a universal gate set as letters

A circuit on `k` qubits over a gate set `G : Fin K → Quantum.Gate` is a word in the finitely
many placed gates `(j, p)`, the gate `G j` at the position `p ≤ k`
(`Quantum.placedMatrix G k`); steps at positions beyond `k` do nothing. If `G` is universal,
the words in the placed gates approximate every special unitary matrix up to a phase
(`Quantum.exists_smul_word_sum_normSq_lt`). Hence the words in the placed gates and their
inverses approximate every special unitary matrix by matrices of determinant one
(`Quantum.exists_signed_word_det_eq_one_sum_normSq_lt`), the hypothesis of the approximation
of unitary matrices by words computed in polynomial time.

Distances are Frobenius distances, written as the explicit sums
`∑ a, ∑ b, Complex.normSq ((A - B) a b)` of their squares.
-/

namespace Quantum

open Complexity.CircuitAcceptance

variable {K : ℕ} (G : Fin K → Gate) (k : ℕ)

/-- The matrix on `k` qubits of the placed gate `(j, p)`: the gate `G j` on the qubits
`p, p + 1, …`, and the identity if it does not fit. -/
def placedMatrix (a : Fin K × Fin (k + 1)) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  stepMatrix G k (a.1, a.2.val)

/-- The matrix of a placed gate is unitary. -/
theorem placedMatrix_mem_unitaryGroup (a : Fin K × Fin (k + 1)) :
    placedMatrix G k a ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ :=
  stepMatrix_unitary G k _

/-- The steps of the circuit of a word in the placed gates: the letters from the last to the
first, since the first step of a circuit is applied first. -/
def placedSteps (w : List (Fin K × Fin (k + 1))) : List (Fin K × ℕ) :=
  w.reverse.map fun a => (a.1, a.2.val)

/-- The circuit of a word in the placed gates is the product of the matrices of its letters. -/
theorem circuitMatrix_placedSteps (w : List (Fin K × Fin (k + 1))) :
    circuitMatrix G k (placedSteps k w) = (w.map (placedMatrix G k)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : placedSteps k (a :: w) = placedSteps k w ++ [(a.1, a.2.val)] := by
      simp [placedSteps]
    rw [h, circuitMatrix_append_mul, ih, List.map_cons, List.prod_cons]
    simp [circuitMatrix, placedMatrix]

/-- Every circuit on `k` qubits is the matrix of a word in the placed gates. -/
theorem exists_word_prod_eq_circuitMatrix (c : List (Fin K × ℕ)) :
    ∃ w : List (Fin K × Fin (k + 1)), (w.map (placedMatrix G k)).prod = circuitMatrix G k c := by
  induction c with
  | nil => exact ⟨[], rfl⟩
  | cons s c ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hs : s.2 ≤ k
    · refine ⟨w ++ [(s.1, ⟨s.2, Nat.lt_succ_of_le hs⟩)], ?_⟩
      rw [List.map_append, List.prod_append, hw]
      simp [circuitMatrix, placedMatrix]
    · refine ⟨w, ?_⟩
      have h1 : stepMatrix G k s = 1 := by
        unfold stepMatrix
        rw [dif_neg (by omega)]
      rw [hw, circuitMatrix, h1, mul_one]

variable {G k}

/-- **Universality for words.** If the gate set `G` is universal, every special unitary matrix
on `k` qubits is approximated, to any precision, by a complex number of modulus one times the
matrix of a word in the placed gates. -/
theorem exists_smul_word_sum_normSq_lt (hG : IsUniversalGateSet G)
    {U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin k → Bool) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℂ) (w : List (Fin K × Fin (k + 1))), ‖z‖ = 1 ∧
      ∑ a, ∑ b, Complex.normSq ((z • (w.map (placedMatrix G k)).prod - U) a b) < ε ^ 2 := by
  have hO : IsOpen {A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ |
      ∑ a, ∑ b, Complex.normSq ((A - U) a b) < ε ^ 2} :=
    isOpen_lt (UnitaryApprox.continuous_sum_normSq_sub U) continuous_const
  have hUO : U ∈ {A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ |
      ∑ a, ∑ b, Complex.normSq ((A - U) a b) < ε ^ 2} := by
    show ∑ a, ∑ b, Complex.normSq ((U - U) a b) < ε ^ 2
    simp only [sub_self, Matrix.zero_apply, map_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨V, hV, z, c, hz, rfl⟩ := mem_closure_iff.1 (hG k hU) _ hO hUO
  obtain ⟨w, hw⟩ := exists_word_prod_eq_circuitMatrix G k c
  exact ⟨z, w, hz, by rw [hw]; exact hV⟩

/-- **Signed words of determinant one.** If the gate set `G` is universal, every special unitary
matrix on `k` qubits is approximated, to any precision, by the matrix of a word in the placed
gates and their inverses whose determinant is one. -/
theorem exists_signed_word_det_eq_one_sum_normSq_lt (hG : IsUniversalGateSet G)
    {U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin k → Bool) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List ((Fin K × Fin (k + 1)) × Bool),
      ((w.map (UnitaryApprox.signed (placedMatrix G k))).prod).det = 1 ∧
      ∑ a, ∑ b, Complex.normSq
        (((w.map (UnitaryApprox.signed (placedMatrix G k))).prod - U) a b) < ε ^ 2 :=
  UnitaryApprox.exists_signed_word_det_eq_one_sum_normSq_lt (placedMatrix G k)
    (placedMatrix_mem_unitaryGroup G k)
    (fun _ hV _ hδ => exists_smul_word_sum_normSq_lt hG hV hδ) hU hε

end Quantum
