import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit

/-!
# Circuit acceptance: the basic facts on circuits and outcome probabilities, by name

The first facts on `Quantum.circuitMatrix`, `Quantum.stepMatrix` and `Quantum.measureProb`,
under the names by which the parts of the proof of BQP-completeness of circuit acceptance use
them. Those on unitarity and on the total probability are the facts of
`Canon.Lemmas.Complexity.CircuitAcceptance.Circuit` under a second name.

* `circuitMatrix_nil`: the matrix of the circuit without steps.
* `circuitMatrix_mem_unitaryGroup`: circuits are unitary.
* `measureProb_nonneg`, `measureProb_mono`, `measureProb_univ`, `measureProb_le_one`: outcome
  probabilities.
-/

namespace Complexity.CircuitAcceptance

open Quantum

section Circuits

variable {ι : Type} (G : ι → Gate) {n : ℕ}

/-- The circuit without steps is the identity. -/
theorem circuitMatrix_nil (n : ℕ) : circuitMatrix G n [] = 1 :=
  rfl

/-- Every circuit is a unitary matrix. -/
theorem circuitMatrix_mem_unitaryGroup (c : List (ι × ℕ)) :
    circuitMatrix G n c ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  circuitMatrix_unitary G n c

end Circuits

section Measure

variable {n : ℕ}

/-- Probabilities are nonnegative. -/
theorem measureProb_nonneg (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : Fin n → Bool)
    (A : Set (Fin n → Bool)) : 0 ≤ measureProb U x A :=
  Finset.sum_nonneg fun y _ => Set.indicator_nonneg (fun _ _ => Complex.normSq_nonneg _) y

/-- A larger set of outcomes is more probable. -/
theorem measureProb_mono (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : Fin n → Bool)
    {A B : Set (Fin n → Bool)} (hAB : A ⊆ B) : measureProb U x A ≤ measureProb U x B :=
  Finset.sum_le_sum fun y _ =>
    Set.indicator_le_indicator_of_subset hAB (fun _ => Complex.normSq_nonneg _) y

/-- The outcome probabilities of a unitary matrix sum to one. -/
theorem measureProb_univ {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool) :
    measureProb U x Set.univ = 1 :=
  measureProb_univ_eq_one hU x

/-- Probabilities of a unitary matrix are at most one. -/
theorem measureProb_le_one {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (x : Fin n → Bool)
    (A : Set (Fin n → Bool)) : measureProb U x A ≤ 1 :=
  (measureProb_mono U x (Set.subset_univ A)).trans (measureProb_univ hU x).le

end Measure

end Complexity.CircuitAcceptance
