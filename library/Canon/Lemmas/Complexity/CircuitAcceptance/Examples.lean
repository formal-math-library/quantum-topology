import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.Complexity.CircuitAcceptance.Code
import Canon.Lemmas.Complexity.CircuitAcceptance.Hardwire

/-!
# Circuit acceptance: the two smallest circuits

The acceptance probability of the circuit without steps and of the circuit of a single NOT gate
at the first qubit, and the answers that the circuit acceptance problem prescribes on their
programs.

* `Complexity.CircuitAcceptance.acc_nil`: the circuit without steps accepts with probability `0`.
* `Complexity.CircuitAcceptance.acc_singleton_not`: a NOT gate at the first qubit accepts with
  probability `1`.
* `Complexity.CircuitAcceptance.problem_progCode_nil`,
  `Complexity.CircuitAcceptance.problem_progCode_not`: on the programs of these two circuits the
  problem admits the answer `[false]`, respectively `[true]`, and no other.
-/

namespace Complexity.CircuitAcceptance

open Quantum Quantum.Register

variable {N : ℕ}

/-- The circuit without steps leaves the first qubit in the state `0`: it accepts with
probability `0`. -/
theorem acc_nil (G : Fin N → Gate) : acc G [] = 0 := by
  change measureProb (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false)
    {y | (List.ofFn y).take 1 = [true]} = 0
  rw [measureProb_one]
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h' : (List.ofFn fun _ : Fin 1 => false).take 1 = [true] := h
  rw [take_one_ofFn Nat.one_pos] at h'
  exact absurd h' (by decide)

/-- The circuit of a single NOT gate at the first qubit turns the first qubit to the state `1`:
it accepts with probability `1`. -/
theorem acc_singleton_not (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) :
    acc G [(iX, 0)] = 1 := by
  have h := acc_reduct G hX [true] 1 le_rfl le_rfl []
  have hred : reduct (fun i => (G i).1) iX 1 [true] [] = [(iX, 0)] := rfl
  rw [hred, circuitMatrix_nil, measureProb_one] at h
  rw [h]
  refine Set.indicator_of_mem ?_ _
  change (List.ofFn fun i : Fin 1 => [true].getD i false).take 1 = [true]
  rw [take_one_ofFn Nat.one_pos]
  rfl

/-- On the program of the circuit without steps, the circuit acceptance problem admits the
answer `[false]` and no other. -/
theorem problem_progCode_nil (G : Fin N → Gate) (y : List Bool) :
    problem G (progCode ([] : List (Fin N × ℕ))) y ↔ y = [false] := by
  constructor
  · intro h
    exact (h [] rfl).2 (by rw [acc_nil]; norm_num)
  · rintro rfl c hc
    obtain rfl : [] = c := progCode_injective hc
    rw [acc_nil]
    exact ⟨fun h => absurd h (by norm_num), fun _ => rfl⟩

/-- On the program of the circuit of a single NOT gate at the first qubit, the circuit
acceptance problem admits the answer `[true]` and no other. -/
theorem problem_progCode_not (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate)
    (y : List Bool) : problem G (progCode [(iX, 0)]) y ↔ y = [true] := by
  constructor
  · intro h
    exact (h [(iX, 0)] rfl).1 (by rw [acc_singleton_not G hX]; norm_num)
  · rintro rfl c hc
    obtain rfl : [(iX, 0)] = c := progCode_injective hc
    rw [acc_singleton_not G hX]
    exact ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩

end Complexity.CircuitAcceptance
