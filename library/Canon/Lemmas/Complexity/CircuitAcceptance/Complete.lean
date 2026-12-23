import Canon.Lemmas.Complexity.CircuitAcceptance.Hardness
import Canon.Lemmas.Complexity.CircuitAcceptance.Membership
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Machine

/-!
# Circuit acceptance is BQP-complete

The circuit acceptance problem over a gate set `G` asks, given the program of a quantum circuit
over `G`, whether the first measured qubit of the circuit, run on the all-zero state, is `1`
with probability at least `2/3` or at most `1/3`. When `G` contains the NOT gate, the swap gate
and the Fredkin gate and all its gates act on at most three qubits, this problem is complete
for BQP over `G`.

* `Complexity.CircuitAcceptance.isBQPHard_problem`: the problem is BQP-hard as soon as `G`
  contains the NOT gate.
* `Complexity.CircuitAcceptance.isBQPComplete_problem`: the problem is BQP-complete.
-/

namespace Complexity.CircuitAcceptance

open Quantum

variable {N : ℕ}

/-- **Circuit acceptance is BQP-hard.** Over a gate set `G` that contains the NOT gate, every
promise problem in BQP over `G` is polynomial-time Turing reducible to the circuit acceptance
problem over `G`: an input is sent to the program of the circuit that writes the input by NOT
gates and then runs the circuit of the solver. -/
theorem isBQPHard_problem (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) :
    IsBQPHard G (problem G) :=
  isBQPHard_problem_of G hX fun a δ hδ =>
    exists_reductionMachine (fun i => (G i).1) iX a δ hδ

/-- **Circuit acceptance is BQP-complete.** Over a gate set `G` that contains the NOT gate, the
swap gate and the Fredkin gate, and whose gates act on at most three qubits, the circuit
acceptance problem over `G` is in BQP over `G` and BQP-hard over `G`. -/
theorem isBQPComplete_problem (G : Fin N → Gate) {iX iS iF : Fin N} (hX : G iX = notGate)
    (hS : G iS = swapGate) (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3) :
    IsBQPComplete G (problem G) :=
  ⟨inBQP_problem G hX hS hF h3, isBQPHard_problem G hX⟩

end Complexity.CircuitAcceptance
