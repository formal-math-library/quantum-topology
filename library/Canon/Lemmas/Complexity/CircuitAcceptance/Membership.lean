import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.Complexity.CircuitAcceptance.Bench
import Canon.Lemmas.Complexity.CircuitAcceptance.Code
import Canon.Lemmas.Complexity.CircuitAcceptance.Copies
import Canon.Lemmas.Complexity.CircuitAcceptance.Run
import Canon.Lemmas.Complexity.CircuitAcceptance.Soundness
import Canon.Lemmas.Complexity.CircuitAcceptance.Uniform
import Canon.Lemmas.Complexity.NaturalValued

/-!
# Circuit acceptance is in BQP

Over a gate set `G` that contains the NOT, SWAP and FREDKIN gates and whose gates have at most
three qubits, the circuit acceptance problem is solved by the universal circuits: on the program
of a circuit `c` of length `n`, followed by `5n + 26` zeros, the universal circuit for programs
of length `n` gives `1` at its first qubit with the probability that at least three of five
independent runs of `c` accept.

* `Complexity.CircuitAcceptance.measureProb_ucircuit`: this probability, on a program.
* `Complexity.CircuitAcceptance.inBQP_problem`: the circuit acceptance problem is in BQP.
-/

namespace Complexity.CircuitAcceptance

open Quantum

variable {N : ℕ}

/-- The acceptance probability of a circuit lies between `0` and `1`. -/
theorem acc_mem_Icc (G : Fin N → Gate) (c : List (Fin N × ℕ)) :
    acc G c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureProb_nonneg _ _ _, measureProb_le_one (circuitMatrix_unitary G _ c) _ _⟩

/-- On the program of a circuit `c`, followed by zeros on the work qubits, the universal circuit
gives `1` at its first qubit with the probability that at least three of five independent runs
of `c` accept. The number `W` of qubits is the length `n` of the program plus `5n + 26`. -/
theorem measureProb_ucircuit (G : Fin N → Gate) {iX iS iF : Fin N} (hX : G iX = notGate)
    (hS : G iS = swapGate) (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3)
    (c : List (Fin N × ℕ)) {W : ℕ}
    (hW : W = (progCode c).length + (5 * (progCode c).length + 26)) :
    measureProb (circuitMatrix G W (ucircuit iX iS iF (progCode c).length))
        (fun i => (progCode c).getD i false) {y | (List.ofFn y).take 1 = [true]} =
      maj5 (acc G c) := by
  have hlen : W = (progCode c).length + (coordList ((progCode c).length + 1)).length := by
    rw [hW, length_coordList]
    ring
  subst hlen
  obtain ⟨p', S', hrun⟩ := srun_uword iX iF c
  have hL := add_three_le_length_progCode c
  rw [ucircuit, measureProb_srun G hS hF h3 (progCode c) (coordList ((progCode c).length + 1))
      (coordList_nodup _) (mem_coordList _) _ p' (.inl 0) S' _ hrun,
    sum_normSq_applyTrace_fullTrace G hX hF h3 _ (Nat.succ_pos _) c hL,
    measureProb_copyCircuit G h3 _ (Nat.succ_pos _) c hL]

/-- The circuit acceptance problem over a gate set that contains the NOT, SWAP and FREDKIN gates
and whose gates have at most three qubits is in BQP: the universal circuit for programs of length
`n` works on `6n + 26` qubits, and its first qubit is the answer. On the program of a circuit
that accepts with probability at least `2/3`, at least three of five runs accept with
probability at least `3/4`; on the program of a circuit that accepts with probability at most
`1/3`, at most two of five runs accept with probability at least `3/4`. -/
theorem inBQP_problem (G : Fin N → Gate) {iX iS iF : Fin N} (hX : G iX = notGate)
    (hS : G iS = swapGate) (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3) :
    InBQP G (problem G) := by
  refine InBQP.SolvedWith.inBQP ⟨5 * Polynomial.X + 26, 6 * Polynomial.X + 25, ucircuit iX iS iF,
    fun n => ?_, inFP_ucircuit iX iS iF, fun x => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  have ha : (5 * Polynomial.X + 26 : Polynomial ℕ).eval x.length = 5 * x.length + 26 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
  have hg : (6 * Polynomial.X + 25 : Polynomial ℕ).eval x.length = 6 * x.length + 25 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
  have hm : x.length + (5 * x.length + 26) - (6 * x.length + 25) = 1 := by omega
  rw [ha, hg, hm]
  have hU := circuitMatrix_unitary G (x.length + (5 * x.length + 26)) (ucircuit iX iS iF x.length)
  have hpos : 0 < x.length + (5 * x.length + 26) := by omega
  by_cases hx : ∃ c : List (Fin N × ℕ), x = progCode c
  · obtain ⟨c, rfl⟩ := hx
    have hP := measureProb_ucircuit G hX hS hF h3 c (W := _) rfl
    obtain ⟨h0, h1⟩ := acc_mem_Icc G c
    have hprob : ∀ y : List Bool, problem G (progCode c) y ↔
        (1 - 1 / 3 ≤ acc G c → y = [true]) ∧ (acc G c ≤ 1 / 3 → y = [false]) := fun y =>
      ⟨fun h => h c rfl, fun h c' hc' => by rw [← progCode_injective hc']; exact h⟩
    by_cases hyes : 1 - 1 / 3 ≤ acc G c
    · refine (maj5_ge hyes h1).trans (hP.symm.le.trans (measureProb_mono _ _ fun y hy => ?_))
      have hy' : (List.ofFn y).take 1 = [true] := hy
      refine (hprob _).2 ⟨fun _ => hy', fun hno => ?_⟩
      linarith
    by_cases hno : acc G c ≤ 1 / 3
    · have hcompl := measureProb_compl hU (fun i => (progCode c).getD i false)
        {y | (List.ofFn y).take 1 = [true]}
      rw [hP] at hcompl
      have hle := maj5_le h0 hno
      refine le_trans (by linarith) (hcompl.symm.le.trans (measureProb_mono _ _ fun y hy => ?_))
      have hy' : ¬ (List.ofFn y).take 1 = [true] := hy
      rw [Register.take_one_ofFn hpos] at hy'
      refine (hprob _).2 ⟨fun h => absurd h hyes, fun _ => ?_⟩
      show (List.ofFn y).take 1 = [false]
      rw [Register.take_one_ofFn hpos]
      cases hb : y ⟨0, hpos⟩
      · rfl
      · rw [hb] at hy'
        exact absurd rfl hy'
    · have huniv : {y : Fin ((progCode c).length + (5 * (progCode c).length + 26)) → Bool |
          problem G (progCode c) ((List.ofFn y).take 1)} = Set.univ :=
        Set.eq_univ_of_forall fun y =>
          (hprob _).2 ⟨fun h => absurd h hyes, fun h => absurd h hno⟩
      rw [huniv, measureProb_univ_eq_one hU]
      norm_num
  · have huniv : {y : Fin (x.length + (5 * x.length + 26)) → Bool |
        problem G x ((List.ofFn y).take 1)} = Set.univ :=
      Set.eq_univ_of_forall fun y c hc => absurd ⟨c, hc⟩ hx
    rw [huniv, measureProb_univ_eq_one hU]
    norm_num

end Complexity.CircuitAcceptance
