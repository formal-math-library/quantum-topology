import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.Complexity.CircuitAcceptance.Code
import Canon.Lemmas.Complexity.CircuitAcceptance.Hardwire
import Canon.Lemmas.Complexity.CircuitAcceptance.Karp

/-!
# Circuit acceptance is BQP-hard, given the reduction machine

Every promise problem in BQP over a gate set `G` that contains the NOT gate reduces to the
circuit acceptance problem over `G`: an input `x` is sent to the program of the circuit that
first writes `x` by NOT gates and then runs the circuit of the solver for the length of `x`.
The oracle machine computes this program, asks the oracle once and outputs the answer.

The one ingredient that is a hypothesis here is the machine that writes the program in
polynomial time.

* `Complexity.CircuitAcceptance.exists_problem_answer`: every program has an answer of length
  one.
* `Complexity.CircuitAcceptance.acc_reduct_ge`, `Complexity.CircuitAcceptance.acc_reduct_le`:
  the acceptance probability of the reduced circuit on yes-instances and on no-instances.
* `Complexity.CircuitAcceptance.isBQPHard_problem_of`: the hardness statement.
-/

namespace Complexity.CircuitAcceptance

open Quantum

variable {N : ℕ}

/-- The empty set of outcomes has probability zero. -/
theorem measureProb_empty {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Bool) : measureProb U x ∅ = 0 := by
  simp [measureProb]

/-- A set of outcomes of positive probability has an element. -/
theorem nonempty_of_measureProb_pos {n : ℕ} {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {x : Fin n → Bool} {A : Set (Fin n → Bool)} (h : 0 < measureProb U x A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty.1 hA, measureProb_empty] at h
  exact lt_irrefl _ h

/-- A word whose first `m` letters are the one letter `b` begins with `b`. -/
theorem take_one_of_take_eq_singleton {b : Bool} {m : ℕ} {l : List Bool}
    (h : l.take m = [b]) : l.take 1 = [b] := by
  cases m with
  | zero => simp at h
  | succ m =>
    cases l with
    | nil => simp at h
    | cons c l =>
      rw [List.take_succ_cons] at h
      rw [List.take_succ_cons, List.take_zero, (List.cons.inj h).1]

/-- Every program has an answer of length one for the circuit acceptance problem. -/
theorem exists_problem_answer (G : Fin N → Gate) (c : List (Fin N × ℕ)) :
    ∃ u : List Bool, problem G (progCode c) u ∧ u.length = 1 := by
  by_cases h : 1 - 1 / 3 ≤ acc G c
  · refine ⟨[true], fun c' hc' => ?_, rfl⟩
    obtain rfl := progCode_injective hc'
    refine ⟨fun _ => rfl, fun h' => ?_⟩
    norm_num at h h'
    linarith
  · refine ⟨[false], fun c' hc' => ?_, rfl⟩
    obtain rfl := progCode_injective hc'
    exact ⟨fun h' => absurd h' h, fun _ => rfl⟩

/-- If the circuit `c`, on `W` qubits in the basis state of `x` followed by zeros, gives a
bit string whose first `m` bits are the one letter `true` with probability at least `2/3`, then
the circuit with `x` hardwired accepts with probability at least `2/3`. -/
theorem acc_reduct_ge (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) (x : List Bool)
    {W : ℕ} (hxW : x.length ≤ W) (c : List (Fin N × ℕ)) (m : ℕ)
    (h : 1 - 1 / 3 ≤ measureProb (circuitMatrix G W c) (fun i => x.getD i false)
      {y | (List.ofFn y).take m = [true]}) :
    1 - 1 / 3 ≤ acc G (reduct (fun i => (G i).1) iX W x c) := by
  have hpos : 0 < measureProb (circuitMatrix G W c) (fun i => x.getD i false)
      {y | (List.ofFn y).take m = [true]} := lt_of_lt_of_le (by norm_num) h
  obtain ⟨y, hy⟩ := nonempty_of_measureProb_pos hpos
  have hW : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp at hy
    · exact hW
  rw [acc_reduct G hX x W hxW hW c]
  exact h.trans (measureProb_mono _ _ fun y hy => take_one_of_take_eq_singleton hy)

/-- If the circuit `c`, on `W` qubits in the basis state of `x` followed by zeros, gives a
bit string whose first `m` bits are the one letter `false` with probability at least `2/3`,
then the circuit with `x` hardwired accepts with probability at most `1/3`. -/
theorem acc_reduct_le (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) (x : List Bool)
    {W : ℕ} (hxW : x.length ≤ W) (c : List (Fin N × ℕ)) (m : ℕ)
    (h : 1 - 1 / 3 ≤ measureProb (circuitMatrix G W c) (fun i => x.getD i false)
      {y | (List.ofFn y).take m = [false]}) :
    acc G (reduct (fun i => (G i).1) iX W x c) ≤ 1 / 3 := by
  have hpos : 0 < measureProb (circuitMatrix G W c) (fun i => x.getD i false)
      {y | (List.ofFn y).take m = [false]} := lt_of_lt_of_le (by norm_num) h
  obtain ⟨y, hy⟩ := nonempty_of_measureProb_pos hpos
  have hW : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp at hy
    · exact hW
  rw [acc_reduct G hX x W hxW hW c]
  have hU := circuitMatrix_mem_unitaryGroup G (n := W) c
  have hsub : {y : Fin W → Bool | (List.ofFn y).take 1 = [true]} ⊆
      {y | (List.ofFn y).take m = [false]}ᶜ := by
    intro y hy hy'
    have h1 : (List.ofFn y).take 1 = [false] := take_one_of_take_eq_singleton hy'
    have h2 : (List.ofFn y).take 1 = [true] := hy
    rw [h2] at h1
    simp at h1
  have h2 := measureProb_mono (circuitMatrix G W c) (fun i => x.getD i false) hsub
  rw [measureProb_compl hU] at h2
  linarith

/-- **Circuit acceptance is BQP-hard, given the reduction machine.** Let the gate set `G`
contain the NOT gate, and suppose that for every polynomial `a` and every polynomial-time
uniform family `δ` of circuit descriptions a machine writes, in polynomial time, the program of
the circuit that hardwires the input `x` and then runs the steps of `δ |x|` that fit into
`|x| + a(|x|)` qubits. Then the circuit acceptance problem over `G` is BQP-hard over `G`. -/
theorem isBQPHard_problem_of (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate)
    (hRed : ∀ (a : Polynomial ℕ) (δ : ℕ → List (Fin N × ℕ)),
      InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ →
      ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ x : List Bool,
        OutputsWithin M x
          (progCode (reduct (fun i => (G i).1) iX (x.length + a.eval x.length) x (δ x.length)))
          (p.eval x.length)) :
    IsBQPHard G (problem G) := by
  refine ⟨1, fun C Y No hP => ?_⟩
  obtain ⟨a, g, δ, -, hδ, hprob⟩ := hP
  obtain ⟨M, p, hM⟩ := hRed a δ hδ
  refine polyTimeTuringReducibleRel_of_karp
    (fun x => progCode (reduct (fun i => (G i).1) iX (x.length + a.eval x.length) x (δ x.length)))
    M p hM (1 + C) (fun x _ => ?_) (fun x u _ hu => ?_)
  · obtain ⟨u, hu, hlen⟩ := exists_problem_answer G
      (reduct (fun i => (G i).1) iX (x.length + a.eval x.length) x (δ x.length))
    refine ⟨u, hu, ?_⟩
    rw [hlen, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.le_add_right 1 _
  · obtain ⟨hyes, hno⟩ := hu _ rfl
    refine ⟨fun hx => hyes ?_, fun hx => hno ?_⟩
    · refine acc_reduct_ge G hX x (Nat.le_add_right _ _) (δ x.length)
        (x.length + a.eval x.length - g.eval x.length)
        ((hprob x).trans (measureProb_mono _ _ fun y hy => ?_))
      exact hy.1 hx
    · refine acc_reduct_le G hX x (Nat.le_add_right _ _) (δ x.length)
        (x.length + a.eval x.length - g.eval x.length)
        ((hprob x).trans (measureProb_mono _ _ fun y hy => ?_))
      exact hy.2 hx

end Complexity.CircuitAcceptance
