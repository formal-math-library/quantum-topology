import Canon.Complexity.BQP
import Canon.Complexity.Basic.Sanity
import Canon.Complexity.ClassP
import Canon.Complexity.ComputableNumber.Sanity
import Canon.Complexity.Oracle.Sanity
import Canon.Quantum.Circuit.Sanity
import Canon.Lemmas.Analysis.SinDigits
import Canon.Lemmas.Complexity.CircuitAcceptance.Complete
import Canon.Lemmas.Complexity.CircuitAcceptance.Examples
import Canon.Lemmas.Complexity.KarpPost
import Canon.Lemmas.Complexity.NaturalValued
import Canon.Lemmas.Complexity.UniversalBQP.Independence
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.Countable
import Canon.Lemmas.TM2.HeadTest
import Canon.Lemmas.TM2.Repeat
import Mathlib.Data.Finsupp.Encodable

/-!
# Tests for the complexity class BQP

* `Complexity.InBQP.circuitCode`: a value, the description determines the circuit.
* `Complexity.IsBQPHard.shortAnswers`: values, bounds above all answers.
* `Complexity.InBQP.SolvedWith`: constant families of circuits; monotonicity in the threshold and
  in the problem; short answers; over the empty gate set all thresholds in `(0, 1]` agree.
* `Complexity.InBQP`: copying the input and reading its first letter are in BQP over every gate
  set; so is writing `n (n - 1) / 2` zeros after the input, for which the polynomials of
  `Complexity.InBQP.SolvedWith`, with natural coefficients, are not enough; monotonicity in the
  problem; further letters after the answers; unsolvable instances and exponentially long answers
  are out; the circuits have polynomially many gates; the form of the source's definition for
  function problems, as a sum over the garbage strings.
* Circuits with gates: the negation of the first letter through a NOT gate, through the
  interference `H T⁴ H = X` over the standard gate set, and with bounded error through a
  reflection with rational entries; a fair coin (the Hadamard gate alone) is not enough to
  answer `true`; the standard gate set is finite and universal with efficiently computable
  entries; more generally no gate whose powers send `|0⟩` to `|1⟩` with probability less than
  `3/4` is enough; a circuit gives at most one answer with probability `3/4`; uniformity: over
  every gate set, negating the first letter on the lengths where a function `f` holds is not in
  BQP for some `f`.
* `Complexity.InPromiseBQP`: the yes-instances and the no-instances of a promise problem in BQP
  are disjoint; stronger promises are easier; the first letter is decided over every gate set;
  the link with `Complexity.InBQP`; polynomials with natural values in place of natural
  coefficients give the same promise problems; the threshold `2/3`: no gate whose powers send
  `|0⟩` to `|1⟩` with probability less than `2/3`, in particular a fair coin, decides the promise
  problem whose inputs are all yes-instances.
* A gate with an angle that no machine computes: over the rotation by a suitable angle, the
  promise problem decided by repeating the rotation is in BQP and is decided by no machine.
* The empty gate set: the problems in BQP are exactly those solved by padding the input with
  zeros and cutting the result, the promise problems in BQP are those decided by the first
  letter.
* `Complexity.IsBQPHard`: over every gate set there is a hard problem, which holds a tagged copy
  of every promise problem in BQP; over the empty gate set every problem with a finite answer
  alphabet is hard; a hard problem that is solved in classical polynomial time, or that has no
  instances, makes BQP classical; for problems with polynomially short answers hardness is the
  plain reducibility of every promise problem in BQP, and in general hardness for every bound
  that leaves an answer to each instance; hardness moves along reductions from a problem with an
  answer on every word; restrictions; answers over an infinite alphabet; over the rotation by a
  suitable angle no problem solved in FP is hard, in particular none with an answer that is
  valid on every instance, and not the problem without instances.
* `Complexity.IsBQPComplete`: outside the source's universal gate sets, over no gates, the
  complete problems are just those in BQP; a hard problem that is not
  complete; a complete problem in FP makes BQP classical; over the rotation by a suitable angle,
  copying the input is in BQP and not complete; a complete problem has a polynomially short
  answer on every instance, so the problem without instances and exponentially long answers are
  complete over no gate set; completeness moves along reductions inside BQP.
* A gate set with a gate: over one one-qubit gate whose powers never move a basis state to the
  other one with probability `2/3`, such as the Hadamard gate, the promise problems in BQP are
  those decided by the first letter, with either threshold, and every problem is hard; such gate
  sets are not universal, and completeness over them is only membership: the constant answer
  `true` is hard and not complete over the Hadamard gate alone.
* A universal gate set over which circuit acceptance is hard and the problem without instances
  is not.
* The two thresholds: a hard problem is hard for the promise problems in BQP with the threshold
  `3/4` of `Complexity.InBQP`; a complete problem is in BQP and every promise problem in BQP,
  both with that threshold, is reducible to it.
* The circuit acceptance problem: given the program of a quantum circuit, say whether its first
  qubit is measured as `1` with probability at least `2/3` or at most `1/3`. It is in BQP over
  every gate set of gates on at most three qubits that contains the NOT, SWAP and Fredkin
  gates, BQP-hard over every gate set that contains the NOT gate, hence BQP-complete over the
  universal gate set of the Hadamard, `π/8`, controlled NOT, NOT, SWAP and Fredkin gates, whose
  entries are efficiently computable; its valid answers on the programs of the circuit without
  steps, of one NOT gate and of one Hadamard gate; a solver in FP for it would put BQP within
  classical polynomial time. It stays BQP-complete when `n (n - 1) / 2` letters are to follow the
  answer on a word of length `n`; polynomials with natural coefficients are not enough for this
  complete problem. Over these gate sets the two thresholds give one notion: a problem
  is hard, or complete, exactly when the promise problems in BQP with the threshold `3/4` are
  reducible to it, since circuit acceptance, to which those with the threshold `2/3` reduce, is
  decided with probability `3/4`.
* Classical polynomial time: over every universal gate set with efficiently computable entries,
  BQP contains the functions in FP and the languages in P.
* The gate set and the threshold: the functions in BQP, the promise problems in BQP and the BQP-hard
  problems are the same for all universal gate sets with efficiently computable entries; every
  number between `1/2` and `1` can stand in place of the thresholds `3/4` and `2/3`.
-/

namespace Complexity

open Quantum Turing

/-! ### Plumbing -/

theorem circuitCode_nil {N : ℕ} : InBQP.circuitCode ([] : List (Fin N × ℕ)) = [] :=
  rfl

theorem circuitCode_cons {N : ℕ} (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    InBQP.circuitCode (s :: c) =
      List.replicate s.1 true ++ false :: (List.replicate s.2 true ++ [false]) ++
        InBQP.circuitCode c :=
  List.flatMap_cons

theorem replicate_true_append_false_inj {i j : ℕ} {l l' : List Bool}
    (h : List.replicate i true ++ false :: l = List.replicate j true ++ false :: l') :
    i = j ∧ l = l' := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j => simp [List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- Property: the description determines the circuit. -/
theorem circuitCode_injective {N : ℕ} : Function.Injective (InBQP.circuitCode (N := N)) := by
  intro c
  induction c with
  | nil =>
    intro c' h
    cases c' with
    | nil => rfl
    | cons s' c' =>
      rw [circuitCode_nil, circuitCode_cons] at h
      cases hs : (s'.1 : ℕ) <;> simp [hs, List.replicate_succ] at h
  | cons s c ih =>
    intro c' h
    cases c' with
    | nil =>
      rw [circuitCode_nil, circuitCode_cons] at h
      cases hs : (s.1 : ℕ) <;> simp [hs, List.replicate_succ] at h
    | cons s' c' =>
      rw [circuitCode_cons, circuitCode_cons] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨h1, h⟩ := replicate_true_append_false_inj h
      obtain ⟨h2, h⟩ := replicate_true_append_false_inj h
      rw [ih h, Prod.ext (Fin.ext h1) h2]

/-- Every constant family of circuits is written in polynomial time. -/
theorem inFP_const_circuit {N : ℕ} (c : List (Fin N × ℕ)) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode fun _ => c :=
  inFP_const (fun n : ℕ => List.replicate n true) (InBQP.circuitCode (N := N))
    (List.replicate_left_injective true) circuitCode_injective c

/-- A constant family of circuits that succeeds with probability at least `θ` on every input
solves the problem with probability at least `θ`. -/
theorem InBQP.SolvedWith.of_const {N : ℕ} {G : Fin N → Quantum.Gate} {θ : ℝ}
    {R : List Bool → List Bool → Prop} (a g : Polynomial ℕ) (c : List (Fin N × ℕ))
    (hg : ∀ n, g.eval n ≤ n + a.eval n)
    (h : ∀ x : List Bool, θ ≤ Quantum.measureProb
      (Quantum.circuitMatrix G (x.length + a.eval x.length) c) (fun i => x.getD i false)
      {y | R x ((List.ofFn y).take (x.length + a.eval x.length - g.eval x.length))}) :
    InBQP.SolvedWith G θ R :=
  ⟨a, g, fun _ => c, hg, inFP_const_circuit c, h⟩

/-- The basis state that a circuit starts from: the input followed by zeros. -/
theorem ofFn_getD (x : List Bool) (k : ℕ) :
    List.ofFn (fun i : Fin (x.length + k) => x.getD i false) = x ++ List.replicate k false := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn]
  by_cases hi : i < x.length
  · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate,
      List.getD_eq_default _ _ (by omega)]

/-! ### Descriptions of circuits -/

/-- Value: the description of the two-step circuit with the gate `2` on the qubits from `1` on and
then the gate `0` on the qubits from `0` on. -/
theorem circuitCode_example :
    InBQP.circuitCode [((2 : Fin 3), 1), (0, 0)] =
      [true, true, false, true, false, false, false] := by
  decide

/-- Property: the description of a circuit is at least twice as long as the circuit. -/
theorem length_le_length_circuitCode {N : ℕ} (c : List (Fin N × ℕ)) :
    2 * c.length ≤ (InBQP.circuitCode c).length := by
  induction c with
  | nil => simp
  | cons s c ih =>
    rw [circuitCode_cons]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega

/-! ### Short answers -/

/-- Value: an answer of one letter to an instance of one letter is within the bound `n + 1`. -/
theorem shortAnswers_example :
    IsBQPHard.shortAnswers (Polynomial.X + 1) (fun x y : List Bool => y.head? = x.head?) [true]
      [true] := by
  simp [IsBQPHard.shortAnswers]

/-- Value: an answer of three letters to an instance of one letter is beyond the bound `n + 1`,
though it is valid for the unrestricted problem. -/
theorem not_shortAnswers_example :
    ¬ IsBQPHard.shortAnswers (Polynomial.X + 1) (fun x y : List Bool => y.head? = x.head?) [true]
      [true, false, false] := by
  simp [IsBQPHard.shortAnswers]

/-- Property: a bound above the lengths of all valid answers does not change the problem. -/
theorem shortAnswers_eq_self {Γ Γ' : Type} (B : Polynomial ℕ) {R : List Γ → List Γ' → Prop}
    (h : ∀ x y, R x y → y.length ≤ B.eval x.length) : IsBQPHard.shortAnswers B R = R := by
  funext x y
  exact propext ⟨fun hy => hy.1, fun hy => ⟨hy, h x y hy⟩⟩

/-- Property: restricting twice is restricting to the smaller bound; in particular restricting
twice with the same bound is restricting once. -/
theorem shortAnswers_shortAnswers {Γ Γ' : Type} (B : Polynomial ℕ)
    (R : List Γ → List Γ' → Prop) :
    IsBQPHard.shortAnswers B (IsBQPHard.shortAnswers B R) = IsBQPHard.shortAnswers B R :=
  shortAnswers_eq_self B fun _ _ hy => hy.2

/-! ### Problems in BQP -/

section InBQP

variable {N : ℕ} {G : Fin N → Quantum.Gate} {R R' : List Bool → List Bool → Prop} {θ θ' : ℝ}

/-- Property: a problem that is solved with probability at least `θ` is solved with every smaller
probability, and stays so when more answers become valid. -/
theorem InBQP.SolvedWith.mono (h : InBQP.SolvedWith G θ R) (hθ : θ' ≤ θ)
    (hR : ∀ x y, R x y → R' x y) : InBQP.SolvedWith G θ' R' := by
  obtain ⟨a, g, δ, hg, hδ, hP⟩ := h
  exact ⟨a, g, δ, hg, hδ,
    fun x => hθ.trans ((hP x).trans (measureProb_mono _ _ fun y hy => hR _ _ hy))⟩

/-- Property: a problem in BQP stays in BQP when more answers become valid. -/
theorem InBQP.mono (h : InBQP G R) (hR : ∀ x y, R x y → R' x y) : InBQP G R' := by
  obtain ⟨a, g, m, P, Q, δ, ha, hg, hm, hδ, hP⟩ := h
  exact ⟨a, g, m, P, Q, δ, ha, hg, hm, hδ,
    fun x => (hP x).trans (measureProb_mono _ _ fun y hy => hR _ _ hy)⟩

/-- The function form of a promise problem accepts every answer on an input, or only answers of
one letter. -/
theorem promise_length (Y No : Set (List Bool)) (x : List Bool) :
    (∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) ∨
      ∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) → y.length = 1 := by
  by_cases hY : x ∈ Y
  · exact Or.inr fun y hy => by rw [hy.1 hY]; rfl
  by_cases hNo : x ∈ No
  · exact Or.inr fun y hy => by rw [hy.2 hNo]; rfl
  · exact Or.inl fun y => ⟨fun h => (hY h).elim, fun h => (hNo h).elim⟩

/-- Link between the two thresholds: a promise problem whose function form, answering `[true]` on
the yes-instances and `[false]` on the no-instances, is in BQP in the sense of the source
(probability `3/4`) is a promise problem in BQP (probability `2/3`). -/
theorem InBQP.inPromiseBQP {Y No : Set (List Bool)}
    (h : InBQP G fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) :
    InPromiseBQP G Y No :=
  InBQP.SolvedWith.mono (h.solvedWith (k := fun _ => 1) 1 (fun n => by simp) (promise_length Y No))
    (by norm_num) fun _ _ hy => hy

/-- Example: the problem for which every answer is valid is in BQP, whatever the gate set. -/
theorem inBQP_true (G : Fin N → Quantum.Gate) : InBQP G fun _ _ => True :=
  InBQP.SolvedWith.inBQP <| InBQP.SolvedWith.of_const 0 0 [] (fun n => by simp) fun x => by
    rw [circuitMatrix_nil]
    exact le_trans (by norm_num) (measureProb_univ (one_mem _) _).ge

/-- Property: a problem that is solved with a positive probability has, on every input, a valid
answer of length at most polynomial in the length of the input. -/
theorem InBQP.SolvedWith.exists_short_answer (hθ : 0 < θ) (h : InBQP.SolvedWith G θ R) :
    ∃ q : Polynomial ℕ, ∀ x, ∃ y, R x y ∧ y.length ≤ q.eval x.length := by
  obtain ⟨a, g, δ, -, -, hP⟩ := h
  refine ⟨Polynomial.X + a, fun x => ?_⟩
  by_contra hx
  have hempty : {y : Fin (x.length + a.eval x.length) → Bool |
      R x ((List.ofFn y).take (x.length + a.eval x.length - g.eval x.length))} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => hx ⟨_, hy, ?_⟩
    simp only [List.length_take, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_X]
    omega
  have := hP x
  rw [hempty] at this
  simp [measureProb] at this
  linarith

/-- Property: a problem in BQP has, on every input, a valid answer of length at most polynomial in
the length of the input. -/
theorem InBQP.exists_short_answer (h : InBQP G R) :
    ∃ q : Polynomial ℕ, ∀ x, ∃ y, R x y ∧ y.length ≤ q.eval x.length := by
  obtain ⟨a, g, m, P, Q, δ, ha, -, hm, -, hP⟩ := h
  obtain ⟨A, hA⟩ := exists_le_eval P ha
  refine ⟨Polynomial.X + A, fun x => ?_⟩
  obtain ⟨y, hy⟩ := nonempty_of_measureProb_pos (lt_of_lt_of_le (by norm_num) (hP x))
  refine ⟨_, hy, ?_⟩
  have h₁ := hA x.length
  simp only [List.length_take, List.length_ofFn, Polynomial.eval_add, Polynomial.eval_X]
  omega

/-- Non-example: a problem with an instance without valid answer is not in BQP. -/
theorem not_inBQP_of_unsolvable {N : ℕ} (G : Fin N → Quantum.Gate)
    (R : List Bool → List Bool → Prop) (x : List Bool) (hx : ∀ y, ¬ R x y) : ¬ InBQP G R :=
  fun h => by
  obtain ⟨q, hq⟩ := h.exists_short_answer
  obtain ⟨y, hy, -⟩ := hq x
  exact hx y hy

/-- Non-example: writing `2 ^ n` letters on inputs of length `n` is not in BQP: the answer is
read off a register of polynomially many qubits. -/
theorem not_inBQP_exponential (G : Fin N → Quantum.Gate) :
    ¬ InBQP G fun x y => y.length = 2 ^ x.length := fun h => by
  obtain ⟨q, hq⟩ := h.exists_short_answer
  obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
  obtain ⟨y, hy, hy'⟩ := hq (List.replicate n true)
  simp only [List.length_replicate] at hy hy'
  omega

/-- Example: copying the input is in BQP, whatever the gate set: the circuit without gates on `n`
qubits returns the input with certainty. -/
theorem inBQP_id {N : ℕ} (G : Fin N → Quantum.Gate) : InBQP G fun x y => y = x :=
  InBQP.SolvedWith.inBQP <| InBQP.SolvedWith.of_const 0 0 [] (fun n => by simp) fun x => by
    rw [circuitMatrix_nil, measureProb_one, Set.indicator_of_mem]
    · norm_num
    · simp only [Set.mem_ofPred_eq, ofFn_getD]
      simp

/-- Example: returning the first letter of the input (`false` for the empty input) is in BQP,
whatever the gate set: one ancilla, no gate, and the first qubit is read. -/
theorem inBQP_firstLetter {N : ℕ} (G : Fin N → Quantum.Gate) :
    InBQP G fun x y => y = [x.getD 0 false] := by
  refine InBQP.SolvedWith.inBQP <|
    InBQP.SolvedWith.of_const 1 Polynomial.X [] (fun n => by simp) fun x => ?_
  rw [circuitMatrix_nil, measureProb_one, Set.indicator_of_mem]
  · norm_num
  · simp only [Set.mem_ofPred_eq, ofFn_getD]
    cases x with
    | nil => simp
    | cons b t =>
      simp only [List.length_cons, Polynomial.eval_one, Polynomial.eval_X, List.getD_cons_zero]
      rw [Nat.add_sub_cancel_left]
      rfl

/-- Example: copying the input of length `n` and writing `n (n - 1) / 2` zeros after it is in BQP,
whatever the gate set: `n (n - 1) / 2` ancillas, no gate and no garbage. The number of ancillas is
a polynomial with natural values and without natural coefficients. -/
theorem inBQP_append_choose {N : ℕ} (G : Fin N → Quantum.Gate) :
    InBQP G fun x y => y = x ++ List.replicate (x.length.choose 2) false := by
  refine ⟨fun n => n.choose 2, fun _ => 0, fun n => n + n.choose 2,
    Polynomial.C 2⁻¹ * Polynomial.X * (Polynomial.X - 1), 0, fun _ => [], fun n => ?_,
    fun n => by simp, fun n => rfl, inFP_const_circuit [], fun x => ?_⟩
  · rw [Nat.cast_choose_two]
    simp
    ring
  · rw [circuitMatrix_nil, measureProb_one, Set.indicator_of_mem]
    · norm_num
    · simp only [Set.mem_ofPred_eq, ofFn_getD]
      exact List.take_of_length_le (by simp)

/-- Property: with numbers of ancillary and garbage qubits that are polynomials with natural
coefficients, the length of the answers is a polynomial with integer coefficients. If the valid
answers on `x` all have length `k` and those on `x'` all have length `k'`, then `|x| - |x'|`
divides `k - k'`. -/
theorem InBQP.SolvedWith.sub_dvd_sub (hθ : 0 < θ) (h : InBQP.SolvedWith G θ R) {x x' : List Bool}
    {k k' : ℕ} (hx : ∀ y, R x y → y.length = k) (hx' : ∀ y, R x' y → y.length = k') :
    (x.length : ℤ) - x'.length ∣ (k : ℤ) - k' := by
  obtain ⟨a, g, δ, hg, -, hP⟩ := h
  have hlen {z : List Bool} {l : ℕ} (hz : ∀ y, R z y → y.length = l) :
      (l : ℤ) = (Polynomial.X + a.map (Nat.castRingHom ℤ) - g.map (Nat.castRingHom ℤ)).eval
        (z.length : ℤ) := by
    obtain ⟨y, hy⟩ := nonempty_of_measureProb_pos (hθ.trans_le (hP z))
    have h₁ := hz _ hy
    have h₂ := hg z.length
    simp only [List.length_take, List.length_ofFn] at h₁
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast_map, Polynomial.eval_natCast_map, eq_natCast, eq_natCast, Nat.cast_id]
    omega
  rw [hlen hx, hlen hx']
  exact Polynomial.sub_dvd_eval_sub _ _ _

/-- Non-example: with numbers of ancillary and garbage qubits that are polynomials with natural
coefficients, writing `n (n - 1) / 2` zeros after the input is not solved with any probability
`θ > 0`, over no gate set. -/
theorem not_solvedWith_append_choose {N : ℕ} (G : Fin N → Quantum.Gate) {θ : ℝ} (hθ : 0 < θ) :
    ¬ InBQP.SolvedWith G θ fun x y => y = x ++ List.replicate (x.length.choose 2) false := by
  intro h
  have h' := h.sub_dvd_sub hθ (x := [false, false]) (x' := []) (k := 3) (k' := 0)
    (fun y hy => by rw [hy]; rfl) fun y hy => by rw [hy]; rfl
  norm_num at h'

/-- Property (padding): a problem in BQP stays in BQP when its answers are to be followed by `e(n)`
letters, whatever they are, for a polynomial `e` with natural values. -/
theorem InBQP.append_letters (h : InBQP G R) {e : ℕ → ℕ} (E : Polynomial ℚ)
    (he : ∀ n : ℕ, (e n : ℚ) = E.eval (n : ℚ)) :
    InBQP G fun x y => ∃ u v, y = u ++ v ∧ R x u ∧ v.length = e x.length := by
  obtain ⟨a, g, m, P, Q, δ, ha, hg, hm, hδ, hP⟩ := h
  refine ⟨fun n => a n + e n, g, fun n => m n + e n, P + E, Q, _, fun n => by simp [ha, he], hg,
    fun n => by have := hm n; simp only; omega, inFP_filter_fits G P ha hδ,
    fun x => (hP x).trans ?_⟩
  have hW : 0 + (x.length + a x.length) ≤ x.length + (a x.length + e x.length) := by omega
  rw [circuitMatrix_eq_place_of_fits G hW _ fun s hs => by simpa using (List.mem_filter.1 hs).2,
    Register.measureProb_place_zero, circuitMatrix_filter_fits]
  have hw : (Register.window hW fun i => x.getD i false) =
      fun i : Fin (x.length + a x.length) => x.getD i false := by
    funext i
    simp [Register.window]
  rw [hw]
  refine measureProb_mono _ _ fun y hy => ?_
  have hmn := hm x.length
  refine ⟨_, _, (List.take_append_drop (m x.length) _).symm, ?_, ?_⟩
  · rw [List.take_take, min_eq_left (Nat.le_add_right _ _), take_ofFn_splice hW _ _ (by omega)]
    exact hy
  · simp only [List.length_drop, List.length_take, List.length_ofFn]
    omega

/-- Property: the circuits of a problem in BQP have polynomially many gates: the family of
circuits can be chosen with at most `q n` steps on inputs of length `n`, for a polynomial `q`. -/
theorem InBQP.exists_size_le (h : InBQP G R) :
    ∃ (a m : ℕ → ℕ) (q : Polynomial ℕ) (δ : ℕ → List (Fin N × ℕ)),
      (∀ n, (δ n).length ≤ q.eval n) ∧
      ∀ x : List Bool, 3 / 4 ≤ Quantum.measureProb
        (Quantum.circuitMatrix G (x.length + a x.length) (δ x.length)) (fun i => x.getD i false)
        {y | R x ((List.ofFn y).take (m x.length))} := by
  obtain ⟨a, g, m, P, Q, δ, -, -, -, hδ, hP⟩ := h
  obtain ⟨q, hq⟩ := hδ.exists_length_out_le
  refine ⟨a, m, q, δ, fun n => ?_, hP⟩
  have h1 := hq n
  have h2 := length_le_length_circuitCode (δ n)
  simp only [List.length_replicate] at h1
  omega

end InBQP

/-- The source's form of the definition (Rowell and Wang, Definition 3.4), for a function problem
`f` whose values on inputs of length `n` have length `m(n)`: there are polynomials `a` and `g`
with natural values and `n + a(n) = m(n) + g(n)`, and a polynomial-time family `δ` of circuits such
that, in the state `U_{δ(n)} |x, 0^{a(n)}⟩ = ∑ a_I |I⟩`, the sum of `|a_I|²` over the basis states
`|I⟩ = |f(x), z⟩`, `z` a string of `g(n)` bits, is at least `3/4`. -/
theorem inBQP_function_iff {N : ℕ} (G : Fin N → Quantum.Gate)
    (f : List Bool → List Bool) (m : ℕ → ℕ) (hf : ∀ x, (f x).length = m x.length) :
    InBQP G (fun x y => y = f x) ↔
      ∃ (a g : ℕ → ℕ) (P Q : Polynomial ℚ) (δ : ℕ → List (Fin N × ℕ)),
        (∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)) ∧ (∀ n : ℕ, (g n : ℚ) = Q.eval (n : ℚ)) ∧
        (∀ n, n + a n = m n + g n) ∧
        InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
        ∀ x : List Bool, 3 / 4 ≤ ∑ z : Fin (g x.length) → Bool,
          Complex.normSq (Quantum.circuitMatrix G (x.length + a x.length) (δ x.length)
            (fun i => (f x ++ List.ofFn z).getD i false)
            (fun i => (x ++ List.replicate (a x.length) false).getD i false)) := by
  have hx0 : ∀ (x : List Bool) (k : ℕ),
      (fun i : Fin (x.length + k) => (x ++ List.replicate k false).getD i false) =
        fun i : Fin (x.length + k) => x.getD i false := by
    intro x k
    funext i
    by_cases hi : (i : ℕ) < x.length
    · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega),
        List.getElem_replicate, List.getD_eq_default _ _ (by omega)]
  constructor
  · rintro ⟨a, g, m', P, Q, δ, ha, hg, hm', hδ, hP⟩
    have hm : ∀ x : List Bool, m' x.length = m x.length := by
      intro x
      obtain ⟨y, hy⟩ := nonempty_of_measureProb_pos
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (hP x))
      have h1 := congrArg List.length hy
      have h2 := hm' x.length
      rw [hf x] at h1
      simp only [List.length_take, List.length_ofFn] at h1
      omega
    refine ⟨a, g, P, Q, δ, ha, hg, fun n => ?_, hδ, fun x => ?_⟩
    · have h1 := hm (List.replicate n false)
      have h2 := hm' n
      simp only [List.length_replicate] at h1
      omega
    · have h1 := hP x
      have h2 := hm' x.length
      rw [measureProb_take_eq_sum (g := g x.length) (by omega) _ _ (f x)
        (by rw [hf x, hm x])] at h1
      rw [hx0]
      exact h1
  · rintro ⟨a, g, P, Q, δ, ha, hg, hmg, hδ, hS⟩
    refine ⟨a, g, m, P, Q, δ, ha, hg, hmg, hδ, fun x => ?_⟩
    have h1 := hS x
    have h2 := hmg x.length
    rw [hx0] at h1
    rw [measureProb_take_eq_sum (g := g x.length) (by omega) _ _ (f x) (hf x)]
    exact h1

/-! ### Promise problems in BQP -/

section InPromiseBQP

variable {N : ℕ} {G : Fin N → Quantum.Gate} {Y No Y' No' : Set (List Bool)}

/-- Property: a promise problem in BQP stays in BQP when the promise is strengthened. -/
theorem InPromiseBQP.mono (h : InPromiseBQP G Y No) (hY : Y' ⊆ Y) (hNo : No' ⊆ No) :
    InPromiseBQP G Y' No' :=
  InBQP.SolvedWith.mono h le_rfl fun _ _ hy => ⟨fun hx => hy.1 (hY hx), fun hx => hy.2 (hNo hx)⟩

/-- Property: no input of a promise problem in BQP is both a yes-instance and a no-instance. -/
theorem InPromiseBQP.disjoint (h : InPromiseBQP G Y No) : Disjoint Y No := by
  rw [Set.disjoint_left]
  intro x hxY hxNo
  obtain ⟨q, hq⟩ := InBQP.SolvedWith.exists_short_answer (by norm_num) h
  obtain ⟨y, hy, -⟩ := hq x
  have h1 := hy.1 hxY
  have h2 := hy.2 hxNo
  rw [h1] at h2
  simp at h2

/-- Link with the polynomials of `Complexity.InBQP`: for promise problems it makes no difference
whether the numbers of ancillary and garbage qubits are polynomials with natural coefficients or
with natural values. -/
theorem inPromiseBQP_iff_natural_values (G : Fin N → Quantum.Gate) (Y No : Set (List Bool)) :
    InPromiseBQP G Y No ↔
      ∃ (a g m : ℕ → ℕ) (P Q : Polynomial ℚ) (δ : ℕ → List (Fin N × ℕ)),
        (∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)) ∧ (∀ n : ℕ, (g n : ℚ) = Q.eval (n : ℚ)) ∧
        (∀ n, n + a n = m n + g n) ∧
        InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
        ∀ x : List Bool, 2 / 3 ≤ Quantum.measureProb
          (Quantum.circuitMatrix G (x.length + a x.length) (δ x.length)) (fun i => x.getD i false)
          {y | (x ∈ Y → (List.ofFn y).take (m x.length) = [true]) ∧
            (x ∈ No → (List.ofFn y).take (m x.length) = [false])} := by
  have h23 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
  rw [h23]
  constructor
  · rintro ⟨a, g, δ, hg, hδ, hP⟩
    exact ⟨fun n => a.eval n, fun n => g.eval n, fun n => n + a.eval n - g.eval n, _, _, δ,
      natCast_eval_eq a, natCast_eval_eq g, fun n => (Nat.sub_add_cancel (hg n)).symm, hδ, hP⟩
  · rintro ⟨a, g, m, P, Q, δ, ha, -, hm, hδ, hP⟩
    exact InBQP.SolvedWith.of_natural_values (by norm_num) (by norm_num) P ha
      (fun n => by have := hm n; omega) (k := fun _ => 1) 1 (fun n => by simp) hδ hP
      (promise_length Y No)

/-- Non-example: a promise problem with an input that is both a yes-instance and a no-instance is
not in BQP. -/
theorem not_inPromiseBQP_of_mem_inter (G : Fin N → Quantum.Gate) {x : List Bool} (hY : x ∈ Y)
    (hNo : x ∈ No) : ¬ InPromiseBQP G Y No :=
  fun h => Set.disjoint_left.1 h.disjoint hY hNo

/-- Example: deciding whether the input begins with the letter `true` is in BQP, whatever the
gate set: the first qubit is read without applying any gate. -/
theorem inPromiseBQP_firstLetter {N : ℕ} (G : Fin N → Quantum.Gate) :
    InPromiseBQP G {x | x.getD 0 false = true} {x | x.getD 0 false = false} :=
  InBQP.inPromiseBQP <| (inBQP_firstLetter G).mono fun x y hy =>
    ⟨fun hx => by rw [hy, show x.getD 0 false = true from hx],
      fun hx => by rw [hy, show x.getD 0 false = false from hx]⟩

/-- Example: the promise problem without instances is in BQP, whatever the gate set. -/
theorem inPromiseBQP_empty (G : Fin N → Quantum.Gate) : InPromiseBQP G ∅ ∅ :=
  InBQP.inPromiseBQP <| (inBQP_true G).mono fun _ _ _ => ⟨fun h => h.elim, fun h => h.elim⟩

end InPromiseBQP

/-! ### Circuits with gates -/

/-- The first measured bit as a word. -/
theorem take_one_ofFn {K : ℕ} (hK : 0 < K) (y : Fin K → Bool) :
    (List.ofFn y).take 1 = [y ⟨0, hK⟩] := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  obtain rfl : i = 0 := by simpa using h₂
  simp

/-- A circuit that acts on every register as a one-qubit matrix `V` on the first qubit, where `V`
sends each basis state `|b⟩` to `|r b⟩` with probability at least `3/4`, puts the problem of
applying `r` to the first letter of the input in BQP. -/
theorem inBQP_of_circuitMatrix_eq_placeGate {N : ℕ} (G : Fin N → Quantum.Gate)
    (c : List (Fin N × ℕ)) (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (hc : ∀ (K : ℕ) (hK : 0 + 1 ≤ K), circuitMatrix G K c = placeGate V K 0 hK)
    (r : Bool → Bool) (h : ∀ b, 1 - 1 / 4 ≤ Complex.normSq (V (fun _ => r b) (fun _ => b))) :
    InBQP G fun x y => y = [r (x.getD 0 false)] := by
  refine InBQP.SolvedWith.inBQP <|
    InBQP.SolvedWith.of_const 1 Polynomial.X c (fun n => by simp) fun x => ?_
  have hK : 0 + 1 ≤ x.length + (1 : Polynomial ℕ).eval x.length := by simp
  have hm : x.length + (1 : Polynomial ℕ).eval x.length -
      (Polynomial.X : Polynomial ℕ).eval x.length = 1 := by simp
  have hA : {y : Fin (x.length + (1 : Polynomial ℕ).eval x.length) → Bool |
      (List.ofFn y).take (x.length + (1 : Polynomial ℕ).eval x.length -
        (Polynomial.X : Polynomial ℕ).eval x.length) = [r (x.getD 0 false)]} =
      {y | y ⟨0, by omega⟩ = r (x.getD 0 false)} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hm, take_one_ofFn (by omega)]
    simp
  rw [hc _ hK, hA, measureProb_placeGate_first]
  exact h _

/-- A circuit of one step, with its gate on the first qubits of the register, is the matrix of
the gate placed there. -/
theorem circuitMatrix_single_zero (g : Quantum.Gate) (K : ℕ) (hK : 0 + g.1 ≤ K) :
    circuitMatrix ![g] K [(0, 0)] = placeGate g.2.1 K 0 hK := by
  rw [circuitMatrix_cons, circuitMatrix_nil, one_mul]
  unfold stepMatrix
  rw [dif_pos (by simpa using hK)]
  rfl

/-- Example: the negation of the first letter is in BQP over the NOT gate: the circuit of one
NOT gate on the first qubit answers with certainty. -/
theorem inBQP_not_xGate : InBQP ![xGate] fun x y => y = [!(x.getD 0 false)] :=
  inBQP_of_circuitMatrix_eq_placeGate ![xGate] [(0, 0)] xMatrix
    (fun K hK => circuitMatrix_single_zero xGate K hK) (fun b => !b) fun b => by
      cases b <;> norm_num [xMatrix]

/-- Example (interference): the negation of the first letter is in BQP over the standard gate
set: the circuit applies a Hadamard gate, four `π/8` gates and a Hadamard gate to the first
qubit, and `H T⁴ H = X` answers with certainty. -/
theorem inBQP_not_standardGates : InBQP standardGates fun x y => y = [!(x.getD 0 false)] := by
  refine inBQP_of_circuitMatrix_eq_placeGate standardGates
    [(0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0)] xMatrix (fun K hK => ?_) (fun b => !b)
    fun b => by cases b <;> norm_num [xMatrix]
  have hH : stepMatrix standardGates K (0, 0) = placeGate hMatrix K 0 hK := by
    unfold stepMatrix
    rw [dif_pos (by simpa [standardGates, hGate] using hK)]
    rfl
  have hT : stepMatrix standardGates K (1, 0) = placeGate tMatrix K 0 hK := by
    unfold stepMatrix
    rw [dif_pos (by simpa [standardGates, tGate] using hK)]
    rfl
  simp only [circuitMatrix_cons, circuitMatrix_nil, one_mul, hH, hT]
  rw [← hMatrix_mul_tMatrix_pow_mul_hMatrix]
  simp only [placeGate_mul, pow_succ, pow_zero, one_mul, mul_assoc]

/-- Example: the hypotheses on the gate set in the source's definition of BQP can be met. The
standard gate set is finite and universal, the entries of its matrices are efficiently computable
numbers, and the negation of the first letter is in BQP over it. -/
theorem exists_universal_gateSet_inBQP :
    ∃ (K : ℕ) (G : Fin K → Quantum.Gate), IsUniversalGateSet G ∧
      (∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) ∧
      InBQP G fun x y => y = [!(x.getD 0 false)] :=
  ⟨3, standardGates, isUniversalGateSet_standardGates, isEfficientlyComputable_standardGates,
    inBQP_not_standardGates⟩

/-- Example (bounded error): the negation of the first letter is in BQP over the gate set of the
reflection `(1/13) [[5, 12], [12, -5]]`: one such gate on the first qubit exchanges the two basis
states with probability `144/169`, which is at least `3/4` and less than one. -/
theorem inBQP_not_reflGate : InBQP ![reflGate] fun x y => y = [!(x.getD 0 false)] :=
  inBQP_of_circuitMatrix_eq_placeGate ![reflGate] [(0, 0)] reflMatrix
    (fun K hK => circuitMatrix_single_zero reflGate K hK) (fun b => !b) fun b => by
      cases b <;> norm_num [reflMatrix, Complex.normSq_eq_norm_sq]

/-- Example (bounded error): deciding whether the input begins with `false` is a promise problem
in BQP over the gate set of the reflection `(1/13) [[5, 12], [12, -5]]`: the circuit errs with
probability `25/169`, which is less than `1/3`. -/
theorem inPromiseBQP_not_reflGate :
    InPromiseBQP ![reflGate] {x | x.getD 0 false = false} {x | x.getD 0 false = true} :=
  InBQP.inPromiseBQP <| inBQP_not_reflGate.mono fun x y hy =>
    ⟨fun hx => by rw [hy, show x.getD 0 false = false from hx]; rfl,
      fun hx => by rw [hy, show x.getD 0 false = true from hx]; rfl⟩

/-- Non-example (thresholds): over the gate set of one one-qubit gate `V`, none of whose powers
sends `|0⟩` to `|1⟩` with probability `θ` or more, the problem whose only valid answer is `[true]`
is not solved with probability `θ > 0`. On the input without letters the register starts from
zeros, and whatever the circuit, its first qubit is measured as `true` with the probability given
by a power of `V`. -/
theorem InBQP.SolvedWith.not_true_of_forall_pow_lt (V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    {θ : ℝ} (hθ : 0 < θ)
    (hV : ∀ e : ℕ, Complex.normSq ((V.1 ^ e) (fun _ => true) (fun _ => false)) < θ) :
    ¬ InBQP.SolvedWith ![(⟨1, V⟩ : Quantum.Gate)] θ fun _ y => y = [true] := by
  rintro ⟨a, g, δ, -, -, hP⟩
  have h := hP []
  by_cases hK : 0 < ([] : List Bool).length + a.eval ([] : List Bool).length
  · obtain ⟨e, he⟩ := measureProb_circuitMatrix_single_gate hK V (δ ([] : List Bool).length)
    have hsub : {y : Fin (([] : List Bool).length + a.eval ([] : List Bool).length) → Bool |
        (List.ofFn y).take (([] : List Bool).length + a.eval ([] : List Bool).length -
          g.eval ([] : List Bool).length) = [true]} ⊆ {y | y ⟨0, hK⟩ = true} := by
      intro y hy
      have h1 := congrArg (fun l => l[0]?) hy
      simp only [List.getElem?_cons_zero] at h1
      rw [List.getElem?_take] at h1
      split_ifs at h1 with hm
      · simp only [List.getElem?_ofFn] at h1
        rw [dif_pos hK] at h1
        exact Option.some.inj h1
    have h2 := (h.trans (measureProb_mono _ _ hsub)).trans_eq (he _ true)
    exact absurd h2 (not_le.2 (by simpa using hV e))
  · have hempty : {y : Fin (([] : List Bool).length + a.eval ([] : List Bool).length) → Bool |
        (List.ofFn y).take (([] : List Bool).length + a.eval ([] : List Bool).length -
          g.eval ([] : List Bool).length) = [true]} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have h1 := congrArg List.length hy
      simp only [List.length_take, List.length_ofFn, List.length_cons, List.length_nil] at h1 hK
      omega
    rw [hempty] at h
    simp [measureProb] at h
    linarith

/-- Non-example (the threshold is `3/4`): over the gate set of one one-qubit gate `V`, none of
whose powers sends `|0⟩` to `|1⟩` with probability `3/4` or more, the problem whose only valid
answer is `[true]` is not in BQP. -/
theorem not_inBQP_true_of_forall_pow_lt (V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (hV : ∀ e : ℕ, Complex.normSq ((V.1 ^ e) (fun _ => true) (fun _ => false)) < 1 - 1 / 4) :
    ¬ InBQP ![(⟨1, V⟩ : Quantum.Gate)] fun _ y => y = [true] := fun h =>
  InBQP.SolvedWith.not_true_of_forall_pow_lt V (by norm_num) hV <|
    h.solvedWith (k := fun _ => 1) 1 (fun n => by simp) fun _ => Or.inr fun y hy => by
      rw [hy]
      rfl

/-- Non-example (the threshold of promise problems is `2/3`): over the gate set of one one-qubit
gate `V`, none of whose powers sends `|0⟩` to `|1⟩` with probability `2/3` or more, the promise
problem whose inputs are all yes-instances is not in BQP. -/
theorem not_inPromiseBQP_univ_of_forall_pow_lt (V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (hV : ∀ e : ℕ, Complex.normSq ((V.1 ^ e) (fun _ => true) (fun _ => false)) < 1 - 1 / 3) :
    ¬ InPromiseBQP ![(⟨1, V⟩ : Quantum.Gate)] Set.univ ∅ := fun h =>
  InBQP.SolvedWith.not_true_of_forall_pow_lt V (by norm_num) hV
    (InBQP.SolvedWith.mono h le_rfl fun x _ hy => hy.1 (Set.mem_univ x))

/-- Non-example (a fair coin is not enough): over the Hadamard gate alone, the problem whose only
valid answer is `[true]` is not in BQP. Whatever the circuit, the first qubit of a register of
zeros is measured as `true` with probability `0` or `1/2`, which is less than `3/4`. -/
theorem not_inBQP_true_hGate : ¬ InBQP ![hGate] fun _ y => y = [true] := by
  refine not_inBQP_true_of_forall_pow_lt ⟨hMatrix, hMatrix_mem_unitaryGroup⟩ fun e => ?_
  rcases hMatrix_pow e with h1 | h1
  · rw [h1, Matrix.one_apply_ne (fun hh => by simpa using congrFun hh 0), map_zero]
    norm_num
  · rw [h1]
    simp [hMatrix, Complex.normSq_eq_norm_sq]
    norm_num

/-- Non-example (a fair coin does not decide): over the Hadamard gate alone, the promise problem
whose inputs are all yes-instances is not in BQP. Whatever the circuit, the first qubit of a
register of zeros is measured as `true` with probability `0` or `1/2`, which is less than
`2/3`. -/
theorem not_inPromiseBQP_univ_hGate : ¬ InPromiseBQP ![hGate] Set.univ ∅ := by
  refine not_inPromiseBQP_univ_of_forall_pow_lt ⟨hMatrix, hMatrix_mem_unitaryGroup⟩ fun e => ?_
  rcases hMatrix_pow e with h1 | h1
  · rw [h1, Matrix.one_apply_ne (fun hh => by simpa using congrFun hh 0), map_zero]
    norm_num
  · rw [h1]
    simp [hMatrix, Complex.normSq_eq_norm_sq]
    norm_num

/-- Property (the threshold is more than one half): a circuit does not give two different answers
with probability at least `3/4` each. -/
theorem measureProb_take_unique {N : ℕ} (G : Fin N → Quantum.Gate) {K : ℕ}
    (c : List (Fin N × ℕ)) (x : Fin K → Bool) (m : ℕ) {v v' : List Bool}
    (h : 1 - 1 / 4 ≤ measureProb (circuitMatrix G K c) x {y | (List.ofFn y).take m = v})
    (h' : 1 - 1 / 4 ≤ measureProb (circuitMatrix G K c) x {y | (List.ofFn y).take m = v'}) :
    v = v' := by
  by_contra hv
  have h3 := measureProb_add_compl (circuitMatrix_mem_unitaryGroup (G := G) (n := K) c) x
    {y | (List.ofFn y).take m = v}
  have h4 := measureProb_mono (circuitMatrix G K c) x
    (A := {y | (List.ofFn y).take m = v'}) (B := {y | (List.ofFn y).take m = v}ᶜ)
    fun y hy hy' => hv (hy'.symm.trans hy)
  linarith

/-- Non-example (uniformity): over every finite gate set, for some `f : ℕ → Bool` the following
problem is not in BQP: negate the first letter of the input when `f` holds at its length, and
return it otherwise. Over the NOT gate every `f` has circuits that solve its problem with
certainty, one NOT gate on the first qubit or no gate. But the families of circuits that machines
write are countably many, a family with its two polynomials solves the problem of one `f` at
most, and the functions `f` are uncountably many. -/
theorem exists_not_inBQP_xor {N : ℕ} (G : Fin N → Quantum.Gate) :
    ∃ f : ℕ → Bool, ¬ InBQP G fun x y => y = [x.getD 0 false ^^ f x.length] := by
  classical
  by_contra hall
  have hall' : ∀ f : ℕ → Bool, ∃ (a g : Polynomial ℕ) (δ : ℕ → List (Fin N × ℕ)),
      (∀ n : ℕ, g.eval n ≤ n + a.eval n) ∧
      InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
      ∀ x : List Bool, 1 - 1 / 4 ≤ measureProb
        (circuitMatrix G (x.length + a.eval x.length) (δ x.length))
        (fun i => x.getD i false)
        {y | (List.ofFn y).take (x.length + a.eval x.length - g.eval x.length) =
          [x.getD 0 false ^^ f x.length]} := fun f =>
    (not_not.1 (not_exists.1 hall f)).solvedWith (k := fun _ => 1) 1 (fun n => by simp)
      fun _ => Or.inr fun y hy => by
        rw [hy]
        rfl
  choose a g δ _ hδ hP using hall'
  have hcount : {δ : ℕ → List (Fin N × ℕ) |
      InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ}.Countable := by
    refine (TM2ComputableAux.countable_computed (fun n : ℕ => List.replicate n true)
      (InBQP.circuitCode (N := N)) circuitCode_injective).mono ?_
    rintro δ ⟨-, -, M, p, h⟩
    exact ⟨M, fun a => ⟨_, h a⟩⟩
  have : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeffEquiv.injective.comp Polynomial.toFinsupp_injective).countable
  have := hcount.to_subtype
  have hF : Function.Injective fun f : ℕ → Bool =>
      ((a f, g f, ⟨δ f, hδ f⟩) : Polynomial ℕ × Polynomial ℕ × {δ : ℕ → List (Fin N × ℕ) |
        InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ}) := by
    intro f f' h
    have ha : a f = a f' := congrArg Prod.fst h
    have hg : g f = g f' := congrArg (fun t => t.2.1) h
    have hd : δ f = δ f' := congrArg (fun t => t.2.2.1) h
    funext n
    have h1 := hP f (List.replicate n false)
    have h2 := hP f' (List.replicate n false)
    rw [← ha, ← hg, ← hd] at h2
    simpa using measureProb_take_unique _ _ _ _ h1 h2
  have := hF.countable
  obtain ⟨e, he⟩ := exists_injective_nat (ℕ → Bool)
  refine Function.cantor_injective (fun s : Set ℕ => e fun n => decide (n ∈ s)) fun s t h => ?_
  ext n
  simpa using congrFun (he h) n

/-- Example (the problems of the family above with `f` constant): over the NOT gate, returning
the first letter of the input and returning its negation are in BQP. -/
theorem inBQP_xor_const_xGate (b : Bool) :
    InBQP ![xGate] fun x y => y = [x.getD 0 false ^^ b] := by
  cases b
  · simpa using inBQP_firstLetter ![xGate]
  · simpa using inBQP_not_xGate

/-! ### A gate with an angle that no machine computes -/

end Complexity

namespace Quantum

/-- The rotation by the angle `θ` on the bit strings of one qubit, the matrix
`[[cos θ, -sin θ], [sin θ, cos θ]]`: it sends `|0⟩` to `cos θ |0⟩ + sin θ |1⟩`. -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun x y =>
    if x 0 = y 0 then (Real.cos θ : ℂ) else if x 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)

/-- Rotations compose by adding their angles. -/
theorem rotMatrix_mul (θ φ : ℝ) : rotMatrix θ * rotMatrix φ = rotMatrix (θ + φ) := by
  ext x y
  rw [Matrix.mul_apply, sum_fin_one_bool]
  revert x y
  simp only [forall_fin_one_bool, rotMatrix, Matrix.of_apply]
  simp only [Real.cos_add, Real.sin_add]
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> ring

/-- The rotation by the angle zero is the identity. -/
theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext x y
  revert x y
  simp [rotMatrix, Matrix.one_apply, funext_iff]

/-- The `n`-th power of the rotation by `θ` is the rotation by `n * θ`. -/
theorem rotMatrix_pow (θ : ℝ) (n : ℕ) : rotMatrix θ ^ n = rotMatrix (n * θ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, rotMatrix_zero]
  | succ n ih =>
    rw [pow_succ, ih, rotMatrix_mul]
    congr 1
    push_cast
    ring

/-- Rotations are unitary. -/
theorem rotMatrix_mem_unitaryGroup (θ : ℝ) :
    rotMatrix θ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  have hstar : star (rotMatrix θ) = rotMatrix (-θ) := by
    ext x y
    revert x y
    simp only [forall_fin_one_bool, rotMatrix, Matrix.star_apply, Matrix.of_apply, Real.cos_neg,
      Real.sin_neg]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff', hstar, rotMatrix_mul, neg_add_cancel, rotMatrix_zero]

/-- The rotation by the angle `θ` as a gate. -/
noncomputable def rotGate (θ : ℝ) : Gate :=
  ⟨1, rotMatrix θ, rotMatrix_mem_unitaryGroup θ⟩

/-- Value: the circuit that applies one gate `n` times to the first qubits of the register is
the `n`-th power of the gate, placed there. -/
theorem circuitMatrix_replicate_zero (g : Quantum.Gate) (K : ℕ) (hK : 0 + g.1 ≤ K) (n : ℕ) :
    circuitMatrix ![g] K (List.replicate n (0, 0)) = placeGate (g.2.1 ^ n) K 0 hK := by
  induction n with
  | zero => rw [List.replicate_zero, circuitMatrix_nil, pow_zero, placeGate_one]
  | succ n ih =>
    have hs : stepMatrix ![g] K (0, 0) = placeGate g.2.1 K 0 hK := by
      unfold stepMatrix
      rw [dif_pos (by simpa using hK)]
      rfl
    rw [List.replicate_succ, circuitMatrix_cons, ih, hs, pow_succ, placeGate_mul]

end Quantum

namespace Complexity

open Quantum Turing

/-- The family of circuits that apply the only gate of a gate set `n` times to the first qubits
on inputs of length `n` is written in polynomial time. -/
theorem inFP_replicate_circuit :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun n => List.replicate n ((0 : Fin 1), 0) := by
  refine ⟨List.replicate_left_injective true, circuitCode_injective,
    FinTM2.repeatAux Bool [false, false], Polynomial.X + 1, fun n => ?_⟩
  have e : InBQP.circuitCode (List.replicate n ((0 : Fin 1), 0)) =
      (List.replicate n [false, false]).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, circuitCode_cons, ih, List.replicate_succ, List.flatten_cons]
      rfl
  have h := FinTM2.repeatAux_outputsInTime (αΓ := Bool) [false, false] (List.replicate n true)
  rw [List.length_replicate] at h
  rw [e]
  exact OutputsWithin.mono h (by simp)

/-- Example (repetition): over the rotation by `θ` alone, the following promise problem is in
BQP: on the input of `k` letters `false`, answer `true` when `sin² (k θ) ≥ 2/3` and `false` when
`sin² (k θ) ≤ 1/3`. The circuit applies the rotation `k` times to the first qubit, which is then
measured as `true` with probability `sin² (k θ)`. -/
theorem inPromiseBQP_rotGate (θ : ℝ) :
    InPromiseBQP ![rotGate θ]
      {x | ∃ k : ℕ, x = List.replicate k false ∧ 2 / 3 ≤ Real.sin (k * θ) ^ 2}
      {x | ∃ k : ℕ, x = List.replicate k false ∧ Real.sin (k * θ) ^ 2 ≤ 1 / 3} := by
  refine ⟨1, Polynomial.X, fun n => List.replicate n (0, 0), fun n => by simp,
    inFP_replicate_circuit, fun x => ?_⟩
  have hK : 0 + 1 ≤ x.length + (1 : Polynomial ℕ).eval x.length := by simp
  have hm : x.length + (1 : Polynomial ℕ).eval x.length -
      (Polynomial.X : Polynomial ℕ).eval x.length = 1 := by simp
  have hc : circuitMatrix ![rotGate θ] (x.length + (1 : Polynomial ℕ).eval x.length)
      (List.replicate x.length (0, 0)) = placeGate (rotMatrix (x.length * θ)) _ 0 hK := by
    rw [circuitMatrix_replicate_zero (rotGate θ) _ hK]
    congr 1
    exact rotMatrix_pow θ x.length
  rw [hc]
  have hU := placeGate_mem_unitaryGroup (rotMatrix_mem_unitaryGroup (x.length * θ)) hK
  have hrep : ∀ k : ℕ, x = List.replicate k false →
      x.getD 0 false = false ∧ (x.length : ℝ) = k := by
    rintro k rfl
    refine ⟨?_, by rw [List.length_replicate]⟩
    cases k <;> rfl
  by_cases hY : ∃ k : ℕ, x = List.replicate k false ∧ 2 / 3 ≤ Real.sin (k * θ) ^ 2
  · obtain ⟨k, hx, hk⟩ := hY
    obtain ⟨h0, hl⟩ := hrep k hx
    rw [← hl] at hk
    refine le_trans ?_ (measureProb_mono _ _ (A := {y | y ⟨0, by omega⟩ = true}) fun y hy =>
      ⟨fun _ => ?_, ?_⟩)
    · rw [measureProb_placeGate_first, h0]
      simp only [rotMatrix, Matrix.of_apply, Bool.true_eq_false, if_false, if_true,
        Complex.normSq_ofReal]
      nlinarith
    · rw [hm, take_one_ofFn (by omega), hy]
    · rintro ⟨k', hx', hk'⟩
      rw [← (hrep k' hx').2] at hk'
      linarith
  · by_cases hNo : ∃ k : ℕ, x = List.replicate k false ∧ Real.sin (k * θ) ^ 2 ≤ 1 / 3
    · obtain ⟨k, hx, hk⟩ := hNo
      obtain ⟨h0, hl⟩ := hrep k hx
      rw [← hl] at hk
      refine le_trans ?_ (measureProb_mono _ _ (A := {y | y ⟨0, by omega⟩ = false}) fun y hy =>
        ⟨fun h => (hY h).elim, fun _ => ?_⟩)
      · rw [measureProb_placeGate_first, h0]
        simp only [rotMatrix, Matrix.of_apply, if_true, Complex.normSq_ofReal]
        have := Real.cos_sq' (x.length * θ)
        nlinarith
      · rw [hm, take_one_ofFn (by omega), hy]
    · have hset : {y : Fin (x.length + (1 : Polynomial ℕ).eval x.length) → Bool |
          (x ∈ {x | ∃ k : ℕ, x = List.replicate k false ∧ 2 / 3 ≤ Real.sin (k * θ) ^ 2} →
            (List.ofFn y).take (x.length + (1 : Polynomial ℕ).eval x.length -
              (Polynomial.X : Polynomial ℕ).eval x.length) = [true]) ∧
          (x ∈ {x | ∃ k : ℕ, x = List.replicate k false ∧ Real.sin (k * θ) ^ 2 ≤ 1 / 3} →
            (List.ofFn y).take (x.length + (1 : Polynomial ℕ).eval x.length -
              (Polynomial.X : Polynomial ℕ).eval x.length) = [false])} = Set.univ :=
        Set.eq_univ_of_forall fun y => ⟨fun h => (hY h).elim, fun h => (hNo h).elim⟩
      rw [hset, measureProb_univ hU]
      norm_num

/-- Non-example (why the entries of the gates have to be computable): for some angle `θ`, no
machine at all decides the promise problem that the rotation by `θ` decides by repetition. The
machines are countably many; in base `16` the `j`-th digit of `θ / π` is `0` when the `j`-th
machine answers `true` on the input of `16 ^ j` letters `false`, and `8` otherwise, so that the
`j`-th machine is wrong on that input. -/
theorem exists_rotGate_not_decidable : ∃ θ : ℝ, ¬ ∃ M : TM2ComputableAux Bool Bool,
    (∀ k : ℕ, 2 / 3 ≤ Real.sin (k * θ) ^ 2 →
      ∃ t, OutputsWithin M (List.replicate k false) [true] t) ∧
    ∀ k : ℕ, Real.sin (k * θ) ^ 2 ≤ 1 / 3 →
      ∃ t, OutputsWithin M (List.replicate k false) [false] t := by
  classical
  obtain ⟨E, hE⟩ := (TM2ComputableAux.countable_outputs (Γ₀ := Bool)
    (Γ₁ := Bool)).exists_eq_range ⟨_, FinTM2.constAux Bool [], rfl⟩
  obtain ⟨θ, hθ⟩ := Real.exists_sin_sq_pow_mul fun j =>
    decide ((List.replicate (16 ^ j) false, [true]) ∈ E j)
  refine ⟨θ, ?_⟩
  rintro ⟨M, hY, hNo⟩
  have hM : {wv : List Bool × List Bool | ∃ t, Nonempty (TM2OutputsInTime M.tm
      (wv.1.map M.inputAlphabet.invFun) (some (wv.2.map M.outputAlphabet.invFun)) t)} ∈
      Set.range E := by
    rw [← hE]
    exact ⟨M, rfl⟩
  obtain ⟨j, hj⟩ := hM
  have hcast : ((16 ^ j : ℕ) : ℝ) * θ = (16 : ℝ) ^ j * θ := by
    push_cast
    ring
  by_cases hb : (List.replicate (16 ^ j) false, [true]) ∈ E j
  · have h1 := (hθ j).1 (by simpa using hb)
    rw [← hcast] at h1
    obtain ⟨t, ht⟩ := hNo (16 ^ j) h1
    rw [hj] at hb
    obtain ⟨t', ht'⟩ := hb
    have h2 : [true] = [false] := OutputsWithin.output_unique ht' ht
    simp at h2
  · have h1 := (hθ j).2 (by simpa using hb)
    rw [← hcast] at h1
    obtain ⟨t, ht⟩ := hY (16 ^ j) h1
    refine hb ?_
    rw [hj]
    exact ⟨t, ht⟩

/-! ### The empty gate set: circuits without gates -/

section EmptyGateSet

variable (G : Fin 0 → Quantum.Gate)

/-- Over the empty gate set the only circuit is the identity, and the measured string is the
input followed by the zeros of the work space. So a problem that is solved with a positive
probability is solved by padding the input with zeros and cutting the result. -/
theorem InBQP.SolvedWith.exists_pad_of_empty {θ : ℝ} (hθ : 0 < θ)
    {R : List Bool → List Bool → Prop} (h : InBQP.SolvedWith G θ R) :
    ∃ a g : Polynomial ℕ, (∀ n, g.eval n ≤ n + a.eval n) ∧
      ∀ x : List Bool, R x ((x ++ List.replicate (a.eval x.length) false).take
        (x.length + a.eval x.length - g.eval x.length)) := by
  obtain ⟨a, g, δ, hg, -, h⟩ := h
  refine ⟨a, g, hg, fun x => ?_⟩
  have hx := h x
  rw [Quantum.circuitMatrix_of_isEmpty, Quantum.measureProb_one] at hx
  by_contra hR
  rw [Set.indicator_of_notMem] at hx
  · exact absurd hx (not_le.2 hθ)
  · intro hmem
    apply hR
    rw [← ofFn_getD]
    exact hmem

/-- Value: over the empty gate set every threshold in `(0, 1]` gives the same class: the problems
solved by writing `a(n)` zeros after the input of length `n` and keeping the first
`n + a(n) - g(n)` letters, for polynomials `a` and `g`. -/
theorem InBQP.solvedWith_empty_iff {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (R : List Bool → List Bool → Prop) :
    InBQP.SolvedWith G θ R ↔ ∃ a g : Polynomial ℕ, (∀ n, g.eval n ≤ n + a.eval n) ∧
      ∀ x : List Bool, R x ((x ++ List.replicate (a.eval x.length) false).take
        (x.length + a.eval x.length - g.eval x.length)) := by
  refine ⟨InBQP.SolvedWith.exists_pad_of_empty G hθ, ?_⟩
  rintro ⟨a, g, hg, h⟩
  refine InBQP.SolvedWith.of_const a g [] hg fun x => ?_
  rw [Quantum.circuitMatrix_of_isEmpty, Quantum.measureProb_one, Set.indicator_of_mem]
  · exact hθ'
  · have hx := h x
    rw [← ofFn_getD] at hx
    exact hx

/-- Value: the problems in BQP over the empty gate set are exactly those solved by writing `a(n)`
zeros after the input of length `n` and keeping the first `m(n)` letters, for polynomials `a` and
`g` with natural values and `n + a(n) = m(n) + g(n)`. -/
theorem inBQP_empty_iff (R : List Bool → List Bool → Prop) :
    InBQP G R ↔ ∃ (a g m : ℕ → ℕ) (P Q : Polynomial ℚ),
      (∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)) ∧ (∀ n : ℕ, (g n : ℚ) = Q.eval (n : ℚ)) ∧
      (∀ n, n + a n = m n + g n) ∧
      ∀ x : List Bool, R x ((x ++ List.replicate (a x.length) false).take (m x.length)) := by
  constructor
  · rintro ⟨a, g, m, P, Q, δ, ha, hg, hm, -, h⟩
    refine ⟨a, g, m, P, Q, ha, hg, hm, fun x => ?_⟩
    have hx := h x
    rw [Quantum.circuitMatrix_of_isEmpty, Quantum.measureProb_one] at hx
    by_contra hR
    rw [Set.indicator_of_notMem] at hx
    · norm_num at hx
    · intro hmem
      apply hR
      rw [← ofFn_getD]
      exact hmem
  · rintro ⟨a, g, m, P, Q, ha, hg, hm, h⟩
    refine ⟨a, g, m, P, Q, fun _ => [], ha, hg, hm, inFP_const_circuit [], fun x => ?_⟩
    rw [Quantum.circuitMatrix_of_isEmpty, Quantum.measureProb_one, Set.indicator_of_mem]
    · norm_num
    · have hx := h x
      rw [← ofFn_getD] at hx
      exact hx

/-- Example: writing a zero after the input is in BQP over the empty gate set: one qubit of work
space, which starts as zero, is measured with the input. -/
theorem inBQP_empty_append_false : InBQP G fun x y => y = x ++ [false] := by
  rw [inBQP_empty_iff G]
  exact ⟨fun _ => 1, fun _ => 0, fun n => n + 1, 1, 0, by simp, by simp, by simp, fun x => by simp⟩

/-- Non-example: writing a one after the input is not in BQP over the empty gate set: the work
space starts as zeros and no gate changes it. -/
theorem not_inBQP_empty_append_true : ¬ InBQP G fun x y => y = x ++ [true] := by
  intro h
  obtain ⟨a, g, m, -, -, -, -, -, h⟩ := (inBQP_empty_iff G _).1 h
  have h' := h []
  simp [List.take_replicate] at h'
  have h2 := congrArg (fun l => l.all fun b => !b) h'
  simp at h2

/-- Non-example: the last letter of the input is not found over the empty gate set: the answer
is read from the first measured bits, which are the first letters of the input. -/
theorem not_inBQP_empty_getLast : ¬ InBQP G fun x y => y = [x.getLastD false] := by
  intro h
  obtain ⟨a, g, m, -, -, -, -, -, h⟩ := (inBQP_empty_iff G _).1 h
  have h' := h [false, true]
  generalize m ([false, true] : List Bool).length = k at h'
  cases k with
  | zero => simp at h'
  | succ k => simp at h'

/-- Value: the promise problems in BQP over the empty gate set are those decided by the first
letter of the input: every yes-instance begins with `true` and no no-instance does. -/
theorem inPromiseBQP_empty_iff (Y No : Set (List Bool)) :
    InPromiseBQP G Y No ↔ (∀ x ∈ Y, x.head? = some true) ∧ ∀ x ∈ No, x.head? ≠ some true := by
  constructor
  · intro h
    obtain ⟨a, g, -, h⟩ := InBQP.SolvedWith.exists_pad_of_empty G (by norm_num) h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h' := (h x).1 hx
      generalize (x.length + Polynomial.eval x.length a - Polynomial.eval x.length g) = m at h'
      cases x with
      | nil =>
        simp only [List.nil_append, List.take_replicate] at h'
        have h2 := congrArg (fun l => l.all fun b => !b) h'
        simp at h2
      | cons b x =>
        cases m with
        | zero => simp at h'
        | succ m =>
          simp only [List.cons_append, List.take_succ_cons, List.cons.injEq] at h'
          simp [h'.1]
    · have h' := (h x).2 hx
      generalize (x.length + Polynomial.eval x.length a - Polynomial.eval x.length g) = m at h'
      cases x with
      | nil => simp
      | cons b x =>
        cases m with
        | zero => simp at h'
        | succ m =>
          simp only [List.cons_append, List.take_succ_cons, List.cons.injEq] at h'
          simp [h'.1]
  · rintro ⟨hY, hN⟩
    refine (InBQP.solvedWith_empty_iff G (by norm_num) (by norm_num) _).2
      ⟨1, Polynomial.X, by simp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h' := hY x hx
      cases x with
      | nil => simp at h'
      | cons b x =>
        simp only [List.head?_cons, Option.some.injEq] at h'
        simp [h', List.take_one]
    · have h' := hN x hx
      cases x with
      | nil => simp
      | cons b x =>
        simp only [List.head?_cons, ne_eq, Option.some.injEq] at h'
        cases b <;> simp_all [List.take_one]

end EmptyGateSet

/-! ### BQP-hardness -/

section Hardness

/-- Limit outside the source's domain: over no gates every search problem with a finite answer
alphabet is BQP-hard. A promise problem in BQP over no gates is decided by the first letter of its
input, which a machine finds in linear time without any question to the oracle. -/
theorem isBQPHard_empty (G : Fin 0 → Quantum.Gate) {Γ Γ' : Type} [Finite Γ']
    (R : List Γ → List Γ' → Prop) : IsBQPHard G R := by
  refine ⟨0, fun C Y No h => ?_⟩
  rw [inPromiseBQP_empty_iff] at h
  refine polyTimeTuringReducibleRel_of_outputsWithin _
    (TM2.headTestAux fun o : Option Bool => o.getD false) (Polynomial.X + 1) fun w _ => ?_
  refine ⟨[w.head?.getD false], ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · rw [h.1 w hw]
    rfl
  · have h' := h.2 w hw
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp_all
  · have h' := TM2.headTestAux_outputsInTime (fun o : Option Bool => o.getD false) w
    simpa [OutputsWithin] using h'

/-- Limit outside the source's domain: the problem without instances is BQP-hard over no gates. -/
theorem isBQPHard_false_of_empty (G : Fin 0 → Quantum.Gate) :
    IsBQPHard G (fun (_ : List Bool) (_ : List Bool) => False) :=
  isBQPHard_empty G _

/-- Example: over every finite gate set there is a BQP-hard problem, one that holds a tagged
copy of every promise problem in BQP: for each such promise problem there is a tag `c` such that
every instance `c ++ x` has an answer and every answer on `c ++ x` is right for `x`. There are
countably many polynomial-time uniform families of circuits; on the instance `1ⁿ 0 x` the
problem asks for the answer that the `n`-th family gives on `x` with probability at least `2/3`.
The reduction writes the tag in front of its input, asks the oracle once and copies the
answer. -/
theorem exists_isBQPHard {N : ℕ} (G : Fin N → Quantum.Gate) :
    ∃ U : List Bool → List Bool → Prop, IsBQPHard G U ∧
      ∀ Y No : Set (List Bool), InPromiseBQP G Y No → ∃ c : List Bool, ∀ x,
        (∃ y, U (c ++ x) y) ∧
          ∀ y, U (c ++ x) y → (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) := by
  classical
  -- the countably many polynomial-time uniform families of circuits
  have hδ : {δ : ℕ → List (Fin N × ℕ) |
      InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ}.Countable := by
    refine (TM2ComputableAux.countable_computed (fun n : ℕ => List.replicate n true)
      (InBQP.circuitCode (N := N)) circuitCode_injective).mono ?_
    rintro δ ⟨-, -, M, p, h⟩
    exact ⟨M, fun a => ⟨_, h a⟩⟩
  have : Countable (Polynomial ℕ) :=
    (AddMonoidAlgebra.coeffEquiv.injective.comp Polynomial.toFinsupp_injective).countable
  obtain ⟨E, hE⟩ := ((Set.countable_univ (α := Polynomial ℕ × Polynomial ℕ)).prod
    hδ).exists_eq_range ⟨((0, 0), fun _ => []), Set.mem_univ _, inFP_const_circuit []⟩
  -- the probability that the `n`-th family answers `b` on `x`
  let P : ℕ → List Bool → Bool → ℝ := fun n x b =>
    measureProb (circuitMatrix G (x.length + (E n).1.1.eval x.length) ((E n).2 x.length))
      (fun i => x.getD i false)
      {y | (List.ofFn y).take
        (x.length + (E n).1.1.eval x.length - (E n).1.2.eval x.length) = [b]}
  have hP : ∀ n x, ¬ (1 - 1 / 3 ≤ P n x true ∧ 1 - 1 / 3 ≤ P n x false) := by
    rintro n x ⟨h1, h2⟩
    have h3 := measureProb_add_compl (circuitMatrix_mem_unitaryGroup (G := G)
      (n := x.length + (E n).1.1.eval x.length) ((E n).2 x.length)) (fun i => x.getD i false)
      {y | (List.ofFn y).take
        (x.length + (E n).1.1.eval x.length - (E n).1.2.eval x.length) = [true]}
    have h4 : P n x false ≤ measureProb
        (circuitMatrix G (x.length + (E n).1.1.eval x.length) ((E n).2 x.length))
        (fun i => x.getD i false)
        {y | (List.ofFn y).take
          (x.length + (E n).1.1.eval x.length - (E n).1.2.eval x.length) = [true]}ᶜ :=
      measureProb_mono _ _ fun y hy hy' => by
        rw [Set.mem_ofPred_eq] at hy hy'
        rw [hy] at hy'
        simp at hy'
    have h5 : P n x true + P n x false ≤ 1 := by
      rw [← h3]
      exact add_le_add_right h4 _
    norm_num at h1 h2
    linarith
  have hfam : ∀ Y No : Set (List Bool), InPromiseBQP G Y No → ∃ n, ∀ x,
      (x ∈ Y → 1 - 1 / 3 ≤ P n x true) ∧ (x ∈ No → 1 - 1 / 3 ≤ P n x false) := by
    rintro Y No ⟨a, g, δ, -, hδ', hYN⟩
    have hmem : ((a, g), δ) ∈ Set.range E := by
      rw [← hE]
      exact ⟨Set.mem_univ _, hδ'⟩
    obtain ⟨n, hn⟩ := hmem
    obtain ⟨rfl, rfl, rfl⟩ : a = (E n).1.1 ∧ g = (E n).1.2 ∧ δ = (E n).2 := by
      rw [hn]
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨n, fun x => ⟨fun hx => (hYN x).trans ?_, fun hx => (hYN x).trans ?_⟩⟩
    · exact measureProb_mono _ _ fun y hy => hy.1 hx
    · exact measureProb_mono _ _ fun y hy => hy.2 hx
  have hex : ∀ n w, ∃ u : List Bool, u.length ≤ 1 ∧ ∀ n' x',
      List.replicate n true ++ false :: w = List.replicate n' true ++ false :: x' →
      (1 - 1 / 3 ≤ P n' x' true → u = [true]) ∧ (1 - 1 / 3 ≤ P n' x' false → u = [false]) := by
    intro n w
    refine ⟨if 1 - 1 / 3 ≤ P n w true then [true] else [false], by split_ifs <;> simp,
      fun n' x' hz => ?_⟩
    obtain ⟨rfl, rfl⟩ := replicate_true_append_false_inj hz
    by_cases h : 1 - 1 / 3 ≤ P n w true
    · rw [if_pos h]
      exact ⟨fun _ => rfl, fun h' => (hP n w ⟨h, h'⟩).elim⟩
    · rw [if_neg h]
      exact ⟨fun h' => (h h').elim, fun _ => rfl⟩
  refine ⟨fun z y => ∀ n x, z = List.replicate n true ++ false :: x →
    (1 - 1 / 3 ≤ P n x true → y = [true]) ∧ (1 - 1 / 3 ≤ P n x false → y = [false]),
    ⟨1, fun C Y No hYN => ?_⟩, fun Y No hYN => ?_⟩
  · obtain ⟨n, hn⟩ := hfam Y No hYN
    refine polyTimeTuringReducibleRel_of_tag id (List.replicate n true ++ [false])
      ((1 + C).comp (Polynomial.X + Polynomial.C (n + 1))) (fun w _ => ?_) fun w u _ hu => ?_
    · obtain ⟨u, hu, hU⟩ := hex n w
      refine ⟨u, fun n' x' hz => hU n' x' ?_, hu.trans ?_⟩
      · rwa [List.map_id, List.append_assoc, List.singleton_append] at hz
      · simp
    · have h1 := hu.1 n w (by rw [List.map_id, List.append_assoc, List.singleton_append])
      refine ⟨⟨fun hw => h1.1 ((hn w).1 hw), fun hw => h1.2 ((hn w).2 hw)⟩,
        hu.2.trans (le_of_eq ?_)⟩
      rw [Polynomial.eval_comp]
      congr 1
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_singleton,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  · obtain ⟨n, hn⟩ := hfam Y No hYN
    refine ⟨List.replicate n true ++ [false], fun x => ⟨?_, fun y hU => ?_⟩⟩
    · obtain ⟨u, -, hU⟩ := hex n x
      refine ⟨u, fun n' x' hz => hU n' x' ?_⟩
      rwa [List.append_assoc, List.singleton_append] at hz
    · have h1 := hU n x (by rw [List.append_assoc, List.singleton_append])
      exact ⟨fun hx => h1.1 ((hn x).1 hx), fun hx => h1.2 ((hn x).2 hx)⟩

variable {N : ℕ} {G : Fin N → Quantum.Gate} {Γ Γ' : Type}

/-- Property: the oracle of a hard problem that has no instance is of no use. If such a problem
is BQP-hard over `G`, then every promise problem in BQP over `G` with disjoint sets of yes- and
no-instances is decided by a polynomial-time machine: BQP over `G` is within classical polynomial
time. -/
theorem IsBQPHard.exists_decider {R : List Γ → List Γ' → Prop} (h : IsBQPHard G R)
    (hR : ∀ w u, ¬ R w u) {Y No : Set (List Bool)} (hd : Disjoint Y No)
    (hYN : InPromiseBQP G Y No) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      (∀ w ∈ Y, OutputsWithin M w [true] (p.eval w.length)) ∧
        ∀ w ∈ No, OutputsWithin M w [false] (p.eval w.length) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨M, p, hM⟩ := (hB 0 Y No hYN).exists_machine_of_no_instance fun w u hu => hR w u hu.1
  refine ⟨M, p, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, hout⟩ := hM w ⟨[true], fun _ => rfl,
      fun hw' => (Set.disjoint_left.1 hd hw hw').elim⟩
    rwa [hv.1 hw] at hout
  · obtain ⟨v, hv, hout⟩ := hM w ⟨[false],
      fun hw' => (Set.disjoint_left.1 hd hw' hw).elim, fun _ => rfl⟩
    rwa [hv.2 hw] at hout

/-- Property: a BQP-hard problem that is solved in classical polynomial time puts BQP within
classical polynomial time. If the function `f` on words is in FP and gives a valid answer of `R`
on each instance that has one, and `R` is BQP-hard over `G`, then every promise problem in BQP
over `G` with disjoint sets of yes- and no-instances is decided by a polynomial-time machine: the
answers of `f` have polynomially bounded length, and the reduction for that bound calls the
machine of `f` in place of its oracle. -/
theorem IsBQPHard.exists_decider_of_inFP {R : List Γ → List Γ' → Prop} {f : List Γ → List Γ'}
    (hf : InFP id id f) (hR : ∀ x, (∃ y, R x y) → R x (f x)) (h : IsBQPHard G R)
    {Y No : Set (List Bool)} (hd : Disjoint Y No) (hYN : InPromiseBQP G Y No) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      (∀ w ∈ Y, OutputsWithin M w [true] (p.eval w.length)) ∧
        ∀ w ∈ No, OutputsWithin M w [false] (p.eval w.length) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨c, hc⟩ := (polyTimeTuringReducibleRel_of_inFP
    (fun (_ : List Empty) (_ : List Empty) => False) hf).exists_short_solution
  have hred : PolyTimeTuringReducibleRel
      (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
      fun w u => ∃ a : List Γ, id a = w ∧ id (f a) = u := by
    refine (hB c Y No hYN).of_subproblem (fun w _ _ => ⟨f w, w, rfl, rfl⟩) ?_
    rintro w u u' ⟨hu', -⟩ ⟨a, rfl, rfl⟩
    obtain ⟨v, ⟨a', ha', rfl⟩, hv⟩ := hc (id a) ⟨_, a, rfl, rfl⟩
    obtain rfl : a' = a := ha'
    exact ⟨hR _ ⟨u', hu'⟩, hv.trans (by simp)⟩
  obtain ⟨M, p, hM⟩ := hred.exists_machine_of_inFP Function.surjective_id hf
  refine ⟨M, p, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, hout⟩ := hM w ⟨[true], fun _ => rfl,
      fun hw' => (Set.disjoint_left.1 hd hw hw').elim⟩
    rwa [hv.1 hw] at hout
  · obtain ⟨v, hv, hout⟩ := hM w ⟨[false],
      fun hw' => (Set.disjoint_left.1 hd hw' hw).elim, fun _ => rfl⟩
    rwa [hv.2 hw] at hout

/-- Property: when every instance that has an answer has one of polynomially bounded length,
BQP-hardness is hardness for every polynomial bound on the answers that leaves an answer to each
such instance: with every such bound `c`, every promise problem in BQP is polynomial-time Turing
reducible to the problem restricted to the answers of length at most `c`. The solvers of the
restricted problem are then the solvers of `R` whose answers are that short. -/
theorem isBQPHard_iff_of_exists_short {R : List Γ → List Γ' → Prop} (c₀ : Polynomial ℕ)
    (hc₀ : ∀ x, (∃ y, R x y) → ∃ y, R x y ∧ y.length ≤ c₀.eval x.length) :
    IsBQPHard G R ↔ ∀ c : Polynomial ℕ,
      (∀ x, (∃ y, R x y) → ∃ y, R x y ∧ y.length ≤ c.eval x.length) →
      ∀ Y No : Set (List Bool), InPromiseBQP G Y No →
        PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
          (IsBQPHard.shortAnswers c R) := by
  refine ⟨fun ⟨B, hB⟩ c hc Y No hYN => ?_, fun h => ⟨c₀, fun C Y No hYN => h _ (fun x hx => ?_)
    Y No hYN⟩⟩
  · refine (hB c Y No hYN).of_subproblem (fun w u hu => ?_) fun w u u' _ hu => ?_
    · obtain ⟨y, hy, hlen⟩ := hc w ⟨u, hu.1⟩
      exact ⟨y, hy, hlen⟩
    · exact ⟨hu.1, hu.2.trans (by simp)⟩
  · obtain ⟨y, hy, hlen⟩ := hc₀ x hx
    exact ⟨y, hy, hlen.trans (by simp)⟩

/-- Property: for a problem whose answers all have polynomially bounded length, BQP-hardness is
the plain statement that every promise problem in BQP is polynomial-time Turing reducible to the
problem itself. -/
theorem isBQPHard_iff_of_bounded {R : List Γ → List Γ' → Prop} (b : Polynomial ℕ)
    (hb : ∀ x y, R x y → y.length ≤ b.eval x.length) :
    IsBQPHard G R ↔ ∀ Y No : Set (List Bool), InPromiseBQP G Y No →
      PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
        R := by
  have e : ∀ B : Polynomial ℕ, IsBQPHard.shortAnswers (B + b) R = R := fun B =>
    shortAnswers_eq_self _ fun x y h => (hb x y h).trans (by simp)
  refine ⟨fun ⟨B, hB⟩ Y No hYN => ?_, fun h => ⟨b, fun C Y No hYN => ?_⟩⟩
  · have h1 := hB b Y No hYN
    rwa [e B] at h1
  · rw [add_comm, e C]
    exact h Y No hYN

/-- Property: BQP-hardness moves along reductions. If `R`, with an answer on every word, is
BQP-hard over `G` and polynomial-time Turing reducible to `R'`, and the answers of both problems
have polynomially bounded length, then `R'` is BQP-hard over `G`. -/
theorem IsBQPHard.of_reducible {Δ Δ' : Type} {R : List Γ → List Γ' → Prop}
    {R' : List Δ → List Δ' → Prop} (b b' : Polynomial ℕ) (hR : ∀ x, ∃ y, R x y)
    (hb : ∀ x y, R x y → y.length ≤ b.eval x.length)
    (hb' : ∀ x y, R' x y → y.length ≤ b'.eval x.length) (h : IsBQPHard G R)
    (hred : PolyTimeTuringReducibleRel R R') : IsBQPHard G R' :=
  (isBQPHard_iff_of_bounded b' hb').2 fun Y No hYN =>
    ((isBQPHard_iff_of_bounded b hb).1 h Y No hYN).trans hR hred

/-- Property: if a problem restricted to a set `D` of instances is BQP-hard, so is the problem
that asks for a solution on the instances in `D` and accepts every answer elsewhere. -/
theorem IsBQPHard.of_promise {R : List Γ → List Γ' → Prop} {D : Set (List Γ)}
    (h : IsBQPHard G fun x y => x ∈ D ∧ R x y) : IsBQPHard G fun x y => x ∈ D → R x y := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun C Y No hYN => (hB C Y No hYN).of_subproblem ?_ ?_⟩
  · exact fun w u hu => ⟨u, fun _ => hu.1.2, hu.2⟩
  · exact fun w u u' hu' hu => ⟨⟨hu'.1.1, hu.1 hu'.1.1⟩, hu.2⟩

/-- Property: if a problem restricted to a set `D` of instances is BQP-hard, so is the whole
problem. -/
theorem IsBQPHard.of_restrict {R : List Γ → List Γ' → Prop} (D : Set (List Γ))
    (h : IsBQPHard G fun x y => x ∈ D ∧ R x y) : IsBQPHard G R := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun C Y No hYN => (hB C Y No hYN).of_subproblem ?_ ?_⟩
  · exact fun w u hu => ⟨u, hu.1.2, hu.2⟩
  · exact fun w u u' hu' hu => ⟨⟨hu'.1.1, hu.1⟩, hu.2⟩

/-- Non-example: a problem whose answers are words over an infinite alphabet is not BQP-hard,
over any gate set: no machine reads such answers. -/
theorem not_isBQPHard_of_infinite (G : Fin N → Quantum.Gate) [Infinite Γ']
    (R : List Γ → List Γ' → Prop) : ¬ IsBQPHard G R := by
  rintro ⟨B, hB⟩
  have := (hB 0 ∅ ∅ (inPromiseBQP_empty G)).finite_answer
  exact not_finite Γ'

/-- Property: a BQP-complete problem that is solved in classical polynomial time puts BQP within
classical polynomial time: if the function `f` on bit strings is in FP and gives a valid answer
of `R` on each instance that has one, and `R` is BQP-complete over `G`, every promise problem in
BQP over `G` with disjoint sets of yes- and no-instances is decided by a polynomial-time
machine. -/
theorem IsBQPComplete.exists_decider_of_inFP {R : List Bool → List Bool → Prop}
    {f : List Bool → List Bool} (hf : InFP id id f) (hR : ∀ x, (∃ y, R x y) → R x (f x))
    (h : IsBQPComplete G R) {Y No : Set (List Bool)} (hd : Disjoint Y No)
    (hYN : InPromiseBQP G Y No) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      (∀ w ∈ Y, OutputsWithin M w [true] (p.eval w.length)) ∧
        ∀ w ∈ No, OutputsWithin M w [false] (p.eval w.length) :=
  h.2.exists_decider_of_inFP hf hR hd hYN

/-- Non-example: over the rotation by a suitable angle, no problem that is solved in classical
polynomial time is BQP-hard: the promise problem that the rotation decides by repetition is in
BQP and is decided by no machine. Here `f` is a function in FP that gives a valid answer of `R`
on each instance that has one. -/
theorem exists_rotGate_not_isBQPHard : ∃ θ : ℝ, ∀ {Γ Γ' : Type} (R : List Γ → List Γ' → Prop)
    (f : List Γ → List Γ'), InFP id id f → (∀ x, (∃ y, R x y) → R x (f x)) →
    ¬ IsBQPHard ![rotGate θ] R := by
  obtain ⟨θ, hθ⟩ := exists_rotGate_not_decidable
  refine ⟨θ, fun R f hf hR h => hθ ?_⟩
  obtain ⟨M, p, hY, hNo⟩ := h.exists_decider_of_inFP hf hR (inPromiseBQP_rotGate θ).disjoint
    (inPromiseBQP_rotGate θ)
  exact ⟨M, fun k hk => ⟨_, hY _ ⟨k, rfl, hk⟩⟩, fun k hk => ⟨_, hNo _ ⟨k, rfl, hk⟩⟩⟩

/-- Non-example: over some gate set, the rotation by a suitable angle, a problem with an answer
that is valid on every instance is not BQP-hard, whatever its other answers are: a long answer
that is always valid cannot be cut off, because hardness is asked for every large bound on the
answers. -/
theorem exists_gateSet_not_isBQPHard_of_forall : ∃ (N : ℕ) (G : Fin N → Quantum.Gate),
    ∀ (R : List Bool → List Bool → Prop) (u : List Bool), (∀ x, R x u) → ¬ IsBQPHard G R := by
  obtain ⟨θ, hθ⟩ := exists_rotGate_not_isBQPHard
  exact ⟨1, ![rotGate θ], fun R u hu => hθ R (fun _ => u)
    (inFP_const id id Function.injective_id Function.injective_id u) fun x _ => hu x⟩

/-- Non-example: over some gate set, the rotation by a suitable angle, the problem without
instances is not BQP-hard: one of its oracles never answers, so a reduction to it would decide
in classical polynomial time a promise problem in BQP that no machine decides. -/
theorem exists_gateSet_not_isBQPHard_false : ∃ (N : ℕ) (G : Fin N → Quantum.Gate),
    ¬ IsBQPHard G fun (_ : List Bool) (_ : List Bool) => False := by
  obtain ⟨θ, hθ⟩ := exists_rotGate_not_isBQPHard
  exact ⟨1, ![rotGate θ], hθ _ id (inFP_id id Function.injective_id) fun _ ⟨_, h⟩ => h.elim⟩

/-- Non-example: a problem in BQP that is not BQP-complete. Over the rotation by a suitable
angle, copying the input is in BQP, as over every gate set, and it is not BQP-hard. -/
theorem exists_rotGate_not_isBQPComplete : ∃ θ : ℝ,
    InBQP ![rotGate θ] (fun x y => y = x) ∧ ¬ IsBQPComplete ![rotGate θ] fun x y => y = x := by
  obtain ⟨θ, hθ⟩ := exists_rotGate_not_isBQPHard
  exact ⟨θ, inBQP_id _, fun h => hθ (fun x y => y = x) id (inFP_id id Function.injective_id)
    (fun _ _ => rfl) h.2⟩

/-- Non-example: over some gate set, the rotation by a suitable angle, copying the input is in
BQP and is not BQP-complete: membership in BQP does not make a problem complete. -/
theorem exists_gateSet_inBQP_not_isBQPComplete : ∃ (N : ℕ) (G : Fin N → Quantum.Gate),
    InBQP G (fun x y : List Bool => y = x) ∧ ¬ IsBQPComplete G fun x y => y = x := by
  obtain ⟨θ, h, hn⟩ := exists_rotGate_not_isBQPComplete
  exact ⟨1, ![rotGate θ], h, hn⟩

/-- Non-example: writing a one after the input is BQP-hard over the empty gate set, as every
problem is, but not BQP-complete: it is not in BQP over no gates. -/
theorem not_isBQPComplete_empty_append_true (G : Fin 0 → Quantum.Gate) :
    IsBQPHard G (fun x y : List Bool => y = x ++ [true]) ∧
      ¬ IsBQPComplete G fun x y => y = x ++ [true] :=
  ⟨isBQPHard_empty G _, fun h => not_inBQP_empty_append_true G h.1⟩

/-- Limit outside the source's domain, which takes a universal gate set: over no gates every
problem is hard, so completeness is only membership in BQP. The statements assume universality. -/
theorem isBQPComplete_empty_iff (G : Fin 0 → Quantum.Gate) (R : List Bool → List Bool → Prop) :
    IsBQPComplete G R ↔ InBQP G R :=
  ⟨fun h => h.1, fun h => ⟨h, isBQPHard_empty G R⟩⟩

/-- Property: a BQP-complete problem has, on every instance, a valid answer of length at most
polynomial in the length of the instance. -/
theorem IsBQPComplete.exists_short_answer {R : List Bool → List Bool → Prop}
    (h : IsBQPComplete G R) : ∃ q : Polynomial ℕ, ∀ x, ∃ y, R x y ∧ y.length ≤ q.eval x.length :=
  h.1.exists_short_answer

/-- Non-example: the problem without instances is BQP-complete over no gate set, although it is
BQP-hard over the empty one. -/
theorem not_isBQPComplete_false (G : Fin N → Quantum.Gate) :
    ¬ IsBQPComplete G fun (_ : List Bool) (_ : List Bool) => False :=
  fun h => not_inBQP_of_unsolvable G _ [] (fun _ hy => hy) h.1

/-- Non-example: writing `2 ^ n` letters on inputs of length `n` is BQP-complete over no gate
set. -/
theorem not_isBQPComplete_exponential (G : Fin N → Quantum.Gate) :
    ¬ IsBQPComplete G fun x y => y.length = 2 ^ x.length :=
  fun h => not_inBQP_exponential G h.1

/-- Property: completeness moves along reductions inside BQP. If `R` is BQP-complete over `G` and
polynomial-time Turing reducible to a problem `R'` in BQP over `G`, and the answers of both
problems have polynomially bounded length, then `R'` is BQP-complete over `G`. -/
theorem IsBQPComplete.of_reducible {R R' : List Bool → List Bool → Prop} (b b' : Polynomial ℕ)
    (hb : ∀ x y, R x y → y.length ≤ b.eval x.length)
    (hb' : ∀ x y, R' x y → y.length ≤ b'.eval x.length) (h : IsBQPComplete G R)
    (hred : PolyTimeTuringReducibleRel R R') (h' : InBQP G R') : IsBQPComplete G R' := by
  obtain ⟨q, hq⟩ := h.exists_short_answer
  exact ⟨h', h.2.of_reducible b b' (fun x => (hq x).imp fun _ hy => hy.1) hb hb' hred⟩

end Hardness

/-! ### A gate set with a gate on which BQP is decided by the first letter -/

section OneGate

/-- Value: over the gate set of one one-qubit gate `V`, none of whose powers moves a basis state
to the other one with probability `2/3` or more, the promise problems in BQP are those decided by
the first letter of the input, as over the empty gate set: every yes-instance begins with `true`
and no no-instance does. Whatever the circuit, the first qubit is measured with the probabilities
given by a power of `V`. -/
theorem inPromiseBQP_iff_of_forall_pow_lt (V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (hV : ∀ (e : ℕ) (b : Bool),
      Complex.normSq ((V.1 ^ e) (fun _ => !b) (fun _ => b)) < 1 - 1 / 3)
    (Y No : Set (List Bool)) :
    InPromiseBQP ![(⟨1, V⟩ : Quantum.Gate)] Y No ↔
      (∀ x ∈ Y, x.head? = some true) ∧ ∀ x ∈ No, x.head? ≠ some true := by
  constructor
  · rintro ⟨a, g, δ, -, -, hP⟩
    -- the first measured bit is the answer `c` with probability at least `2/3`
    have key : ∀ (x : List Bool) (c : Bool),
        (∀ y : List Bool, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) → y = [c]) →
        x.getD 0 false = c := by
      intro x c hc
      have h := hP x
      by_cases hK : 0 < x.length + a.eval x.length
      · obtain ⟨e, he⟩ := measureProb_circuitMatrix_single_gate hK V (δ x.length)
        have hsub : {y : Fin (x.length + a.eval x.length) → Bool |
            (x ∈ Y →
                (List.ofFn y).take (x.length + a.eval x.length - g.eval x.length) = [true]) ∧
              (x ∈ No →
                (List.ofFn y).take (x.length + a.eval x.length - g.eval x.length) = [false])} ⊆
            {y | y ⟨0, hK⟩ = c} := by
          intro y hy
          have h1 := congrArg (fun l => l[0]?) (hc _ hy)
          simp only [List.getElem?_cons_zero] at h1
          rw [List.getElem?_take] at h1
          split_ifs at h1 with hm
          · simp only [List.getElem?_ofFn] at h1
            rw [dif_pos hK] at h1
            exact Option.some.inj h1
        have h2 := (h.trans (measureProb_mono _ _ hsub)).trans_eq (he _ c)
        by_contra hne
        have h3 : x.getD 0 false = !c := by
          revert hne
          cases c <;> cases x.getD 0 false <;> simp
        have h4 := hV e (!c)
        rw [Bool.not_not, ← h3] at h4
        exact absurd h2 (not_le.2 h4)
      · have hempty : {y : Fin (x.length + a.eval x.length) → Bool |
            (x ∈ Y →
                (List.ofFn y).take (x.length + a.eval x.length - g.eval x.length) = [true]) ∧
              (x ∈ No →
                (List.ofFn y).take (x.length + a.eval x.length - g.eval x.length) = [false])} =
            ∅ := by
          refine Set.eq_empty_of_forall_notMem fun y hy => ?_
          have h1 := congrArg List.length (hc _ hy)
          simp only [List.length_take, List.length_ofFn, List.length_cons, List.length_nil] at h1
          omega
        rw [hempty] at h
        simp [measureProb] at h
        linarith
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := key x true fun y hy => hy.1 hx
      cases x with
      | nil => simp at h1
      | cons b x => simpa using h1
    · have h1 := key x false fun y hy => hy.2 hx
      cases x with
      | nil => simp
      | cons b x => simpa using h1
  · rintro ⟨hY, hN⟩
    refine (inPromiseBQP_firstLetter _).mono (fun x hx => ?_) fun x hx => ?_
    · have h1 := hY x hx
      cases x with
      | nil => simp at h1
      | cons b x => simpa using h1
    · have h1 := hN x hx
      cases x with
      | nil => simp
      | cons b x => simpa using h1

/-- Example: over the gate set of one one-qubit gate `V`, none of whose powers moves a basis state
to the other one with probability `2/3` or more, every search problem with a finite answer
alphabet is BQP-hard, as over the empty gate set: a promise problem in BQP over this gate set is
decided by the first letter of its input, which a machine finds in linear time without any
question to the oracle. -/
theorem isBQPHard_of_forall_pow_lt (V : Matrix.unitaryGroup (Fin 1 → Bool) ℂ)
    (hV : ∀ (e : ℕ) (b : Bool),
      Complex.normSq ((V.1 ^ e) (fun _ => !b) (fun _ => b)) < 1 - 1 / 3)
    {Γ Γ' : Type} [Finite Γ'] (R : List Γ → List Γ' → Prop) :
    IsBQPHard ![(⟨1, V⟩ : Quantum.Gate)] R := by
  refine ⟨0, fun C Y No h => ?_⟩
  rw [inPromiseBQP_iff_of_forall_pow_lt V hV] at h
  refine polyTimeTuringReducibleRel_of_outputsWithin _
    (TM2.headTestAux fun o : Option Bool => o.getD false) (Polynomial.X + 1) fun w _ => ?_
  refine ⟨[w.head?.getD false], ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · rw [h.1 w hw]
    rfl
  · have h' := h.2 w hw
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp_all
  · have h' := TM2.headTestAux_outputsInTime (fun o : Option Bool => o.getD false) w
    simpa [OutputsWithin] using h'

/-- The powers of the Hadamard matrix, the identity and the Hadamard matrix itself, move a basis
state to the other one with probability less than `2/3`. -/
theorem normSq_hMatrix_pow_lt (e : ℕ) (b : Bool) :
    Complex.normSq ((hMatrix ^ e) (fun _ => !b) (fun _ => b)) < 1 - 1 / 3 := by
  rcases hMatrix_pow e with h1 | h1
  · rw [h1, Matrix.one_apply_ne (fun hh => by simpa using congrFun hh 0), map_zero]
    norm_num
  · rw [h1]
    cases b <;> simp [hMatrix, Complex.normSq_eq_norm_sq] <;> norm_num

/-- Value: the promise problems in BQP over the Hadamard gate alone are those decided by the
first letter of the input, as over the empty gate set: a fair coin decides nothing. -/
theorem inPromiseBQP_hGate_iff (Y No : Set (List Bool)) :
    InPromiseBQP ![hGate] Y No ↔
      (∀ x ∈ Y, x.head? = some true) ∧ ∀ x ∈ No, x.head? ≠ some true :=
  inPromiseBQP_iff_of_forall_pow_lt ⟨hMatrix, hMatrix_mem_unitaryGroup⟩ normSq_hMatrix_pow_lt
    Y No

/-- Property (the two thresholds agree over the Hadamard gate alone): a promise problem is in
BQP there, with the threshold `2/3`, exactly when its function form, answering `[true]` on the
yes-instances and `[false]` on the no-instances, is in BQP with the threshold `3/4`. -/
theorem inPromiseBQP_hGate_iff_inBQP (Y No : Set (List Bool)) :
    InPromiseBQP ![hGate] Y No ↔
      InBQP ![hGate] fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) := by
  refine ⟨fun h => ?_, InBQP.inPromiseBQP⟩
  rw [inPromiseBQP_hGate_iff] at h
  refine (inBQP_firstLetter _).mono fun x y hy => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := h.1 x hx
    cases x with
    | nil => simp at h1
    | cons b x =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      rw [hy, h1]
      rfl
  · have h1 := h.2 x hx
    cases x with
    | nil =>
      rw [hy]
      rfl
    | cons b x =>
      cases b
      · rw [hy]
        rfl
      · simp at h1

/-- Limit outside the source's domain: over the Hadamard gate alone, which is not universal, every
search problem with a finite answer alphabet is BQP-hard. -/
theorem isBQPHard_hGate {Γ Γ' : Type} [Finite Γ'] (R : List Γ → List Γ' → Prop) :
    IsBQPHard ![hGate] R :=
  isBQPHard_of_forall_pow_lt ⟨hMatrix, hMatrix_mem_unitaryGroup⟩ normSq_hMatrix_pow_lt R

/-- Non-example: over the Hadamard gate alone the problem whose only valid answer is `[true]` is
BQP-hard, as every problem is, and not BQP-complete: a fair coin does not answer it. -/
theorem not_isBQPComplete_hGate_true :
    IsBQPHard ![hGate] (fun (_ y : List Bool) => y = [true]) ∧
      ¬ IsBQPComplete ![hGate] fun _ y => y = [true] :=
  ⟨isBQPHard_hGate _, fun h => not_inBQP_true_hGate h.1⟩

/-- Limit outside the source's domain: the Hadamard gate alone is not universal, so completeness
over it is only membership in BQP. -/
theorem isBQPComplete_hGate_iff (R : List Bool → List Bool → Prop) :
    IsBQPComplete ![hGate] R ↔ InBQP ![hGate] R :=
  ⟨fun h => h.1, fun h => ⟨h, isBQPHard_hGate R⟩⟩

end OneGate

/-! ### The two thresholds -/

section Thresholds

variable {N : ℕ} {G : Fin N → Quantum.Gate} {Γ Γ' : Type}

/-- Property (the two thresholds): a BQP-hard problem is hard for the promise problems that are
in BQP with the threshold `3/4` of `InBQP`: every promise problem whose function form, answering
`[true]` on the yes-instances and `[false]` on the no-instances, is in BQP is polynomial-time
Turing reducible to it. The threshold `2/3` of `InPromiseBQP` only adds promise problems to
reduce. -/
theorem IsBQPHard.reducible_of_inBQP {R : List Γ → List Γ' → Prop} (h : IsBQPHard G R) :
    ∃ B₀ : Polynomial ℕ, ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)),
      InBQP G (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) →
      PolyTimeTuringReducibleRel
        (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
        (IsBQPHard.shortAnswers (B₀ + C) R) := by
  obtain ⟨B₀, hB⟩ := h
  exact ⟨B₀, fun C Y No hYN => hB C Y No (InBQP.inPromiseBQP hYN)⟩

/-- Property (one threshold): a BQP-complete problem is in BQP and every promise problem in BQP,
both with the threshold `3/4` of `InBQP`, is polynomial-time Turing reducible to it. -/
theorem IsBQPComplete.reducible_of_inBQP {R : List Bool → List Bool → Prop}
    (h : IsBQPComplete G R) :
    InBQP G R ∧ ∃ B₀ : Polynomial ℕ, ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)),
      InBQP G (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) →
      PolyTimeTuringReducibleRel
        (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
        (IsBQPHard.shortAnswers (B₀ + C) R) :=
  ⟨h.1, h.2.reducible_of_inBQP⟩

end Thresholds

end Complexity

/-! ### The SWAP and Fredkin gates -/

namespace Quantum

/-- The SWAP matrix on the bit strings of two qubits: it sends `|a, b⟩` to `|b, a⟩`. -/
def swapMatrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- The Fredkin matrix (controlled SWAP) on the bit strings of three qubits, the qubit `0` being
the control: it sends `|1, b, c⟩` to `|1, c, b⟩` and `|0, b, c⟩` to itself. -/
def fredkinMatrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.of fun x y =>
    if x 0 = y 0 ∧ x 1 = (if y 0 then y 2 else y 1) ∧ x 2 = (if y 0 then y 1 else y 2) then 1
    else 0

/-- The NOT matrix is the matrix of the permutation of the basis states that negates the bit. -/
theorem xMatrix_eq_permMatrix :
    xMatrix = Complexity.CircuitAcceptance.permMatrix Complexity.CircuitAcceptance.notPerm := by
  ext x y
  have h : x 0 = !y 0 ↔ x = Complexity.CircuitAcceptance.notPerm y := by
    rw [show Complexity.CircuitAcceptance.notPerm y = fun i => !y i from rfl]
    simp [funext_iff, Fin.forall_fin_one]
  simp only [xMatrix, Complexity.CircuitAcceptance.permMatrix, Matrix.of_apply, h]

/-- The SWAP matrix is the matrix of the permutation of the basis states that exchanges the two
bits. -/
theorem swapMatrix_eq_permMatrix :
    swapMatrix = Complexity.CircuitAcceptance.permMatrix Complexity.CircuitAcceptance.swapPerm := by
  ext x y
  have h : x 0 = y 1 ∧ x 1 = y 0 ↔ x = Complexity.CircuitAcceptance.swapPerm y := by
    rw [show Complexity.CircuitAcceptance.swapPerm y = fun i => y (Equiv.swap 0 1 i) from rfl]
    simp [funext_iff, Fin.forall_fin_two]
  simp only [swapMatrix, Complexity.CircuitAcceptance.permMatrix, Matrix.of_apply, h]

/-- The Fredkin matrix is the matrix of the permutation of the basis states that exchanges the
last two bits when the first bit is set. -/
theorem fredkinMatrix_eq_permMatrix :
    fredkinMatrix =
      Complexity.CircuitAcceptance.permMatrix Complexity.CircuitAcceptance.fredkinPerm := by
  ext x y
  have h : x 0 = y 0 ∧ x 1 = (if y 0 then y 2 else y 1) ∧ x 2 = (if y 0 then y 1 else y 2) ↔
      x = Complexity.CircuitAcceptance.fredkinPerm y := by
    rw [show Complexity.CircuitAcceptance.fredkinPerm y =
      fun i => if y 0 then y (Equiv.swap 1 2 i) else y i from rfl]
    cases h0 : y 0 <;>
      simp +contextual [funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_of_ne_of_ne, h0]
  simp only [fredkinMatrix, Complexity.CircuitAcceptance.permMatrix, Matrix.of_apply, h]

/-- The SWAP matrix is unitary. -/
theorem swapMatrix_mem_unitaryGroup : swapMatrix ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  swapMatrix_eq_permMatrix ▸ Complexity.CircuitAcceptance.permMatrix_mem_unitaryGroup _

/-- The Fredkin matrix is unitary. -/
theorem fredkinMatrix_mem_unitaryGroup :
    fredkinMatrix ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ :=
  fredkinMatrix_eq_permMatrix ▸ Complexity.CircuitAcceptance.permMatrix_mem_unitaryGroup _

/-- The SWAP gate. -/
def swapGate : Gate :=
  ⟨2, swapMatrix, swapMatrix_mem_unitaryGroup⟩

/-- The Fredkin gate. -/
def fredkinGate : Gate :=
  ⟨3, fredkinMatrix, fredkinMatrix_mem_unitaryGroup⟩

/-- The NOT gate is the permutation gate of the negation of the bit. -/
theorem xGate_eq_permGate : xGate = Complexity.CircuitAcceptance.notGate :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext xMatrix_eq_permMatrix))

/-- The SWAP gate is the permutation gate of the exchange of two bits. -/
theorem swapGate_eq_permGate : swapGate = Complexity.CircuitAcceptance.swapGate :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext swapMatrix_eq_permMatrix))

/-- The Fredkin gate is the permutation gate of the controlled exchange of two bits. -/
theorem fredkinGate_eq_permGate : fredkinGate = Complexity.CircuitAcceptance.fredkinGate :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext fredkinMatrix_eq_permMatrix))

end Quantum

namespace Complexity

open Quantum Turing

/-! ### The circuit acceptance problem over a universal gate set -/

section CircuitAcceptance

/-- The flags of the symbol `k` of a program over `N` gates: `N + 2` letters, of which the
letter `k` alone is `true`. -/
def programFlags (N k : ℕ) : List Bool :=
  (List.range (N + 2)).map fun j => j == k

/-- The program of a circuit over `N` gates. The step `(i, p)`, the gate `i` on the qubits from
`p` on, is written as `p` symbols `0`, the symbol `i + 2` and `p` symbols `1`: move the register
by `p` places, apply the gate `i` to its first qubits, move it back. The program is the word of
the flags of these symbols, step after step, read from right to left. -/
def programCode {N : ℕ} (c : List (Fin N × ℕ)) : List Bool :=
  ((c.flatMap fun s => List.replicate s.2 0 ++ (s.1.val + 2) :: List.replicate s.2 1).flatMap
    (programFlags N)).reverse

/-- The acceptance probability of the circuit `c` over `G`: the probability that the first
qubit is measured as `1` when `c` is run on the zero state of the qubits that it uses, as many
as the largest `p + k` over its steps `(i, p)`, with `k` the number of qubits of the gate `i`,
and at least one. -/
noncomputable def acceptanceProb {N : ℕ} (G : Fin N → Gate) (c : List (Fin N × ℕ)) : ℝ :=
  measureProb (circuitMatrix G (c.foldr (fun s m => max (s.2 + (G s.1).1) m) 1) c)
    (fun _ => false) {y | (List.ofFn y).take 1 = [true]}

/-- The circuit acceptance problem over the gate set `G`. On the program of a circuit that
accepts with probability at least `2/3` the only valid answer is `[true]`; on the program of a
circuit that accepts with probability at most `1/3` the only valid answer is `[false]`; on every
other word every answer is valid. -/
def circuitAcceptance {N : ℕ} (G : Fin N → Gate) : List Bool → List Bool → Prop :=
  fun w y => ∀ c : List (Fin N × ℕ), w = programCode c →
    (2 / 3 ≤ acceptanceProb G c → y = [true]) ∧ (acceptanceProb G c ≤ 1 / 3 → y = [false])

/-- The gate set of the Hadamard, `π/8`, controlled NOT, NOT, SWAP and Fredkin gates, in this
order. -/
noncomputable def acceptanceGates : Fin 6 → Gate :=
  ![hGate, tGate, cnotGate, xGate, swapGate, fredkinGate]

/-- The index of a symbol of a program: `0` and `1` for the two moves of the register, `i + 2`
for the gate `i`. -/
def symbolIndex {N : ℕ} : CircuitAcceptance.Sym N → ℕ
  | .rot => 0
  | .unrot => 1
  | .gate i => i.val + 2

/-- The flags of a symbol are the flags of its index. -/
theorem programFlags_symbolIndex {N : ℕ} (σ : CircuitAcceptance.Sym N) :
    programFlags N (symbolIndex σ) = CircuitAcceptance.onehot σ := by
  have hr : List.range (N + 2) = 0 :: 1 :: (List.range N).map (· + 2) := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  unfold programFlags
  rw [hr]
  cases σ with
  | rot =>
    simp only [symbolIndex, CircuitAcceptance.onehot, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (congrArg₂ _ (by simp) ?_)
    exact List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      simp⟩
  | unrot =>
    simp only [symbolIndex, CircuitAcceptance.onehot, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (congrArg₂ _ (by simp) ?_)
    exact List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      simp⟩
  | gate i =>
    simp only [symbolIndex, CircuitAcceptance.onehot, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp) (congrArg₂ _ (by simp) ?_)
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp [Fin.ext_iff, beq_eq_decide]

/-- The program of a circuit is its program in the sense of the lemmas on the universal
circuit. -/
theorem programCode_eq_progCode {N : ℕ} (c : List (Fin N × ℕ)) :
    programCode c = CircuitAcceptance.progCode c := by
  have h : (c.flatMap fun s => List.replicate s.2 0 ++ (s.1.val + 2) :: List.replicate s.2 1) =
      (CircuitAcceptance.stream c).map symbolIndex := by
    simp [CircuitAcceptance.stream, List.map_flatMap, symbolIndex]
  unfold programCode CircuitAcceptance.progCode
  rw [h, List.flatMap_map]
  simp only [programFlags_symbolIndex]

/-- The circuit acceptance problem is the problem of the lemmas on the universal circuit. -/
theorem circuitAcceptance_eq_problem {N : ℕ} (G : Fin N → Gate) :
    circuitAcceptance G = CircuitAcceptance.problem G := by
  funext w y
  have h23 : (2 / 3 : ℝ) = 1 - 1 / 3 := by norm_num
  simp only [circuitAcceptance, CircuitAcceptance.problem, programCode_eq_progCode, h23]
  rfl

/-- Value: the program of the circuit of one NOT gate on the first qubit, over the six gates,
is the word of the eight flags of the symbol `5`, read from right to left. -/
theorem programCode_not :
    programCode [((3 : Fin 6), 0)] = [false, false, true, false, false, false, false, false] := by
  decide

/-- Property: the program determines the circuit. -/
theorem programCode_injective {N : ℕ} :
    Function.Injective (programCode : List (Fin N × ℕ) → List Bool) := by
  intro c c' h
  rw [programCode_eq_progCode, programCode_eq_progCode] at h
  exact CircuitAcceptance.progCode_injective h

/-- Value: the circuit without steps accepts with probability `0`. -/
theorem acceptanceProb_nil {N : ℕ} (G : Fin N → Gate) : acceptanceProb G [] = 0 :=
  CircuitAcceptance.acc_nil G

/-- Value: the circuit of one NOT gate on the first qubit accepts with probability `1`. -/
theorem acceptanceProb_not {N : ℕ} (G : Fin N → Gate) {iX : Fin N} (hX : G iX = xGate) :
    acceptanceProb G [(iX, 0)] = 1 :=
  CircuitAcceptance.acc_singleton_not G (hX.trans xGate_eq_permGate)

/-- Value: on the program of the circuit without steps the only valid answer is `[false]`. -/
theorem circuitAcceptance_nil {N : ℕ} (G : Fin N → Gate) (y : List Bool) :
    circuitAcceptance G (programCode ([] : List (Fin N × ℕ))) y ↔ y = [false] := by
  rw [circuitAcceptance_eq_problem, programCode_eq_progCode]
  exact CircuitAcceptance.problem_progCode_nil G y

/-- Value: on the program of the circuit of one NOT gate on the first qubit the only valid
answer is `[true]`. -/
theorem circuitAcceptance_not {N : ℕ} (G : Fin N → Gate) {iX : Fin N} (hX : G iX = xGate)
    (y : List Bool) : circuitAcceptance G (programCode [(iX, 0)]) y ↔ y = [true] := by
  rw [circuitAcceptance_eq_problem, programCode_eq_progCode]
  exact CircuitAcceptance.problem_progCode_not G (hX.trans xGate_eq_permGate) y

/-- Value: over the gate set of the Hadamard, `π/8`, controlled NOT, NOT, SWAP and Fredkin
gates, the circuit of one Hadamard gate on the first qubit accepts with probability `1/2`. -/
theorem acceptanceProb_hadamard : acceptanceProb acceptanceGates [((0 : Fin 6), 0)] = 1 / 2 := by
  change measureProb (circuitMatrix acceptanceGates 1 [(0, 0)]) (fun _ => false)
    {y | (List.ofFn y).take 1 = [true]} = 1 / 2
  have h : stepMatrix acceptanceGates 1 (0, 0) = hMatrix := by
    unfold stepMatrix
    rw [dif_pos (by simp [acceptanceGates, hGate])]
    exact placeGate_full _ _
  rw [circuitMatrix_cons, circuitMatrix_nil, one_mul, h]
  simp only [measureProb, sum_fin_one_bool]
  simp [hMatrix, Complex.normSq_eq_norm_sq]

/-- Value: on the program of the circuit of one Hadamard gate, which accepts with probability
`1/2`, every answer is valid. -/
theorem circuitAcceptance_hadamard (y : List Bool) :
    circuitAcceptance acceptanceGates (programCode [((0 : Fin 6), 0)]) y := by
  intro c hc
  obtain rfl : [((0 : Fin 6), 0)] = c := programCode_injective hc
  rw [acceptanceProb_hadamard]
  exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩

/-- The entries of the NOT matrix are efficiently computable numbers. -/
theorem isEfficientlyComputable_xMatrix (x y : Fin 1 → Bool) :
    IsEfficientlyComputable (xMatrix x y) := by
  unfold xMatrix
  rw [Matrix.of_apply]
  split_ifs
  exacts [isEfficientlyComputable_one, isEfficientlyComputable_zero]

/-- The entries of the SWAP matrix are efficiently computable numbers. -/
theorem isEfficientlyComputable_swapMatrix (x y : Fin 2 → Bool) :
    IsEfficientlyComputable (swapMatrix x y) := by
  unfold swapMatrix
  rw [Matrix.of_apply]
  split_ifs
  exacts [isEfficientlyComputable_one, isEfficientlyComputable_zero]

/-- The entries of the Fredkin matrix are efficiently computable numbers. -/
theorem isEfficientlyComputable_fredkinMatrix (x y : Fin 3 → Bool) :
    IsEfficientlyComputable (fredkinMatrix x y) := by
  unfold fredkinMatrix
  rw [Matrix.of_apply]
  split_ifs
  exacts [isEfficientlyComputable_one, isEfficientlyComputable_zero,
    isEfficientlyComputable_one, isEfficientlyComputable_zero]

/-- Example: the circuit acceptance problem is in BQP over every finite gate set of gates on at
most three qubits that contains the NOT, SWAP and Fredkin gates. A polynomial-time uniform
family of circuits over `G` runs the program that it is given, five times on fresh qubits, and
answers with the majority of the five first qubits. -/
theorem inBQP_circuitAcceptance {N : ℕ} (G : Fin N → Gate) {iX iS iF : Fin N}
    (hX : G iX = xGate) (hS : G iS = swapGate) (hF : G iF = fredkinGate)
    (h3 : ∀ i, (G i).1 ≤ 3) : InBQP G (circuitAcceptance G) := by
  rw [circuitAcceptance_eq_problem]
  exact CircuitAcceptance.inBQP_problem G (hX.trans xGate_eq_permGate)
    (hS.trans swapGate_eq_permGate) (hF.trans fredkinGate_eq_permGate) h3

/-- Example: over such a gate set the promise problem of the programs of the circuits that
accept with probability at least `2/3`, against those of the circuits that accept with
probability at most `1/3`, is in BQP. -/
theorem inPromiseBQP_circuitAcceptance {N : ℕ} (G : Fin N → Gate) {iX iS iF : Fin N}
    (hX : G iX = xGate) (hS : G iS = swapGate) (hF : G iF = fredkinGate)
    (h3 : ∀ i, (G i).1 ≤ 3) :
    InPromiseBQP G {w | ∃ c, w = programCode c ∧ 2 / 3 ≤ acceptanceProb G c}
      {w | ∃ c, w = programCode c ∧ acceptanceProb G c ≤ 1 / 3} :=
  InBQP.inPromiseBQP <| (inBQP_circuitAcceptance G hX hS hF h3).mono fun _ _ h =>
    ⟨fun ⟨c, hc, hp⟩ => (h c hc).1 hp, fun ⟨c, hc, hp⟩ => (h c hc).2 hp⟩

/-- Example: the circuit acceptance problem is BQP-hard over every finite gate set that
contains the NOT gate. A promise problem in BQP is decided by a uniform family of circuits; the
reduction sends an input `x` to the program of the circuit that writes `x` with NOT gates and
then runs the circuit of the family for the length of `x`, and asks the oracle once. -/
theorem isBQPHard_circuitAcceptance {N : ℕ} (G : Fin N → Gate) {iX : Fin N}
    (hX : G iX = xGate) : IsBQPHard G (circuitAcceptance G) := by
  rw [circuitAcceptance_eq_problem]
  exact CircuitAcceptance.isBQPHard_problem G (hX.trans xGate_eq_permGate)

/-- Example: the circuit acceptance problem is BQP-complete over every finite gate set of gates
on at most three qubits that contains the NOT, SWAP and Fredkin gates. -/
theorem isBQPComplete_circuitAcceptance {N : ℕ} (G : Fin N → Gate) {iX iS iF : Fin N}
    (hX : G iX = xGate) (hS : G iS = swapGate) (hF : G iF = fredkinGate)
    (h3 : ∀ i, (G i).1 ≤ 3) : IsBQPComplete G (circuitAcceptance G) := by
  rw [circuitAcceptance_eq_problem]
  exact CircuitAcceptance.isBQPComplete_problem G (hX.trans xGate_eq_permGate)
    (hS.trans swapGate_eq_permGate) (hF.trans fredkinGate_eq_permGate) h3

/-- The gate set of the Hadamard, `π/8`, controlled NOT, NOT, SWAP and Fredkin gates is
universal: it contains the standard gate set. -/
theorem isUniversalGateSet_acceptanceGates : IsUniversalGateSet acceptanceGates := by
  refine IsUniversalGateSet.of_comp acceptanceGates (Fin.castAdd 3) ?_
  have h : acceptanceGates ∘ Fin.castAdd 3 = standardGates := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact isUniversalGateSet_standardGates

/-- The gates of the gate set of the Hadamard, `π/8`, controlled NOT, NOT, SWAP and Fredkin
gates act on at most three qubits. -/
theorem fst_acceptanceGates_le (i : Fin 6) : (acceptanceGates i).1 ≤ 3 := by
  fin_cases i <;> decide

/-- Example (a universal gate set): over the universal gate set of the Hadamard, `π/8`,
controlled NOT, NOT, SWAP and Fredkin gates, the circuit acceptance problem is in BQP, its
promise problem is in BQP, and it is BQP-hard. -/
theorem inBQP_and_isBQPHard_circuitAcceptance_acceptanceGates :
    IsUniversalGateSet acceptanceGates ∧
      InBQP acceptanceGates (circuitAcceptance acceptanceGates) ∧
      InPromiseBQP acceptanceGates
        {w | ∃ c, w = programCode c ∧ 2 / 3 ≤ acceptanceProb acceptanceGates c}
        {w | ∃ c, w = programCode c ∧ acceptanceProb acceptanceGates c ≤ 1 / 3} ∧
      IsBQPHard acceptanceGates (circuitAcceptance acceptanceGates) :=
  ⟨isUniversalGateSet_acceptanceGates,
    inBQP_circuitAcceptance acceptanceGates (iX := 3) (iS := 4) (iF := 5) rfl rfl rfl
      fst_acceptanceGates_le,
    inPromiseBQP_circuitAcceptance acceptanceGates (iX := 3) (iS := 4) (iF := 5) rfl rfl rfl
      fst_acceptanceGates_le,
    isBQPHard_circuitAcceptance acceptanceGates (iX := 3) rfl⟩

/-- Example (a universal gate set): the gate set of the Hadamard, `π/8`, controlled NOT, NOT,
SWAP and Fredkin gates is universal and the entries of its matrices are efficiently computable
numbers. The program determines the circuit; on the program of the circuit without steps the
only valid answer of the circuit acceptance problem is `[false]`, on the program of one NOT
gate it is `[true]`, and on the program of one Hadamard gate, which accepts with probability
`1/2`, every answer is valid. The circuit acceptance problem over this gate set is BQP-complete
over it. -/
theorem isBQPComplete_circuitAcceptance_acceptanceGates :
    IsUniversalGateSet acceptanceGates ∧
      (∀ i a b, IsEfficientlyComputable ((acceptanceGates i).2.1 a b)) ∧
      Function.Injective (programCode (N := 6)) ∧
      (∀ y, circuitAcceptance acceptanceGates (programCode ([] : List (Fin 6 × ℕ))) y ↔
        y = [false]) ∧
      (∀ y, circuitAcceptance acceptanceGates (programCode [((3 : Fin 6), 0)]) y ↔ y = [true]) ∧
      (∀ y, circuitAcceptance acceptanceGates (programCode [((0 : Fin 6), 0)]) y) ∧
      IsBQPComplete acceptanceGates (circuitAcceptance acceptanceGates) := by
  refine ⟨isUniversalGateSet_acceptanceGates, fun i => ?_, programCode_injective,
    circuitAcceptance_nil acceptanceGates, circuitAcceptance_not acceptanceGates (iX := 3) rfl,
    circuitAcceptance_hadamard,
    isBQPComplete_circuitAcceptance acceptanceGates (iX := 3) (iS := 4) (iF := 5) rfl rfl rfl
      fst_acceptanceGates_le⟩
  fin_cases i
  · exact isEfficientlyComputable_hMatrix
  · exact isEfficientlyComputable_tMatrix
  · exact isEfficientlyComputable_cnotMatrix
  · exact isEfficientlyComputable_xMatrix
  · exact isEfficientlyComputable_swapMatrix
  · exact isEfficientlyComputable_fredkinMatrix

/-- Property: a function in FP that answers the circuit acceptance problem over a gate set
that contains the NOT gate would put BQP over that gate set within classical polynomial time:
every promise problem in BQP over it with disjoint sets of yes- and no-instances would be
decided by a polynomial-time machine. -/
theorem exists_decider_of_inFP_circuitAcceptance {N : ℕ} {G : Fin N → Gate} {iX : Fin N}
    (hX : G iX = xGate) {f : List Bool → List Bool} (hf : InFP id id f)
    (hR : ∀ x, circuitAcceptance G x (f x)) {Y No : Set (List Bool)} (hd : Disjoint Y No)
    (hYN : InPromiseBQP G Y No) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      (∀ w ∈ Y, OutputsWithin M w [true] (p.eval w.length)) ∧
        ∀ w ∈ No, OutputsWithin M w [false] (p.eval w.length) :=
  (isBQPHard_circuitAcceptance G hX).exists_decider_of_inFP hf (fun x _ => hR x) hd hYN

/-- Link with `Complexity.PolyTimeTuringReducible`: if the problem of computing a function `f`
on words, with values of polynomially bounded length, is BQP-hard, then every decision problem
in BQP, as the function that sends a word to the one-letter word of its truth value, is
polynomial-time Turing reducible to `f`, both being function problems on words. -/
theorem IsBQPHard.polyTimeTuringReducible_of_inPromiseBQP {N : ℕ} {G : Fin N → Gate}
    {Γ Γ' : Type} {f : List Γ → List Γ'} (b : Polynomial ℕ)
    (hb : ∀ x, (f x).length ≤ b.eval x.length) (h : IsBQPHard G fun x y => y = f x)
    (D : List Bool → Bool) (hD : InPromiseBQP G {x | D x = true} {x | D x = false}) :
    PolyTimeTuringReducible (fun x : List Bool => x) (fun v : List Bool => v) (fun x => [D x])
      (fun x : List Γ => x) (fun v : List Γ' => v) f := by
  have r := (isBQPHard_iff_of_bounded b fun x y hy => hy ▸ hb x).1 h _ _ hD
  have r₁ : PolyTimeTuringReducibleRel (fun w v : List Bool => ∃ a, a = w ∧ [D a] = v)
      fun x y => y = f x := by
    refine r.to_subproblem (fun w _ _ => ⟨[D w], ?_⟩) fun w v _ _ hv => ⟨w, rfl, ?_⟩
    · exact ⟨fun hw => congrArg (fun b : Bool => [b]) (show D w = true from hw),
        fun hw => congrArg (fun b : Bool => [b]) (show D w = false from hw)⟩
    · cases hDw : D w
      · exact (hv.2 hDw).symm
      · exact (hv.1 hDw).symm
  refine (polyTimeTuringReducible_iff_rel fun a a' e => congrArg f e).2
    ⟨fun a a' e => by rw [e], ?_⟩
  refine r₁.of_subproblem (fun w _ _ => ⟨f w, w, rfl, rfl⟩) fun w u _ _ hu => ?_
  obtain ⟨_, rfl, rfl⟩ := hu
  rfl

/-- Property: the machine of a reduction writes short solutions. A problem that is
polynomial-time Turing reducible to `R` stays reducible to `R` when its solutions are restricted
to those of length at most `(b + c)(|w|)` on each instance `w`, for a suitable polynomial `b`
and every polynomial `c`. -/
theorem PolyTimeTuringReducibleRel.shortAnswers {Γ₁ Γ₁' Γ₂ Γ₂' : Type}
    {S : List Γ₁ → List Γ₁' → Prop} {R : List Γ₂ → List Γ₂' → Prop}
    (h : PolyTimeTuringReducibleRel S R) :
    ∃ b : Polynomial ℕ, ∀ c : Polynomial ℕ,
      PolyTimeTuringReducibleRel (IsBQPHard.shortAnswers (b + c) S) R := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (TM2.opsBound tm) * p, fun c =>
    ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO w hw => ?_⟩⟩
  obtain ⟨v, hc, hv, ⟨hev⟩⟩ := hrun O hO w (hw.imp fun _ h => h.1)
  refine ⟨v, hc, ⟨hv, ?_⟩, ⟨hev⟩⟩
  have h1 := length_le_of_stepsTo_oracleStep tm kq ka qs as _ (n := hev.steps) hev.evals_in_steps
    hk.2.2.2.2.1.symm
  have h0 : ((initList tm (w.map e₀.symm)).stk tm.k₁).length ≤ w.length := by
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  have h2 : TM2.opsBound tm * hev.steps ≤ TM2.opsBound tm * p.eval w.length :=
    Nat.mul_le_mul_left _ hev.steps_le_m
  simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/-- Every word has an answer of one letter for the circuit acceptance problem. -/
theorem exists_circuitAcceptance_singleton {N : ℕ} (G : Fin N → Gate) (w : List Bool) :
    ∃ b : Bool, circuitAcceptance G w [b] := by
  by_cases hw : ∃ c, w = programCode c ∧ acceptanceProb G c ≤ 1 / 3
  · obtain ⟨c, rfl, hp⟩ := hw
    refine ⟨false, fun c' hc' => ⟨fun hp' => ?_, fun _ => rfl⟩⟩
    obtain rfl := programCode_injective hc'
    linarith
  · exact ⟨true, fun c hc => ⟨fun _ => rfl, fun hp => (hw ⟨c, hc, hp⟩).elim⟩⟩

/-- Example (polynomials with natural values): over the universal gate set of the Hadamard, `π/8`,
controlled NOT, NOT, SWAP and Fredkin gates, the following problem is BQP-complete: answer the
circuit acceptance problem on a word of length `n`, and write `n (n - 1) / 2` letters after the
answer. With numbers of ancillary and garbage qubits that are polynomials with natural
coefficients it is not solved with any probability `θ > 0`. -/
theorem isBQPComplete_circuitAcceptance_append_choose :
    IsBQPComplete acceptanceGates (fun x y => ∃ u v, y = u ++ v ∧
        circuitAcceptance acceptanceGates x u ∧ v.length = x.length.choose 2) ∧
      ∀ θ : ℝ, 0 < θ → ¬ InBQP.SolvedWith acceptanceGates θ fun x y => ∃ u v, y = u ++ v ∧
        circuitAcceptance acceptanceGates x u ∧ v.length = x.length.choose 2 := by
  refine ⟨⟨inBQP_and_isBQPHard_circuitAcceptance_acceptanceGates.2.1.append_letters
    (e := fun n => n.choose 2) (Polynomial.C 2⁻¹ * Polynomial.X * (Polynomial.X - 1))
    fun n => ?_, ?_⟩, fun θ hθ h => ?_⟩
  · rw [Nat.cast_choose_two]
    simp
    ring
  · obtain ⟨B, hB⟩ := isBQPHard_circuitAcceptance acceptanceGates (iX := 3) rfl
    refine ⟨Polynomial.X ^ 2 + 1, fun C Y No hYN => (hB 1 Y No hYN).trans (fun w => ?_) ?_⟩
    · obtain ⟨b, hb⟩ := exists_circuitAcceptance_singleton acceptanceGates w
      exact ⟨[b], hb, by simp⟩
    · have hhead : PolyFun fun y : List Bool => [y.head?.getD false] :=
        polyFun_iff.2 ⟨TM2.headTestAux fun o : Option Bool => o.getD false, Polynomial.X + 1,
          fun w => by
            simpa [OutputsWithin] using
              TM2.headTestAux_outputsInTime (fun o : Option Bool => o.getD false) w⟩
      have hid : PolyFun fun w : List Bool => w := (polyFun_map id).congr List.map_id
      refine polyTimeTuringReducibleRel_shortAnswers_of_karp_post (hid.polyFunOn Set.univ)
        (hhead.polyFunOn Set.univ) _ (fun _ _ => trivial) (fun x _ => ?_) (fun _ _ _ _ _ => trivial)
        fun x y _ hy _ => ⟨fun c hc => ?_, by simp⟩
      · obtain ⟨b, hb⟩ := exists_circuitAcceptance_singleton acceptanceGates x
        refine ⟨[b] ++ List.replicate (x.length.choose 2) false, ⟨_, _, rfl, hb, by simp⟩, ?_⟩
        have h₁ : x.length.choose 2 ≤ x.length ^ 2 := Nat.choose_le_pow _ _
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · obtain ⟨u, v, rfl, hu, -⟩ := hy
        refine ⟨fun hp => ?_, fun hp => ?_⟩
        · rw [(hu c hc).1 hp]
          rfl
        · rw [(hu c hc).2 hp]
          rfl
  · have h' := h.sub_dvd_sub hθ (x := programCode [((3 : Fin 6), 0)])
      (x' := programCode ([] : List (Fin 6 × ℕ))) (k := 29) (k' := 1)
      (by
        rintro _ ⟨u, v, rfl, hu, hv⟩
        rw [(circuitAcceptance_not acceptanceGates (iX := 3) rfl u).1 hu, List.length_append, hv]
        decide)
      (by
        rintro _ ⟨u, v, rfl, hu, hv⟩
        rw [(circuitAcceptance_nil acceptanceGates u).1 hu, List.length_append, hv]
        decide)
    rw [programCode_not] at h'
    norm_num [programCode] at h'

/-- Property (the two thresholds give one notion of hardness): over a finite gate set of gates on
at most three qubits that contains the NOT, SWAP and Fredkin gates, a problem is BQP-hard as
soon as every promise problem that is in BQP with the threshold `3/4` of `InBQP` is
polynomial-time Turing reducible to it. A promise problem decided with probability `2/3`
reduces to circuit acceptance; circuit acceptance is decided with probability `3/4`, by five
runs and a majority vote, so it reduces to the problem; and the two reductions compose, because
circuit acceptance has an answer on every word. -/
theorem isBQPHard_iff_forall_inBQP {N : ℕ} (G : Fin N → Gate) {iX iS iF : Fin N}
    (hX : G iX = xGate) (hS : G iS = swapGate) (hF : G iF = fredkinGate)
    (h3 : ∀ i, (G i).1 ≤ 3) {Γ Γ' : Type} (R : List Γ → List Γ' → Prop) :
    IsBQPHard G R ↔ ∃ B₀ : Polynomial ℕ, ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)),
      InBQP G (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) →
      PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
        (IsBQPHard.shortAnswers (B₀ + C) R) := by
  refine ⟨fun h => h.reducible_of_inBQP, fun ⟨B₀, hB⟩ => ⟨B₀, fun C Y No hYN => ?_⟩⟩
  -- circuit acceptance is a promise problem decided with probability `3/4`
  have hacc : InBQP G fun x y =>
      (x ∈ {w | ∃ c, w = programCode c ∧ 2 / 3 ≤ acceptanceProb G c} → y = [true]) ∧
      (x ∈ {w | ∃ c, w = programCode c ∧ acceptanceProb G c ≤ 1 / 3} → y = [false]) :=
    (inBQP_circuitAcceptance G hX hS hF h3).mono fun _ _ h =>
      ⟨fun ⟨c, hc, hp⟩ => (h c hc).1 hp, fun ⟨c, hc, hp⟩ => (h c hc).2 hp⟩
  obtain ⟨b, hb⟩ := (hB C _ _ hacc).shortAnswers
  obtain ⟨B₁, hB₁⟩ := isBQPHard_circuitAcceptance G hX
  -- the problem in the middle: circuit acceptance with answers of bounded length
  have h₂ : PolyTimeTuringReducibleRel
      (IsBQPHard.shortAnswers (B₁ + (b + 1)) (circuitAcceptance G))
      (IsBQPHard.shortAnswers (B₀ + C) R) := by
    refine (hb (B₁ + 1)).to_subproblem (fun w v hv => ⟨v, ⟨?_, ?_⟩, ?_⟩)
      fun w v v' _ hv => ⟨fun c hc => ⟨fun hp => hv.1.1 ⟨c, hc, hp⟩, fun hp => hv.1.2 ⟨c, hc, hp⟩⟩,
        hv.2.trans (le_of_eq ?_)⟩
    · rintro ⟨c, hc, hp⟩
      exact (hv.1 c hc).1 hp
    · rintro ⟨c, hc, hp⟩
      exact (hv.1 c hc).2 hp
    · exact hv.2.trans (le_of_eq (by simp only [Polynomial.eval_add]; ring))
    · simp only [Polynomial.eval_add]
      ring
  refine (hB₁ (b + 1) Y No hYN).trans (fun w => ?_) h₂
  -- every word has a short answer
  obtain ⟨u, hu⟩ := exists_circuitAcceptance_singleton G w
  refine ⟨[u], hu, ?_⟩
  simp only [List.length_singleton, Polynomial.eval_add, Polynomial.eval_one]
  omega

/-- Property (completeness with one threshold): over a finite gate set of gates on at most three
qubits that contains the NOT, SWAP and Fredkin gates, a problem is BQP-complete exactly when it
is in BQP and every promise problem in BQP, both with the threshold `3/4` of `InBQP`, is
polynomial-time Turing reducible to it. The threshold `2/3` of `InPromiseBQP` in the definition
of hardness changes nothing. No promise problem is amplified for this but circuit acceptance,
which is decided with probability `3/4` by five runs and a majority vote
(`inBQP_circuitAcceptance`). -/
theorem isBQPComplete_iff_forall_inBQP {N : ℕ} (G : Fin N → Gate) {iX iS iF : Fin N}
    (hX : G iX = xGate) (hS : G iS = swapGate) (hF : G iF = fredkinGate)
    (h3 : ∀ i, (G i).1 ≤ 3) (R : List Bool → List Bool → Prop) :
    IsBQPComplete G R ↔ InBQP G R ∧ ∃ B₀ : Polynomial ℕ,
      ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)),
        InBQP G (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) →
        PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
          (IsBQPHard.shortAnswers (B₀ + C) R) :=
  and_congr_right fun _ => isBQPHard_iff_forall_inBQP G hX hS hF h3 R

/-- Example (a universal gate set): over the universal gate set of the Hadamard, `π/8`,
controlled NOT, NOT, SWAP and Fredkin gates, a problem is BQP-complete exactly when it is in BQP
and every promise problem in BQP, both with the threshold `3/4` of the source, is
polynomial-time Turing reducible to it. -/
theorem isBQPComplete_acceptanceGates_iff (R : List Bool → List Bool → Prop) :
    IsBQPComplete acceptanceGates R ↔ InBQP acceptanceGates R ∧ ∃ B₀ : Polynomial ℕ,
      ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)),
        InBQP acceptanceGates (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) →
        PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
          (IsBQPHard.shortAnswers (B₀ + C) R) :=
  isBQPComplete_iff_forall_inBQP acceptanceGates (iX := 3) (iS := 4) (iF := 5) rfl rfl rfl
    fst_acceptanceGates_le R

/-- Property: enlarging the gate set at the end keeps every solved problem solved: the descriptions
of the circuits stay the same words. -/
theorem InBQP.SolvedWith.append {N M : ℕ} {G : Fin N → Gate} {θ : ℝ}
    {R : List Bool → List Bool → Prop} (G' : Fin M → Gate) (h : InBQP.SolvedWith G θ R) :
    InBQP.SolvedWith (Fin.append G G') θ R := by
  obtain ⟨a, g, δ, hg, ⟨henc, -, T, p, hT⟩, hP⟩ := h
  have hcode : ∀ c : List (Fin N × ℕ),
      InBQP.circuitCode (c.map (Prod.map (Fin.castAdd M) id)) = InBQP.circuitCode c := fun c => by
    induction c with
    | nil => rfl
    | cons s c ih => rw [List.map_cons, circuitCode_cons, circuitCode_cons, ih]; rfl
  have hmat : ∀ (K : ℕ) (c : List (Fin N × ℕ)),
      circuitMatrix (Fin.append G G') K (c.map (Prod.map (Fin.castAdd M) id)) =
        circuitMatrix G K c := fun K c => by
    induction c with
    | nil => rfl
    | cons s c ih =>
      rw [List.map_cons, circuitMatrix_cons, circuitMatrix_cons, ih]
      congr 1
      have key : ∀ g g' : Gate, g = g' → ∀ i : ℕ,
          (if h : i + g.1 ≤ K then placeGate g.2.1 K i h else 1) =
            if h : i + g'.1 ≤ K then placeGate g'.2.1 K i h else 1 := by
        rintro g _ rfl i
        rfl
      exact key _ _ (Fin.append_left G G' s.1) s.2
  refine ⟨a, g, fun n => (δ n).map (Prod.map (Fin.castAdd M) id), hg,
    ⟨henc, circuitCode_injective, T, p, fun n => ?_⟩, fun x => ?_⟩
  · rw [hcode]
    exact hT n
  · rw [hmat]
    exact hP x

/-- Non-example (a universal gate set): hardness is not automatic over universal gate sets. Add
a rotation by a suitable angle to the gates of circuit acceptance: circuit acceptance is
BQP-hard over the universal gate set so obtained, and the problem without instances is not. -/
theorem exists_isUniversalGateSet_not_isBQPHard_false : ∃ (N : ℕ) (G : Fin N → Gate),
    IsUniversalGateSet G ∧ IsBQPHard G (circuitAcceptance G) ∧
      ¬ IsBQPHard G fun (_ : List Bool) (_ : List Bool) => False := by
  obtain ⟨θ, hθ⟩ := exists_rotGate_not_decidable
  refine ⟨1 + 6, Fin.append ![rotGate θ] acceptanceGates, ?_, ?_, fun h => hθ ?_⟩
  · refine IsUniversalGateSet.of_comp _ (Fin.natAdd 1) ?_
    have e : Fin.append ![rotGate θ] acceptanceGates ∘ Fin.natAdd 1 = acceptanceGates :=
      funext fun i => Fin.append_right _ _ i
    rw [e]
    exact isUniversalGateSet_acceptanceGates
  · exact isBQPHard_circuitAcceptance _ (iX := Fin.natAdd 1 3) (Fin.append_right _ _ 3)
  · have hp := InBQP.SolvedWith.append acceptanceGates (inPromiseBQP_rotGate θ)
    obtain ⟨M, p, hY, hNo⟩ :=
      h.exists_decider (fun _ _ hf => hf) (inPromiseBQP_rotGate θ).disjoint hp
    exact ⟨M, fun k hk => ⟨_, hY _ ⟨k, rfl, hk⟩⟩, fun k hk => ⟨_, hNo _ ⟨k, rfl, hk⟩⟩⟩

end CircuitAcceptance

/-! ### Classical polynomial time -/

/-- Property (`P ⊆ BQP`, for functions): let `G` be a universal gate set whose gates have
efficiently computable entries. The problem of computing a function `f` on bit strings is in BQP
over `G` if `f` is in FP and its values on the strings of length `n` have length `m(n)`, for a
polynomial `m` with natural values. -/
theorem inBQP_of_inFP {N : ℕ} {G : Fin N → Gate} (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {f : List Bool → List Bool}
    (hf : InFP (fun x : List Bool => x) (fun y : List Bool => y) f) {m : ℕ → ℕ}
    (P : Polynomial ℚ) (hP : ∀ n : ℕ, (m n : ℚ) = P.eval (n : ℚ))
    (hm : ∀ x, (f x).length = m x.length) : InBQP G fun x y => y = f x :=
  InBQP.of_inFP hG hGc hf P hP hm

/-- Property (`P ⊆ BQP`, for decision problems): over every universal gate set whose gates have
efficiently computable entries, the promise problem with the words of a language in P as its
yes-instances and all other words as its no-instances is in BQP. -/
theorem inPromiseBQP_of_mem_classP {N : ℕ} {G : Fin N → Gate} (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {L : Language Bool}
    (hL : L ∈ classP Bool) : InPromiseBQP G {x | x ∈ L} {x | x ∉ L} := by
  classical
  obtain ⟨M, p, hM⟩ := hL
  have hf : InFP (fun x : List Bool => x) (fun y : List Bool => y) fun x => [decide (x ∈ L)] := by
    refine ⟨fun _ _ h => h, fun _ _ h => h, M, p, fun x => ?_⟩
    by_cases hx : x ∈ L
    · simpa [hx] using (hM x).1 hx
    · simpa [hx] using (hM x).2 hx
  refine (InBQP.SolvedWith.of_inFP hG hGc hf 1 (fun x => by simp)
    (show (1 - 1 / 3 : ℝ) < 1 by norm_num)).mono le_rfl ?_
  rintro x _ rfl
  exact ⟨fun hx => by simp_all, fun hx => by simp_all⟩

/-! ### The gate set and the threshold -/

section Independence

variable {K N : ℕ} {H : Fin K → Gate} {G : Fin N → Gate}

/-- Property (the gate set): the problem of computing a function `f` on bit strings is in BQP over
one universal gate set with efficiently computable entries if and only if it is in BQP over any
other one. -/
theorem inBQP_iff_of_isUniversalGateSet (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) (f : List Bool → List Bool) :
    (InBQP H fun x y => y = f x) ↔ InBQP G fun x y => y = f x :=
  ⟨.of_isUniversalGateSet hG hGc hHc, .of_isUniversalGateSet hH hHc hGc⟩

/-- Property (the threshold): over a universal gate set with efficiently computable entries, the
threshold `3/4` can be replaced by any number `θ` with `1/2 < θ < 1`. A function `f` whose values on
the strings of length `n` have length `m(n)`, for a polynomial `m` with integer coefficients, is in
BQP if and only if a uniform family of circuits computes it with probability at least `θ`. -/
theorem inBQP_iff_solvedWith (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {f : List Bool → List Bool}
    {m : ℕ → ℕ} (r : Polynomial ℤ) (hr : ∀ n : ℕ, (m n : ℤ) = r.eval (n : ℤ))
    (hm : ∀ x, (f x).length = m x.length) {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    (InBQP G fun x y => y = f x) ↔ InBQP.SolvedWith G θ fun x y => y = f x := by
  have hf (x : List Bool) : (∀ y, y = f x) ∨ ∃ z, z.length = m x.length ∧ ∀ y, y = f x → y = z :=
    Or.inr ⟨f x, hm x, fun _ h => h⟩
  exact ⟨fun h => .of_half_lt hG hGc hGc r hr hf (by norm_num) hθ'
      (h.solvedWith r hr fun x => Or.inr fun y hy => by rw [hy, hm]),
    fun h => (InBQP.SolvedWith.of_half_lt hG hGc hGc r hr hf hθ (by norm_num) h).inBQP⟩

/-- Property (the gate set and the threshold): a promise problem is in BQP over one universal gate
set with efficiently computable entries if and only if it is decided over any other one with
probability at least `θ`, for any number `θ` with `1/2 < θ < 1` in place of `2/3`. -/
theorem inPromiseBQP_iff_solvedWith (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) (Y No : Set (List Bool)) {θ : ℝ}
    (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    InPromiseBQP H Y No ↔
      InBQP.SolvedWith G θ fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) := by
  have hR (x : List Bool) : (∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) ∨
      ∃ z, z.length = 1 ∧ ∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) → y = z := by
    by_cases hY : x ∈ Y
    · exact Or.inr ⟨[true], rfl, fun y hy => hy.1 hY⟩
    by_cases hNo : x ∈ No
    · exact Or.inr ⟨[false], rfl, fun y hy => hy.2 hNo⟩
    · exact Or.inl fun y => ⟨fun h => (hY h).elim, fun h => (hNo h).elim⟩
  exact ⟨.of_half_lt (m := fun _ => 1) hG hGc hHc 1 (fun n => by simp) hR (by norm_num) hθ',
    .of_half_lt (m := fun _ => 1) hH hHc hGc 1 (fun n => by simp) hR hθ (by norm_num)⟩

/-- Property (the gate set): a search problem is BQP-hard over one universal gate set with
efficiently computable entries if and only if it is BQP-hard over any other one. -/
theorem isBQPHard_iff_of_isUniversalGateSet (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {Γ Γ' : Type}
    (R : List Γ → List Γ' → Prop) : IsBQPHard H R ↔ IsBQPHard G R := by
  have h (Y No : Set (List Bool)) : InPromiseBQP H Y No ↔ InPromiseBQP G Y No :=
    inPromiseBQP_iff_solvedWith hH hHc hG hGc Y No (by norm_num) (by norm_num)
  simp only [IsBQPHard, h]

/-- Property (the gate set): the problem of computing a function is BQP-complete over one universal
gate set with efficiently computable entries if and only if it is so over any other one. -/
theorem isBQPComplete_iff_of_isUniversalGateSet (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) (f : List Bool → List Bool) :
    (IsBQPComplete H fun x y => y = f x) ↔ IsBQPComplete G fun x y => y = f x :=
  and_congr (inBQP_iff_of_isUniversalGateSet hH hHc hG hGc f)
    (isBQPHard_iff_of_isUniversalGateSet hH hHc hG hGc _)

end Independence

end Complexity
