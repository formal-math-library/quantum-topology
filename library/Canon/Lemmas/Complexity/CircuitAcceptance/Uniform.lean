import Canon.Lemmas.Complexity.CircuitAcceptance.DecodeMachine
import Canon.Lemmas.Complexity.CircuitAcceptance.PatternMachine
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Complexity.Words

/-!
# Uniformity of circuits given by words of instructions

A family of circuits `n ↦ decodeFrom iS iF 0 (u n)` is polynomial-time uniform as soon as the
family of words of instructions `u` is written by a polynomial-time machine on the input `1ⁿ`:
the decoding machine of `Complexity.CircuitAcceptance.exists_decodeMachine` is run after it, and
the length of `u n` is polynomially bounded because a machine writes a bounded number of letters
in each step.

## Main declarations

* `circuitCode_injective`: the description determines the circuit.
* `inFP_decodeFrom_of_outputsWithin`: the composition with the decoding machine.
* `inFP_ucircuit`: the universal circuits form a polynomial-time uniform family.
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ}

/-- Two words that begin with letters `true` followed by a letter `false` and agree have the same
number of leading letters `true` and agree after the letter `false`. -/
theorem replicate_true_append_false_inj {i j : ℕ} {l l' : List Bool}
    (h : List.replicate i true ++ false :: l = List.replicate j true ++ false :: l') :
    i = j ∧ l = l' := by
  obtain ⟨h₁, h₂⟩ := List.eq_and_eq_of_append_cons_eq_append_cons (by simp) (by simp) h
  exact ⟨by simpa using congrArg List.length h₁, h₂⟩

/-- The description of a circuit determines the circuit. -/
theorem circuitCode_injective : Function.Injective (InBQP.circuitCode (N := N)) := by
  intro c
  induction c with
  | nil =>
    intro c' h
    cases c' with
    | nil => rfl
    | cons s' c' =>
      obtain ⟨i, p⟩ := s'
      rw [circuitCode_nil, circuitCode_cons] at h
      have := congrArg List.length h
      simp at this
  | cons s c ih =>
    intro c' h
    obtain ⟨i, p⟩ := s
    cases c' with
    | nil =>
      rw [circuitCode_nil, circuitCode_cons] at h
      have := congrArg List.length h
      simp at this
    | cons s' c' =>
      obtain ⟨i', p'⟩ := s'
      rw [circuitCode_cons, circuitCode_cons] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨h1, h⟩ := replicate_true_append_false_inj h
      obtain ⟨h2, h⟩ := replicate_true_append_false_inj h
      rw [ih h, Fin.ext h1, h2]

/-- If a machine writes the word of instructions `u n` on the input `1ⁿ` in polynomial time,
then the family of circuits `n ↦ decodeFrom iS iF 0 (u n)` is polynomial-time uniform: the
description of the circuit is written in polynomial time on the input `1ⁿ`. -/
theorem inFP_decodeFrom_of_outputsWithin (iS iF : Fin N) (u : ℕ → List (Instr N))
    (M : Turing.TM2ComputableAux Bool (Instr N)) (p : Polynomial ℕ)
    (h : ∀ n : ℕ, OutputsWithin M (List.replicate n true) (u n) (p.eval n)) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun n => decodeFrom iS iF 0 (u n) := by
  obtain ⟨M₂, p₂, h₂⟩ := exists_decodeMachine iS iF
  refine ⟨List.replicate_left_injective true, circuitCode_injective, M.seq M₂, ?_⟩
  let q : Polynomial ℕ := Polynomial.X + Polynomial.C (Complexity.TM2.opsBound M.tm) * p
  refine ⟨p + 2 * q + 2 + p₂.comp q, fun n => ?_⟩
  have hlen : (u n).length ≤ q.eval n := by
    obtain ⟨r⟩ := h n
    have := Complexity.TM2.length_output_le M.tm r
    simpa [q] using this
  have hrun := Turing.TM2ComputableAux.seq_outputsInTime M M₂ (h n) (h₂ (u n))
  refine Turing.FinTM2.nonempty_outputsInTime_mono hrun ?_
  have h₃ : p₂.eval (u n).length ≤ (p₂.comp q).eval n :=
    Polynomial.eval_le_eval_comp_nat p₂ q hlen
  simp only [List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  omega

/-- The universal circuits form a polynomial-time uniform family: on the input `1ⁿ` a machine
writes the description of the universal circuit for programs of length `n` in time polynomial in
`n`. The word of instructions is written by the pattern machine and decoded. -/
theorem inFP_ucircuit (iX iS iF : Fin N) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode (ucircuit iX iS iF) := by
  obtain ⟨M, p, h⟩ := exists_patternMachine (N := N) prePattern cellPattern (finalWord iX iF)
    (N + 2) (by omega)
  exact inFP_decodeFrom_of_outputsWithin iS iF (uword iX iF) M p h

end Complexity.CircuitAcceptance
