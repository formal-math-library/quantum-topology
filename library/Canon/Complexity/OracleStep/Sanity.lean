import Canon.Complexity.OracleStep
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.TM2.Fixed
import Canon.Lemmas.TM2.Run

/-!
# Tests for the step function of an oracle machine

A small machine, whose query state has a visible transition of its own, is run step by step
against two explicit oracles; what is observed fixes the event of a query (the oracle reads the
query stack top letter first, the query stack is erased, the answer replaces the answer stack and
control passes to the answer state, the register and the transition of the query state being left
alone), the ordinary transition of the query state at a query outside the domain of the oracle,
and the end of a halted run. General properties follow: the textbook rules determine the step of
a machine with a total oracle, on one query tape or on two; every step other than an answered
query is a step of the plain machine, so that the machine is the plain one when its oracle
answers nothing; only halted configurations lack a successor; only the word on the query stack
matters; a query forgets the old content of the answer stack; stacks other than the answer stack
grow by the machine's own pushes alone; and an answer is read at bounded speed: none of it is
read in the step in which it arrives, and a step takes boundedly many letters off a stack.

The last part is about `Complexity.strictOracleStep`, the step of a machine that may ask only
what its oracle answers: it is `Complexity.oracleStep` except at a query outside the domain of
the oracle, where it waits; such a run has no value in Mathlib's evaluation; halting runs are
runs of `Complexity.oracleStep`, and they persist when the oracle is extended.
-/

namespace Complexity

open Turing StateTransition

/-- A machine on four stacks of bits (0 input, 1 output, 2 query, 3 answer) with a one-bit
register. Label 0 moves the input onto the query stack, letter by letter, and passes to the query
state 1. The transition of label 1, made at unanswered queries only, writes `true` on the output
and passes to label 2. The answer state 2 moves the top letter of the answer stack to the output
and copies it onto the query stack, and returns to label 1 if that letter is `true`; otherwise it
clears the register and halts. -/
def toyMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m := fun l => match l with
    | 0 => TM2.Stmt.pop 0 (fun _ o => o)
        (TM2.Stmt.branch Option.isSome
          (TM2.Stmt.push 2 (fun s => s.getD false) (TM2.Stmt.goto fun _ => 0))
          (TM2.Stmt.goto fun _ => 1))
    | 1 => TM2.Stmt.push 1 (fun _ => true) (TM2.Stmt.goto fun _ => 2)
    | 2 => TM2.Stmt.pop 3 (fun _ o => o)
        (TM2.Stmt.push 1 (fun s => s.getD false)
          (TM2.Stmt.push 2 (fun s => s.getD false)
            (TM2.Stmt.branch (fun s => s.getD false) (TM2.Stmt.goto fun _ => 1)
              (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))))

/-- An oracle that answers every query: the complemented query followed by `false`. -/
def toyOracle : List Bool → Option (List Bool) := fun q => some (q.map not ++ [false])

/-- An oracle that answers only the query `[false, true]`. -/
def toyPartialOracle : List Bool → Option (List Bool) := fun q =>
  if q = [false, true] then some [true, false, false] else none

/-- What is observed of a configuration of `toyMachine`: label, register, and the four stacks
in the order input, output, query, answer, each top letter first. -/
def toyObs (c : toyMachine.Cfg) : Option (Fin 3) × Option Bool × List (List Bool) :=
  (c.l, c.var, [c.stk (0 : Fin 4), c.stk (1 : Fin 4), c.stk (2 : Fin 4), c.stk (3 : Fin 4)])

/-- What is observed after `n` steps of the step function `step` from the initial configuration
of `toyMachine` on the input `w`; `none` if the run has ended before. -/
def toyRun (step : toyMachine.Cfg → Option toyMachine.Cfg) (n : ℕ) (w : List Bool) :
    Option (Option (Fin 3) × Option Bool × List (List Bool)) :=
  ((flip bind step)^[n] (some (initList toyMachine w))).map toyObs

/-- The step of `toyMachine` with query state 1 and answer state 2. -/
noncomputable def toyStep (O : List Bool → Option (List Bool)) :
    toyMachine.Cfg → Option toyMachine.Cfg :=
  oracleStep toyMachine (2 : Fin 4) (3 : Fin 4) (1 : Fin 3) (2 : Fin 3) O

/-- The waiting step of `toyMachine` with query state 1 and answer state 2. -/
noncomputable def toyStrictStep (O : List Bool → Option (List Bool)) :
    toyMachine.Cfg → Option toyMachine.Cfg :=
  strictOracleStep toyMachine (2 : Fin 4) (3 : Fin 4) (1 : Fin 3) (2 : Fin 3) O


/-- The rules of a query at state 1 of `toyMachine` in a form that can be run: an answered query
erases the query stack, installs the answer and passes to state 2. -/
def toyRules (O : List Bool → Option (List Bool)) (c : toyMachine.Cfg) : Option toyMachine.Cfg :=
  if (toyObs c).1 = some 1 then
    (O (c.stk (2 : Fin 4))).elim (toyMachine.step c) fun u => some
      ⟨some (2 : Fin 3), c.var, Function.update (Function.update c.stk (2 : Fin 4) []) (3 : Fin 4) u⟩
  else toyMachine.step c

/-- The waiting variant of `toyRules`. -/
def toyStrictRules (O : List Bool → Option (List Bool)) (c : toyMachine.Cfg) :
    Option toyMachine.Cfg :=
  if (toyObs c).1 = some 1 ∧ O (c.stk (2 : Fin 4)) = none then some c else toyRules O c

/-- `toyStep` follows `toyRules`. -/
theorem toyStep_eq (O : List Bool → Option (List Bool)) : toyStep O = toyRules O := by
  funext c
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · by_cases h : l = (1 : Fin 3)
    · subst h
      cases hO : O (S (2 : Fin 4)) <;> simp only [toyStep, toyRules, oracleStep, hO] <;>
        exact (if_pos rfl).trans (if_pos rfl).symm
    · simp only [toyStep, toyRules, oracleStep]
      exact (if_neg h).trans (if_neg fun e => h (Option.some.inj e)).symm

/-- `toyStrictStep` follows `toyStrictRules`. -/
theorem toyStrictStep_eq (O : List Bool → Option (List Bool)) :
    toyStrictStep O = toyStrictRules O := by
  funext c
  show _ = toyStrictRules O c
  rw [toyStrictRules, ← toyStep_eq]
  simp only [toyStrictStep, strictOracleStep, toyStep]
  congr 1

/-- Value: after three plain steps the input `[true, false]` lies mirrored on the query stack. -/
theorem oracleStep_toy_three :
    toyRun (toyStep toyOracle) 3 [true, false] =
      some (some 1, none, [[], [], [false, true], []]) := by
  rw [toyStep_eq]
  decide

/-- Value: the first query. The oracle reads `[false, true]`; the query stack is erased, the
answer `[true, false, false]` lies on the answer stack and the machine is at the answer state:
nothing is read or written by a statement in this step. -/
theorem oracleStep_toy_four :
    toyRun (toyStep toyOracle) 4 [true, false] =
      some (some 2, none, [[], [], [], [true, false, false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the answer state reads one letter, `true`, and returns to the query state. -/
theorem oracleStep_toy_five :
    toyRun (toyStep toyOracle) 5 [true, false] =
      some (some 1, some true, [[], [true], [true], [false, false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the second query. The answer `[false, false]` to `[true]` replaces what was left on
the answer stack, the query stack is erased and the register is kept. -/
theorem oracleStep_toy_six :
    toyRun (toyStep toyOracle) 6 [true, false] =
      some (some 2, some true, [[], [true], [], [false, false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the answer state reads `false` and halts. -/
theorem oracleStep_toy_seven :
    toyRun (toyStep toyOracle) 7 [true, false] =
      some (none, none, [[], [false, true], [false], [false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: a halted configuration has no successor. -/
theorem oracleStep_toy_eight :
    toyRun (toyStep toyOracle) 8 [true, false] = none := by
  rw [toyStep_eq]
  decide

/-- Value: with the oracle that answers only `[false, true]` the first query goes through. -/
theorem oracleStep_toy_partial_four :
    toyRun (toyStep toyPartialOracle) 4 [true, false] =
      some (some 2, none, [[], [], [], [true, false, false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the second query, `[true]`, lies outside the domain of that oracle, so the sixth step
is the transition of the query state: it writes `true` on the output. Nothing is erased and no
answer arrives. -/
theorem oracleStep_toy_partial_six :
    toyRun (toyStep toyPartialOracle) 6 [true, false] =
      some (some 2, some true, [[], [true, true], [true], [false, false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the answer state then reads what the first answer left there, and the machine halts. -/
theorem oracleStep_toy_partial_seven :
    toyRun (toyStep toyPartialOracle) 7 [true, false] =
      some (none, none, [[], [false, true, true], [false, true], [false]]) := by
  rw [toyStep_eq]
  decide

/-- Value: the strict step makes the same first five steps against that oracle. -/
theorem strictOracleStep_toy_partial_five :
    toyRun (toyStrictStep toyPartialOracle) 5 [true, false] =
      some (some 1, some true, [[], [true], [true], [false, false]]) := by
  rw [toyStrictStep_eq]
  decide

/-- Value: at the second query, which that oracle does not answer, the strict step returns the
configuration reached after five steps; nothing is erased and nothing is read. -/
theorem strictOracleStep_toy_partial_nine :
    toyRun (toyStrictStep toyPartialOracle) 9 [true, false] =
      some (some 1, some true, [[], [true], [true], [false, false]]) := by
  rw [toyStrictStep_eq]
  decide

section General

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)

/-- Property: at a label other than the query state the step carries out the statement of the
label, whatever the oracle. -/
theorem oracleStep_no_query (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) {l : tm.Λ}
    (ha : l ≠ qs) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    oracleStep tm kq ka qs as O ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) :=
  if_neg ha

/-- Property: at the query state, when the oracle answers by `u`, the query stack is emptied,
the answer stack receives `u` and control passes to the answer state, nothing else being done. -/
theorem oracleStep_answered (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) {u : List (tm.Γ ka)} (hO : O (S kq) = some u) :
    oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update (Function.update S kq []) ka u⟩ := by
  simp [oracleStep, hO]

/-- Property: at the query state, a query outside the domain of the oracle gets no answer, and
the step is the transition of the query state on the stacks as they are. -/
theorem oracleStep_unanswered (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hO : O (S kq) = none) :
    oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ = some (TM2.stepAux (tm.m qs) v S) := by
  simp [oracleStep, hO]
  rfl

/-- Property: every step other than an answered query is a step of the plain machine. -/
theorem oracleStep_eq_step_of_not_answered (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (c : tm.Cfg) (h : c.l = some qs → O (c.stk kq) = none) :
    oracleStep tm kq ka qs as O c = tm.step c := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · by_cases ha : l = qs
    · subst ha
      exact oracleStep_unanswered tm kq ka l as O v S (h rfl)
    · exact oracleStep_no_query tm kq ka qs as O ha v S

/-- Property: with an oracle that answers nothing the machine steps as the plain machine,
whatever its query and answer states. -/
theorem oracleStep_eq_step_of_no_answer :
    oracleStep tm kq ka qs as (fun _ => none) = tm.step := by
  funext c
  exact oracleStep_eq_step_of_not_answered tm kq ka qs as _ c fun _ => rfl

/-- Property: the textbook rules are given back. With a total oracle, a step function is
`oracleStep` as soon as it obeys the three rules: no successor at a halted configuration; at the
query state the answer replaces the query and control passes to the answer state, in one step and
with nothing else changed; at every other label the statement of the label. The statement of the
query state plays no part. -/
theorem oracleStep_eq_of_textbook_rules
    (O : List (tm.Γ kq) → List (tm.Γ ka)) {st : tm.Cfg → Option tm.Cfg}
    (h₀ : ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), st ⟨none, v, S⟩ = none)
    (h₁ : ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), st ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update (Function.update S kq []) ka (O (S kq))⟩)
    (h₂ : ∀ (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)), l ≠ qs →
      st ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S)) :
    st = oracleStep tm kq ka qs as fun q => some (O q) := by
  funext c
  obtain ⟨_ | l, v, S⟩ := c
  · exact h₀ v S
  · by_cases hl : l = qs
    · subst hl
      rw [h₁, oracleStep_answered tm kq ka l as (fun q => some (O q)) v S rfl]
    · rw [h₂ l v S hl, oracleStep_no_query tm kq ka qs as _ hl v S]

/-- Property: the one-tape form. When the query stack also serves as the answer stack, a query
to a total oracle `O` replaces the word `w` held by that stack by `O w`, and control passes to
the answer state. -/
theorem oracleStep_one_stack (k : tm.K) (O : List (tm.Γ k) → List (tm.Γ k)) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    oracleStep tm k k qs as (fun q => some (O q)) ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update S k (O (S k))⟩ := by
  rw [oracleStep_answered tm k k qs as (fun q => some (O q)) v S rfl, Function.update_idem]

/-- Property: whatever the oracle, the configurations without successor are the halted ones, as
for a machine without oracle: a query, answered or not, does not end the run. -/
theorem oracleStep_eq_none_iff (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) (c : tm.Cfg) :
    oracleStep tm kq ka qs as O c = none ↔ c.l = none := by
  obtain ⟨_ | l, v, S⟩ := c
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => by cases h⟩
    by_cases ha : l = qs
    · subst ha
      cases hO : O (S kq) with
      | none => rw [oracleStep_unanswered tm kq ka l as O v S hO] at h; cases h
      | some u => rw [oracleStep_answered tm kq ka l as O v S hO] at h; cases h
    · rw [oracleStep_no_query tm kq ka qs as O ha v S] at h
      cases h

/-- Property: only the word on the query stack is shown to the oracle: two oracles that agree
on it give the same step. -/
theorem oracleStep_congr_oracle (O O' : List (tm.Γ kq) → Option (List (tm.Γ ka))) (c : tm.Cfg)
    (h : O (c.stk kq) = O' (c.stk kq)) :
    oracleStep tm kq ka qs as O c = oracleStep tm kq ka qs as O' c := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => simp only [oracleStep]; rw [show O (S kq) = O' (S kq) from h]

/-- Property: an answered query forgets what the answer stack held: when the query and answer
stacks are distinct, the step of an answered query does not depend on the previous content of
the answer stack. -/
theorem oracleStep_update_answer (hne : kq ≠ ka)
    (O : List (tm.Γ kq) → Option (List (tm.Γ ka))) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) {u : List (tm.Γ ka)} (hO : O (S kq) = some u)
    (w : List (tm.Γ ka)) :
    oracleStep tm kq ka qs as O ⟨some qs, v, Function.update S ka w⟩ =
      oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ := by
  have hO' : O (Function.update S ka w kq) = some u := by
    rw [Function.update_of_ne hne]
    exact hO
  rw [oracleStep_answered tm kq ka qs as O v _ hO', oracleStep_answered tm kq ka qs as O v S hO,
    Function.update_comm hne.symm, Function.update_idem]

/-- Property: a step with an answered query, or at a label other than the query state, is the
same against every oracle that extends the given one. -/
theorem oracleStep_mono {O O' : List (tm.Γ kq) → Option (List (tm.Γ ka))}
    (h : ∀ q u, O q = some u → O' q = some u) (c : tm.Cfg)
    (hc : c.l = some qs → (O (c.stk kq)).isSome) :
    oracleStep tm kq ka qs as O' c = oracleStep tm kq ka qs as O c := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · by_cases ha : l = qs
    · subst ha
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hc rfl)
      rw [oracleStep_answered tm kq ka l as O v S hu,
        oracleStep_answered tm kq ka l as O' v S (h _ _ hu)]
    · rw [oracleStep_no_query tm kq ka qs as O ha v S,
        oracleStep_no_query tm kq ka qs as O' ha v S]

/-- Property: a step, query or not, lengthens every stack other than the answer stack by at
most the number of pushes and pops of one statement: the oracle writes on the answer stack
only. -/
theorem length_stk_le_of_oracleStep (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    {c c' : tm.Cfg} (h : oracleStep tm kq ka qs as O c = some c') {k : tm.K} (hk : k ≠ ka) :
    (c'.stk k).length ≤ (c.stk k).length + TM2.opsBound tm := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · have plain : TM2.stepAux (tm.m l) v S = c' →
        (c'.stk k).length ≤ (S k).length + TM2.opsBound tm := by
      rintro rfl
      exact (TM2.length_stepAux_le (tm.m l) v S k).trans
        (Nat.add_le_add_left (TM2.stackOps_le_opsBound tm l) _)
    by_cases ha : l = qs
    · subst ha
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_unanswered tm kq ka l as O v S hO] at h
        exact plain (Option.some.inj h)
      | some u =>
        rw [oracleStep_answered tm kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        show (Function.update (Function.update S kq []) ka u k).length ≤ (S k).length + _
        rw [Function.update_of_ne hk]
        by_cases hq : k = kq
        · subst hq; simp
        · rw [Function.update_of_ne hq]
          exact Nat.le_add_right _ _
    · rw [oracleStep_no_query tm kq ka qs as O ha v S] at h
      exact plain (Option.some.inj h)

/-- Property: the answer is read at bounded speed. A step at a label other than the query state
shortens no stack, the answer stack included, by more than the number of pushes and pops of one
statement, so the machine takes time proportional to the part of an answer that it reads. -/
theorem length_stk_le_add_of_oracleStep (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    {l : tm.Λ} (ha : l ≠ qs) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) {c' : tm.Cfg}
    (h : oracleStep tm kq ka qs as O ⟨some l, v, S⟩ = some c') (k : tm.K) :
    (S k).length ≤ (c'.stk k).length + TM2.opsBound tm := by
  rw [oracleStep_no_query tm kq ka qs as O ha v S] at h
  have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
  rw [← h']
  exact (TM2.length_le_stepAux (tm.m l) v S k).trans
    (Nat.add_le_add_left (TM2.stackOps_le_opsBound tm l) _)

/-- Property: the step of a query reads none of the answer: it is on the answer stack whole after
the step in which it arrives. -/
theorem stk_answer_of_oracleStep (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) {u : List (tm.Γ ka)}
    (hO : O (S kq) = some u) {c' : tm.Cfg}
    (h : oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ = some c') : c'.stk ka = u := by
  rw [oracleStep_answered tm kq ka qs as O v S hO] at h
  obtain rfl := Option.some.inj h
  exact Function.update_self _ _ _

/-- Property: at the query state, when the query lies outside the domain of the oracle, the
strict step returns the configuration itself, with its query and answer stacks as they were. -/
theorem strictOracleStep_unanswered (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hO : O (S kq) = none) :
    strictOracleStep tm kq ka qs as O ⟨some qs, v, S⟩ = some ⟨some qs, v, S⟩ := by
  simp [strictOracleStep, hO]

/-- Property: at every configuration that does not stand at an unanswered query, the strict step
is `oracleStep`. -/
theorem strictOracleStep_eq_oracleStep (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (c : tm.Cfg) (hc : c.l = some qs → (O (c.stk kq)).isSome) :
    strictOracleStep tm kq ka qs as O c = oracleStep tm kq ka qs as O c := by
  unfold strictOracleStep
  refine if_neg fun h => ?_
  have := hc h.1
  rw [h.2] at this
  cases this

/-- Property: with a total oracle the strict step is `oracleStep`. -/
theorem strictOracleStep_total (O : List (tm.Γ kq) → List (tm.Γ ka)) :
    strictOracleStep tm kq ka qs as (fun q => some (O q)) =
      oracleStep tm kq ka qs as fun q => some (O q) := by
  funext c
  exact strictOracleStep_eq_oracleStep tm kq ka qs as _ c fun _ => rfl

/-- Property: for the strict step too, the configurations without successor are the halted
ones: waiting at an unanswered query does not end the run. -/
theorem strictOracleStep_eq_none_iff (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (c : tm.Cfg) : strictOracleStep tm kq ka qs as O c = none ↔ c.l = none := by
  by_cases hc : c.l = some qs → (O (c.stk kq)).isSome
  · rw [strictOracleStep_eq_oracleStep tm kq ka qs as O c hc, oracleStep_eq_none_iff]
  · obtain ⟨l, v, S⟩ := c
    push Not at hc
    obtain ⟨hl, hO⟩ := hc
    obtain rfl : l = some qs := hl
    rw [strictOracleStep_unanswered tm kq ka qs as O v S (by simpa using hO)]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Property: with the strict step, a machine that stands at a query outside the domain of the
oracle is still there after any number of steps. -/
theorem strictOracleStep_unanswered_iterate (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hO : O (S kq) = none) (n : ℕ) :
    (flip bind (strictOracleStep tm kq ka qs as O))^[n] (some ⟨some qs, v, S⟩) =
      some ⟨some qs, v, S⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact strictOracleStep_unanswered tm kq ka qs as O v S hO

/-- Property: with the strict step, a run that comes to a query outside the domain of the oracle
diverges: it has no value in Mathlib's evaluation `StateTransition.eval` of a step function, and
it reaches no halted configuration. -/
theorem eval_strictOracleStep_unanswered (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))
    {c : tm.Cfg} {v : tm.σ} {S : ∀ k, List (tm.Γ k)}
    (hrun : Reaches (strictOracleStep tm kq ka qs as O) c ⟨some qs, v, S⟩)
    (hO : O (S kq) = none) :
    eval (strictOracleStep tm kq ka qs as O) c = Part.none ∧
      ∀ c', Reaches (strictOracleStep tm kq ka qs as O) c c' → c'.l ≠ none := by
  have hd : ¬ (eval (strictOracleStep tm kq ka qs as O) c).Dom :=
    not_dom_eval_of_reaches_step_self hrun (strictOracleStep_unanswered tm kq ka qs as O v S hO)
  refine ⟨Part.eq_none_iff'.2 hd, fun c' hc' hl => hd ?_⟩
  exact Part.dom_iff_mem.2
    ⟨c', mem_eval.2 ⟨hc', (strictOracleStep_eq_none_iff tm kq ka qs as O c').2 hl⟩⟩

/-- A run of the strict step that ends in a halted configuration starts at no unanswered
query. -/
theorem isSome_of_stepsTo_strictOracleStep {O : List (tm.Γ kq) → Option (List (tm.Γ ka))}
    {n : ℕ} {c c' : tm.Cfg} (hr : StepsTo (strictOracleStep tm kq ka qs as O) n c c')
    (hc' : c'.l = none) (hl : c.l = some qs) : (O (c.stk kq)).isSome := by
  by_contra hO
  obtain ⟨lc, v, S⟩ := c
  obtain rfl : lc = some qs := hl
  have hO' : O (S kq) = none := by simpa using hO
  have := hr.eq_of_step_self (strictOracleStep_unanswered tm kq ka qs as O v S hO')
  rw [this] at hc'
  cases hc'

/-- Property: a run of the strict step that ends in a halted configuration is a run of
`oracleStep`, of the same length: all its queries are answered. -/
theorem stepsTo_oracleStep_of_stepsTo_strictOracleStep
    {O : List (tm.Γ kq) → Option (List (tm.Γ ka))} {n : ℕ} {c c' : tm.Cfg}
    (hr : StepsTo (strictOracleStep tm kq ka qs as O) n c c') (hc' : c'.l = none) :
    StepsTo (oracleStep tm kq ka qs as O) n c c' := by
  induction n generalizing c with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨b, hb, hbc⟩ := stepsTo_succ.1 hr
    refine StepsTo.head ?_ (ih hbc)
    rw [← strictOracleStep_eq_oracleStep tm kq ka qs as O c
      (isSome_of_stepsTo_strictOracleStep tm kq ka qs as hr hc'), hb]

/-- Property: halting runs of the strict step are monotone in the oracle: a run that ends in a
halted configuration against a partial oracle is a run, of the same length, against every oracle
that extends it. A run that is waiting at an unanswered query need not persist: the query may
now be answered. -/
theorem stepsTo_strictOracleStep_mono {O O' : List (tm.Γ kq) → Option (List (tm.Γ ka))}
    (h : ∀ q u, O q = some u → O' q = some u) {n : ℕ} {c c' : tm.Cfg}
    (hr : StepsTo (strictOracleStep tm kq ka qs as O) n c c') (hc' : c'.l = none) :
    StepsTo (strictOracleStep tm kq ka qs as O') n c c' := by
  induction n generalizing c with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨b, hb, hbc⟩ := stepsTo_succ.1 hr
    refine StepsTo.head ?_ (ih hbc)
    have hc := isSome_of_stepsTo_strictOracleStep tm kq ka qs as hr hc'
    have hc'' : c.l = some qs → (O' (c.stk kq)).isSome := fun hl => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hc hl)
      rw [h _ _ hu]
      rfl
    rw [strictOracleStep_eq_oracleStep tm kq ka qs as O' c hc'',
      oracleStep_mono tm kq ka qs as h c hc,
      ← strictOracleStep_eq_oracleStep tm kq ka qs as O c hc, hb]

end General

/-- The first `n` steps of a run of `toyMachine`, when they can all be made, are a run in the
sense of Mathlib. -/
theorem reaches_of_toyRun {step : toyMachine.Cfg → Option toyMachine.Cfg} {n : ℕ}
    {w : List Bool} {x : Option (Fin 3) × Option Bool × List (List Bool)}
    (h : toyRun step n w = some x) :
    ∃ c, toyObs c = x ∧ Reaches step (initList toyMachine w) c := by
  obtain ⟨c, hc, hx⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, hx, StepsTo.reaches (n := n) hc⟩

/-- Example: the run of `toyMachine` on `[true, false]` has a value in
Mathlib's evaluation of a step function: a halted configuration with `[false, true]` on the
output stack. -/
theorem oracleStep_toy_halts :
    ∃ c ∈ eval (toyStep toyOracle) (initList toyMachine [true, false]),
      c.l = none ∧ c.stk (1 : Fin 4) = [false, true] := by
  obtain ⟨c, hc, hr⟩ := reaches_of_toyRun oracleStep_toy_seven
  have hl : c.l = none := congrArg Prod.fst hc
  have hs : [c.stk (0 : Fin 4), c.stk (1 : Fin 4), c.stk (2 : Fin 4), c.stk (3 : Fin 4)] =
      [[], [false, true], [false], [false]] := congrArg (fun x => x.2.2) hc
  have h1 : c.stk (1 : Fin 4) = [false, true] := (List.cons.inj (List.cons.inj hs).2).1
  exact ⟨c, mem_eval.2 ⟨hr, (oracleStep_eq_none_iff toyMachine _ _ _ _ toyOracle c).2 hl⟩, hl, h1⟩

/-- Example: against the oracle that answers only `[false, true]` the run of `toyMachine` on
`[true, false]` goes on after its unanswered second query and halts, the extra `true` on the
output being the trace of the transition of the query state. -/
theorem oracleStep_toy_partial_halts :
    ∃ c ∈ eval (toyStep toyPartialOracle) (initList toyMachine [true, false]),
      c.l = none ∧ c.stk (1 : Fin 4) = [false, true, true] := by
  obtain ⟨c, hc, hr⟩ := reaches_of_toyRun oracleStep_toy_partial_seven
  have hl : c.l = none := congrArg Prod.fst hc
  have hs : [c.stk (0 : Fin 4), c.stk (1 : Fin 4), c.stk (2 : Fin 4), c.stk (3 : Fin 4)] =
      [[], [false, true, true], [false, true], [false]] := congrArg (fun x => x.2.2) hc
  have h1 : c.stk (1 : Fin 4) = [false, true, true] := (List.cons.inj (List.cons.inj hs).2).1
  exact ⟨c, mem_eval.2 ⟨hr, (oracleStep_eq_none_iff toyMachine _ _ _ _ toyPartialOracle c).2 hl⟩,
    hl, h1⟩

/-- Non-example of a halting run: with the strict step and the oracle that answers only
`[false, true]`, the run of `toyMachine` on `[true, false]` has no value in Mathlib's evaluation:
it waits for ever at its second query. -/
theorem strictOracleStep_toy_partial_diverges :
    ¬ (eval (toyStrictStep toyPartialOracle) (initList toyMachine [true, false])).Dom := by
  obtain ⟨c, hc, hr⟩ := reaches_of_toyRun strictOracleStep_toy_partial_five
  have hl : c.l = some (1 : Fin 3) := congrArg Prod.fst hc
  have hs : [c.stk (0 : Fin 4), c.stk (1 : Fin 4), c.stk (2 : Fin 4), c.stk (3 : Fin 4)] =
      [[], [true], [true], [false, false]] := congrArg (fun x => x.2.2) hc
  have h2 : c.stk (2 : Fin 4) = [true] := (List.cons.inj (List.cons.inj (List.cons.inj hs).2).2).1
  obtain ⟨l, v, S⟩ := c
  obtain rfl : l = some (1 : Fin 3) := hl
  refine (eval_strictOracleStep_unanswered toyMachine (2 : Fin 4) (3 : Fin 4) (1 : Fin 3)
    (2 : Fin 3) toyPartialOracle hr ?_).1 ▸ id
  rw [show S (2 : Fin 4) = [true] from h2]
  rfl

end Complexity
