import Canon.Complexity.OracleStep
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Complexity.TwoStateOracle
import Canon.Lemmas.TM2.Fixed
import Canon.Lemmas.TM2.Run

/-!
# Runs of oracle machines

Elementary facts on iterates of `Complexity.oracleStep`, the step function of an oracle machine:
the step at the query state, with a query that the oracle answers or leaves unanswered, and at any
other label, the bound on the growth of every stack other than the answer stack, the
resulting bound on the length of the output of a halting run, and the comparison with the step
function of the underlying machine when the oracle never answers; and the
same steps and bound for `Complexity.strictOracleStep`, which blocks at a query that the oracle
does not answer.
-/

namespace Complexity

open Turing StateTransition

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
  (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))

/-- At a label other than the query state, the oracle step carries out the statement of the
label. -/
theorem oracleStep_of_ne {l : tm.Λ} (h : l ≠ qs) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    oracleStep tm kq ka qs as O ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) :=
  if_neg h

/-- At the query state, when the oracle answers by `u`, the oracle step empties the query stack,
installs `u` on the answer stack and passes to the answer state. -/
theorem oracleStep_of_answered (v : tm.σ) (S : ∀ k, List (tm.Γ k))
    {u : List (tm.Γ ka)} (hu : O (S kq) = some u) :
    oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update (Function.update S kq []) ka u⟩ := by
  simp [oracleStep, hu]

/-- At the query state, when the oracle does not answer, the oracle step carries out the
statement of the query state on the stacks as they are. -/
theorem oracleStep_of_unanswered (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hu : O (S kq) = none) :
    oracleStep tm kq ka qs as O ⟨some qs, v, S⟩ = some (TM2.stepAux (tm.m qs) v S) := by
  simp [oracleStep, hu]
  rfl

/-- With an oracle that never answers, the oracle step is the step of the underlying machine. -/
theorem oracleStep_none : oracleStep tm kq ka qs as (fun _ => none) = tm.step := by
  funext c
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · by_cases h : l = qs
    · subst h
      exact oracleStep_of_unanswered tm kq ka l as _ v S rfl
    · exact oracleStep_of_ne tm kq ka qs as _ h v S

/-- One oracle step lengthens no stack other than the answer stack by more than
`Complexity.TM2.opsBound tm` letters, whatever the length of the oracle's answer. -/
theorem length_oracleStep_le {c c' : tm.Cfg} (h : oracleStep tm kq ka qs as O c = some c')
    {k : tm.K} (hk : k ≠ ka) : (c'.stk k).length ≤ (c.stk k).length + TM2.opsBound tm := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · have plain : ∀ {c' : tm.Cfg}, TM2.stepAux (tm.m l) v S = c' →
        (c'.stk k).length ≤ (S k).length + TM2.opsBound tm := by
      rintro c' rfl
      exact (TM2.length_stepAux_le _ _ _ _).trans
        (Nat.add_le_add_left (TM2.stackOps_le_opsBound tm l) _)
    by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm kq ka l as O v S hO] at h
        exact plain (Option.some.inj h)
      | some u =>
        rw [oracleStep_of_answered tm kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        change (Function.update (Function.update S kq []) ka u k).length ≤ (S k).length + _
        rw [Function.update_of_ne hk]
        by_cases hq : k = kq
        · subst hq; simp
        · rw [Function.update_of_ne hq]
          exact Nat.le_add_right _ _
    · rw [oracleStep_of_ne tm kq ka qs as O hl v S] at h
      exact plain (Option.some.inj h)

/-- After `n` oracle steps every stack other than the answer stack is at most
`opsBound tm * n` letters longer than at the start. -/
theorem length_le_of_stepsTo_oracleStep {n : ℕ} {c c' : tm.Cfg}
    (h : StepsTo (oracleStep tm kq ka qs as O) n c c') {k : tm.K} (hk : k ≠ ka) :
    (c'.stk k).length ≤ (c.stk k).length + TM2.opsBound tm * n := by
  induction n generalizing c with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    simp
  | succ n ih =>
    obtain ⟨b, hb, hbc⟩ := stepsTo_succ.1 h
    have h1 := length_oracleStep_le tm kq ka qs as O hb hk
    have h2 := ih hbc
    rw [Nat.mul_succ]
    omega

/-- The output of a halting run of an oracle machine whose answer stack is not its output stack
is at most `opsBound tm * n` letters longer than the input, `n` the number of steps: the answers
of the oracle have to be moved to the output letter by letter. -/
theorem length_output_le_of_stepsTo_oracleStep (hka : ka ≠ tm.k₁) {n : ℕ}
    {l : List (tm.Γ tm.k₀)} {l' : List (tm.Γ tm.k₁)}
    (h : StepsTo (oracleStep tm kq ka qs as O) n (initList tm l) (haltList tm l')) :
    l'.length ≤ l.length + TM2.opsBound tm * n := by
  have h1 := length_le_of_stepsTo_oracleStep tm kq ka qs as O h (Ne.symm hka)
  rw [TM2.length_haltList_stk, TM2.length_initList_stk, if_pos rfl] at h1
  split_ifs at h1 <;> omega

/-- A step of `Complexity.strictOracleStep`, for which a query that the oracle does not answer
blocks the run, returns the configuration itself or is the oracle step. -/
theorem strictOracleStep_eq_some {c c' : tm.Cfg}
    (h : strictOracleStep tm kq ka qs as O c = some c') :
    c' = c ∨ oracleStep tm kq ka qs as O c = some c' := by
  unfold strictOracleStep at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr h

/-- At a label other than the query state, the strict step carries out the statement of the
label. -/
theorem strictOracleStep_of_ne {l : tm.Λ} (h : l ≠ qs) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    strictOracleStep tm kq ka qs as O ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := by
  unfold strictOracleStep
  rw [if_neg (by simp [h])]
  exact oracleStep_of_ne tm kq ka qs as O h v S

/-- At the query state, when the oracle answers by `u`, the strict step empties the query stack,
installs `u` on the answer stack and passes to the answer state. -/
theorem strictOracleStep_of_answered (v : tm.σ) (S : ∀ k, List (tm.Γ k)) {u : List (tm.Γ ka)}
    (hu : O (S kq) = some u) :
    strictOracleStep tm kq ka qs as O ⟨some qs, v, S⟩ =
      some ⟨some as, v, Function.update (Function.update S kq []) ka u⟩ := by
  unfold strictOracleStep
  rw [if_neg (by simp [hu])]
  exact oracleStep_of_answered tm kq ka qs as O v S hu

/-- One strict step lengthens no stack other than the answer stack by more than
`Complexity.TM2.opsBound tm` letters. -/
theorem length_strictOracleStep_le {c c' : tm.Cfg}
    (h : strictOracleStep tm kq ka qs as O c = some c') {k : tm.K} (hk : k ≠ ka) :
    (c'.stk k).length ≤ (c.stk k).length + TM2.opsBound tm := by
  rcases strictOracleStep_eq_some tm kq ka qs as O h with rfl | h'
  · exact Nat.le_add_right _ _
  · exact length_oracleStep_le tm kq ka qs as O h' hk

/-- With an oracle that never answers, every run of the oracle machine is a run of the
underlying machine. -/
theorem stepsTo_step_of_stepsTo_oracleStep_none {n : ℕ} {c c' : tm.Cfg}
    (h : StepsTo (oracleStep tm kq ka qs as fun _ => none) n c c') : StepsTo tm.step n c c' := by
  rwa [oracleStep_none] at h

/-- A run of a machine is a run of equal length of the machine that has a query state and an
answer state added, whatever the oracle: the added states are never reached. -/
theorem stepsTo_twoStateQuery {n : ℕ} {c c' : tm.Cfg} (h : StepsTo tm.step n c c') :
    StepsTo (oracleStep (tm.twoStateQuery fun _ => false) (Sum.inl kq) (Sum.inl ka)
      (Sum.inr true) (Sum.inr false) O) n
      (c.lift tm.main fun k => k.elim) (c'.lift tm.main fun k => k.elim) :=
  h.map _ fun a b hab => by
    obtain ⟨_ | l, v, S⟩ := a
    · cases hab
    · obtain rfl : TM2.stepAux (tm.m l) v S = b := Option.some.inj hab
      refine (oracleStep_of_ne (tm.twoStateQuery fun _ => false) (Sum.inl kq) (Sum.inl ka) _ _ O
        (l := Sum.inl l) Sum.inl_ne_inr _ _).trans (congrArg some ?_)
      exact TM2.stepAux_lift _ _ _ _ _

end Complexity
