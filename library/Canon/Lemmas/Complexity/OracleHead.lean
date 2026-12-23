import Canon.Lemmas.Complexity.OracleRun

/-!
# An oracle machine that reads the first letter of an answer

On the input `w` the machine `Complexity.headMachine` asks the oracle for `w`, reads the first
letter of the answer and leaves the rest of it on the answer stack. It outputs this letter, and in
front of it the word `w` if it is told to keep its input. The number of its steps does not depend on
the length of the answer (`Complexity.headMachine_stepsTo`).
-/

namespace Complexity

open Turing StateTransition

/-- The six stacks of `headMachine`. -/
inductive HeadStack
  | input | output | query | answer | spare | kept
  deriving DecidableEq

instance : Fintype HeadStack :=
  ⟨{.input, .output, .query, .answer, .spare, .kept}, fun k => by cases k <;> simp⟩

/-- The five labels of `headMachine`. -/
inductive HeadLabel
  | unload | reload | ask | read | write
  deriving DecidableEq

instance : Fintype HeadLabel :=
  ⟨{.unload, .reload, .ask, .read, .write}, fun l => by cases l <;> simp⟩

variable {Γ : Type} [Fintype Γ]

/-- The machine that asks the oracle for its input and outputs the first letter of the answer,
behind the input if `keep` is true. The letter `g₀` is never written. -/
def headMachine (keep : Bool) (g₀ : Γ) : FinTM2 where
  K := HeadStack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Γ
  Λ := HeadLabel
  main := .unload
  σ := Option Γ
  initialState := none
  Γk₀Fin := (inferInstance : Fintype Γ)
  m := fun l => match l with
    | .unload => TM2.Stmt.pop HeadStack.input (fun _ o => o)
        (TM2.Stmt.branch Option.isSome
          (TM2.Stmt.push HeadStack.spare (fun v => v.getD g₀)
            (TM2.Stmt.push HeadStack.kept (fun v => v.getD g₀)
              (TM2.Stmt.goto fun _ => HeadLabel.unload)))
          (TM2.Stmt.goto fun _ => HeadLabel.reload))
    | .reload => TM2.Stmt.pop HeadStack.spare (fun _ o => o)
        (TM2.Stmt.branch Option.isSome
          (TM2.Stmt.push HeadStack.query (fun v => v.getD g₀)
            (TM2.Stmt.goto fun _ => HeadLabel.reload))
          (TM2.Stmt.goto fun _ => HeadLabel.ask))
    | .ask => TM2.Stmt.halt
    | .read => TM2.Stmt.pop HeadStack.answer (fun _ o => o)
        (TM2.Stmt.branch Option.isSome
          (TM2.Stmt.push HeadStack.output (fun v => v.getD g₀)
            (TM2.Stmt.goto fun _ => HeadLabel.write))
          (TM2.Stmt.goto fun _ => HeadLabel.write))
    | .write => if keep then
          TM2.Stmt.pop HeadStack.kept (fun _ o => o)
            (TM2.Stmt.branch Option.isSome
              (TM2.Stmt.push HeadStack.output (fun v => v.getD g₀)
                (TM2.Stmt.goto fun _ => HeadLabel.write))
              TM2.Stmt.halt)
        else TM2.Stmt.halt

variable (keep : Bool) (g₀ : Γ)

/-- The stacks of `headMachine` with the given contents. -/
def headStacks (i o q a s r : List Γ) : HeadStack → List Γ
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .spare => s
  | .kept => r

/-- The configuration of `headMachine` at the label `l` with register `v` and the given stacks. -/
def headCfg (l : Option HeadLabel) (v : Option Γ) (i o q a s r : List Γ) :
    (headMachine keep g₀).Cfg :=
  ⟨l, v, headStacks i o q a s r⟩

/-- The initial configuration of `headMachine`, stack by stack. -/
theorem headMachine_initList (w : List Γ) :
    initList (headMachine keep g₀) w =
      headCfg keep g₀ (some .unload) none w [] [] [] [] [] := by
  unfold initList headCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List Γ → Option (List Γ))

/-- The step function of `headMachine` run with the oracle `O`. -/
noncomputable def headStep : (headMachine keep g₀).Cfg → Option (headMachine keep g₀).Cfg :=
  oracleStep (headMachine keep g₀) HeadStack.query HeadStack.answer HeadLabel.ask HeadLabel.read O

/-- A step of `headMachine` at a label other than the query state. -/
theorem headStep_of_ne {l : HeadLabel} (h : l ≠ .ask) (v : Option Γ) (i o q a s r : List Γ)
    {c : (headMachine keep g₀).Cfg}
    (hc : TM2.stepAux ((headMachine keep g₀).m l) v (headStacks i o q a s r) = c) :
    headStep keep g₀ O (headCfg keep g₀ (some l) v i o q a s r) = some c :=
  (oracleStep_of_ne (headMachine keep g₀) HeadStack.query HeadStack.answer HeadLabel.ask
    HeadLabel.read O (l := l) h v _).trans (congrArg some hc)

/-- The unloading loop moves the input, mirrored, to the spare stack and to the stack where it is
kept. -/
theorem headStep_unload (v : Option Γ) (i o q a s r : List Γ) :
    StepsTo (headStep keep g₀ O) (i.length + 1) (headCfg keep g₀ (some .unload) v i o q a s r)
      (headCfg keep g₀ (some .reload) none [] o q a (i.reverse ++ s) (i.reverse ++ r)) := by
  induction i generalizing v s r with
  | nil =>
    refine StepsTo.single (headStep_of_ne keep g₀ O (by decide) v [] o q a s r ?_)
    change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
    congr 1
    funext k
    cases k <;> rfl
  | cons x i ih =>
    have h := StepsTo.head (headStep_of_ne keep g₀ O (l := .unload) (by decide) v (x :: i) o q a s r
      (c := headCfg keep g₀ (some .unload) (some x) i o q a (x :: s) (x :: r)) (by
        change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
        congr 1
        funext k
        cases k <;> rfl)) (ih (some x) (x :: s) (x :: r))
    simpa using h

/-- The reloading loop moves the spare stack, mirrored, to the query stack. -/
theorem headStep_reload (v : Option Γ) (i o q a s r : List Γ) :
    StepsTo (headStep keep g₀ O) (s.length + 1) (headCfg keep g₀ (some .reload) v i o q a s r)
      (headCfg keep g₀ (some .ask) none i o (s.reverse ++ q) a [] r) := by
  induction s generalizing v q with
  | nil =>
    refine StepsTo.single (headStep_of_ne keep g₀ O (by decide) v i o q a [] r ?_)
    change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
    congr 1
    funext k
    cases k <;> rfl
  | cons x s ih =>
    have h := StepsTo.head (headStep_of_ne keep g₀ O (l := .reload) (by decide) v i o q a (x :: s) r
      (c := headCfg keep g₀ (some .reload) (some x) i o (x :: q) a s r) (by
        change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
        congr 1
        funext k
        cases k <;> rfl)) (ih (some x) (x :: q))
    simpa using h

/-- The writing loop puts the input, if it is to be kept, in front of the output. -/
theorem headStep_write (v : Option Γ) (i o q a s r : List Γ) :
    ∃ (m : ℕ) (r' : List Γ), m ≤ r.length + 1 ∧
      StepsTo (headStep keep g₀ O) m (headCfg keep g₀ (some .write) v i o q a s r)
        (headCfg keep g₀ none (if keep then none else v) i (if keep then r.reverse ++ o else o)
          q a s r') := by
  cases keep
  · exact ⟨1, r, by omega, StepsTo.single (headStep_of_ne false g₀ O (by decide) v i o q a s r rfl)⟩
  · refine ⟨r.length + 1, [], le_rfl, ?_⟩
    induction r generalizing v o with
    | nil =>
      refine StepsTo.single (headStep_of_ne true g₀ O (by decide) v i o q a s [] ?_)
      change (⟨_, _, _⟩ : (headMachine true g₀).Cfg) = ⟨_, _, _⟩
      congr 1
      funext k
      cases k <;> rfl
    | cons x r ih =>
      have h := StepsTo.head (headStep_of_ne true g₀ O (l := .write) (by decide) v i o q a s
        (x :: r) (c := headCfg true g₀ (some .write) (some x) i (x :: o) q a s r) (by
          change (⟨_, _, _⟩ : (headMachine true g₀).Cfg) = ⟨_, _, _⟩
          congr 1
          funext k
          cases k <;> rfl)) (ih (some x) (x :: o))
      simpa using h

/-- The run of `headMachine`: on the input `w`, with an oracle that answers `w` by a word with the
first letter `g`, the machine halts with the output `g`, or `w` followed by `g`, after at most
`3 * w.length + 5` steps, however long the answer is. -/
theorem headMachine_stepsTo (w : List Γ) {g : Γ} {u : List Γ} (hu : O w = some (g :: u)) :
    ∃ (m : ℕ) (c : (headMachine keep g₀).Cfg), m ≤ 3 * w.length + 5 ∧ c.l = none ∧
      c.stk HeadStack.output = (if keep then w ++ [g] else [g]) ∧
      StepsTo (oracleStep (headMachine keep g₀) HeadStack.query HeadStack.answer HeadLabel.ask
        HeadLabel.read O) m (initList (headMachine keep g₀) w) c := by
  rw [headMachine_initList]
  have h₁ := headStep_unload keep g₀ O none w [] [] [] [] []
  have h₂ := headStep_reload keep g₀ O none [] [] [] [] (w.reverse ++ []) (w.reverse ++ [])
  have h₃ : StepsTo (headStep keep g₀ O) 1
      (headCfg keep g₀ (some .ask) none [] [] ((w.reverse ++ []).reverse ++ []) [] []
        (w.reverse ++ []))
      (headCfg keep g₀ (some .read) none [] [] [] (g :: u) [] (w.reverse ++ [])) := by
    refine StepsTo.single ((oracleStep_of_answered (headMachine keep g₀) HeadStack.query
      HeadStack.answer HeadLabel.ask HeadLabel.read O none _ (u := g :: u) ?_).trans
        (congrArg some ?_))
    · have e : (w.reverse ++ []).reverse ++ [] = w := by simp
      exact (congrArg O e).trans hu
    · change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
      congr 1
      funext k
      cases k <;> rfl
  have h₄ : StepsTo (headStep keep g₀ O) 1
      (headCfg keep g₀ (some .read) none [] [] [] (g :: u) [] (w.reverse ++ []))
      (headCfg keep g₀ (some .write) (some g) [] [g] [] u [] (w.reverse ++ [])) := by
    refine StepsTo.single (headStep_of_ne keep g₀ O (by decide) none [] [] [] (g :: u) []
      (w.reverse ++ []) ?_)
    change (⟨_, _, _⟩ : (headMachine keep g₀).Cfg) = ⟨_, _, _⟩
    congr 1
    funext k
    cases k <;> rfl
  obtain ⟨m, r', hm, h₅⟩ := headStep_write keep g₀ O (some g) [] [g] [] u [] (w.reverse ++ [])
  refine ⟨_, _, ?_, rfl, ?_, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩
  · simp only [List.append_nil, List.length_reverse] at hm ⊢
    omega
  · change (if keep then (w.reverse ++ []).reverse ++ [g] else [g]) = _
    simp

end Complexity
