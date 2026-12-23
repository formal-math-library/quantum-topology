import Canon.Lemmas.Complexity.OracleRun

/-!
# An oracle machine that asks twice

`Complexity.twiceMachine Γ g₀` is an oracle machine with five stacks over one alphabet `Γ`. It
asks the oracle its input word, then asks the oracle the answer that it got, and copies the
second answer to its output. It has one query state and one answer state; a flag in its register
tells the second round from the first. With the answers `u` and `u'` it halts after exactly
`2 * w.length + 2 * u.length + 2 * u'.length + 8` steps (`Complexity.twiceMachine_stepsTo`).

This is the machine behind reductions with two queries of which the second depends on the answer
to the first: a function applied twice reduces to the function.
-/

namespace Complexity

open Turing StateTransition

/-- The five stacks of `twiceMachine`. -/
inductive TwiceStack
  | input | output | query | answer | spare
  deriving DecidableEq

instance : Fintype TwiceStack :=
  ⟨{.input, .output, .query, .answer, .spare}, fun k => by cases k <;> simp⟩

/-- The six labels of `twiceMachine`: `ask` is the query state and `fetch` the answer state. -/
inductive TwiceLabel
  | unload | reload | ask | fetch | requery | write
  deriving DecidableEq

instance : Fintype TwiceLabel :=
  ⟨{.unload, .reload, .ask, .fetch, .requery, .write}, fun l => by cases l <;> simp⟩

variable {Γ : Type} [Fintype Γ]

/-- The statement that moves the top letter of the stack `k` to the stack `k'` and stays at the
label `self`, or carries out `last` when the stack `k` is empty. The first component of the
register holds the letter that is being moved; the letter `g₀` is never written. -/
def twiceMove (g₀ : Γ) (k k' : TwiceStack) (self : TwiceLabel)
    (last : TM2.Stmt (fun _ : TwiceStack => Γ) TwiceLabel (Option Γ × Bool)) :
    TM2.Stmt (fun _ : TwiceStack => Γ) TwiceLabel (Option Γ × Bool) :=
  TM2.Stmt.pop k (fun v o => (o, v.2))
    (TM2.Stmt.branch (fun v => v.1.isSome)
      (TM2.Stmt.push k' (fun v => v.1.getD g₀) (TM2.Stmt.goto fun _ => self))
      last)

/-- The machine that asks the oracle its input, then the answer, and outputs the second answer.
The second component of the register is set when the first answer has been copied. -/
def twiceMachine (Γ : Type) [Fintype Γ] (g₀ : Γ) : FinTM2 where
  K := TwiceStack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Γ
  Λ := TwiceLabel
  main := .unload
  σ := Option Γ × Bool
  initialState := (none, false)
  Γk₀Fin := (inferInstance : Fintype Γ)
  m := fun l => match l with
    | .unload => twiceMove g₀ .input .spare .unload (TM2.Stmt.goto fun _ => TwiceLabel.reload)
    | .reload => twiceMove g₀ .spare .query .reload (TM2.Stmt.goto fun _ => TwiceLabel.ask)
    | .ask => TM2.Stmt.goto fun _ => TwiceLabel.fetch
    | .fetch => twiceMove g₀ .answer .spare .fetch
        (TM2.Stmt.branch (fun v => v.2) (TM2.Stmt.goto fun _ => TwiceLabel.write)
          (TM2.Stmt.goto fun _ => TwiceLabel.requery))
    | .requery => twiceMove g₀ .spare .query .requery
        (TM2.Stmt.load (fun _ => (none, true)) (TM2.Stmt.goto fun _ => TwiceLabel.ask))
    | .write => twiceMove g₀ .spare .output .write
        (TM2.Stmt.load (fun _ => (none, false)) TM2.Stmt.halt)

variable (g₀ : Γ)

/-- The stacks of `twiceMachine` with the given contents. -/
def twiceStacks (i o q a s : List Γ) : TwiceStack → List Γ
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .spare => s

/-- The configuration of `twiceMachine` at the label `l` with register `v` and the given
stacks. -/
def twiceCfg (l : Option TwiceLabel) (v : Option Γ × Bool) (i o q a s : List Γ) :
    (twiceMachine Γ g₀).Cfg :=
  ⟨l, v, twiceStacks i o q a s⟩

/-- The initial configuration of `twiceMachine`, stack by stack. -/
theorem twiceMachine_initList (w : List Γ) :
    initList (twiceMachine Γ g₀) w = twiceCfg g₀ (some .unload) (none, false) w [] [] [] [] := by
  unfold initList twiceCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `twiceMachine`, stack by stack. -/
theorem twiceMachine_haltList (u : List Γ) :
    haltList (twiceMachine Γ g₀) u = twiceCfg g₀ none (none, false) [] u [] [] [] := by
  unfold haltList twiceCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List Γ → Option (List Γ))

/-- The step function of `twiceMachine` run with the oracle `O`. -/
noncomputable def twiceStep : (twiceMachine Γ g₀).Cfg → Option (twiceMachine Γ g₀).Cfg :=
  oracleStep (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer TwiceLabel.ask TwiceLabel.fetch O

/-- Unloading: a letter of the input is moved to the spare stack. -/
theorem twiceStep_unload_cons (v : Option Γ × Bool) (x : Γ) (i o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .unload) v (x :: i) o q a s) =
      some (twiceCfg g₀ (some .unload) (some x, v.2) i o q a (x :: s)) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.unload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading ends when the input is exhausted. -/
theorem twiceStep_unload_nil (v : Option Γ × Bool) (o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .unload) v [] o q a s) =
      some (twiceCfg g₀ (some .reload) (none, v.2) [] o q a s) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.unload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading: a letter of the spare stack is moved to the query stack. -/
theorem twiceStep_reload_cons (v : Option Γ × Bool) (x : Γ) (i o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .reload) v i o q a (x :: s)) =
      some (twiceCfg g₀ (some .reload) (some x, v.2) i o (x :: q) a s) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.reload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading ends when the spare stack is exhausted: the first query is ready. -/
theorem twiceStep_reload_nil (v : Option Γ × Bool) (i o q a : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .reload) v i o q a []) =
      some (twiceCfg g₀ (some .ask) (none, v.2) i o q a []) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.reload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A query: the oracle's answer to the word on the query stack replaces the answer
stack, and the query stack is emptied. -/
theorem twiceStep_ask (v : Option Γ × Bool) (i o q a s : List Γ) {u : List Γ} (hu : O q = some u) :
    twiceStep g₀ O (twiceCfg g₀ (some .ask) v i o q a s) =
      some (twiceCfg g₀ (some .fetch) v i o [] u s) := by
  refine (oracleStep_of_answered (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O v _ (u := u) hu).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching: a letter of the answer is moved to the spare stack. -/
theorem twiceStep_fetch_cons (v : Option Γ × Bool) (x : Γ) (i o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .fetch) v i o q (x :: a) s) =
      some (twiceCfg g₀ (some .fetch) (some x, v.2) i o q a (x :: s)) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.fetch) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching ends when the answer stack is exhausted. -/
theorem twiceStep_fetch_nil (v : Option Γ × Bool) (i o q s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .fetch) v i o q [] s) =
      some (twiceCfg g₀ (some (bif v.2 then .write else .requery)) (none, v.2) i o q [] s) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.fetch) nofun v _).trans (congrArg some ?_)
  obtain ⟨g, b⟩ := v
  cases b <;>
    · change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
      congr 1
      funext k
      cases k <;> rfl

/-- Asking again: a letter of the spare stack is moved to the query stack. -/
theorem twiceStep_requery_cons (v : Option Γ × Bool) (x : Γ) (i o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .requery) v i o q a (x :: s)) =
      some (twiceCfg g₀ (some .requery) (some x, v.2) i o (x :: q) a s) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.requery) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The second query is ready when the spare stack is exhausted. -/
theorem twiceStep_requery_nil (v : Option Γ × Bool) (i o q a : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .requery) v i o q a []) =
      some (twiceCfg g₀ (some .ask) (none, true) i o q a []) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.requery) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing: a letter of the spare stack is moved to the output. -/
theorem twiceStep_write_cons (v : Option Γ × Bool) (x : Γ) (i o q a s : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .write) v i o q a (x :: s)) =
      some (twiceCfg g₀ (some .write) (some x, v.2) i (x :: o) q a s) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.write) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing ends when the spare stack is exhausted: the machine halts. -/
theorem twiceStep_write_nil (v : Option Γ × Bool) (i o q a : List Γ) :
    twiceStep g₀ O (twiceCfg g₀ (some .write) v i o q a []) =
      some (twiceCfg g₀ none (none, false) i o q a []) := by
  refine (oracleStep_of_ne (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer
    TwiceLabel.ask TwiceLabel.fetch O (l := TwiceLabel.write) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (twiceMachine Γ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The unloading loop moves the input, mirrored, to the spare stack. -/
theorem twiceMachine_stepsTo_unload (v : Option Γ × Bool) (i o q a s : List Γ) :
    StepsTo (twiceStep g₀ O) (i.length + 1) (twiceCfg g₀ (some .unload) v i o q a s)
      (twiceCfg g₀ (some .reload) (none, v.2) [] o q a (i.reverse ++ s)) := by
  induction i generalizing v s with
  | nil => exact StepsTo.single (twiceStep_unload_nil g₀ O v o q a s)
  | cons x i ih =>
    have h := StepsTo.head (twiceStep_unload_cons g₀ O v x i o q a s) (ih (some x, v.2) (x :: s))
    simpa using h

/-- The reloading loop moves the spare stack, mirrored, to the query stack. -/
theorem twiceMachine_stepsTo_reload (v : Option Γ × Bool) (i o q a s : List Γ) :
    StepsTo (twiceStep g₀ O) (s.length + 1) (twiceCfg g₀ (some .reload) v i o q a s)
      (twiceCfg g₀ (some .ask) (none, v.2) i o (s.reverse ++ q) a []) := by
  induction s generalizing v q with
  | nil => exact StepsTo.single (twiceStep_reload_nil g₀ O v i o q a)
  | cons x s ih =>
    have h := StepsTo.head (twiceStep_reload_cons g₀ O v x i o q a s) (ih (some x, v.2) (x :: q))
    simpa using h

/-- The fetching loop moves the answer, mirrored, to the spare stack. -/
theorem twiceMachine_stepsTo_fetch (v : Option Γ × Bool) (i o q a s : List Γ) :
    StepsTo (twiceStep g₀ O) (a.length + 1) (twiceCfg g₀ (some .fetch) v i o q a s)
      (twiceCfg g₀ (some (bif v.2 then .write else .requery)) (none, v.2) i o q [] (a.reverse ++ s)) := by
  induction a generalizing v s with
  | nil => exact StepsTo.single (twiceStep_fetch_nil g₀ O v i o q s)
  | cons x a ih =>
    have h := StepsTo.head (twiceStep_fetch_cons g₀ O v x i o q a s) (ih (some x, v.2) (x :: s))
    simpa using h

/-- The second reloading loop moves the spare stack, mirrored, to the query stack. -/
theorem twiceMachine_stepsTo_requery (v : Option Γ × Bool) (i o q a s : List Γ) :
    StepsTo (twiceStep g₀ O) (s.length + 1) (twiceCfg g₀ (some .requery) v i o q a s)
      (twiceCfg g₀ (some .ask) (none, true) i o (s.reverse ++ q) a []) := by
  induction s generalizing v q with
  | nil => exact StepsTo.single (twiceStep_requery_nil g₀ O v i o q a)
  | cons x s ih =>
    have h := StepsTo.head (twiceStep_requery_cons g₀ O v x i o q a s) (ih (some x, v.2) (x :: q))
    simpa using h

/-- The writing loop moves the spare stack, mirrored, to the output, and halts. -/
theorem twiceMachine_stepsTo_write (v : Option Γ × Bool) (i o q a s : List Γ) :
    StepsTo (twiceStep g₀ O) (s.length + 1) (twiceCfg g₀ (some .write) v i o q a s)
      (twiceCfg g₀ none (none, false) i (s.reverse ++ o) q a []) := by
  induction s generalizing v o with
  | nil => exact StepsTo.single (twiceStep_write_nil g₀ O v i o q a)
  | cons x s ih =>
    have h := StepsTo.head (twiceStep_write_cons g₀ O v x i o q a s) (ih (some x, v.2) (x :: o))
    simpa using h

/-- The run of `twiceMachine`: on the input `w`, with an oracle that answers `w` by `u` and `u`
by `u'`, the machine halts with output `u'` after exactly
`2 * w.length + 2 * u.length + 2 * u'.length + 8` steps. -/
theorem twiceMachine_stepsTo (w : List Γ) {u u' : List Γ} (hu : O w = some u)
    (hu' : O u = some u') :
    StepsTo (oracleStep (twiceMachine Γ g₀) TwiceStack.query TwiceStack.answer TwiceLabel.ask TwiceLabel.fetch O)
      (2 * w.length + 2 * u.length + 2 * u'.length + 8) (initList (twiceMachine Γ g₀) w)
      (haltList (twiceMachine Γ g₀) u') := by
  rw [twiceMachine_initList, twiceMachine_haltList]
  have h₁ := twiceMachine_stepsTo_unload g₀ O (none, false) w [] [] [] []
  have h₂ := twiceMachine_stepsTo_reload g₀ O (none, false) [] [] [] [] (w.reverse ++ [])
  have h₃ := StepsTo.single (twiceStep_ask g₀ O (none, false) [] []
    ((w.reverse ++ []).reverse ++ []) [] [] (u := u) (by simpa using hu))
  have h₄ := twiceMachine_stepsTo_fetch g₀ O (none, false) [] [] [] u []
  have h₅ := twiceMachine_stepsTo_requery g₀ O (none, false) [] [] [] [] (u.reverse ++ [])
  have h₆ := StepsTo.single (twiceStep_ask g₀ O (none, true) [] []
    ((u.reverse ++ []).reverse ++ []) [] [] (u := u') (by simpa using hu'))
  have h₇ := twiceMachine_stepsTo_fetch g₀ O (none, true) [] [] [] u' []
  have h₈ := twiceMachine_stepsTo_write g₀ O (none, true) [] [] [] [] (u'.reverse ++ [])
  have h := ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈
  have e : w.length + 1 + ((w.reverse ++ []).length + 1) + 1 + (u.length + 1) +
      ((u.reverse ++ []).length + 1) + 1 + (u'.length + 1) + ((u'.reverse ++ []).length + 1) =
      2 * w.length + 2 * u.length + 2 * u'.length + 8 := by
    simp only [List.append_nil, List.length_reverse]
    omega
  rw [e] at h
  simp only [List.append_nil, List.reverse_reverse] at h
  exact h

end Complexity
