import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.TM2.Const

/-!
# An oracle machine that asks one tagged query

`Complexity.tagMachine ι c d₀ g₀` is a machine with six stacks. On the input word `w` it writes
the word `c ++ w.map ι` on its query stack, consults the oracle once and copies the answer to
its output. With the oracle answer `u` it halts after exactly `2 * w.length + 2 * u.length + 5`
steps (`Complexity.tagMachine_stepsTo`).

This is the machine behind the reducibility of a problem to itself and to any problem that
contains a tagged copy of it.
-/

namespace Complexity

open Turing StateTransition

/-- The six stacks of `tagMachine`. -/
inductive TagStack
  | input | output | query | answer | spareQuery | spareAnswer
  deriving DecidableEq

instance : Fintype TagStack :=
  ⟨{.input, .output, .query, .answer, .spareQuery, .spareAnswer}, fun k => by cases k <;> simp⟩

/-- The five labels of `tagMachine`. -/
inductive TagLabel
  | unload | reload | ask | fetch | write
  deriving DecidableEq

instance : Fintype TagLabel :=
  ⟨{.unload, .reload, .ask, .fetch, .write}, fun l => by cases l <;> simp⟩

/-- The alphabets of the stacks of `tagMachine`: input letters `Γ`, query letters `Δ`, answer and
output letters `Γ'`. -/
def tagAlphabet (Γ Δ Γ' : Type) : TagStack → Type
  | .input => Γ
  | .output => Γ'
  | .query => Δ
  | .answer => Γ'
  | .spareQuery => Δ
  | .spareAnswer => Γ'

variable {Γ Δ Γ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ']

/-- The machine that asks the oracle the query `c ++ w.map ι` on the input `w` and outputs the
answer. Its register holds the letter that is being moved. The letters `d₀` and `g₀` are never
written. -/
def tagMachine (ι : Γ → Δ) (c : List Δ) (d₀ : Δ) (g₀ : Γ') : FinTM2 where
  K := TagStack
  k₀ := .input
  k₁ := .output
  Γ := tagAlphabet Γ Δ Γ'
  Λ := TagLabel
  main := .unload
  σ := Option Δ × Option Γ'
  initialState := (none, none)
  Γk₀Fin := (inferInstance : Fintype Γ)
  m := fun l => match l with
    | .unload => TM2.Stmt.pop TagStack.input (fun _ o => (o.map ι, none))
        (TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.push TagStack.spareQuery (fun v => v.1.getD d₀)
            (TM2.Stmt.goto fun _ => TagLabel.unload))
          (TM2.Stmt.goto fun _ => TagLabel.reload))
    | .reload => TM2.Stmt.pop TagStack.spareQuery (fun _ o => (o, none))
        (TM2.Stmt.branch (fun v => v.1.isSome)
          (TM2.Stmt.push TagStack.query (fun v => v.1.getD d₀)
            (TM2.Stmt.goto fun _ => TagLabel.reload))
          (TM2.Stmt.pushWord TagStack.query c (TM2.Stmt.goto fun _ => TagLabel.ask)))
    | .ask => TM2.Stmt.goto fun _ => TagLabel.fetch
    | .fetch => TM2.Stmt.pop TagStack.answer (fun _ o => (none, o))
        (TM2.Stmt.branch (fun v => v.2.isSome)
          (TM2.Stmt.push TagStack.spareAnswer (fun v => v.2.getD g₀)
            (TM2.Stmt.goto fun _ => TagLabel.fetch))
          (TM2.Stmt.goto fun _ => TagLabel.write))
    | .write => TM2.Stmt.pop TagStack.spareAnswer (fun _ o => (none, o))
        (TM2.Stmt.branch (fun v => v.2.isSome)
          (TM2.Stmt.push TagStack.output (fun v => v.2.getD g₀)
            (TM2.Stmt.goto fun _ => TagLabel.write))
          TM2.Stmt.halt)

variable (ι : Γ → Δ) (c : List Δ) (d₀ : Δ) (g₀ : Γ')

/-- The stacks of `tagMachine` with the given contents. -/
def tagStacks (i : List Γ) (o : List Γ') (q : List Δ) (a : List Γ') (sq : List Δ)
    (sa : List Γ') : ∀ k : TagStack, List (tagAlphabet Γ Δ Γ' k)
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .spareQuery => sq
  | .spareAnswer => sa

/-- The configuration of `tagMachine` at the label `l` with register `v` and the given stacks. -/
def tagCfg (l : Option TagLabel) (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') : (tagMachine ι c d₀ g₀).Cfg :=
  ⟨l, v, tagStacks i o q a sq sa⟩

/-- The initial configuration of `tagMachine`, stack by stack. -/
theorem tagMachine_initList (w : List Γ) :
    initList (tagMachine ι c d₀ g₀) w =
      tagCfg ι c d₀ g₀ (some .unload) (none, none) w [] [] [] [] [] := by
  unfold initList tagCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `tagMachine`, stack by stack. -/
theorem tagMachine_haltList (u : List Γ') :
    haltList (tagMachine ι c d₀ g₀) u = tagCfg ι c d₀ g₀ none (none, none) [] u [] [] [] [] := by
  unfold haltList tagCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List Δ → Option (List Γ'))

/-- The step function of `tagMachine` run with the oracle `O`. -/
noncomputable def tagStep : (tagMachine ι c d₀ g₀).Cfg → Option (tagMachine ι c d₀ g₀).Cfg :=
  oracleStep (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O

/-- Unloading: a letter of the input is translated and moved to the spare query stack. -/
theorem tagStep_unload_cons (v : Option Δ × Option Γ') (x : Γ) (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .unload) v (x :: i) o q a sq sa) =
      some (tagCfg ι c d₀ g₀ (some .unload) (some (ι x), none) i o q a (ι x :: sq) sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.unload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading ends when the input is exhausted. -/
theorem tagStep_unload_nil (v : Option Δ × Option Γ') (o : List Γ') (q : List Δ) (a : List Γ')
    (sq : List Δ) (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .unload) v [] o q a sq sa) =
      some (tagCfg ι c d₀ g₀ (some .reload) (none, none) [] o q a sq sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.unload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading: a letter of the spare query stack is moved to the query stack. -/
theorem tagStep_reload_cons (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (a : List Γ') (d : Δ) (sq : List Δ) (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .reload) v i o q a (d :: sq) sa) =
      some (tagCfg ι c d₀ g₀ (some .reload) (some d, none) i o (d :: q) a sq sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.reload) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading ends when the spare query stack is exhausted: the tag `c` is put on top of the
query stack. -/
theorem tagStep_reload_nil (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (a : List Γ') (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .reload) v i o q a [] sa) =
      some (tagCfg ι c d₀ g₀ (some .ask) (none, none) i o (c ++ q) a [] sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.reload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushWord (Γ := tagAlphabet Γ Δ Γ') TagStack.query c
    (TM2.Stmt.goto fun _ => TagLabel.ask)) (none, none) _ = _
  refine (TM2.stepAux_pushWord (Γ := tagAlphabet Γ Δ Γ') TagStack.query c _ _ _).trans ?_
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The query: the oracle's answer to the word on the query stack replaces the answer stack, and
the query stack is emptied. -/
theorem tagStep_ask (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (a : List Γ') (sq : List Δ) (sa : List Γ') {u : List Γ'} (hu : O q = some u) :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .ask) v i o q a sq sa) =
      some (tagCfg ι c d₀ g₀ (some .fetch) v i o [] u sq sa) := by
  refine (oracleStep_of_answered (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O v _ (u := u) hu).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching: a letter of the answer is moved to the spare answer stack. -/
theorem tagStep_fetch_cons (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (g : Γ') (a : List Γ') (sq : List Δ) (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .fetch) v i o q (g :: a) sq sa) =
      some (tagCfg ι c d₀ g₀ (some .fetch) (none, some g) i o q a sq (g :: sa)) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.fetch) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching ends when the answer stack is exhausted. -/
theorem tagStep_fetch_nil (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (sq : List Δ) (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .fetch) v i o q [] sq sa) =
      some (tagCfg ι c d₀ g₀ (some .write) (none, none) i o q [] sq sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.fetch) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing: a letter of the spare answer stack is moved to the output. -/
theorem tagStep_write_cons (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (a : List Γ') (sq : List Δ) (g : Γ') (sa : List Γ') :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .write) v i o q a sq (g :: sa)) =
      some (tagCfg ι c d₀ g₀ (some .write) (none, some g) i (g :: o) q a sq sa) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.write) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing ends when the spare answer stack is exhausted: the machine halts. -/
theorem tagStep_write_nil (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ') (q : List Δ)
    (a : List Γ') (sq : List Δ) :
    tagStep ι c d₀ g₀ O (tagCfg ι c d₀ g₀ (some .write) v i o q a sq []) =
      some (tagCfg ι c d₀ g₀ none (none, none) i o q a sq []) := by
  refine (oracleStep_of_ne (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer
    TagLabel.ask TagLabel.fetch O
    (l := TagLabel.write) nofun v _).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (tagMachine ι c d₀ g₀).Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The unloading loop moves the whole input, translated and mirrored, to the spare query
stack. -/
theorem tagMachine_stepsTo_unload (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    StepsTo (tagStep ι c d₀ g₀ O) (i.length + 1)
      (tagCfg ι c d₀ g₀ (some .unload) v i o q a sq sa)
      (tagCfg ι c d₀ g₀ (some .reload) (none, none) [] o q a ((i.map ι).reverse ++ sq) sa) := by
  induction i generalizing v sq with
  | nil => exact StepsTo.single (tagStep_unload_nil ι c d₀ g₀ O v o q a sq sa)
  | cons x i ih =>
    have h := StepsTo.head (tagStep_unload_cons ι c d₀ g₀ O v x i o q a sq sa)
      (ih (some (ι x), none) (ι x :: sq))
    simpa using h

/-- The reloading loop moves the spare query stack, mirrored, to the query stack and puts the
tag on top. -/
theorem tagMachine_stepsTo_reload (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    StepsTo (tagStep ι c d₀ g₀ O) (sq.length + 1)
      (tagCfg ι c d₀ g₀ (some .reload) v i o q a sq sa)
      (tagCfg ι c d₀ g₀ (some .ask) (none, none) i o (c ++ (sq.reverse ++ q)) a [] sa) := by
  induction sq generalizing v q with
  | nil => exact StepsTo.single (tagStep_reload_nil ι c d₀ g₀ O v i o q a sa)
  | cons d sq ih =>
    have h := StepsTo.head (tagStep_reload_cons ι c d₀ g₀ O v i o q a d sq sa)
      (ih (some d, none) (d :: q))
    simpa using h

/-- The fetching loop moves the answer, mirrored, to the spare answer stack. -/
theorem tagMachine_stepsTo_fetch (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    StepsTo (tagStep ι c d₀ g₀ O) (a.length + 1)
      (tagCfg ι c d₀ g₀ (some .fetch) v i o q a sq sa)
      (tagCfg ι c d₀ g₀ (some .write) (none, none) i o q [] sq (a.reverse ++ sa)) := by
  induction a generalizing v sa with
  | nil => exact StepsTo.single (tagStep_fetch_nil ι c d₀ g₀ O v i o q sq sa)
  | cons g a ih =>
    have h := StepsTo.head (tagStep_fetch_cons ι c d₀ g₀ O v i o q g a sq sa)
      (ih (none, some g) (g :: sa))
    simpa using h

/-- The writing loop moves the spare answer stack, mirrored, to the output, and halts. -/
theorem tagMachine_stepsTo_write (v : Option Δ × Option Γ') (i : List Γ) (o : List Γ')
    (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    StepsTo (tagStep ι c d₀ g₀ O) (sa.length + 1)
      (tagCfg ι c d₀ g₀ (some .write) v i o q a sq sa)
      (tagCfg ι c d₀ g₀ none (none, none) i (sa.reverse ++ o) q a sq []) := by
  induction sa generalizing v o with
  | nil => exact StepsTo.single (tagStep_write_nil ι c d₀ g₀ O v i o q a sq)
  | cons g sa ih =>
    have h := StepsTo.head (tagStep_write_cons ι c d₀ g₀ O v i o q a sq g sa)
      (ih (none, some g) (g :: o))
    simpa using h

/-- The run of `tagMachine`: on the input `w`, with an oracle that answers the query
`c ++ w.map ι` by `u`, the machine halts with output `u` after exactly
`2 * w.length + 2 * u.length + 5` steps. -/
theorem tagMachine_stepsTo (w : List Γ) {u : List Γ'} (hu : O (c ++ w.map ι) = some u) :
    StepsTo (oracleStep (tagMachine ι c d₀ g₀) TagStack.query TagStack.answer TagLabel.ask TagLabel.fetch O)
      (2 * w.length + 2 * u.length + 5) (initList (tagMachine ι c d₀ g₀) w)
      (haltList (tagMachine ι c d₀ g₀) u) := by
  rw [tagMachine_initList, tagMachine_haltList]
  have h₁ := tagMachine_stepsTo_unload ι c d₀ g₀ O (none, none) w [] [] [] [] []
  have h₂ := tagMachine_stepsTo_reload ι c d₀ g₀ O (none, none) [] [] [] []
    ((w.map ι).reverse ++ []) []
  have h₃ := StepsTo.single (tagStep_ask ι c d₀ g₀ O (none, none) [] []
    (c ++ (((w.map ι).reverse ++ []).reverse ++ [])) [] [] [] (u := u) (by simpa using hu))
  have h₄ := tagMachine_stepsTo_fetch ι c d₀ g₀ O (none, none) [] [] [] u [] []
  have h₅ := tagMachine_stepsTo_write ι c d₀ g₀ O (none, none) [] [] [] [] [] (u.reverse ++ [])
  have h := (((h₁.trans h₂).trans h₃).trans h₄).trans h₅
  have e : w.length + 1 + (((w.map ι).reverse ++ []).length + 1) + 1 + (u.length + 1) +
      ((u.reverse ++ []).length + 1) = 2 * w.length + 2 * u.length + 5 := by
    simp only [List.append_nil, List.length_reverse, List.length_map]
    omega
  rw [e] at h
  simp only [List.append_nil, List.reverse_reverse] at h
  exact h

end Complexity
