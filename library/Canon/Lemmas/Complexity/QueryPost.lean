import Canon.Lemmas.Complexity.KarpPost
import Canon.Lemmas.Complexity.PolyFun.Append

/-!
# A reduction that asks one query and computes with the answer and the instance

A polynomial-time computable map `F` from the codes of the instances of a function problem to
codes of instances of a second problem, and a polynomial-time computable map `Post` that turns
the instance together with the answer of the second problem into the answer of the first, give a
polynomial-time Turing reduction: the oracle machine computes `F x`, asks the oracle once while
it keeps `x`, and computes `Post` of `x` and the answer.

## Main declarations

* `Complexity.keepMachine`: the oracle machine that, on a word `x` followed by a query `q`, asks
  the oracle `q` and outputs `x` followed by the answer; `Complexity.keepMachine_stepsTo` is its
  run, of length linear in the lengths of `x`, `q` and the answer.
* `Complexity.queryPostMachine`, `Complexity.queryPostMachine_stepsTo`: a first machine, the
  query of `keepMachine`, and a second machine on the kept word and the answer.
* `Complexity.polyTimeTuringReducible_of_query_post`: the Turing reduction.
-/

namespace Complexity

open Turing StateTransition

/-- The seven stacks of `keepMachine`. -/
inductive KeepStack
  | input | output | query | answer | keep | spareQuery | spareAnswer
  deriving DecidableEq

instance : Fintype KeepStack :=
  ⟨{.input, .output, .query, .answer, .keep, .spareQuery, .spareAnswer},
    fun k => by cases k <;> simp⟩

/-- The six labels of `keepMachine`. -/
inductive KeepLabel
  | unload | reload | ask | fetch | write | restore
  deriving DecidableEq

instance : Fintype KeepLabel :=
  ⟨{.unload, .reload, .ask, .fetch, .write, .restore}, fun l => by cases l <;> simp⟩

/-- The alphabets of the stacks of `keepMachine`: kept letters `Γ`, query letters `Δ`, answer
letters `Γ'`; the input holds kept letters and query letters, the output kept letters and answer
letters. -/
def keepAlphabet (Γ Δ Γ' : Type) : KeepStack → Type
  | .input => Γ ⊕ Δ
  | .output => Γ ⊕ Γ'
  | .query => Δ
  | .answer => Γ'
  | .keep => Γ
  | .spareQuery => Δ
  | .spareAnswer => Γ'

variable (Γ Δ Γ' : Type) [Fintype Γ] [Fintype Δ] [Fintype Γ']

/-- The machine that reads a word of kept letters and query letters, stores the kept letters,
asks the oracle the word of the query letters, and outputs the kept letters followed by the
answer. Its register holds the letter that is being moved. -/
noncomputable def keepMachine : FinTM2 where
  K := KeepStack
  k₀ := .input
  k₁ := .output
  Γ := keepAlphabet Γ Δ Γ'
  Λ := KeepLabel
  main := .unload
  σ := Option Γ × Option Δ × Option Γ'
  initialState := (none, none, none)
  Γk₀Fin := (inferInstance : Fintype (Γ ⊕ Δ))
  m := fun l => match l with
    | .unload => TM2.Stmt.pop KeepStack.input
        (fun _ o => (o.bind Sum.getLeft?, o.bind Sum.getRight?, none))
        (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep (fun v => v.1)
          (TM2.Stmt.goto fun _ => KeepLabel.unload)
          (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareQuery (fun v => v.2.1)
            (TM2.Stmt.goto fun _ => KeepLabel.unload)
            (TM2.Stmt.goto fun _ => KeepLabel.reload)
            (Finset.univ : Finset Δ).toList)
          (Finset.univ : Finset Γ).toList)
    | .reload => TM2.Stmt.pop KeepStack.spareQuery (fun _ o => (none, o, none))
        (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.query (fun v => v.2.1)
          (TM2.Stmt.goto fun _ => KeepLabel.reload)
          (TM2.Stmt.goto fun _ => KeepLabel.ask)
          (Finset.univ : Finset Δ).toList)
    | .ask => TM2.Stmt.goto fun _ => KeepLabel.fetch
    | .fetch => TM2.Stmt.pop KeepStack.answer (fun _ o => (none, none, o))
        (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareAnswer (fun v => v.2.2)
          (TM2.Stmt.goto fun _ => KeepLabel.fetch)
          (TM2.Stmt.goto fun _ => KeepLabel.write)
          (Finset.univ : Finset Γ').toList)
    | .write => TM2.Stmt.pop KeepStack.spareAnswer (fun _ o => (none, none, o))
        (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
          (fun v => v.2.2.map Sum.inr)
          (TM2.Stmt.goto fun _ => KeepLabel.write)
          (TM2.Stmt.goto fun _ => KeepLabel.restore)
          (Finset.univ : Finset (Γ ⊕ Γ')).toList)
    | .restore => TM2.Stmt.pop KeepStack.keep (fun _ o => (o, none, none))
        (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
          (fun v => v.1.map Sum.inl)
          (TM2.Stmt.goto fun _ => KeepLabel.restore)
          TM2.Stmt.halt
          (Finset.univ : Finset (Γ ⊕ Γ')).toList)

variable {Γ Δ Γ'}

/-- The stacks of `keepMachine` with the given contents. -/
def keepStacks (i : List (Γ ⊕ Δ)) (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ)
    (sq : List Δ) (sa : List Γ') : ∀ k : KeepStack, List (keepAlphabet Γ Δ Γ' k)
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .keep => x
  | .spareQuery => sq
  | .spareAnswer => sa

/-- The configuration of `keepMachine` at the label `l` with register `v` and the given
stacks. -/
def keepCfg (l : Option KeepLabel) (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    (keepMachine Γ Δ Γ').Cfg :=
  ⟨l, v, keepStacks i o q a x sq sa⟩

/-- The initial configuration of `keepMachine`, stack by stack. -/
theorem keepMachine_initList (w : List (Γ ⊕ Δ)) :
    initList (keepMachine Γ Δ Γ') w =
      keepCfg (some .unload) (none, none, none) w [] [] [] [] [] [] := by
  unfold initList keepCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `keepMachine`, stack by stack. -/
theorem keepMachine_haltList (u : List (Γ ⊕ Γ')) :
    haltList (keepMachine Γ Δ Γ') u = keepCfg none (none, none, none) [] u [] [] [] [] [] := by
  unfold haltList keepCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List Δ → Option (List Γ'))

/-- The step function of `keepMachine` run with the oracle `O`. -/
noncomputable def keepStep : (keepMachine Γ Δ Γ').Cfg → Option (keepMachine Γ Δ Γ').Cfg :=
  oracleStep (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer KeepLabel.ask KeepLabel.fetch O

/-- Unloading: a kept letter of the input is moved to the keep stack. -/
theorem keepStep_unload_inl (v : Option Γ × Option Δ × Option Γ') (g : Γ) (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    keepStep O (keepCfg (some .unload) v (Sum.inl g :: i) o q a x sq sa) =
      some (keepCfg (some .unload) (some g, none, none) i o q a (g :: x) sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.unload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ _) (some g, none, none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ (s := (some g, none, none)) (γ := g)
    rfl (Finset.mem_toList.2 (Finset.mem_univ g)) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading: a query letter of the input is moved to the spare query stack. -/
theorem keepStep_unload_inr (v : Option Γ × Option Δ × Option Γ') (d : Δ) (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    keepStep O (keepCfg (some .unload) v (Sum.inr d :: i) o q a x sq sa) =
      some (keepCfg (some .unload) (none, some d, none) i o q a x (d :: sq) sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.unload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ _) (none, some d, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ _
    (s := (none, some d, none)) rfl _).trans ?_
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareQuery
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ (s := (none, some d, none)) (γ := d)
    rfl (Finset.mem_toList.2 (Finset.mem_univ d)) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading ends when the input is exhausted. -/
theorem keepStep_unload_nil (v : Option Γ × Option Δ × Option Γ') (o : List (Γ ⊕ Γ'))
    (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    keepStep O (keepCfg (some .unload) v [] o q a x sq sa) =
      some (keepCfg (some .reload) (none, none, none) [] o q a x sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.unload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.keep
    (fun v : Option Γ × Option Δ × Option Γ' => v.1) _ _ _ (s := (none, none, none)) rfl _).trans ?_
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareQuery
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading: a letter of the spare query stack is moved to the query stack. -/
theorem keepStep_reload_cons (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (d : Δ) (sq : List Δ)
    (sa : List Γ') :
    keepStep O (keepCfg (some .reload) v i o q a x (d :: sq) sa) =
      some (keepCfg (some .reload) (none, some d, none) i o (d :: q) a x sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.reload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.query
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ _) (none, some d, none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.query
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ (s := (none, some d, none)) (γ := d)
    rfl (Finset.mem_toList.2 (Finset.mem_univ d)) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading ends when the spare query stack is exhausted. -/
theorem keepStep_reload_nil (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sa : List Γ') :
    keepStep O (keepCfg (some .reload) v i o q a x [] sa) =
      some (keepCfg (some .ask) (none, none, none) i o q a x [] sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.reload) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.query
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.query
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.1) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The query: the oracle's answer to the word on the query stack replaces the answer stack, and
the query stack is emptied. -/
theorem keepStep_ask (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ')
    {u : List Γ'} (hu : O q = some u) :
    keepStep O (keepCfg (some .ask) v i o q a x sq sa) =
      some (keepCfg (some .fetch) v i o [] u x sq sa) := by
  refine (oracleStep_of_answered (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O v _ (u := u) hu).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching: a letter of the answer is moved to the spare answer stack. -/
theorem keepStep_fetch_cons (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (g : Γ') (a : List Γ') (x : List Γ) (sq : List Δ)
    (sa : List Γ') :
    keepStep O (keepCfg (some .fetch) v i o q (g :: a) x sq sa) =
      some (keepCfg (some .fetch) (none, none, some g) i o q a x sq (g :: sa)) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.fetch) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareAnswer
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2) _ _ _) (none, none, some g) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareAnswer
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2) _ _ (s := (none, none, some g)) (γ := g)
    rfl (Finset.mem_toList.2 (Finset.mem_univ g)) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching ends when the answer stack is exhausted. -/
theorem keepStep_fetch_nil (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (x : List Γ) (sq : List Δ) (sa : List Γ') :
    keepStep O (keepCfg (some .fetch) v i o q [] x sq sa) =
      some (keepCfg (some .write) (none, none, none) i o q [] x sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.fetch) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareAnswer
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.spareAnswer
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing: a letter of the spare answer stack is moved to the output. -/
theorem keepStep_write_cons (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (g : Γ')
    (sa : List Γ') :
    keepStep O (keepCfg (some .write) v i o q a x sq (g :: sa)) =
      some (keepCfg (some .write) (none, none, some g) i (Sum.inr g :: o) q a x sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.write) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2.map Sum.inr) _ _ _) (none, none, some g) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2.map Sum.inr) _ _
    (s := (none, none, some g)) (γ := Sum.inr g)
    rfl (Finset.mem_toList.2 (Finset.mem_univ (Sum.inr g : Γ ⊕ Γ'))) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing ends when the spare answer stack is exhausted. -/
theorem keepStep_write_nil (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) :
    keepStep O (keepCfg (some .write) v i o q a x sq []) =
      some (keepCfg (some .restore) (none, none, none) i o q a x sq []) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.write) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2.map Sum.inr) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.2.2.map Sum.inr) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Restoring: a letter of the keep stack is moved to the output. -/
theorem keepStep_restore_cons (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (g : Γ) (x : List Γ) (sq : List Δ)
    (sa : List Γ') :
    keepStep O (keepCfg (some .restore) v i o q a (g :: x) sq sa) =
      some (keepCfg (some .restore) (some g, none, none) i (Sum.inl g :: o) q a x sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.restore) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.1.map Sum.inl) _ _ _) (some g, none, none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.1.map Sum.inl) _ _
    (s := (some g, none, none)) (γ := Sum.inl g)
    rfl (Finset.mem_toList.2 (Finset.mem_univ (Sum.inl g : Γ ⊕ Γ'))) _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Restoring ends when the keep stack is exhausted: the machine halts. -/
theorem keepStep_restore_nil (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (sq : List Δ) (sa : List Γ') :
    keepStep O (keepCfg (some .restore) v i o q a [] sq sa) =
      some (keepCfg none (none, none, none) i o q a [] sq sa) := by
  refine (oracleStep_of_ne (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer
    KeepLabel.ask KeepLabel.fetch O
    (l := KeepLabel.restore) nofun v _).trans (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.1.map Sum.inl) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepAlphabet Γ Δ Γ') KeepStack.output
    (fun v : Option Γ × Option Δ × Option Γ' => v.1.map Sum.inl) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The unloading loop moves the kept letters of the input, mirrored, to the keep stack, and
its query letters, mirrored, to the spare query stack. -/
theorem keepMachine_stepsTo_unload (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    StepsTo (keepStep O) (i.length + 1) (keepCfg (some .unload) v i o q a x sq sa)
      (keepCfg (some .reload) (none, none, none) [] o q a
        ((i.filterMap Sum.getLeft?).reverse ++ x) ((i.filterMap Sum.getRight?).reverse ++ sq)
        sa) := by
  induction i generalizing v x sq with
  | nil => exact StepsTo.single (keepStep_unload_nil O v o q a x sq sa)
  | cons c i ih =>
    rcases c with g | d
    · have h := StepsTo.head (keepStep_unload_inl O v g i o q a x sq sa)
        (ih (some g, none, none) (g :: x) sq)
      simpa [List.filterMap_cons] using h
    · have h := StepsTo.head (keepStep_unload_inr O v d i o q a x sq sa)
        (ih (none, some d, none) x (d :: sq))
      simpa [List.filterMap_cons] using h

/-- The reloading loop moves the spare query stack, mirrored, to the query stack. -/
theorem keepMachine_stepsTo_reload (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    StepsTo (keepStep O) (sq.length + 1) (keepCfg (some .reload) v i o q a x sq sa)
      (keepCfg (some .ask) (none, none, none) i o (sq.reverse ++ q) a x [] sa) := by
  induction sq generalizing v q with
  | nil => exact StepsTo.single (keepStep_reload_nil O v i o q a x sa)
  | cons d sq ih =>
    have h := StepsTo.head (keepStep_reload_cons O v i o q a x d sq sa)
      (ih (none, some d, none) (d :: q))
    simpa using h

/-- The fetching loop moves the answer, mirrored, to the spare answer stack. -/
theorem keepMachine_stepsTo_fetch (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    StepsTo (keepStep O) (a.length + 1) (keepCfg (some .fetch) v i o q a x sq sa)
      (keepCfg (some .write) (none, none, none) i o q [] x sq (a.reverse ++ sa)) := by
  induction a generalizing v sa with
  | nil => exact StepsTo.single (keepStep_fetch_nil O v i o q x sq sa)
  | cons g a ih =>
    have h := StepsTo.head (keepStep_fetch_cons O v i o q g a x sq sa)
      (ih (none, none, some g) (g :: sa))
    simpa using h

/-- The writing loop moves the spare answer stack, mirrored, to the output. -/
theorem keepMachine_stepsTo_write (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    StepsTo (keepStep O) (sa.length + 1) (keepCfg (some .write) v i o q a x sq sa)
      (keepCfg (some .restore) (none, none, none) i ((sa.map Sum.inr).reverse ++ o) q a x sq
        []) := by
  induction sa generalizing v o with
  | nil => exact StepsTo.single (keepStep_write_nil O v i o q a x sq)
  | cons g sa ih =>
    have h := StepsTo.head (keepStep_write_cons O v i o q a x sq g sa)
      (ih (none, none, some g) (Sum.inr g :: o))
    simpa using h

/-- The restoring loop moves the keep stack, mirrored, to the output, and halts. -/
theorem keepMachine_stepsTo_restore (v : Option Γ × Option Δ × Option Γ') (i : List (Γ ⊕ Δ))
    (o : List (Γ ⊕ Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List Δ) (sa : List Γ') :
    StepsTo (keepStep O) (x.length + 1) (keepCfg (some .restore) v i o q a x sq sa)
      (keepCfg none (none, none, none) i ((x.map Sum.inl).reverse ++ o) q a [] sq sa) := by
  induction x generalizing v o with
  | nil => exact StepsTo.single (keepStep_restore_nil O v i o q a sq sa)
  | cons g x ih =>
    have h := StepsTo.head (keepStep_restore_cons O v i o q a g x sq sa)
      (ih (some g, none, none) (Sum.inl g :: o))
    simpa using h

/-- The run of `keepMachine`: on the word `x` of kept letters followed by the query `q`, with an
oracle that answers `q` by `u`, the machine halts with `x` followed by `u` as its output after
exactly `2 * x.length + 2 * q.length + 2 * u.length + 6` steps. -/
theorem keepMachine_stepsTo (x : List Γ) (q : List Δ) {u : List Γ'} (hu : O q = some u) :
    StepsTo (oracleStep (keepMachine Γ Δ Γ') KeepStack.query KeepStack.answer KeepLabel.ask KeepLabel.fetch O)
      (2 * x.length + 2 * q.length + 2 * u.length + 6)
      (initList (keepMachine Γ Δ Γ') (x.map Sum.inl ++ q.map Sum.inr : List (Γ ⊕ Δ)))
      (haltList (keepMachine Γ Δ Γ') (x.map Sum.inl ++ u.map Sum.inr : List (Γ ⊕ Γ'))) := by
  rw [keepMachine_initList, keepMachine_haltList]
  have e₁ : (x.map (Sum.inl : Γ → Γ ⊕ Δ) ++ q.map Sum.inr).filterMap Sum.getLeft? = x := by
    rw [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
      List.append_nil]
  have e₂ : (x.map (Sum.inl : Γ → Γ ⊕ Δ) ++ q.map Sum.inr).filterMap Sum.getRight? = q := by
    rw [List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
      List.nil_append]
  have h₁ := keepMachine_stepsTo_unload O (none, none, none)
    (x.map (Sum.inl : Γ → Γ ⊕ Δ) ++ q.map Sum.inr) [] [] [] [] [] []
  rw [e₁, e₂, List.append_nil, List.append_nil] at h₁
  have h₂ := keepMachine_stepsTo_reload O (none, none, none) [] [] [] [] x.reverse q.reverse []
  rw [List.reverse_reverse, List.append_nil] at h₂
  have h₃ := StepsTo.single (keepStep_ask O (none, none, none) [] [] q [] x.reverse [] []
    (u := u) hu)
  have h₄ := keepMachine_stepsTo_fetch O (none, none, none) [] [] [] u x.reverse [] []
  rw [List.append_nil] at h₄
  have h₅ := keepMachine_stepsTo_write O (none, none, none) [] [] [] [] x.reverse [] u.reverse
  rw [List.append_nil, ← List.map_reverse, List.reverse_reverse] at h₅
  have h₆ := keepMachine_stepsTo_restore O (none, none, none) [] (u.map Sum.inr) [] []
    x.reverse [] []
  rw [← List.map_reverse, List.reverse_reverse] at h₆
  have h := ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆
  have e : (x.map (Sum.inl : Γ → Γ ⊕ Δ) ++ q.map Sum.inr).length + 1 + (q.reverse.length + 1) +
      1 + (u.length + 1) + (u.reverse.length + 1) + (x.reverse.length + 1) =
      2 * x.length + 2 * q.length + 2 * u.length + 6 := by
    simp only [List.length_append, List.length_map, List.length_reverse]
    omega
  rw [e] at h
  exact h

section QueryPost

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Γ₂']

/-- The oracle machine of a reduction that asks one query: it runs `M`, which writes the input
followed by a query, asks the oracle the query while it keeps the input, and runs `N` on the
input followed by the answer. -/
noncomputable def queryPostMachine (M : TM2ComputableAux Γ₁ (Γ₁ ⊕ Γ₂))
    (N : TM2ComputableAux (Γ₁ ⊕ Γ₂') Γ₁') : FinTM2 :=
  FinTM2.seqMachine
    (FinTM2.seqMachine M.tm (keepMachine Γ₁ Γ₂ Γ₂') fun γ => M.outputAlphabet γ) N.tm
    fun c : Γ₁ ⊕ Γ₂' => N.inputAlphabet.invFun c

/-- The run of `queryPostMachine M N`: if `M` outputs `x` followed by the query `y` on `x` after
`n₁` steps, the oracle answers `y` by `u`, and `N` outputs `z` on `x` followed by `u` after `n₂`
steps, then the machine, started on `x` with this oracle, halts with output `z` after
`n₁ + 6 * x.length + 4 * y.length + 4 * u.length + n₂ + 10` steps. -/
theorem queryPostMachine_stepsTo (M : TM2ComputableAux Γ₁ (Γ₁ ⊕ Γ₂))
    (N : TM2ComputableAux (Γ₁ ⊕ Γ₂') Γ₁') (O : List Γ₂ → Option (List Γ₂')) {x : List Γ₁}
    {y : List Γ₂} {u : List Γ₂'} {z : List Γ₁'} {n₁ n₂ : ℕ}
    (h₁ : StepsTo M.tm.step n₁ (initList M.tm (x.map M.inputAlphabet.invFun))
      (haltList M.tm ((x.map Sum.inl ++ y.map Sum.inr).map M.outputAlphabet.invFun)))
    (hu : O y = some u)
    (h₂ : StepsTo N.tm.step n₂
      (initList N.tm ((x.map Sum.inl ++ u.map Sum.inr).map N.inputAlphabet.invFun))
      (haltList N.tm (z.map N.outputAlphabet.invFun))) :
    StepsTo (oracleStep (queryPostMachine M N) (.inr (.inl (.inl KeepStack.query)))
        (.inr (.inl (.inl KeepStack.answer))) (.inr (.inl (.inl KeepLabel.ask)))
        (.inr (.inl (.inl KeepLabel.fetch))) O)
      (n₁ + 6 * x.length + 4 * y.length + 4 * u.length + n₂ + 10)
      (initList (queryPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (queryPostMachine M N) (z.map N.outputAlphabet.invFun)) := by
  -- the word that `M` writes, read by the machine that asks
  have e : ((x.map Sum.inl ++ y.map Sum.inr : List (Γ₁ ⊕ Γ₂)).map
      M.outputAlphabet.invFun).map (fun γ => M.outputAlphabet γ) =
      (x.map Sum.inl ++ y.map Sum.inr : List (Γ₁ ⊕ Γ₂)) := by
    rw [List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans (List.map_id _)
    exact M.outputAlphabet.right_inv b
  have hk : StepsTo
      (oracleStep (keepMachine Γ₁ Γ₂ Γ₂') KeepStack.query KeepStack.answer KeepLabel.ask KeepLabel.fetch O)
      (2 * x.length + 2 * y.length + 2 * u.length + 6)
      (initList (keepMachine Γ₁ Γ₂ Γ₂')
        (((x.map Sum.inl ++ y.map Sum.inr : List (Γ₁ ⊕ Γ₂)).map
          M.outputAlphabet.invFun).map fun γ => M.outputAlphabet γ))
      (haltList (keepMachine Γ₁ Γ₂ Γ₂') (x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂'))) :=
    Eq.mp (congrArg (fun w : List (Γ₁ ⊕ Γ₂) => StepsTo
        (oracleStep (keepMachine Γ₁ Γ₂ Γ₂') KeepStack.query KeepStack.answer KeepLabel.ask KeepLabel.fetch O)
        (2 * x.length + 2 * y.length + 2 * u.length + 6) (initList (keepMachine Γ₁ Γ₂ Γ₂') w)
        (haltList (keepMachine Γ₁ Γ₂ Γ₂') (x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂'))))
      e.symm) (keepMachine_stepsTo O x y hu)
  -- the first two machines
  have hi := FinTM2.seqMachine_oracle_stepsTo M.tm (keepMachine Γ₁ Γ₂ Γ₂')
    (fun γ => M.outputAlphabet γ) KeepStack.query KeepStack.answer KeepLabel.ask KeepLabel.fetch O h₁ hk
  -- followed by the third
  have h : StepsTo (oracleStep (queryPostMachine M N) (.inr (.inl (.inl KeepStack.query)))
        (.inr (.inl (.inl KeepStack.answer))) (.inr (.inl (.inl KeepLabel.ask)))
        (.inr (.inl (.inl KeepLabel.fetch))) O)
      (n₁ + (x.length + y.length + 1) + (x.length + y.length + 1) +
        (2 * x.length + 2 * y.length + 2 * u.length + 6) +
        ((x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂')).length + 1) +
        ((x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂')).length + 1) + n₂)
      (initList (queryPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (queryPostMachine M N) (z.map N.outputAlphabet.invFun)) := by
    have h := FinTM2.seqMachine_oracle_first_stepsTo
      (FinTM2.seqMachine M.tm (keepMachine Γ₁ Γ₂ Γ₂') fun γ => M.outputAlphabet γ) N.tm
      (fun c : Γ₁ ⊕ Γ₂' => N.inputAlphabet.invFun c) (.inl KeepStack.query)
      (.inl KeepStack.answer) (.inl KeepLabel.ask) (.inl KeepLabel.fetch) O hi h₂
    simp only [List.length_append, List.length_map] at h
    exact h
  have en : n₁ + (x.length + y.length + 1) + (x.length + y.length + 1) +
      (2 * x.length + 2 * y.length + 2 * u.length + 6) +
      ((x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂')).length + 1) +
      ((x.map Sum.inl ++ u.map Sum.inr : List (Γ₁ ⊕ Γ₂')).length + 1) + n₂ =
      n₁ + 6 * x.length + 4 * y.length + 4 * u.length + n₂ + 10 := by
    simp only [List.length_append, List.length_map]
    omega
  rw [en] at h
  exact h

end QueryPost

/-- **A reduction that asks one query and computes with the instance and the answer.** Let `F`
be computed in polynomial time on a set `D` of words that contains the code of every instance of
the first problem, and `Post` on a set `E` of words. Let `F` send the code of every instance `a`
to the code of an instance of the second problem, and, for every instance `b` with that code, let
the word of the value of `b` have length at most `B` of the length of the code of `a`, let the
code of `a` followed by that word (the two with the marks `Sum.inl` and `Sum.inr`) lie in `E`,
and let `Post` send it to the word of the value of `a`. Then the first problem is polynomial-time
Turing reducible to the second: the oracle machine computes `F` of its input, asks the oracle
once while it keeps the input, and computes `Post` of the input and the answer. -/
theorem polyTimeTuringReducible_of_query_post {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Finite Γ₁]
    [Finite Γ₂] [Finite Γ₂'] {enc₁ : α₁ → List Γ₁} {out₁ : β₁ → List Γ₁'} {f₁ : α₁ → β₁}
    {enc₂ : α₂ → List Γ₂} {out₂ : β₂ → List Γ₂'} {f₂ : α₂ → β₂} {D : Set (List Γ₁)}
    {E : Set (List (Γ₁ ⊕ Γ₂'))} {F : List Γ₁ → List Γ₂} {Post : List (Γ₁ ⊕ Γ₂') → List Γ₁'}
    (hF : PolyFunOn D F) (hPost : PolyFunOn E Post) (B : Polynomial ℕ) (hD : ∀ a, enc₁ a ∈ D)
    (hinst : ∀ a, ∃ b, enc₂ b = F (enc₁ a))
    (hlen : ∀ a b, enc₂ b = F (enc₁ a) → (out₂ (f₂ b)).length ≤ B.eval (enc₁ a).length)
    (hE : ∀ a b, enc₂ b = F (enc₁ a) →
      ((enc₁ a).map Sum.inl ++ (out₂ (f₂ b)).map Sum.inr : List (Γ₁ ⊕ Γ₂')) ∈ E)
    (hback : ∀ a b, enc₂ b = F (enc₁ a) →
      Post ((enc₁ a).map Sum.inl ++ (out₂ (f₂ b)).map Sum.inr) = out₁ (f₁ a)) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  classical
  have : Fintype Γ₁ := Fintype.ofFinite Γ₁
  have : Fintype Γ₂ := Fintype.ofFinite Γ₂
  have : Fintype Γ₂' := Fintype.ofFinite Γ₂'
  -- the machine that writes its input followed by the query
  have hG : PolyFunOn D fun w : List Γ₁ =>
      (w.map Sum.inl ++ (F w).map Sum.inr : List (Γ₁ ⊕ Γ₂)) :=
    ((polyFun_map Sum.inl).polyFunOn D).append ((polyFun_map Sum.inr).comp_polyFunOn hF)
  obtain ⟨L, hL⟩ := hF.length_le
  obtain ⟨M, p, hM⟩ := hG
  obtain ⟨N, p', hN⟩ := hPost
  refine ⟨queryPostMachine M N, .inr (.inl (.inl KeepStack.query)),
    .inr (.inl (.inl KeepStack.answer)), .inr (.inl (.inl KeepLabel.ask)),
    .inr (.inl (.inl KeepLabel.fetch)), M.inputAlphabet, N.outputAlphabet,
    Equiv.refl Γ₂, Equiv.refl Γ₂',
    p + Polynomial.C 6 * Polynomial.X + Polynomial.C 4 * L + Polynomial.C 4 * B +
      p'.comp (Polynomial.X + B) + Polynomial.C 10,
    ⟨fun h => KeepStack.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))),
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => KeepLabel.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))⟩, inferInstance, ?_⟩
  intro O hO a
  obtain ⟨b₀, hb₀⟩ := hinst a
  obtain ⟨b, hb, hOb⟩ := hO b₀
  have hbF : enc₂ b = F (enc₁ a) := hb.trans hb₀
  obtain ⟨n₁, hn₁, r₁⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hM (enc₁ a) (hD a))
  obtain ⟨n₂, hn₂, r₂⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hN _ (hE a b hbF))
  rw [hback a b hbF] at r₂
  have hu : (fun y : List Γ₂ => (O (y.map (Equiv.refl Γ₂))).map
      (List.map (Equiv.refl Γ₂').symm)) (F (enc₁ a)) = some (out₂ (f₂ b)) := by
    simpa [← hb₀] using hOb
  have run := queryPostMachine_stepsTo M N (fun y : List Γ₂ =>
    (O (y.map (Equiv.refl Γ₂))).map (List.map (Equiv.refl Γ₂').symm)) r₁ hu r₂
  refine nonempty_evalsToInTime_iff.2 ⟨n₁ + 6 * (enc₁ a).length + 4 * (F (enc₁ a)).length +
    4 * (out₂ (f₂ b)).length + n₂ + 10, ?_, run⟩
  have h₁ : (F (enc₁ a)).length ≤ L.eval (enc₁ a).length := hL _ (hD a)
  have h₂ : (out₂ (f₂ b)).length ≤ B.eval (enc₁ a).length := hlen a b hbF
  have h₃ : p'.eval ((enc₁ a).length + (out₂ (f₂ b)).length) ≤
      (p'.comp (Polynomial.X + B)).eval (enc₁ a).length :=
    Polynomial.eval_le_eval_comp_nat p' (Polynomial.X + B) (by
      rw [Polynomial.eval_add, Polynomial.eval_X]
      omega)
  have h₄ : ((enc₁ a).map Sum.inl ++ (out₂ (f₂ b)).map Sum.inr : List (Γ₁ ⊕ Γ₂')).length =
      (enc₁ a).length + (out₂ (f₂ b)).length := by
    simp only [List.length_append, List.length_map]
  rw [h₄] at hn₂
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end Complexity
