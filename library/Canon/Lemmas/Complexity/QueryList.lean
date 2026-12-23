import Canon.Lemmas.Complexity.QueryPost

/-!
# A reduction that asks a list of queries and computes with the answers and the instance

The oracle machine of `Canon.Lemmas.Complexity.QueryPost` asks one query. Here the first machine
writes a list of queries, a separator before each of them; the oracle is asked each query in
turn, while the instance is kept; and a second machine computes on the instance followed by the
list of the answers, a separator before each of them.

## Main declarations

* `Complexity.keepListMachine`: the oracle machine that, on a word `x` followed by the queries
  `q₁, …, qₘ`, asks the oracle each `qᵢ` and outputs `x` followed by the answers;
  `Complexity.keepListMachine_stepsTo` is its run, of length linear in the lengths of `x`, of
  the queries and of the answers.
* `Complexity.queryListPostMachine`, `Complexity.queryListPostMachine_stepsTo`: a first machine,
  the queries of `keepListMachine`, and a second machine on the kept word and the answers.
* `Complexity.polyTimeTuringReducible_of_queryList_post`: the Turing reduction.
-/

namespace Complexity

open Turing StateTransition

/-- The seven stacks of `keepListMachine`. -/
inductive KeepListStack
  | input | output | query | answer | keep | spareQuery | spareAnswer
  deriving DecidableEq

instance : Fintype KeepListStack :=
  ⟨{.input, .output, .query, .answer, .keep, .spareQuery, .spareAnswer},
    fun k => by cases k <;> simp⟩

/-- The six labels of `keepListMachine`. -/
inductive KeepListLabel
  | unload | reload | ask | fetch | write | restore
  deriving DecidableEq

instance : Fintype KeepListLabel :=
  ⟨{.unload, .reload, .ask, .fetch, .write, .restore}, fun l => by cases l <;> simp⟩

/-- The alphabets of the stacks of `keepListMachine`: kept letters `Γ`, query letters `Δ`,
answer letters `Γ'`, and `none` for the separator that stands before each query and before each
answer; the input holds kept letters, query letters and separators, the output kept letters,
answer letters and separators. -/
def keepListAlphabet (Γ Δ Γ' : Type) : KeepListStack → Type
  | .input => Γ ⊕ Option Δ
  | .output => Γ ⊕ Option Γ'
  | .query => Δ
  | .answer => Γ'
  | .keep => Γ
  | .spareQuery => Option Δ
  | .spareAnswer => Γ'

variable (Γ Δ Γ' : Type) [Fintype Γ] [Fintype Δ] [Fintype Γ']

/-- The machine that reads a word of kept letters, query letters and separators, stores the kept
letters, asks the oracle each of the words of query letters that follow a separator, the last
one first, and outputs the kept letters followed by the answers, a separator before each. Its
register holds the letter that is being moved. -/
noncomputable def keepListMachine : FinTM2 where
  K := KeepListStack
  k₀ := .input
  k₁ := .output
  Γ := keepListAlphabet Γ Δ Γ'
  Λ := KeepListLabel
  main := .unload
  σ := Option Γ × Option (Option Δ) × Option Γ'
  initialState := (none, none, none)
  Γk₀Fin := (inferInstance : Fintype (Γ ⊕ Option Δ))
  m := fun l => match l with
    | .unload => TM2.Stmt.pop KeepListStack.input
        (fun _ o => (o.bind Sum.getLeft?, o.bind Sum.getRight?, none))
        (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep (fun v => v.1)
          (TM2.Stmt.goto fun _ => KeepListLabel.unload)
          (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareQuery
            (fun v => v.2.1)
            (TM2.Stmt.goto fun _ => KeepListLabel.unload)
            (TM2.Stmt.goto fun _ => KeepListLabel.reload)
            (Finset.univ : Finset (Option Δ)).toList)
          (Finset.univ : Finset Γ).toList)
    | .reload => TM2.Stmt.pop KeepListStack.spareQuery (fun _ o => (none, o, none))
        (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
          (fun v => v.2.1.join)
          (TM2.Stmt.goto fun _ => KeepListLabel.reload)
          (TM2.Stmt.branch (fun v => v.2.1.isSome)
            (TM2.Stmt.goto fun _ => KeepListLabel.ask)
            (TM2.Stmt.goto fun _ => KeepListLabel.restore))
          (Finset.univ : Finset Δ).toList)
    | .ask => TM2.Stmt.goto fun _ => KeepListLabel.fetch
    | .fetch => TM2.Stmt.pop KeepListStack.answer (fun _ o => (none, none, o))
        (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareAnswer
          (fun v => v.2.2)
          (TM2.Stmt.goto fun _ => KeepListLabel.fetch)
          (TM2.Stmt.goto fun _ => KeepListLabel.write)
          (Finset.univ : Finset Γ').toList)
    | .write => TM2.Stmt.pop KeepListStack.spareAnswer (fun _ o => (none, none, o))
        (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
          (fun v => v.2.2.map fun g => Sum.inr (some g))
          (TM2.Stmt.goto fun _ => KeepListLabel.write)
          (TM2.Stmt.push KeepListStack.output (fun _ => (Sum.inr none : Γ ⊕ Option Γ'))
            (TM2.Stmt.goto fun _ => KeepListLabel.reload))
          (Finset.univ : Finset (Γ ⊕ Option Γ')).toList)
    | .restore => TM2.Stmt.pop KeepListStack.keep (fun _ o => (o, none, none))
        (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
          (fun v => v.1.map Sum.inl)
          (TM2.Stmt.goto fun _ => KeepListLabel.restore)
          TM2.Stmt.halt
          (Finset.univ : Finset (Γ ⊕ Option Γ')).toList)

variable {Γ Δ Γ'}

/-- The stacks of `keepListMachine` with the given contents. -/
def keepListStacks (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ)
    (a : List Γ') (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    ∀ k : KeepListStack, List (keepListAlphabet Γ Δ Γ' k)
  | .input => i
  | .output => o
  | .query => q
  | .answer => a
  | .keep => x
  | .spareQuery => sq
  | .spareAnswer => sa

/-- The configuration of `keepListMachine` at the label `l` with register `v` and the given
stacks. -/
def keepListCfg (l : Option KeepListLabel) (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') : (keepListMachine Γ Δ Γ').Cfg :=
  ⟨l, v, keepListStacks i o q a x sq sa⟩

/-- The initial configuration of `keepListMachine`, stack by stack. -/
theorem keepListMachine_initList (w : List (Γ ⊕ Option Δ)) :
    initList (keepListMachine Γ Δ Γ') w =
      keepListCfg (some .unload) (none, none, none) w [] [] [] [] [] [] := by
  unfold initList keepListCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `keepListMachine`, stack by stack. -/
theorem keepListMachine_haltList (u : List (Γ ⊕ Option Γ')) :
    haltList (keepListMachine Γ Δ Γ') u =
      keepListCfg none (none, none, none) [] u [] [] [] [] [] := by
  unfold haltList keepListCfg
  congr 1
  funext k
  cases k <;> rfl

variable (O : List Δ → Option (List Γ'))

/-- The step function of `keepListMachine` run with the oracle `O`. -/
noncomputable def keepListStep :
    (keepListMachine Γ Δ Γ').Cfg → Option (keepListMachine Γ Δ Γ').Cfg :=
  oracleStep (keepListMachine Γ Δ Γ') KeepListStack.query KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O

/-- Unloading: a kept letter of the input is moved to the keep stack. -/
theorem keepListStep_unload_inl (v : Option Γ × Option (Option Δ) × Option Γ') (g : Γ)
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .unload) v (Sum.inl g :: i) o q a x sq sa) =
      some (keepListCfg (some .unload) (some g, none, none) i o q a (g :: x) sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.unload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ _) (some g, none, none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ (s := (some g, none, none))
    (γ := g) rfl (Finset.mem_toList.2 (Finset.mem_univ g)) _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading: a query letter or a separator of the input is moved to the spare query stack. -/
theorem keepListStep_unload_inr (v : Option Γ × Option (Option Δ) × Option Γ') (d : Option Δ)
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .unload) v (Sum.inr d :: i) o q a x sq sa) =
      some (keepListCfg (some .unload) (none, some d, none) i o q a x (d :: sq) sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.unload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ _) (none, some d, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ _
    (s := (none, some d, none)) rfl _).trans ?_
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareQuery
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1) _ _ (s := (none, some d, none))
    (γ := d) rfl (Finset.mem_toList.2 (Finset.mem_univ d)) _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Unloading ends when the input is exhausted. -/
theorem keepListStep_unload_nil (v : Option Γ × Option (Option Δ) × Option Γ')
    (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ') (x : List Γ) (sq : List (Option Δ))
    (sa : List Γ') :
    keepListStep O (keepListCfg (some .unload) v [] o q a x sq sa) =
      some (keepListCfg (some .reload) (none, none, none) [] o q a x sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.unload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.keep
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareQuery
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading: a letter of the spare query stack is moved to the query stack. -/
theorem keepListStep_reload_some (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (d : Δ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .reload) v i o q a x (some d :: sq) sa) =
      some (keepListCfg (some .reload) (none, some (some d), none) i o (d :: q) a x sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.reload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _ _)
    (none, some (some d), none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _
    (s := (none, some (some d), none)) (γ := d) rfl (Finset.mem_toList.2 (Finset.mem_univ d))
    _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading ends at a separator: a query is ready. -/
theorem keepListStep_reload_none (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .reload) v i o q a x (none :: sq) sa) =
      some (keepListCfg (some .ask) (none, some none, none) i o q a x sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.reload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _ _)
    (none, some none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _ _
    (s := (none, some none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Reloading ends when the spare query stack is exhausted: every query has been asked. -/
theorem keepListStep_reload_nil (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sa : List Γ') :
    keepListStep O (keepListCfg (some .reload) v i o q a x [] sa) =
      some (keepListCfg (some .restore) (none, none, none) i o q a x [] sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.reload) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _ _)
    (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.query
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.1.join) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A query: the oracle's answer to the word on the query stack replaces the answer stack, and
the query stack is emptied. -/
theorem keepListStep_ask (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') {u : List Γ'} (hu : O q = some u) :
    keepListStep O (keepListCfg (some .ask) v i o q a x sq sa) =
      some (keepListCfg (some .fetch) v i o [] u x sq sa) := by
  refine (oracleStep_of_answered (keepListMachine Γ Δ Γ') KeepListStack.query KeepListStack.answer
    KeepListLabel.ask KeepListLabel.fetch O v _ (u := u) hu).trans (congrArg some ?_)
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching: a letter of the answer is moved to the spare answer stack. -/
theorem keepListStep_fetch_cons (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (g : Γ') (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .fetch) v i o q (g :: a) x sq sa) =
      some (keepListCfg (some .fetch) (none, none, some g) i o q a x sq (g :: sa)) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.fetch) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ')
    KeepListStack.spareAnswer (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2) _ _ _)
    (none, none, some g) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareAnswer
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2) _ _ (s := (none, none, some g))
    (γ := g) rfl (Finset.mem_toList.2 (Finset.mem_univ g)) _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fetching ends when the answer stack is exhausted. -/
theorem keepListStep_fetch_nil (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (x : List Γ)
    (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .fetch) v i o q [] x sq sa) =
      some (keepListCfg (some .write) (none, none, none) i o q [] x sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.fetch) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ')
    KeepListStack.spareAnswer (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2) _ _ _)
    (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.spareAnswer
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing: a letter of the spare answer stack is moved to the output. -/
theorem keepListStep_write_cons (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (g : Γ') (sa : List Γ') :
    keepListStep O (keepListCfg (some .write) v i o q a x sq (g :: sa)) =
      some (keepListCfg (some .write) (none, none, some g) i (Sum.inr (some g) :: o) q a x sq
        sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.write) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2.map fun g => Sum.inr (some g))
    _ _ _) (none, none, some g) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2.map fun g => Sum.inr (some g))
    _ _ (s := (none, none, some g)) (γ := Sum.inr (some g)) rfl
    (Finset.mem_toList.2 (Finset.mem_univ (Sum.inr (some g) : Γ ⊕ Option Γ'))) _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Writing ends when the spare answer stack is exhausted: the separator is put before the
answer, and the next query is reloaded. -/
theorem keepListStep_write_nil (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) :
    keepListStep O (keepListCfg (some .write) v i o q a x sq []) =
      some (keepListCfg (some .reload) (none, none, none) i (Sum.inr none :: o) q a x sq
        []) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.write) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2.map fun g => Sum.inr (some g))
    _ _ _) (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.2.2.map fun g => Sum.inr (some g))
    _ _ _ (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Restoring: a letter of the keep stack is moved to the output. -/
theorem keepListStep_restore_cons (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ') (g : Γ)
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .restore) v i o q a (g :: x) sq sa) =
      some (keepListCfg (some .restore) (some g, none, none) i (Sum.inl g :: o) q a x sq
        sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.restore) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1.map Sum.inl) _ _ _)
    (some g, none, none) _ = _
  refine (TM2.stepAux_pushCases_some (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1.map Sum.inl) _ _
    (s := (some g, none, none)) (γ := Sum.inl g) rfl
    (Finset.mem_toList.2 (Finset.mem_univ (Sum.inl g : Γ ⊕ Option Γ'))) _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Restoring ends when the keep stack is exhausted: the machine halts. -/
theorem keepListStep_restore_nil (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (sq : List (Option Δ)) (sa : List Γ') :
    keepListStep O (keepListCfg (some .restore) v i o q a [] sq sa) =
      some (keepListCfg none (none, none, none) i o q a [] sq sa) := by
  refine (oracleStep_of_ne (keepListMachine Γ Δ Γ') KeepListStack.query
    KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O
    (l := KeepListLabel.restore) nofun v _).trans
    (congrArg some ?_)
  change TM2.stepAux (TM2.Stmt.pushCases (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1.map Sum.inl) _ _ _)
    (none, none, none) _ = _
  refine (TM2.stepAux_pushCases_none (Γ := keepListAlphabet Γ Δ Γ') KeepListStack.output
    (fun v : Option Γ × Option (Option Δ) × Option Γ' => v.1.map Sum.inl) _ _ _
    (s := (none, none, none)) rfl _).trans ?_
  change (⟨_, _, _⟩ : (keepListMachine Γ Δ Γ').Cfg) = ⟨_, _, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- The unloading loop moves the kept letters of the input, mirrored, to the keep stack, and
its query letters and separators, mirrored, to the spare query stack. -/
theorem keepListMachine_stepsTo_unload (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    StepsTo (keepListStep O) (i.length + 1) (keepListCfg (some .unload) v i o q a x sq sa)
      (keepListCfg (some .reload) (none, none, none) [] o q a
        ((i.filterMap Sum.getLeft?).reverse ++ x) ((i.filterMap Sum.getRight?).reverse ++ sq)
        sa) := by
  induction i generalizing v x sq with
  | nil => exact StepsTo.single (keepListStep_unload_nil O v o q a x sq sa)
  | cons c i ih =>
    rcases c with g | d
    · have h := StepsTo.head (keepListStep_unload_inl O v g i o q a x sq sa)
        (ih (some g, none, none) (g :: x) sq)
      simpa [List.filterMap_cons] using h
    · have h := StepsTo.head (keepListStep_unload_inr O v d i o q a x sq sa)
        (ih (none, some d, none) x (d :: sq))
      simpa [List.filterMap_cons] using h

/-- The reloading loop moves the letters above the first separator of the spare query stack,
mirrored, to the query stack, and removes the separator. -/
theorem keepListMachine_stepsTo_reload (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (w : List Δ) (sq : List (Option Δ)) (sa : List Γ') :
    StepsTo (keepListStep O) (w.length + 1)
      (keepListCfg (some .reload) v i o q a x (w.map some ++ none :: sq) sa)
      (keepListCfg (some .ask) (none, some none, none) i o (w.reverse ++ q) a x sq sa) := by
  induction w generalizing v q with
  | nil => exact StepsTo.single (keepListStep_reload_none O v i o q a x sq sa)
  | cons d w ih =>
    have h := StepsTo.head (keepListStep_reload_some O v i o q a x d (w.map some ++ none :: sq)
      sa) (ih (none, some (some d), none) (d :: q))
    simpa using h

/-- The fetching loop moves the answer, mirrored, to the spare answer stack. -/
theorem keepListMachine_stepsTo_fetch (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    StepsTo (keepListStep O) (a.length + 1) (keepListCfg (some .fetch) v i o q a x sq sa)
      (keepListCfg (some .write) (none, none, none) i o q [] x sq (a.reverse ++ sa)) := by
  induction a generalizing v sa with
  | nil => exact StepsTo.single (keepListStep_fetch_nil O v i o q x sq sa)
  | cons g a ih =>
    have h := StepsTo.head (keepListStep_fetch_cons O v i o q g a x sq sa)
      (ih (none, none, some g) (g :: sa))
    simpa using h

/-- The writing loop moves the spare answer stack, mirrored, to the output, and puts a separator
before it. -/
theorem keepListMachine_stepsTo_write (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    StepsTo (keepListStep O) (sa.length + 1) (keepListCfg (some .write) v i o q a x sq sa)
      (keepListCfg (some .reload) (none, none, none) i
        (Sum.inr none :: ((sa.map fun g => Sum.inr (some g)).reverse ++ o)) q a x sq []) := by
  induction sa generalizing v o with
  | nil => exact StepsTo.single (keepListStep_write_nil O v i o q a x sq)
  | cons g sa ih =>
    have h := StepsTo.head (keepListStep_write_cons O v i o q a x sq g sa)
      (ih (none, none, some g) (Sum.inr (some g) :: o))
    simpa using h

/-- The restoring loop moves the keep stack, mirrored, to the output, and halts. -/
theorem keepListMachine_stepsTo_restore (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (q : List Δ) (a : List Γ')
    (x : List Γ) (sq : List (Option Δ)) (sa : List Γ') :
    StepsTo (keepListStep O) (x.length + 1) (keepListCfg (some .restore) v i o q a x sq sa)
      (keepListCfg none (none, none, none) i ((x.map Sum.inl).reverse ++ o) q a [] sq sa) := by
  induction x generalizing v o with
  | nil => exact StepsTo.single (keepListStep_restore_nil O v i o q a sq sa)
  | cons g x ih =>
    have h := StepsTo.head (keepListStep_restore_cons O v i o q a g x sq sa)
      (ih (some g, none, none) (Sum.inl g :: o))
    simpa using h

/-- One query: the mirror image of the query `w` above a separator on the spare query stack is
asked, and its answer `u`, after a separator, is put on the output. -/
theorem keepListMachine_stepsTo_query (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (x : List Γ) (w : List Δ)
    (sq : List (Option Δ)) {u : List Γ'} (hu : O w = some u) :
    StepsTo (keepListStep O) (w.length + 2 * u.length + 4)
      (keepListCfg (some .reload) v i o [] [] x (w.reverse.map some ++ none :: sq) [])
      (keepListCfg (some .reload) (none, none, none) i
        ((none :: u.map some).map Sum.inr ++ o) [] [] x sq []) := by
  have h₁ := keepListMachine_stepsTo_reload O v i o [] [] x w.reverse sq []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₁
  have h₂ := StepsTo.single (keepListStep_ask O (none, some none, none) i o w [] x sq []
    (u := u) hu)
  have h₃ := keepListMachine_stepsTo_fetch O (none, some none, none) i o [] u x sq []
  rw [List.append_nil] at h₃
  have h₄ := keepListMachine_stepsTo_write O (none, none, none) i o [] [] x sq u.reverse
  rw [List.length_reverse, ← List.map_reverse, List.reverse_reverse] at h₄
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  have e : w.length + 1 + 1 + (u.length + 1) + (u.length + 1) = w.length + 2 * u.length + 4 := by
    omega
  rw [e] at h
  simpa [Function.comp_def] using h

/-- The loop of the queries: the queries `qs`, each mirrored and above a separator on the spare
query stack, are asked from the top, and their answers `us` are put on the output, the first
answer deepest, a separator before each; then the spare query stack is empty and the kept word
is restored. -/
theorem keepListMachine_stepsTo_queries (v : Option Γ × Option (Option Δ) × Option Γ')
    (i : List (Γ ⊕ Option Δ)) (o : List (Γ ⊕ Option Γ')) (x : List Γ) {qs : List (List Δ)}
    {us : List (List Γ')} (h : List.Forall₂ (fun q u => O q = some u) qs us) :
    StepsTo (keepListStep O)
      ((qs.flatMap fun q => q.reverse.map some ++ [none]).length +
        2 * (us.reverse.flatMap fun u => none :: u.map some).length + qs.length + 1)
      (keepListCfg (some .reload) v i o [] [] x
        (qs.flatMap fun q => q.reverse.map some ++ [none]) [])
      (keepListCfg (some .restore) (none, none, none) i
        ((us.reverse.flatMap fun u => none :: u.map some).map Sum.inr ++ o) [] [] x [] []) := by
  induction h generalizing v o with
  | nil => exact StepsTo.single (keepListStep_reload_nil O v i o [] [] x [])
  | @cons q u qs us hu _ ih =>
    have h₁ := keepListMachine_stepsTo_query O v i o x q
      (qs.flatMap fun q => q.reverse.map some ++ [none]) hu
    have h₂ := ih (none, none, none) ((none :: u.map some).map Sum.inr ++ o)
    have h := h₁.trans h₂
    have e : q.length + 2 * u.length + 4 +
        ((qs.flatMap fun q => q.reverse.map some ++ [none]).length +
          2 * (us.reverse.flatMap fun u => none :: u.map some).length + qs.length + 1) =
        ((q :: qs).flatMap fun q => q.reverse.map some ++ [none]).length +
          2 * ((u :: us).reverse.flatMap fun u => none :: u.map some).length +
          (q :: qs).length + 1 := by
      simp only [List.flatMap_cons, List.reverse_cons, List.flatMap_append, List.flatMap_nil,
        List.length_append, List.length_cons, List.length_map, List.length_reverse,
        List.length_nil, List.append_nil]
      omega
    rw [e] at h
    simpa [List.flatMap_cons, List.flatMap_append] using h

/-- The run of `keepListMachine`: on the word `x` of kept letters followed by the queries `qs`,
a separator before each, with an oracle that answers the queries by the words `us`, the machine
halts with `x` followed by the answers, a separator before each, as its output; the number of
steps is linear in the lengths of the input and of the output. -/
theorem keepListMachine_stepsTo (x : List Γ) {qs : List (List Δ)} {us : List (List Γ')}
    (h : List.Forall₂ (fun q u => O q = some u) qs us) :
    StepsTo
      (oracleStep (keepListMachine Γ Δ Γ') KeepListStack.query KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch
        O)
      (2 * x.length + 2 * (qs.flatMap fun q => none :: q.map some).length +
        2 * (us.flatMap fun u => none :: u.map some).length + qs.length + 3)
      (initList (keepListMachine Γ Δ Γ')
        (x.map Sum.inl ++ (qs.flatMap fun q => none :: q.map some).map Sum.inr :
          List (Γ ⊕ Option Δ)))
      (haltList (keepListMachine Γ Δ Γ')
        (x.map Sum.inl ++ (us.flatMap fun u => none :: u.map some).map Sum.inr :
          List (Γ ⊕ Option Γ'))) := by
  rw [keepListMachine_initList, keepListMachine_haltList]
  -- the spare query stack after the unloading
  have erev : (qs.flatMap fun q : List Δ => none :: q.map some).reverse =
      qs.reverse.flatMap fun q => q.reverse.map some ++ [none] := by
    rw [List.reverse_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    simp [List.map_reverse]
  have e₁ : (x.map (Sum.inl : Γ → Γ ⊕ Option Δ) ++
      (qs.flatMap fun q : List Δ => none :: q.map some).map Sum.inr).filterMap
      Sum.getLeft? = x := by
    rw [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
      List.append_nil]
  have e₂ : (x.map (Sum.inl : Γ → Γ ⊕ Option Δ) ++
      (qs.flatMap fun q : List Δ => none :: q.map some).map Sum.inr).filterMap
      Sum.getRight? = qs.flatMap fun q : List Δ => none :: q.map some := by
    rw [List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
      List.nil_append]
  have h₁ := keepListMachine_stepsTo_unload O (none, none, none)
    (x.map (Sum.inl : Γ → Γ ⊕ Option Δ) ++
      (qs.flatMap fun q : List Δ => none :: q.map some).map Sum.inr) [] [] [] [] [] []
  rw [e₁, e₂, List.append_nil, List.append_nil, erev] at h₁
  have h₂ := keepListMachine_stepsTo_queries O (none, none, none) [] [] x.reverse
    (List.rel_reverse h)
  rw [List.reverse_reverse, List.append_nil] at h₂
  have h₃ := keepListMachine_stepsTo_restore O (none, none, none) []
    ((us.flatMap fun u : List Γ' => none :: u.map some).map Sum.inr) [] [] x.reverse [] []
  rw [← List.map_reverse, List.reverse_reverse] at h₃
  have h := (h₁.trans h₂).trans h₃
  have e : (x.map (Sum.inl : Γ → Γ ⊕ Option Δ) ++
        (qs.flatMap fun q : List Δ => none :: q.map some).map Sum.inr).length + 1 +
      ((qs.reverse.flatMap fun q : List Δ => q.reverse.map some ++ [none]).length +
        2 * (us.flatMap fun u : List Γ' => none :: u.map some).length +
        qs.reverse.length + 1) + (x.reverse.length + 1) =
      2 * x.length + 2 * (qs.flatMap fun q : List Δ => none :: q.map some).length +
        2 * (us.flatMap fun u : List Γ' => none :: u.map some).length + qs.length + 3 := by
    rw [← erev]
    simp only [List.length_append, List.length_map, List.length_reverse]
    omega
  rw [e] at h
  exact h

section QueryListPost

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Γ₂']

/-- The oracle machine of a reduction that asks a list of queries: it runs `M`, which writes the
input followed by the queries, asks the oracle each query while it keeps the input, and runs `N`
on the input followed by the answers. -/
noncomputable def queryListPostMachine (M : TM2ComputableAux Γ₁ (Γ₁ ⊕ Option Γ₂))
    (N : TM2ComputableAux (Γ₁ ⊕ Option Γ₂') Γ₁') : FinTM2 :=
  FinTM2.seqMachine
    (FinTM2.seqMachine M.tm (keepListMachine Γ₁ Γ₂ Γ₂') fun γ => M.outputAlphabet γ) N.tm
    fun c : Γ₁ ⊕ Option Γ₂' => N.inputAlphabet.invFun c

/-- The run of `queryListPostMachine M N`: if `M` outputs `x` followed by the word `J` of the
queries `qs` on `x` after `n₁` steps, the oracle answers the queries by the words `us`, written
together as the word `J'`, and `N` outputs `z` on `x` followed by `J'` after `n₂` steps, then
the machine, started on `x` with this oracle, halts with output `z` after
`n₁ + 6 * |x| + 4 * |J| + 4 * |J'| + |qs| + n₂ + 7` steps. -/
theorem queryListPostMachine_stepsTo (M : TM2ComputableAux Γ₁ (Γ₁ ⊕ Option Γ₂))
    (N : TM2ComputableAux (Γ₁ ⊕ Option Γ₂') Γ₁') (O : List Γ₂ → Option (List Γ₂'))
    {x : List Γ₁} {qs : List (List Γ₂)} {us : List (List Γ₂')} {z : List Γ₁'} {n₁ n₂ : ℕ}
    (h₁ : StepsTo M.tm.step n₁ (initList M.tm (x.map M.inputAlphabet.invFun))
      (haltList M.tm ((x.map Sum.inl ++ (qs.flatMap fun q : List Γ₂ =>
        none :: q.map some).map Sum.inr).map M.outputAlphabet.invFun)))
    (hu : List.Forall₂ (fun q u => O q = some u) qs us)
    (h₂ : StepsTo N.tm.step n₂
      (initList N.tm ((x.map Sum.inl ++ (us.flatMap fun u : List Γ₂' =>
        none :: u.map some).map Sum.inr).map N.inputAlphabet.invFun))
      (haltList N.tm (z.map N.outputAlphabet.invFun))) :
    StepsTo (oracleStep (queryListPostMachine M N) (.inr (.inl (.inl KeepListStack.query)))
        (.inr (.inl (.inl KeepListStack.answer))) (.inr (.inl (.inl KeepListLabel.ask)))
        (.inr (.inl (.inl KeepListLabel.fetch))) O)
      (n₁ + 6 * x.length + 4 * (qs.flatMap fun q => none :: q.map some).length +
        4 * (us.flatMap fun u => none :: u.map some).length + qs.length + n₂ + 7)
      (initList (queryListPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (queryListPostMachine M N) (z.map N.outputAlphabet.invFun)) := by
  -- the word that `M` writes, read by the machine that asks
  have e : ((x.map Sum.inl ++ (qs.flatMap fun q : List Γ₂ => none :: q.map some).map Sum.inr :
      List (Γ₁ ⊕ Option Γ₂)).map M.outputAlphabet.invFun).map (fun γ => M.outputAlphabet γ) =
      (x.map Sum.inl ++ (qs.flatMap fun q : List Γ₂ => none :: q.map some).map Sum.inr :
        List (Γ₁ ⊕ Option Γ₂)) := by
    rw [List.map_map]
    refine (List.map_congr_left fun b _ => ?_).trans (List.map_id _)
    exact M.outputAlphabet.right_inv b
  have hk := keepListMachine_stepsTo O x hu
  rw [← e] at hk
  -- the first two machines
  have hi := FinTM2.seqMachine_oracle_stepsTo M.tm (keepListMachine Γ₁ Γ₂ Γ₂')
    (fun γ => M.outputAlphabet γ) KeepListStack.query KeepListStack.answer KeepListLabel.ask KeepListLabel.fetch O h₁ hk
  -- followed by the third
  have h : StepsTo (oracleStep (queryListPostMachine M N)
        (.inr (.inl (.inl KeepListStack.query))) (.inr (.inl (.inl KeepListStack.answer)))
        (.inr (.inl (.inl KeepListLabel.ask)))
        (.inr (.inl (.inl KeepListLabel.fetch))) O)
      (n₁ + (x.length + (qs.flatMap fun q : List Γ₂ => none :: q.map some).length + 1) +
        (x.length + (qs.flatMap fun q : List Γ₂ => none :: q.map some).length + 1) +
        (2 * x.length + 2 * (qs.flatMap fun q : List Γ₂ => none :: q.map some).length +
          2 * (us.flatMap fun u : List Γ₂' => none :: u.map some).length + qs.length + 3) +
        ((x.map Sum.inl ++ (us.flatMap fun u : List Γ₂' => none :: u.map some).map Sum.inr :
          List (Γ₁ ⊕ Option Γ₂')).length + 1) +
        ((x.map Sum.inl ++ (us.flatMap fun u : List Γ₂' => none :: u.map some).map Sum.inr :
          List (Γ₁ ⊕ Option Γ₂')).length + 1) + n₂)
      (initList (queryListPostMachine M N) (x.map M.inputAlphabet.invFun))
      (haltList (queryListPostMachine M N) (z.map N.outputAlphabet.invFun)) := by
    have h := FinTM2.seqMachine_oracle_first_stepsTo
      (FinTM2.seqMachine M.tm (keepListMachine Γ₁ Γ₂ Γ₂') fun γ => M.outputAlphabet γ) N.tm
      (fun c : Γ₁ ⊕ Option Γ₂' => N.inputAlphabet.invFun c) (.inl KeepListStack.query)
      (.inl KeepListStack.answer)
      (.inl KeepListLabel.ask) (.inl KeepListLabel.fetch) O hi h₂
    simp only [List.length_append, List.length_map] at h
    exact h
  have en : n₁ + (x.length + (qs.flatMap fun q : List Γ₂ => none :: q.map some).length + 1) +
      (x.length + (qs.flatMap fun q : List Γ₂ => none :: q.map some).length + 1) +
      (2 * x.length + 2 * (qs.flatMap fun q : List Γ₂ => none :: q.map some).length +
        2 * (us.flatMap fun u : List Γ₂' => none :: u.map some).length + qs.length + 3) +
      ((x.map Sum.inl ++ (us.flatMap fun u : List Γ₂' => none :: u.map some).map Sum.inr :
        List (Γ₁ ⊕ Option Γ₂')).length + 1) +
      ((x.map Sum.inl ++ (us.flatMap fun u : List Γ₂' => none :: u.map some).map Sum.inr :
        List (Γ₁ ⊕ Option Γ₂')).length + 1) + n₂ =
      n₁ + 6 * x.length + 4 * (qs.flatMap fun q : List Γ₂ => none :: q.map some).length +
        4 * (us.flatMap fun u : List Γ₂' => none :: u.map some).length + qs.length + n₂ +
        7 := by
    simp only [List.length_append, List.length_map]
    omega
  rw [en] at h
  exact h

end QueryListPost

/-- **A reduction that asks a list of queries and computes with the instance and the answers.**
Let `Q` send the code of every instance `a` of the first problem to a list of codes of instances
of the second problem, and let the word that writes this list, a separator `none` before each
code, be computed in polynomial time on a set `D` of words that contains the code of every
instance. Let `Post` be computed in polynomial time on a set `E` of words. For every list `l` of
instances with the codes `Q (enc₁ a)`, let the words of their values have length at most `B` of
the length of the code of `a`, let the code of `a` followed by these words, a separator before
each (the code and the words with the marks `Sum.inl` and `Sum.inr`), lie in `E`, and let `Post`
send it to the word of the value of `a`. Then the first problem is polynomial-time Turing
reducible to the second: the oracle machine writes the queries, asks the oracle each of them in
turn while it keeps its input, and computes `Post` of the input and the answers. -/
theorem polyTimeTuringReducible_of_queryList_post {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Finite Γ₁]
    [Finite Γ₂] [Finite Γ₂'] {enc₁ : α₁ → List Γ₁} {out₁ : β₁ → List Γ₁'} {f₁ : α₁ → β₁}
    {enc₂ : α₂ → List Γ₂} {out₂ : β₂ → List Γ₂'} {f₂ : α₂ → β₂} {D : Set (List Γ₁)}
    {E : Set (List (Γ₁ ⊕ Option Γ₂'))} {Q : List Γ₁ → List (List Γ₂)}
    {Post : List (Γ₁ ⊕ Option Γ₂') → List Γ₁'}
    (hQ : PolyFunOn D fun w => (Q w).flatMap fun q => none :: q.map some)
    (hPost : PolyFunOn E Post) (B : Polynomial ℕ) (hD : ∀ a, enc₁ a ∈ D)
    (hinst : ∀ a, ∀ q ∈ Q (enc₁ a), ∃ b, enc₂ b = q)
    (hlen : ∀ a b, enc₂ b ∈ Q (enc₁ a) → (out₂ (f₂ b)).length ≤ B.eval (enc₁ a).length)
    (hE : ∀ a (l : List α₂), l.map enc₂ = Q (enc₁ a) →
      ((enc₁ a).map Sum.inl ++ (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).map Sum.inr :
        List (Γ₁ ⊕ Option Γ₂')) ∈ E)
    (hback : ∀ a (l : List α₂), l.map enc₂ = Q (enc₁ a) →
      Post ((enc₁ a).map Sum.inl ++
        (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).map Sum.inr) = out₁ (f₁ a)) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  classical
  have : Fintype Γ₁ := Fintype.ofFinite Γ₁
  have : Fintype Γ₂ := Fintype.ofFinite Γ₂
  have : Fintype Γ₂' := Fintype.ofFinite Γ₂'
  -- the machine that writes its input followed by the queries
  have hG : PolyFunOn D fun w : List Γ₁ => (w.map Sum.inl ++
      ((Q w).flatMap fun q => none :: q.map some).map Sum.inr : List (Γ₁ ⊕ Option Γ₂)) :=
    ((polyFun_map Sum.inl).polyFunOn D).append ((polyFun_map Sum.inr).comp_polyFunOn hQ)
  obtain ⟨L, hL⟩ := hQ.length_le
  obtain ⟨M, p, hM⟩ := hG
  obtain ⟨N, p', hN⟩ := hPost
  refine ⟨queryListPostMachine M N, .inr (.inl (.inl KeepListStack.query)),
    .inr (.inl (.inl KeepListStack.answer)), .inr (.inl (.inl KeepListLabel.ask)),
    .inr (.inl (.inl KeepListLabel.fetch)), M.inputAlphabet,
    N.outputAlphabet, Equiv.refl Γ₂, Equiv.refl Γ₂',
    p + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * L + Polynomial.C 4 * (L * (B + 1)) +
      p'.comp (Polynomial.X + L * (B + 1)) + Polynomial.C 7,
    ⟨fun h => KeepListStack.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))),
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl,
      fun h => KeepListLabel.noConfusion (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))⟩, inferInstance, ?_⟩
  intro O hO a
  -- the instances whose values the oracle gives
  have hsel : ∀ q ∈ Q (enc₁ a), ∃ b, enc₂ b = q ∧ O q = some (out₂ (f₂ b)) := fun q hq => by
    obtain ⟨b₀, rfl⟩ := hinst a q hq
    exact hO b₀
  obtain ⟨l, hl, hlO⟩ : ∃ l : List α₂, l.map enc₂ = Q (enc₁ a) ∧
      ∀ b ∈ l, O (enc₂ b) = some (out₂ (f₂ b)) := by
    generalize Q (enc₁ a) = qs at hsel
    induction qs with
    | nil => exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons q qs ih =>
      obtain ⟨b, rfl, hb⟩ := hsel q List.mem_cons_self
      obtain ⟨l, rfl, hl⟩ := ih fun q' hq' => hsel q' (List.mem_cons_of_mem _ hq')
      exact ⟨b :: l, rfl, fun b' hb' => by
        rcases List.mem_cons.1 hb' with rfl | h
        · exact hb
        · exact hl b' h⟩
  have hu : List.Forall₂ (fun q u => (fun y : List Γ₂ => (O (y.map (Equiv.refl Γ₂))).map
      (List.map (Equiv.refl Γ₂').symm)) q = some u) (l.map enc₂)
      (l.map fun b => out₂ (f₂ b)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun b hb => by simpa using hlO b hb
  have eq₁ : ((l.map enc₂).flatMap fun q => none :: q.map some) =
      (Q (enc₁ a)).flatMap fun q => none :: q.map some := by
    rw [hl]
  have eq₂ : ((l.map fun b => out₂ (f₂ b)).flatMap fun u => none :: u.map some) =
      l.flatMap fun b => none :: (out₂ (f₂ b)).map some := by
    rw [List.flatMap_map]
  obtain ⟨n₁, hn₁, r₁⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hM (enc₁ a) (hD a))
  obtain ⟨n₂, hn₂, r₂⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hN _ (hE a l hl))
  rw [hback a l hl, ← eq₂] at r₂
  have r₁' : StepsTo M.tm.step n₁ (initList M.tm ((enc₁ a).map M.inputAlphabet.invFun))
      (haltList M.tm (((enc₁ a).map Sum.inl ++ ((l.map enc₂).flatMap fun q : List Γ₂ =>
        none :: q.map some).map Sum.inr).map M.outputAlphabet.invFun)) := by
    rw [eq₁]
    exact r₁
  have run := queryListPostMachine_stepsTo M N (fun y : List Γ₂ =>
    (O (y.map (Equiv.refl Γ₂))).map (List.map (Equiv.refl Γ₂').symm)) r₁' hu r₂
  rw [eq₁, eq₂] at run
  refine nonempty_evalsToInTime_iff.2 ⟨_, ?_, run⟩
  -- the lengths of the words
  have h₁ : ((Q (enc₁ a)).flatMap fun q => none :: q.map some).length ≤
      L.eval (enc₁ a).length := hL _ (hD a)
  have hm : (l.map enc₂).length ≤
      ((Q (enc₁ a)).flatMap fun q => none :: q.map some).length := by
    rw [← eq₁, List.length_flatMap]
    refine le_trans ?_ (List.card_nsmul_le_sum _ 1 fun n hn => ?_)
    · simp
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hn
      simp
  have h₂ : (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).length ≤
      L.eval (enc₁ a).length * (B.eval (enc₁ a).length + 1) := by
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (B.eval (enc₁ a).length + 1) fun n hn => ?_).trans ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      have := hlen a b (hl ▸ List.mem_map_of_mem hb)
      simp only [List.length_cons, List.length_map]
      omega
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      simp only [List.length_map] at hm ⊢
      omega
  have h₃ : p'.eval ((enc₁ a).length +
      (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).length) ≤
      (p'.comp (Polynomial.X + L * (B + 1))).eval (enc₁ a).length :=
    Polynomial.eval_le_eval_comp_nat p' (Polynomial.X + L * (B + 1)) (by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_one]
      omega)
  have h₄ : ((enc₁ a).map Sum.inl ++
      (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).map Sum.inr :
      List (Γ₁ ⊕ Option Γ₂')).length = (enc₁ a).length +
      (l.flatMap fun b => none :: (out₂ (f₂ b)).map some).length := by
    simp only [List.length_append, List.length_map]
  rw [h₄] at hn₂
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  simp only [List.length_map] at hm ⊢
  omega

end Complexity
