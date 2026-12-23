import Canon.Lemmas.Complexity.PolyFun.Basic

/-!
# A stack machine run in a loop

`Turing.FinTM2.loopMachine tm tr ok` runs the machine `tm` again and again: after each run it
looks at the first letter of the output; if `ok` accepts it, the machine halts with this
output, and otherwise the output, translated letter by letter by `tr`, is moved back to the
input stack of `tm`, through a spare stack, and `tm` is started again.

## Main declarations

* `Turing.FinTM2.loopMachine`: the machine.
* `Turing.FinTM2.loopMachine_stepsTo`: a chain of halting runs of `tm`, each on the translated
  output of the one before, the last of which is the first whose output `ok` accepts, gives a
  halting run of the machine.
* `Turing.TM2ComputableAux.loop`: the same for machines with their alphabets.
* `Complexity.outputsWithin_loop`: the time bound for such a chain of runs, in terms of the
  number of rounds, the time of each run and the lengths of the outputs.
-/

namespace Turing.FinTM2

open StateTransition TM2

section Loop

variable (tm : FinTM2) (tr : tm.Γ tm.k₁ → tm.Γ tm.k₀) (ok : Option (tm.Γ tm.k₁) → Bool)

/-- The alphabets of `loopMachine`: a spare stack over the input alphabet of the machine, and
the stacks of the machine. -/
abbrev loopΓ : Unit ⊕ (tm.K ⊕ Empty) → Type :=
  TM2.sumΓ (fun _ : Unit => tm.Γ tm.k₀) (TM2.sumΓ tm.Γ fun _ : Empty => Unit)

/-- The labels of `loopMachine`: the labels of the machine, a label at which the output is
tested, and two labels for moving the output back to the input stack. -/
abbrev LoopΛ : Type := tm.Λ ⊕ Option Bool

/-- The states of `loopMachine`: a register for the letter that is being moved, the state of the
machine, and the result of the test. -/
abbrev Loopσ : Type := Option (tm.Γ tm.k₀) × tm.σ × Bool

/-- The program of `loopMachine`: the machine run as a subroutine, the test of the first letter
of its output, the loop that moves the output, translated by `tr`, to the spare stack, and the
loop that moves the spare stack to the input stack and starts the machine again. -/
noncomputable def loopProg :
    LoopΛ tm → TM2.Stmt (loopΓ tm) (LoopΛ tm) (Loopσ tm)
  | .inl l => (tm.m l).sub (.inr none) fun l' => .inl l'
  | .inr none =>
    TM2.Stmt.peek (Γ := loopΓ tm) (.inr (.inl tm.k₁)) (fun s o => (none, s.2.1, ok o))
      (TM2.Stmt.branch (fun s => s.2.2)
        (TM2.Stmt.load (fun s => (none, s.2.1, false)) TM2.Stmt.halt)
        (TM2.Stmt.goto fun _ => .inr (some false)))
  | .inr (some false) =>
    TM2.Stmt.pop (Γ := loopΓ tm) (.inr (.inl tm.k₁)) (fun s o => (o.map tr, s.2.1, false))
      (TM2.Stmt.pushCases (Γ := loopΓ tm) (.inl ()) (fun s => s.1)
        (TM2.Stmt.goto fun _ => .inr (some false))
        (TM2.Stmt.goto fun _ => .inr (some true))
        (@Finset.univ _ tm.Γk₀Fin).toList)
  | .inr (some true) =>
    TM2.Stmt.pop (Γ := loopΓ tm) (.inl ()) (fun s o => (o, s.2.1, false))
      (TM2.Stmt.pushCases (Γ := loopΓ tm) (.inr (.inl tm.k₀)) (fun s => s.1)
        (TM2.Stmt.goto fun _ => .inr (some true))
        (TM2.Stmt.load (fun s => (none, s.2.1, false)) (TM2.Stmt.goto fun _ => .inl tm.main))
        (@Finset.univ _ tm.Γk₀Fin).toList)

/-- The machine that runs `tm` repeatedly, each time on its last output translated letter by
letter by `tr`, until the first letter of the output is accepted by `ok`. -/
noncomputable def loopMachine : FinTM2 where
  K := Unit ⊕ (tm.K ⊕ Empty)
  kFin := @instFintypeSum _ _ _ (@instFintypeSum _ _ tm.kFin _)
  k₀ := .inr (.inl tm.k₀)
  k₁ := .inr (.inl tm.k₁)
  Γ := loopΓ tm
  Λ := LoopΛ tm
  main := .inl tm.main
  ΛFin := @instFintypeSum _ _ tm.ΛFin _
  σ := Loopσ tm
  initialState := (none, tm.initialState, false)
  σFin := @instFintypeProd _ _ (@instFintypeOption _ tm.Γk₀Fin) (@instFintypeProd _ _ tm.σFin _)
  Γk₀Fin := tm.Γk₀Fin
  m := loopProg tm tr ok

/-- The stacks of `loopMachine`: the spare stack and the stacks of the machine. -/
def loopStk (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) : ∀ k, List (loopΓ tm k) :=
  TM2.liftStk (fun _ => T) (TM2.liftStk S fun _ => [])

/-- Replacing a stack of the machine. -/
theorem update_loopStk_inr_inl (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (k : tm.K)
    (l : List (tm.Γ k)) :
    Function.update (loopStk tm T S) (.inr (.inl k)) l = loopStk tm T (Function.update S k l) := by
  simp [loopStk]

/-- Replacing the spare stack. -/
theorem update_loopStk_spare (T l : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) :
    Function.update (loopStk tm T S) (.inl ()) l = loopStk tm l S := by
  have : Function.update (fun _ : Unit => T) () l = fun _ => l := by
    funext u
    cases u
    simp
  simp [loopStk, this]

/-- A configuration of the machine, read as a configuration of `loopMachine` during a run of
the machine: where the machine has halted, `loopMachine` is about to test its output. -/
def loopCfg (c : tm.Cfg) : (loopMachine tm tr ok).Cfg :=
  ⟨some (c.l.elim (.inr none) fun l => .inl l), (none, c.var, false), loopStk tm [] c.stk⟩

/-- During a run of the machine, `loopMachine` steps as the machine does. -/
theorem loopStep_body {c c' : tm.Cfg} (h : tm.step c = some c') :
    (loopMachine tm tr ok).step (loopCfg tm tr ok c) = some (loopCfg tm tr ok c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    refine congrArg some ?_
    change TM2.stepAux ((tm.m l).sub _ _) _ _ = _
    exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- The test of an output that `ok` accepts: the machine halts. -/
theorem loopStep_test_done (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (hs : ok (S tm.k₁).head? = true) :
    (loopMachine tm tr ok).step ⟨some (.inr none), (r, v, b), loopStk tm T S⟩ =
      some ⟨none, (none, v, false), loopStk tm T S⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr none)) _ _ = _
  have hS : loopStk tm T S (.inr (.inl tm.k₁)) = S tm.k₁ := rfl
  simp only [loopProg, TM2.stepAux, hS, hs, cond_true]
  rfl

/-- The test of an output that `ok` does not accept: the output is to be moved. -/
theorem loopStep_test_go (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (hs : ok (S tm.k₁).head? = false) :
    (loopMachine tm tr ok).step ⟨some (.inr none), (r, v, b), loopStk tm T S⟩ =
      some ⟨some (.inr (some false)), (none, v, false), loopStk tm T S⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr none)) _ _ = _
  have hS : loopStk tm T S (.inr (.inl tm.k₁)) = S tm.k₁ := rfl
  simp only [loopProg, TM2.stepAux, hS, hs, cond_false]
  rfl

/-- Moving the output: a letter is translated and moved to the spare stack. -/
theorem loopStep_unload_cons (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) {γ : tm.Γ tm.k₁}
    {x : List (tm.Γ tm.k₁)} (hx : S tm.k₁ = γ :: x) :
    (loopMachine tm tr ok).step ⟨some (.inr (some false)), (r, v, b), loopStk tm T S⟩ =
      some ⟨some (.inr (some false)), (some (tr γ), v, false),
        loopStk tm (tr γ :: T) (Function.update S tm.k₁ x)⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr (some false))) _ _ = _
  have hS : loopStk tm T S (.inr (.inl tm.k₁)) = γ :: x := hx
  simp only [loopProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some,
    update_loopStk_inr_inl]
  refine (TM2.stepAux_pushCases_some (Γ := loopΓ tm) (.inl ())
    (fun s : Loopσ tm => s.1) _ _ (γ := tr γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_loopStk_spare]
  rfl

/-- Moving the output ends when the output stack of the machine is exhausted. -/
theorem loopStep_unload_nil (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (hx : S tm.k₁ = []) :
    (loopMachine tm tr ok).step ⟨some (.inr (some false)), (r, v, b), loopStk tm T S⟩ =
      some ⟨some (.inr (some true)), (none, v, false),
        loopStk tm T (Function.update S tm.k₁ [])⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr (some false))) _ _ = _
  have hS : loopStk tm T S (.inr (.inl tm.k₁)) = [] := hx
  simp only [loopProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none,
    update_loopStk_inr_inl]
  refine (TM2.stepAux_pushCases_none (Γ := loopΓ tm) (.inl ())
    (fun s : Loopσ tm => s.1) _ _ _ rfl _).trans ?_
  rfl

/-- Loading the machine: a letter of the spare stack is moved to its input stack. -/
theorem loopStep_reload_cons (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (γ : tm.Γ tm.k₀) :
    (loopMachine tm tr ok).step ⟨some (.inr (some true)), (r, v, b), loopStk tm (γ :: T) S⟩ =
      some ⟨some (.inr (some true)), (some γ, v, false),
        loopStk tm T (Function.update S tm.k₀ (γ :: S tm.k₀))⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr (some true))) _ _ = _
  have hS : loopStk tm (γ :: T) S (.inl ()) = γ :: T := rfl
  simp only [loopProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_loopStk_spare]
  refine (TM2.stepAux_pushCases_some (Γ := loopΓ tm) (.inr (.inl tm.k₀))
    (fun s : Loopσ tm => s.1) _ _ (γ := γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_loopStk_inr_inl]
  rfl

/-- Loading ends when the spare stack is exhausted: the machine starts again. -/
theorem loopStep_reload_nil (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (S : ∀ k, List (tm.Γ k)) :
    (loopMachine tm tr ok).step ⟨some (.inr (some true)), (r, v, b), loopStk tm [] S⟩ =
      some ⟨some (.inl tm.main), (none, v, false), loopStk tm [] S⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (loopProg tm tr ok (.inr (some true))) _ _ = _
  have hS : loopStk tm [] S (.inl ()) = [] := rfl
  simp only [loopProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_loopStk_spare]
  refine (TM2.stepAux_pushCases_none (Γ := loopΓ tm) (.inr (.inl tm.k₀))
    (fun s : Loopσ tm => s.1) _ _ _ rfl _).trans ?_
  rfl

/-- The first loop moves the whole output of the machine, translated and mirrored, to the spare
stack. -/
theorem loop_unload_stepsTo (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) :
    StepsTo (loopMachine tm tr ok).step ((S tm.k₁).length + 1)
      ⟨some (.inr (some false)), (r, v, b), loopStk tm T S⟩
      ⟨some (.inr (some true)), (none, v, false),
        loopStk tm (((S tm.k₁).map tr).reverse ++ T) (Function.update S tm.k₁ [])⟩ := by
  generalize hx : S tm.k₁ = x
  induction x generalizing S r b T with
  | nil => exact StepsTo.single (loopStep_unload_nil tm tr ok r v b T S hx)
  | cons γ x ih =>
    have h := StepsTo.head (loopStep_unload_cons tm tr ok r v b T S hx)
      (ih (some (tr γ)) false (tr γ :: T) (Function.update S tm.k₁ x)
        (Function.update_self _ _ _))
    have e₁ : Function.update (Function.update S tm.k₁ x) tm.k₁ [] =
        Function.update S tm.k₁ [] := Function.update_idem _ _ _
    have e₂ : ((γ :: x).map tr).reverse ++ T = (x.map tr).reverse ++ tr γ :: T := by simp
    rw [e₂, ← e₁]
    exact h

/-- The second loop moves the spare stack, mirrored, to the input stack of the machine and
starts it. -/
theorem loop_reload_stepsTo (r : Option (tm.Γ tm.k₀)) (v : tm.σ) (b : Bool)
    (T : List (tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) :
    StepsTo (loopMachine tm tr ok).step (T.length + 1)
      ⟨some (.inr (some true)), (r, v, b), loopStk tm T S⟩
      ⟨some (.inl tm.main), (none, v, false),
        loopStk tm [] (Function.update S tm.k₀ (T.reverse ++ S tm.k₀))⟩ := by
  induction T generalizing S r b with
  | nil =>
    have e : Function.update S tm.k₀ (([] : List (tm.Γ tm.k₀)).reverse ++ S tm.k₀) = S := by
      simp
    rw [e]
    exact StepsTo.single (loopStep_reload_nil tm tr ok r v b S)
  | cons γ t ih =>
    have h := StepsTo.head (loopStep_reload_cons tm tr ok r v b t S γ)
      (ih (some γ) false (Function.update S tm.k₀ (γ :: S tm.k₀)))
    have e : Function.update (Function.update S tm.k₀ (γ :: S tm.k₀)) tm.k₀
        (t.reverse ++ Function.update S tm.k₀ (γ :: S tm.k₀) tm.k₀) =
          Function.update S tm.k₀ ((γ :: t).reverse ++ S tm.k₀) := by
      simp
    rw [← e]
    exact h

/-- The initial configuration of `loopMachine` is that of the machine. -/
theorem loopMachine_initList (w : List (tm.Γ tm.k₀)) :
    initList (loopMachine tm tr ok) w = loopCfg tm tr ok (initList tm w) := by
  have h : (initList (loopMachine tm tr ok) w).stk = loopStk tm [] (initList tm w).stk := by
    funext k
    rcases k with k | k | k
    · exact initList_stk_of_ne (loopMachine tm tr ok) w Sum.inl_ne_inr
    · by_cases h : k = tm.k₀
      · subst h
        exact (initList_stk_k₀ (loopMachine tm tr ok) w).trans (initList_stk_k₀ tm w).symm
      · exact (initList_stk_of_ne (loopMachine tm tr ok) w
          fun h' => h (Sum.inl.inj (Sum.inr.inj h'))).trans (initList_stk_of_ne tm w h).symm
    · exact k.elim
  unfold loopCfg
  rw [← h]
  rfl

/-- The halting configurations of `loopMachine` are those of the machine, with the spare stack
empty. -/
theorem loopMachine_haltList (v : List (tm.Γ tm.k₁)) :
    haltList (loopMachine tm tr ok) v =
      ⟨none, (none, tm.initialState, false), loopStk tm [] (haltList tm v).stk⟩ := by
  have h : (haltList (loopMachine tm tr ok) v).stk = loopStk tm [] (haltList tm v).stk := by
    funext k
    rcases k with k | k | k
    · exact haltList_stk_of_ne (loopMachine tm tr ok) v Sum.inl_ne_inr
    · by_cases h : k = tm.k₁
      · subst h
        exact (haltList_stk_k₁ (loopMachine tm tr ok) v).trans (haltList_stk_k₁ tm v).symm
      · exact (haltList_stk_of_ne (loopMachine tm tr ok) v
          fun h' => h (Sum.inl.inj (Sum.inr.inj h'))).trans (haltList_stk_of_ne tm v h).symm
    · exact k.elim
  rw [← h]
  rfl

/-- A round that is not the last: a halting run of the machine whose output `ok` does not accept
is followed by the `2 * u.length + 3` steps that test the output and move it back, and the
machine is ready to run on the translated output. -/
theorem loop_round_stepsTo {n : ℕ} {w : List (tm.Γ tm.k₀)} {u : List (tm.Γ tm.k₁)}
    (h : StepsTo tm.step n (initList tm w) (haltList tm u)) (hs : ok u.head? = false) :
    StepsTo (loopMachine tm tr ok).step (n + 1 + (u.length + 1) + (u.length + 1))
      (loopCfg tm tr ok (initList tm w)) (loopCfg tm tr ok (initList tm (u.map tr))) := by
  -- the run of the machine
  have r₁ : StepsTo (loopMachine tm tr ok).step n (loopCfg tm tr ok (initList tm w))
      (loopCfg tm tr ok (haltList tm u)) :=
    h.map _ fun _ _ hab => loopStep_body tm tr ok hab
  -- the test
  have r₂ := StepsTo.single (loopStep_test_go tm tr ok none tm.initialState false []
    (haltList tm u).stk (by rw [haltList_stk_k₁]; exact hs))
  -- the output is moved to the spare stack
  have r₃ := loop_unload_stepsTo tm tr ok none tm.initialState false [] (haltList tm u).stk
  rw [haltList_stk_k₁, update_haltList_stk, List.append_nil] at r₃
  -- and from there to the input stack
  have r₄ := loop_reload_stepsTo tm tr ok none tm.initialState false (u.map tr).reverse
    (fun _ => [])
  rw [List.reverse_reverse, List.append_nil, ← initList_stk_eq_update, List.length_reverse,
    List.length_map] at r₄
  exact ((r₁.trans r₂).trans r₃).trans r₄

/-- The last round: a halting run of the machine whose output `ok` accepts is followed by one
step, and `loopMachine` has halted with the same output. -/
theorem loop_last_stepsTo {n : ℕ} {w : List (tm.Γ tm.k₀)} {u : List (tm.Γ tm.k₁)}
    (h : StepsTo tm.step n (initList tm w) (haltList tm u)) (hs : ok u.head? = true) :
    StepsTo (loopMachine tm tr ok).step (n + 1)
      (loopCfg tm tr ok (initList tm w)) (haltList (loopMachine tm tr ok) u) := by
  have r₁ : StepsTo (loopMachine tm tr ok).step n (loopCfg tm tr ok (initList tm w))
      (loopCfg tm tr ok (haltList tm u)) :=
    h.map _ fun _ _ hab => loopStep_body tm tr ok hab
  have r₂ := StepsTo.single (loopStep_test_done tm tr ok none tm.initialState false []
    (haltList tm u).stk (by rw [haltList_stk_k₁]; exact hs))
  rw [loopMachine_haltList]
  exact r₁.trans r₂

/-- A chain of `n + 1` halting runs of the machine, each after the first on the translated
output of the one before, such that `ok` accepts the output of the last run and of no earlier
run, gives a halting run of `loopMachine` with the output of the last run. If the run number `i`
takes `t i` steps and has an output of length at most `L`, the run of `loopMachine` takes at most
`(n + 1) * (t' + 2 * L + 3)` steps, where `t'` bounds all the `t i`. -/
theorem loopMachine_stepsTo (w : ℕ → List (tm.Γ tm.k₀)) (u : ℕ → List (tm.Γ tm.k₁))
    (t : ℕ → ℕ) (n L t' : ℕ)
    (hrun : ∀ i ≤ n, StepsTo tm.step (t i) (initList tm (w i)) (haltList tm (u i)))
    (hnext : ∀ i < n, w (i + 1) = (u i).map tr)
    (hgo : ∀ i < n, ok (u i).head? = false) (hok : ok (u n).head? = true)
    (hL : ∀ i ≤ n, (u i).length ≤ L) (ht : ∀ i ≤ n, t i ≤ t') :
    ∃ N ≤ (n + 1) * (t' + 2 * L + 3),
      StepsTo (loopMachine tm tr ok).step N (initList (loopMachine tm tr ok) (w 0))
        (haltList (loopMachine tm tr ok) (u n)) := by
  rw [loopMachine_initList]
  induction n generalizing w u t with
  | zero =>
    refine ⟨t 0 + 1, ?_, loop_last_stepsTo tm tr ok (hrun 0 le_rfl) hok⟩
    have := ht 0 le_rfl
    omega
  | succ n ih =>
    obtain ⟨N, hN, hrest⟩ := ih (fun i => w (i + 1)) (fun i => u (i + 1)) (fun i => t (i + 1))
      (fun i hi => hrun (i + 1) (by omega)) (fun i hi => hnext (i + 1) (by omega))
      (fun i hi => hgo (i + 1) (by omega)) hok (fun i hi => hL (i + 1) (by omega))
      (fun i hi => ht (i + 1) (by omega))
    have r := loop_round_stepsTo tm tr ok (hrun 0 (by omega)) (hgo 0 (by omega))
    rw [← hnext 0 (by omega)] at r
    refine ⟨t 0 + 1 + ((u 0).length + 1) + ((u 0).length + 1) + N, ?_, r.trans hrest⟩
    have h₁ := ht 0 (by omega)
    have h₂ := hL 0 (by omega)
    have h₃ : (n + 1 + 1) * (t' + 2 * L + 3) = (n + 1) * (t' + 2 * L + 3) + (t' + 2 * L + 3) := by
      ring
    omega

end Loop

end Turing.FinTM2

namespace Turing.TM2ComputableAux

open StateTransition FinTM2

variable {Γ : Type}

/-- A machine with equal input and output alphabets, run in a loop until the first letter of its
output is accepted by `ok`. -/
noncomputable def loop (M : TM2ComputableAux Γ Γ) (ok : Option Γ → Bool) :
    TM2ComputableAux Γ Γ where
  tm := loopMachine M.tm (fun γ => M.inputAlphabet.invFun (M.outputAlphabet γ))
    fun o => ok (o.map M.outputAlphabet)
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

end Turing.TM2ComputableAux

namespace Complexity

open Turing StateTransition

variable {Γ : Type}

/-- A chain of runs of a machine `M` with equal input and output alphabets: if `M` outputs
`f (f^[i] w)` on `f^[i] w` within `t'` steps for every `i ≤ n`, all these words have length at
most `L`, and `ok` accepts the first letter of `f^[n + 1] w` but not of `f^[i + 1] w` for
`i < n`, then `M.loop ok` outputs `f^[n + 1] w` on `w` within `(n + 1) * (t' + 2 * L + 3)`
steps. -/
theorem outputsWithin_loop (M : TM2ComputableAux Γ Γ) (ok : Option Γ → Bool)
    (f : List Γ → List Γ) (w : List Γ) (n L t' : ℕ)
    (hrun : ∀ i ≤ n, OutputsWithin M (f^[i] w) (f^[i + 1] w) t')
    (hgo : ∀ i < n, ok (f^[i + 1] w).head? = false) (hok : ok (f^[n + 1] w).head? = true)
    (hL : ∀ i ≤ n, (f^[i + 1] w).length ≤ L) :
    OutputsWithin (M.loop ok) w (f^[n + 1] w) ((n + 1) * (t' + 2 * L + 3)) := by
  classical
  have hrun' : ∀ i, ∃ t, i ≤ n → t ≤ t' ∧
      StepsTo M.tm.step t (initList M.tm ((f^[i] w).map M.inputAlphabet.invFun))
        (haltList M.tm ((f^[i + 1] w).map M.outputAlphabet.invFun)) := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨t, ht, h⟩ := FinTM2.nonempty_outputsInTime_iff.1 (hrun i hi)
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using hrun'
  have hhead : ∀ v : List Γ, ((v.map M.outputAlphabet.invFun).head?).map M.outputAlphabet =
      v.head? := by
    intro v
    cases v with
    | nil => rfl
    | cons a v => simp
  obtain ⟨N, hN, h⟩ := FinTM2.loopMachine_stepsTo M.tm
    (fun γ => M.inputAlphabet.invFun (M.outputAlphabet γ))
    (fun o => ok (o.map M.outputAlphabet))
    (fun i => (f^[i] w).map M.inputAlphabet.invFun)
    (fun i => (f^[i + 1] w).map M.outputAlphabet.invFun) t n L t'
    (fun i hi => (ht i hi).2)
    (fun i _ => by
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      exact (congrArg M.inputAlphabet.invFun (M.outputAlphabet.right_inv x)).symm)
    (fun i hi => by rw [hhead]; exact hgo i hi)
    (by rw [hhead]; exact hok)
    (fun i hi => by rw [List.length_map]; exact hL i hi)
    (fun i hi => (ht i hi).1)
  exact FinTM2.nonempty_outputsInTime_iff.2 ⟨N, hN, h⟩

end Complexity
