import Canon.Lemmas.TM2.Subroutine

/-!
# Two stack machines run one after the other

`Turing.FinTM2.seqMachine tm₁ tm₂ tr` runs the machine `tm₁`, moves its output, translated letter
by letter by `tr`, to the input stack of `tm₂`, and runs `tm₂`. Its stacks are those of the two
machines and one spare stack: the output of `tm₁` is first moved to the spare stack, which
mirrors it, and from there to the input stack of `tm₂`, which restores it. The first machine is
run as a subroutine (`Turing.TM2.Stmt.sub`), the second as a lifted program
(`Turing.TM2.liftProg`), so that the machine halts where the second machine halts.

## Main declarations

* `Turing.FinTM2.seqMachine`: the machine.
* `Turing.FinTM2.seqMachine_stepsTo`: a halting run of `tm₁` with output `u` and a halting run of
  `tm₂` on the translation of `u` give a halting run of the machine, longer than the two
  together by `2 * u.length + 2` steps.
* `Turing.TM2ComputableAux.seq`, `Turing.TM2ComputableAux.seq_outputsInTime`: the same for
  machines with their alphabets.
-/

namespace Turing.FinTM2

open StateTransition TM2

section Seq

variable (tm₁ tm₂ : FinTM2) (tr : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)

/-- The alphabets of `seqMachine`: the stacks of the second machine, those of the first, and a
spare stack over the input alphabet of the second machine. -/
abbrev seqΓ : tm₂.K ⊕ (tm₁.K ⊕ Unit) → Type :=
  TM2.sumΓ tm₂.Γ (TM2.sumΓ tm₁.Γ fun _ : Unit => tm₂.Γ tm₂.k₀)

/-- The labels of `seqMachine`: the labels of the second machine, those of the first, and two
labels for moving the output of the first machine. -/
abbrev SeqΛ : Type := tm₂.Λ ⊕ (tm₁.Λ ⊕ Bool)

/-- The states of `seqMachine`: the states of the two machines and a register for the letter
that is being moved. -/
abbrev Seqσ : Type := tm₂.σ × tm₁.σ × Option (tm₂.Γ tm₂.k₀)

/-- The statements of `seqMachine` at its new labels: the first machine run as a subroutine, the
loop that moves its output, translated by `tr`, to the spare stack, and the loop that moves the
spare stack to the input stack of the second machine and starts it. -/
noncomputable def seqNew :
    tm₁.Λ ⊕ Bool → TM2.Stmt (seqΓ tm₁ tm₂) (SeqΛ tm₁ tm₂) (Seqσ tm₁ tm₂)
  | .inl l => (tm₁.m l).sub (.inr (.inr false)) fun l' => .inr (.inl l')
  | .inr false =>
    TM2.Stmt.pop (Γ := seqΓ tm₁ tm₂) (.inr (.inl tm₁.k₁)) (fun s o => (s.1, s.2.1, o.map tr))
      (TM2.Stmt.pushCases (Γ := seqΓ tm₁ tm₂) (.inr (.inr ())) (fun s => s.2.2)
        (TM2.Stmt.goto fun _ => .inr (.inr false))
        (TM2.Stmt.goto fun _ => .inr (.inr true))
        (@Finset.univ _ tm₂.Γk₀Fin).toList)
  | .inr true =>
    TM2.Stmt.pop (Γ := seqΓ tm₁ tm₂) (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
      (TM2.Stmt.pushCases (Γ := seqΓ tm₁ tm₂) (.inl tm₂.k₀) (fun s => s.2.2)
        (TM2.Stmt.goto fun _ => .inr (.inr true))
        (TM2.Stmt.goto fun _ => .inl tm₂.main)
        (@Finset.univ _ tm₂.Γk₀Fin).toList)

/-- The machine that runs `tm₁`, moves its output, translated letter by letter by `tr`, to the
input stack of `tm₂`, and runs `tm₂`. -/
noncomputable def seqMachine : FinTM2 where
  K := tm₂.K ⊕ (tm₁.K ⊕ Unit)
  kFin := @instFintypeSum _ _ tm₂.kFin (@instFintypeSum _ _ tm₁.kFin _)
  k₀ := .inr (.inl tm₁.k₀)
  k₁ := .inl tm₂.k₁
  Γ := seqΓ tm₁ tm₂
  Λ := SeqΛ tm₁ tm₂
  main := .inr (.inl tm₁.main)
  ΛFin := @instFintypeSum _ _ tm₂.ΛFin (@instFintypeSum _ _ tm₁.ΛFin _)
  σ := Seqσ tm₁ tm₂
  initialState := (tm₂.initialState, tm₁.initialState, none)
  σFin := @instFintypeProd _ _ tm₂.σFin
    (@instFintypeProd _ _ tm₁.σFin (@instFintypeOption _ tm₂.Γk₀Fin))
  Γk₀Fin := tm₁.Γk₀Fin
  m := TM2.liftProg tm₂.m (seqNew tm₁ tm₂ tr)

/-- The stacks of `seqMachine`: those of the second machine, those of the first, and the spare
stack. -/
def seqStk (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    ∀ k, List (seqΓ tm₁ tm₂ k) :=
  TM2.liftStk S₂ (TM2.liftStk S₁ fun _ => T)

/-- Replacing a stack of the second machine. -/
theorem update_seqStk_inl (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) (k : tm₂.K) (l : List (tm₂.Γ k)) :
    Function.update (seqStk tm₁ tm₂ S₂ S₁ T) (.inl k) l =
      seqStk tm₁ tm₂ (Function.update S₂ k l) S₁ T := by
  simp [seqStk]

/-- Replacing a stack of the first machine. -/
theorem update_seqStk_inr_inl (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) (k : tm₁.K) (l : List (tm₁.Γ k)) :
    Function.update (seqStk tm₁ tm₂ S₂ S₁ T) (.inr (.inl k)) l =
      seqStk tm₁ tm₂ S₂ (Function.update S₁ k l) T := by
  simp [seqStk]

/-- Replacing the spare stack. -/
theorem update_seqStk_spare (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k))
    (T l : List (tm₂.Γ tm₂.k₀)) :
    Function.update (seqStk tm₁ tm₂ S₂ S₁ T) (.inr (.inr ())) l = seqStk tm₁ tm₂ S₂ S₁ l := by
  have : Function.update (fun _ : Unit => T) () l = fun _ => l := by
    funext u
    cases u
    simp
  simp [seqStk, this]

/-- A configuration of the first machine, read as a configuration of `seqMachine` in its first
phase: where the first machine has halted, `seqMachine` is about to move its output. -/
def seqCfg₁ (c : tm₁.Cfg) : (seqMachine tm₁ tm₂ tr).Cfg :=
  ⟨some (c.l.elim (.inr (.inr false)) fun l => .inr (.inl l)),
    (tm₂.initialState, c.var, none), seqStk tm₁ tm₂ (fun _ => []) c.stk []⟩

/-- In its first phase `seqMachine` steps as the first machine does. -/
theorem seqStep_first {c c' : tm₁.Cfg} (h : tm₁.step c = some c') :
    (seqMachine tm₁ tm₂ tr).step (seqCfg₁ tm₁ tm₂ tr c) = some (seqCfg₁ tm₁ tm₂ tr c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl : TM2.stepAux (tm₁.m l) v S = c' := Option.some.inj h
    refine congrArg some ?_
    change TM2.stepAux ((tm₁.m l).sub _ _) _ _ = _
    exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- Moving the output: a letter is translated and moved to the spare stack. -/
theorem seqStep_unload_cons (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    {γ : tm₁.Γ tm₁.k₁} {x : List (tm₁.Γ tm₁.k₁)} (hx : S₁ tm₁.k₁ = γ :: x) :
    (seqMachine tm₁ tm₂ tr).step
        ⟨some (.inr (.inr false)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩ =
      some ⟨some (.inr (.inr false)), (v₂, v₁, some (tr γ)),
        seqStk tm₁ tm₂ S₂ (Function.update S₁ tm₁.k₁ x) (tr γ :: T)⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (seqNew tm₁ tm₂ tr (.inr false)) _ _ = _
  have hS : seqStk tm₁ tm₂ S₂ S₁ T (.inr (.inl tm₁.k₁)) = γ :: x := hx
  simp only [seqNew, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some,
    update_seqStk_inr_inl]
  refine (TM2.stepAux_pushCases_some (Γ := seqΓ tm₁ tm₂) (.inr (.inr ()))
    (fun s : Seqσ tm₁ tm₂ => s.2.2) _ _ (γ := tr γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm₂.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_seqStk_spare]
  rfl

/-- Moving the output ends when the output stack of the first machine is exhausted. -/
theorem seqStep_unload_nil (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (hx : S₁ tm₁.k₁ = []) :
    (seqMachine tm₁ tm₂ tr).step
        ⟨some (.inr (.inr false)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩ =
      some ⟨some (.inr (.inr true)), (v₂, v₁, none),
        seqStk tm₁ tm₂ S₂ (Function.update S₁ tm₁.k₁ []) T⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (seqNew tm₁ tm₂ tr (.inr false)) _ _ = _
  have hS : seqStk tm₁ tm₂ S₂ S₁ T (.inr (.inl tm₁.k₁)) = [] := hx
  simp only [seqNew, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none,
    update_seqStk_inr_inl]
  refine (TM2.stepAux_pushCases_none (Γ := seqΓ tm₁ tm₂) (.inr (.inr ()))
    (fun s : Seqσ tm₁ tm₂ => s.2.2) _ _ _ rfl _).trans ?_
  rfl

/-- Loading the second machine: a letter of the spare stack is moved to its input stack. -/
theorem seqStep_reload_cons (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (γ : tm₂.Γ tm₂.k₀) :
    (seqMachine tm₁ tm₂ tr).step
        ⟨some (.inr (.inr true)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ (γ :: T)⟩ =
      some ⟨some (.inr (.inr true)), (v₂, v₁, some γ),
        seqStk tm₁ tm₂ (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)) S₁ T⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (seqNew tm₁ tm₂ tr (.inr true)) _ _ = _
  have hS : seqStk tm₁ tm₂ S₂ S₁ (γ :: T) (.inr (.inr ())) = γ :: T := rfl
  simp only [seqNew, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_seqStk_spare]
  refine (TM2.stepAux_pushCases_some (Γ := seqΓ tm₁ tm₂) (.inl tm₂.k₀)
    (fun s : Seqσ tm₁ tm₂ => s.2.2) _ _ (γ := γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm₂.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_seqStk_inl]
  rfl

/-- Loading ends when the spare stack is exhausted: the second machine starts. -/
theorem seqStep_reload_nil (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) :
    (seqMachine tm₁ tm₂ tr).step
        ⟨some (.inr (.inr true)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ []⟩ =
      some ⟨some (.inl tm₂.main), (v₂, v₁, none), seqStk tm₁ tm₂ S₂ S₁ []⟩ := by
  refine congrArg some ?_
  change TM2.stepAux (seqNew tm₁ tm₂ tr (.inr true)) _ _ = _
  have hS : seqStk tm₁ tm₂ S₂ S₁ [] (.inr (.inr ())) = [] := rfl
  simp only [seqNew, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_seqStk_spare]
  refine (TM2.stepAux_pushCases_none (Γ := seqΓ tm₁ tm₂) (.inl tm₂.k₀)
    (fun s : Seqσ tm₁ tm₂ => s.2.2) _ _ _ rfl _).trans ?_
  rfl

/-- The first loop moves the whole output of the first machine, translated and mirrored, to the
spare stack. -/
theorem seq_unload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqMachine tm₁ tm₂ tr).step ((S₁ tm₁.k₁).length + 1)
      ⟨some (.inr (.inr false)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inr (.inr true)), (v₂, v₁, none),
        seqStk tm₁ tm₂ S₂ (Function.update S₁ tm₁.k₁ []) (((S₁ tm₁.k₁).map tr).reverse ++ T)⟩ := by
  generalize hx : S₁ tm₁.k₁ = x
  induction x generalizing S₁ r T with
  | nil => exact StepsTo.single (seqStep_unload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx)
  | cons γ x ih =>
    have h := StepsTo.head (seqStep_unload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ T hx)
      (ih (some (tr γ)) (Function.update S₁ tm₁.k₁ x) (tr γ :: T) (Function.update_self _ _ _))
    have e₁ : Function.update (Function.update S₁ tm₁.k₁ x) tm₁.k₁ [] =
        Function.update S₁ tm₁.k₁ [] := Function.update_idem _ _ _
    have e₂ : ((γ :: x).map tr).reverse ++ T = (x.map tr).reverse ++ tr γ :: T := by simp
    rw [e₂, ← e₁]
    exact h

/-- The second loop moves the spare stack, mirrored, to the input stack of the second machine
and starts it. -/
theorem seq_reload_stepsTo (v₂ : tm₂.σ) (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀))
    (S₂ : ∀ k, List (tm₂.Γ k)) (S₁ : ∀ k, List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    StepsTo (seqMachine tm₁ tm₂ tr).step (T.length + 1)
      ⟨some (.inr (.inr true)), (v₂, v₁, r), seqStk tm₁ tm₂ S₂ S₁ T⟩
      ⟨some (.inl tm₂.main), (v₂, v₁, none),
        seqStk tm₁ tm₂ (Function.update S₂ tm₂.k₀ (T.reverse ++ S₂ tm₂.k₀)) S₁ []⟩ := by
  induction T generalizing S₂ r with
  | nil =>
    have e : Function.update S₂ tm₂.k₀ (([] : List (tm₂.Γ tm₂.k₀)).reverse ++ S₂ tm₂.k₀) = S₂ := by
      simp
    rw [e]
    exact StepsTo.single (seqStep_reload_nil tm₁ tm₂ tr v₂ v₁ r S₂ S₁)
  | cons γ t ih =>
    have h := StepsTo.head (seqStep_reload_cons tm₁ tm₂ tr v₂ v₁ r S₂ S₁ t γ)
      (ih (some γ) (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)))
    have e : Function.update (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)) tm₂.k₀
        (t.reverse ++ Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀) tm₂.k₀) =
          Function.update S₂ tm₂.k₀ ((γ :: t).reverse ++ S₂ tm₂.k₀) := by
      simp
    rw [← e]
    exact h

/-- The stacks of an initial configuration: the input on the input stack, nothing elsewhere. -/
theorem initList_stk_eq_update (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk = Function.update (fun _ => []) tm.k₀ w := by
  funext k
  by_cases h : k = tm.k₀
  · subst h
    rw [initList_stk_k₀, Function.update_self]
  · rw [initList_stk_of_ne tm w h, Function.update_of_ne h]

/-- Emptying the output stack of a halting configuration leaves all stacks empty. -/
theorem update_haltList_stk (tm : FinTM2) (v : List (tm.Γ tm.k₁)) :
    Function.update (haltList tm v).stk tm.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm.k₁
  · subst h
    rw [Function.update_self]
  · rw [Function.update_of_ne h, haltList_stk_of_ne tm v h]

/-- The initial configuration of `seqMachine` is that of the first machine. -/
theorem seqMachine_initList (w : List (tm₁.Γ tm₁.k₀)) :
    initList (seqMachine tm₁ tm₂ tr) w = seqCfg₁ tm₁ tm₂ tr (initList tm₁ w) := by
  have h : (initList (seqMachine tm₁ tm₂ tr) w).stk =
      seqStk tm₁ tm₂ (fun _ => []) (initList tm₁ w).stk [] := by
    funext k
    rcases k with k | k | k
    · exact initList_stk_of_ne (seqMachine tm₁ tm₂ tr) w Sum.inl_ne_inr
    · by_cases h : k = tm₁.k₀
      · subst h
        exact (initList_stk_k₀ (seqMachine tm₁ tm₂ tr) w).trans (initList_stk_k₀ tm₁ w).symm
      · exact (initList_stk_of_ne (seqMachine tm₁ tm₂ tr) w
          fun h' => h (Sum.inl.inj (Sum.inr.inj h'))).trans (initList_stk_of_ne tm₁ w h).symm
    · exact initList_stk_of_ne (seqMachine tm₁ tm₂ tr) w
        fun h' => Sum.inr_ne_inl (Sum.inr.inj h')
  unfold seqCfg₁
  rw [← h]
  rfl

/-- The halting configurations of `seqMachine` are those of the second machine, with the stacks
of the first machine and the spare stack empty. -/
theorem seqMachine_haltList (v : List (tm₂.Γ tm₂.k₁)) :
    haltList (seqMachine tm₁ tm₂ tr) v =
      ⟨none, (tm₂.initialState, tm₁.initialState, none),
        seqStk tm₁ tm₂ (haltList tm₂ v).stk (fun _ => []) []⟩ := by
  have h : (haltList (seqMachine tm₁ tm₂ tr) v).stk =
      seqStk tm₁ tm₂ (haltList tm₂ v).stk (fun _ => []) [] := by
    funext k
    rcases k with k | k | k
    · by_cases h : k = tm₂.k₁
      · subst h
        exact (haltList_stk_k₁ (seqMachine tm₁ tm₂ tr) v).trans (haltList_stk_k₁ tm₂ v).symm
      · exact (haltList_stk_of_ne (seqMachine tm₁ tm₂ tr) v
          fun h' => h (Sum.inl.inj h')).trans (haltList_stk_of_ne tm₂ v h).symm
    · exact haltList_stk_of_ne (seqMachine tm₁ tm₂ tr) v Sum.inr_ne_inl
    · exact haltList_stk_of_ne (seqMachine tm₁ tm₂ tr) v Sum.inr_ne_inl
  rw [← h]
  rfl

/-- A halting run of the first machine with output `u`, and a halting run of the second machine
on the translation of `u`, give a halting run of `seqMachine`; it is longer than the two runs
together by the `2 * u.length + 2` steps that move `u`. -/
theorem seqMachine_stepsTo {n₁ n₂ : ℕ} {w : List (tm₁.Γ tm₁.k₀)} {u : List (tm₁.Γ tm₁.k₁)}
    {v : List (tm₂.Γ tm₂.k₁)} (h₁ : StepsTo tm₁.step n₁ (initList tm₁ w) (haltList tm₁ u))
    (h₂ : StepsTo tm₂.step n₂ (initList tm₂ (u.map tr)) (haltList tm₂ v)) :
    StepsTo (seqMachine tm₁ tm₂ tr).step (n₁ + (u.length + 1) + (u.length + 1) + n₂)
      (initList (seqMachine tm₁ tm₂ tr) w) (haltList (seqMachine tm₁ tm₂ tr) v) := by
  rw [seqMachine_initList, seqMachine_haltList]
  -- the run of the first machine
  have r₁ : StepsTo (seqMachine tm₁ tm₂ tr).step n₁ (seqCfg₁ tm₁ tm₂ tr (initList tm₁ w))
      (seqCfg₁ tm₁ tm₂ tr (haltList tm₁ u)) :=
    h₁.map _ fun _ _ hab => seqStep_first tm₁ tm₂ tr hab
  -- its output is moved to the spare stack
  have r₂ := seq_unload_stepsTo tm₁ tm₂ tr tm₂.initialState tm₁.initialState none (fun _ => [])
    (haltList tm₁ u).stk []
  rw [haltList_stk_k₁, update_haltList_stk, List.append_nil] at r₂
  -- and from there to the input stack of the second machine
  have r₃ := seq_reload_stepsTo tm₁ tm₂ tr tm₂.initialState tm₁.initialState none (fun _ => [])
    (fun _ => []) (u.map tr).reverse
  rw [List.reverse_reverse, List.append_nil, ← initList_stk_eq_update, List.length_reverse,
    List.length_map] at r₃
  -- the run of the second machine
  have r₄ : StepsTo (seqMachine tm₁ tm₂ tr).step n₂
      ((initList tm₂ (u.map tr)).lift (tm₁.initialState, none)
        (TM2.liftStk (fun _ => []) fun _ => []))
      ((haltList tm₂ v).lift (tm₁.initialState, none) (TM2.liftStk (fun _ => []) fun _ => [])) :=
    TM2.stepsTo_liftProg tm₂.m (seqNew tm₁ tm₂ tr) _ _ h₂
  exact ((r₁.trans r₂).trans r₃).trans r₄

end Seq

end Turing.FinTM2

namespace Turing.TM2ComputableAux

open StateTransition FinTM2

variable {Γ₀ Γ₁ Γ₂ : Type}

/-- Two machines with their alphabets, run one after the other: the output of the first is the
input of the second. -/
noncomputable def seq (M₁ : TM2ComputableAux Γ₀ Γ₁) (M₂ : TM2ComputableAux Γ₁ Γ₂) :
    TM2ComputableAux Γ₀ Γ₂ where
  tm := seqMachine M₁.tm M₂.tm fun γ => M₂.inputAlphabet.invFun (M₁.outputAlphabet γ)
  inputAlphabet := M₁.inputAlphabet
  outputAlphabet := M₂.outputAlphabet

/-- If the first machine outputs `u` on `w` within `t₁` steps and the second machine outputs `v`
on `u` within `t₂` steps, then the two machines run one after the other output `v` on `w` within
`t₁ + 2 * u.length + 2 + t₂` steps. -/
theorem seq_outputsInTime (M₁ : TM2ComputableAux Γ₀ Γ₁) (M₂ : TM2ComputableAux Γ₁ Γ₂)
    {w : List Γ₀} {u : List Γ₁} {v : List Γ₂} {t₁ t₂ : ℕ}
    (h₁ : Nonempty (TM2OutputsInTime M₁.tm (w.map M₁.inputAlphabet.invFun)
      (some (u.map M₁.outputAlphabet.invFun)) t₁))
    (h₂ : Nonempty (TM2OutputsInTime M₂.tm (u.map M₂.inputAlphabet.invFun)
      (some (v.map M₂.outputAlphabet.invFun)) t₂)) :
    Nonempty (TM2OutputsInTime (M₁.seq M₂).tm (w.map (M₁.seq M₂).inputAlphabet.invFun)
      (some (v.map (M₁.seq M₂).outputAlphabet.invFun)) (t₁ + 2 * u.length + 2 + t₂)) := by
  obtain ⟨n₁, hn₁, r₁⟩ := nonempty_outputsInTime_iff.1 h₁
  obtain ⟨n₂, hn₂, r₂⟩ := nonempty_outputsInTime_iff.1 h₂
  have e : (u.map M₁.outputAlphabet.invFun).map
      (fun γ => M₂.inputAlphabet.invFun (M₁.outputAlphabet γ)) = u.map M₂.inputAlphabet.invFun := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact congrArg M₂.inputAlphabet.invFun (M₁.outputAlphabet.right_inv x)
  rw [← e] at r₂
  have r := seqMachine_stepsTo M₁.tm M₂.tm _ r₁ r₂
  refine nonempty_outputsInTime_iff.2 ⟨_, ?_, r⟩
  rw [List.length_map]
  omega

end Turing.TM2ComputableAux
