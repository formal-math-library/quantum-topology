import Canon.Lemmas.TM2.Run

/-!
# Oracle machines with one query state and one answer state

An oracle machine may have any number of asking labels, each carrying out its own statement
with the answer. Here such a machine is rewritten as a machine with two dedicated labels, a query
state whose statement is the jump to an answer state; the comparison of the runs is with the
tests of the step function of oracle machines.

* `Turing.FinTM2.twoStateQuery tm ask`: the rewritten machine; it keeps the stacks, remembers
  the asking label in its register while it queries, and carries out the statement of that label
  at the answer state.
* `Turing.FinTM2.initList_twoStateQuery`, `Turing.FinTM2.haltList_twoStateQuery`: initial and
  halting configurations correspond.
-/

namespace Turing.FinTM2

variable (tm : FinTM2)

/-- Dispatch at the answer state: among the labels of a list, the one stored in the register is
found, the register forgets it, and the statement of that label is carried out. -/
noncomputable def answerDispatch : List tm.Λ →
    TM2.Stmt (TM2.sumΓ tm.Γ (Empty.elim : Empty → Type)) (tm.Λ ⊕ Bool) (tm.σ × tm.Λ)
  | [] => TM2.Stmt.halt
  | l :: ls =>
    open Classical in
    TM2.Stmt.branch (fun s => decide (s.2 = l))
      (TM2.Stmt.load (fun s => (s.1, tm.main)) (tm.m l).lift) (answerDispatch ls)

/-- The rewriting of a machine with query labels `ask` to one with the query state `Sum.inr true`
and the answer state `Sum.inr false`: a label that asks stores itself in the register and jumps
to the query state, whose statement is the jump to the answer state, where the statement of the
stored label is carried out. -/
noncomputable abbrev twoStateQuery (ask : tm.Λ → Bool) : FinTM2 where
  K := tm.K ⊕ Empty
  kFin := @instFintypeSum _ _ tm.kFin _
  k₀ := Sum.inl tm.k₀
  k₁ := Sum.inl tm.k₁
  Γ := TM2.sumΓ tm.Γ (Empty.elim : Empty → Type)
  Λ := tm.Λ ⊕ Bool
  main := Sum.inl tm.main
  ΛFin := @instFintypeSum _ _ tm.ΛFin _
  σ := tm.σ × tm.Λ
  initialState := (tm.initialState, tm.main)
  σFin := @instFintypeProd _ _ tm.σFin tm.ΛFin
  Γk₀Fin := tm.Γk₀Fin
  m := Sum.elim
    (fun l => if ask l then
        TM2.Stmt.load (fun s => (s.1, l)) (TM2.Stmt.goto fun _ => Sum.inr true)
      else (tm.m l).lift)
    (fun b => if b then TM2.Stmt.goto fun _ => Sum.inr false
      else answerDispatch tm (@Finset.univ tm.Λ tm.ΛFin).toList)

/-- The dispatch finds the stored label. -/
theorem stepAux_answerDispatch {ls : List tm.Λ} {l : tm.Λ} (hl : l ∈ ls) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (T : ∀ k : Empty, List (Empty.elim k)) :
    TM2.stepAux (answerDispatch tm ls) (v, l) (TM2.liftStk S T) =
      (TM2.stepAux (tm.m l) v S).lift tm.main T := by
  induction ls with
  | nil => simp at hl
  | cons l' ls ih =>
    by_cases h : l = l'
    · subst h
      simp [answerDispatch, TM2.stepAux, TM2.stepAux_lift]
    · have hl' : l ∈ ls := (List.mem_cons.1 hl).resolve_left h
      simp [answerDispatch, TM2.stepAux, h, ih hl']

variable (ask : tm.Λ → Bool)

/-- The initial configurations correspond. -/
theorem initList_twoStateQuery (w : List (tm.Γ tm.k₀)) :
    initList (tm.twoStateQuery ask) w = (initList tm w).lift tm.main fun k => k.elim := by
  have h : (initList (tm.twoStateQuery ask) w).stk =
      TM2.liftStk (initList tm w).stk fun k => k.elim := by
    funext k
    rcases k with k | k
    · by_cases h : k = tm.k₀
      · subst h
        exact (initList_stk_k₀ (tm.twoStateQuery ask) w).trans
          (initList_stk_k₀ tm w).symm
      · exact (initList_stk_of_ne (tm.twoStateQuery ask) w
          fun h' => h (Sum.inl.inj h')).trans (initList_stk_of_ne tm w h).symm
    · exact k.elim
  unfold TM2.Cfg.lift
  rw [← h]
  rfl

/-- The halting configurations correspond. -/
theorem haltList_twoStateQuery (u : List (tm.Γ tm.k₁)) :
    haltList (tm.twoStateQuery ask) u = (haltList tm u).lift tm.main fun k => k.elim := by
  have h : (haltList (tm.twoStateQuery ask) u).stk =
      TM2.liftStk (haltList tm u).stk fun k => k.elim := by
    funext k
    rcases k with k | k
    · by_cases h : k = tm.k₁
      · subst h
        exact (haltList_stk_k₁ (tm.twoStateQuery ask) u).trans
          (haltList_stk_k₁ tm u).symm
      · exact (haltList_stk_of_ne (tm.twoStateQuery ask) u
          fun h' => h (Sum.inl.inj h')).trans (haltList_stk_of_ne tm u h).symm
    · exact k.elim
  unfold TM2.Cfg.lift
  rw [← h]
  rfl

end Turing.FinTM2
