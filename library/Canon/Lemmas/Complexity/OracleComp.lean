import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.TM2.Subroutine

/-!
# Composition of oracle machines

An oracle machine `tm₁` that asks queries, and an oracle machine `tm₂` that answers them with the
help of its own oracle, are combined into one oracle machine `Complexity.compMachine`: at the
query state of `tm₁` the word on its query stack is moved to the input stack of `tm₂`, the machine
`tm₂` is run as a subroutine, its output is moved to the answer stack of `tm₁`, and `tm₁` goes
on at its answer state. The query and answer states of the combined machine are those of the copy
of `tm₂`, whose statements are run as those of a subroutine (`Turing.TM2.Stmt.sub`).

* `Complexity.compMachine`: the combined machine.
* `Complexity.callCfg`, `Complexity.returnCfg`: a machine at the beginning and at the end of a call
  as a subroutine. An answer that it has received in an earlier call may still stand on its answer
  stack.
* `Complexity.compStep_query_stepsTo`: a query of `tm₁` is answered by a run of `tm₂`.
* `Complexity.compMachine_stepsTo`: a run of `tm₁` by the strict step
  (`Complexity.strictOracleStep`: every query that is asked is answered), with an oracle whose
  answers `tm₂` computes, gives a run of the combined machine with the same end; it
  is longer by the running times of `tm₂` and by the lengths of the words that are moved.
-/

namespace Complexity

open Turing StateTransition

section AnswerStack

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
  (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))

/-- One oracle step leaves on the answer stack at most `Complexity.TM2.opsBound tm` letters more
than the longer of its previous content and the answer of the oracle. -/
theorem length_oracleStep_answer_le {c c' : tm.Cfg}
    (h : oracleStep tm kq ka qs as O c = some c')
    {B : ℕ} (hB : ∀ u, O (c.stk kq) = some u → u.length ≤ B) :
    (c'.stk ka).length ≤ max (c.stk ka).length B + TM2.opsBound tm := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · have plain : ∀ {c' : tm.Cfg}, TM2.stepAux (tm.m l) v S = c' →
        (c'.stk ka).length ≤ max (S ka).length B + TM2.opsBound tm := by
      rintro c' rfl
      exact (TM2.length_stepAux_le _ _ _ _).trans
        (Nat.add_le_add (le_max_left _ _) (TM2.stackOps_le_opsBound tm l))
    by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm kq ka l as O v S hO] at h
        exact plain (Option.some.inj h)
      | some u =>
        rw [oracleStep_of_answered tm kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        change (Function.update (Function.update S kq []) ka u ka).length ≤ max (S ka).length B + _
        rw [Function.update_self]
        exact le_add_right ((hB u hO).trans (le_max_right _ _))
    · rw [oracleStep_of_ne tm kq ka qs as O hl v S] at h
      exact plain (Option.some.inj h)

/-- One strict step leaves on the answer stack at most `Complexity.TM2.opsBound tm` letters more
than the longer of its previous content and the answer of the oracle. -/
theorem length_strictOracleStep_answer_le {c c' : tm.Cfg}
    (h : strictOracleStep tm kq ka qs as O c = some c')
    {B : ℕ} (hB : ∀ u, O (c.stk kq) = some u → u.length ≤ B) :
    (c'.stk ka).length ≤ max (c.stk ka).length B + TM2.opsBound tm := by
  rcases strictOracleStep_eq_some tm kq ka qs as O h with rfl | h'
  · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
  · exact length_oracleStep_answer_le tm kq ka qs as O h' hB

end AnswerStack

/-- The phases of a subroutine call of `compMachine`. -/
inductive CompPhase
  | unload | reload | clear | fetch | write
  deriving DecidableEq

instance : Fintype CompPhase :=
  ⟨{.unload, .reload, .clear, .fetch, .write}, fun l => by cases l <;> simp⟩

section Machine

variable (tm₁ : FinTM2) (kq₁ ka₁ : tm₁.K) (qs₁ as₁ : tm₁.Λ) (tm₂ : FinTM2)
  (qmap : tm₁.Γ kq₁ → tm₂.Γ tm₂.k₀) (amap : tm₂.Γ tm₂.k₁ → tm₁.Γ ka₁)

/-- The alphabets of the two spare stacks of `compMachine`: the input alphabet of the
subroutine, and the answer alphabet of the calling machine. -/
abbrev compSpareΓ : Bool → Type
  | false => tm₂.Γ tm₂.k₀
  | true => tm₁.Γ ka₁

/-- The alphabets of `compMachine`: the stacks of the calling machine, those of the subroutine,
and two spare stacks. -/
abbrev compΓ : tm₁.K ⊕ (tm₂.K ⊕ Bool) → Type :=
  TM2.sumΓ tm₁.Γ (TM2.sumΓ tm₂.Γ (compSpareΓ tm₁ ka₁ tm₂))

/-- The labels of `compMachine`: the labels of the calling machine, those of the subroutine and
the five phases of a call. -/
abbrev CompΛ : Type := tm₁.Λ ⊕ (tm₂.Λ ⊕ CompPhase)

/-- The states of `compMachine`: the states of the two machines and two registers for the
letters that are being moved. -/
abbrev Compσ : Type := tm₁.σ × tm₂.σ × Option (tm₂.Γ tm₂.k₀) × Option (tm₁.Γ ka₁)

variable [Fintype (tm₁.Γ ka₁)]

/-- The program of `compMachine`. A call does not reset the subroutine: it starts with the state
and the stacks that the call before has left. So the subroutine is meant to halt as
`Complexity.returnCfg` says, in its initial state and with every stack but the output stack and
the answer stack empty; then each call starts as `Complexity.callCfg` says
(`compStep_query_stepsTo`). -/
noncomputable def compProg :
    CompΛ tm₁ tm₂ → TM2.Stmt (compΓ tm₁ ka₁ tm₂) (CompΛ tm₁ tm₂) (Compσ tm₁ ka₁ tm₂)
  | .inl l =>
    open Classical in
    if l = qs₁ then TM2.Stmt.goto fun _ => .inr (.inr .unload) else (tm₁.m l).lift
  | .inr (.inl l₂) => (tm₂.m l₂).sub (.inr (.inr .fetch)) fun l' => .inr (.inl l')
  | .inr (.inr .unload) =>
    TM2.Stmt.pop (Γ := compΓ tm₁ ka₁ tm₂) (.inl kq₁)
      (fun s o => (s.1, s.2.1, o.map qmap, s.2.2.2))
      (TM2.Stmt.pushCases (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr false)) (fun s => s.2.2.1)
        (TM2.Stmt.goto fun _ => .inr (.inr .unload))
        (TM2.Stmt.goto fun _ => .inr (.inr .reload))
        (@Finset.univ _ tm₂.Γk₀Fin).toList)
  | .inr (.inr .reload) =>
    TM2.Stmt.pop (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr false))
      (fun s o => (s.1, s.2.1, o, s.2.2.2))
      (TM2.Stmt.pushCases (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inl tm₂.k₀)) (fun s => s.2.2.1)
        (TM2.Stmt.goto fun _ => .inr (.inr .reload))
        (TM2.Stmt.goto fun _ => .inr (.inr .clear))
        (@Finset.univ _ tm₂.Γk₀Fin).toList)
  | .inr (.inr .clear) =>
    TM2.Stmt.pop (Γ := compΓ tm₁ ka₁ tm₂) (.inl ka₁)
      (fun s o => (s.1, s.2.1, s.2.2.1, o))
      (TM2.Stmt.branch (fun s => s.2.2.2.isSome)
        (TM2.Stmt.goto fun _ => .inr (.inr .clear))
        (TM2.Stmt.goto fun _ => .inr (.inl tm₂.main)))
  | .inr (.inr .fetch) =>
    TM2.Stmt.pop (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inl tm₂.k₁))
      (fun s o => (s.1, s.2.1, s.2.2.1, o.map amap))
      (TM2.Stmt.pushCases (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr true)) (fun s => s.2.2.2)
        (TM2.Stmt.goto fun _ => .inr (.inr .fetch))
        (TM2.Stmt.goto fun _ => .inr (.inr .write))
        (Finset.univ : Finset (tm₁.Γ ka₁)).toList)
  | .inr (.inr .write) =>
    TM2.Stmt.pop (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr true))
      (fun s o => (s.1, s.2.1, s.2.2.1, o))
      (TM2.Stmt.pushCases (Γ := compΓ tm₁ ka₁ tm₂) (.inl ka₁) (fun s => s.2.2.2)
        (TM2.Stmt.goto fun _ => .inr (.inr .write))
        (TM2.Stmt.goto fun _ => .inl as₁)
        (Finset.univ : Finset (tm₁.Γ ka₁)).toList)

/-- The machine `tm₁` with the machine `tm₂` as a subroutine that answers its queries: at a
query state `qs₁` of `tm₁` the word on the query stack `kq₁` is translated by
`qmap` and moved to the input stack of `tm₂`, the answer stack `ka₁` is emptied, `tm₂` is run,
its output is translated by `amap` and moved to `ka₁`, and control passes to the answer state
`as₁`. Nothing resets `tm₂` between two calls: it has to halt as `Complexity.returnCfg` says. -/
noncomputable def compMachine : FinTM2 where
  K := tm₁.K ⊕ (tm₂.K ⊕ Bool)
  kFin := @instFintypeSum _ _ tm₁.kFin (@instFintypeSum _ _ tm₂.kFin _)
  k₀ := .inl tm₁.k₀
  k₁ := .inl tm₁.k₁
  Γ := compΓ tm₁ ka₁ tm₂
  Λ := CompΛ tm₁ tm₂
  main := .inl tm₁.main
  ΛFin := @instFintypeSum _ _ tm₁.ΛFin (@instFintypeSum _ _ tm₂.ΛFin _)
  σ := Compσ tm₁ ka₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none, none)
  σFin := @instFintypeProd _ _ tm₁.σFin (@instFintypeProd _ _ tm₂.σFin
    (@instFintypeProd _ _ (@instFintypeOption _ tm₂.Γk₀Fin) _))
  Γk₀Fin := tm₁.Γk₀Fin
  m := compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap

end Machine

/-- A machine called as a subroutine with the word `w`: it is in its initial state, `w` is on its
input stack and its other stacks are empty, but for the answer stack `ka`, which holds what the call
before has left there. -/
def callCfg (tm : FinTM2) (ka : tm.K) (J : List (tm.Γ ka)) (w : List (tm.Γ tm.k₀)) : tm.Cfg :=
  ⟨some tm.main, tm.initialState, Function.update (Function.update (fun _ => []) ka J) tm.k₀ w⟩

/-- A machine that returns the word `u` from a call: it has halted in its initial state, `u` is on
its output stack and its other stacks are empty, but for the answer stack `ka`. -/
def returnCfg (tm : FinTM2) (ka : tm.K) (J : List (tm.Γ ka)) (u : List (tm.Γ tm.k₁)) : tm.Cfg :=
  ⟨none, tm.initialState, Function.update (Function.update (fun _ => []) ka J) tm.k₁ u⟩

/-- A machine called with nothing on its answer stack is in an initial configuration. -/
theorem callCfg_nil (tm : FinTM2) (ka : tm.K) (w : List (tm.Γ tm.k₀)) :
    callCfg tm ka [] w = initList tm w := by
  have : Function.update (Function.update (fun _ => [] : ∀ k, List (tm.Γ k)) ka []) tm.k₀ w =
      (initList tm w).stk := by
    rw [Function.update_eq_self ka (fun _ => [] : ∀ k, List (tm.Γ k))]
    funext k
    by_cases h : k = tm.k₀
    · subst h
      rw [FinTM2.initList_stk_k₀, Function.update_self]
    · rw [FinTM2.initList_stk_of_ne tm w h, Function.update_of_ne h]
  unfold callCfg
  rw [this]
  rfl

/-- A machine that returns from a call with nothing on its answer stack is in a halting
configuration. -/
theorem returnCfg_nil (tm : FinTM2) (ka : tm.K) (u : List (tm.Γ tm.k₁)) :
    returnCfg tm ka [] u = haltList tm u := by
  have : Function.update (Function.update (fun _ => [] : ∀ k, List (tm.Γ k)) ka []) tm.k₁ u =
      (haltList tm u).stk := by
    rw [Function.update_eq_self ka (fun _ => [] : ∀ k, List (tm.Γ k))]
    funext k
    by_cases h : k = tm.k₁
    · subst h
      rw [FinTM2.haltList_stk_k₁, Function.update_self]
    · rw [FinTM2.haltList_stk_of_ne tm u h, Function.update_of_ne h]
  unfold returnCfg
  rw [this]
  rfl

/-- When a machine is called, its output stack is no longer than the word that it is called with. -/
theorem length_callCfg_stk_le (tm : FinTM2) {ka : tm.K} (h : ka ≠ tm.k₁) (J : List (tm.Γ ka))
    (w : List (tm.Γ tm.k₀)) : ((callCfg tm ka J w).stk tm.k₁).length ≤ w.length := by
  change (Function.update (Function.update (fun _ => []) ka J) tm.k₀ w tm.k₁).length ≤ w.length
  by_cases e : tm.k₁ = tm.k₀
  · rw [e, Function.update_self]
  · rw [Function.update_of_ne e, Function.update_of_ne h.symm]
    exact Nat.zero_le _

section Steps

variable (tm₁ : FinTM2) (kq₁ ka₁ : tm₁.K) (qs₁ as₁ : tm₁.Λ) (tm₂ : FinTM2)
  (kq₂ ka₂ : tm₂.K) (qs₂ as₂ : tm₂.Λ) (qmap : tm₁.Γ kq₁ → tm₂.Γ tm₂.k₀)
  (amap : tm₂.Γ tm₂.k₁ → tm₁.Γ ka₁) [Fintype (tm₁.Γ ka₁)]
  (O : List (tm₂.Γ kq₂) → Option (List (tm₂.Γ ka₂)))

/-- The contents of the two spare stacks of `compMachine`. -/
def compSpare (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    ∀ b, List (compSpareΓ tm₁ ka₁ tm₂ b)
  | false => Tq
  | true => Ta

/-- The stacks of `compMachine`: those of the calling machine, those of the subroutine, and the
two spare stacks. -/
def compStk (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀))
    (Ta : List (tm₁.Γ ka₁)) : ∀ k, List (compΓ tm₁ ka₁ tm₂ k) :=
  TM2.liftStk S₁ (TM2.liftStk S₂ (compSpare tm₁ ka₁ tm₂ Tq Ta))

omit [Fintype (tm₁.Γ ka₁)] in
theorem update_compStk_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) (k : tm₁.K) (l : List (tm₁.Γ k)) :
    Function.update (compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta) (.inl k) l =
      compStk tm₁ ka₁ tm₂ (Function.update S₁ k l) S₂ Tq Ta := by
  simp [compStk]

omit [Fintype (tm₁.Γ ka₁)] in
theorem update_compStk_inr_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) (k : tm₂.K) (l : List (tm₂.Γ k)) :
    Function.update (compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta) (.inr (.inl k)) l =
      compStk tm₁ ka₁ tm₂ S₁ (Function.update S₂ k l) Tq Ta := by
  simp [compStk]

omit [Fintype (tm₁.Γ ka₁)] in
theorem update_compStk_false (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) (l : List (tm₂.Γ tm₂.k₀)) :
    Function.update (compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta) (.inr (.inr false)) l =
      compStk tm₁ ka₁ tm₂ S₁ S₂ l Ta := by
  have : Function.update (compSpare tm₁ ka₁ tm₂ Tq Ta) false l = compSpare tm₁ ka₁ tm₂ l Ta := by
    funext b
    cases b <;> rfl
  simp [compStk, this]

omit [Fintype (tm₁.Γ ka₁)] in
theorem update_compStk_true (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) (l : List (tm₁.Γ ka₁)) :
    Function.update (compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta) (.inr (.inr true)) l =
      compStk tm₁ ka₁ tm₂ S₁ S₂ Tq l := by
  have : Function.update (compSpare tm₁ ka₁ tm₂ Tq Ta) true l = compSpare tm₁ ka₁ tm₂ Tq l := by
    funext b
    cases b <;> rfl
  simp [compStk, this]

variable {tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap} in
/-- The configuration of `compMachine` at the label `l`, with the states `v` and `s₂` of the two
machines, the registers `rq` and `ra`, and the given stacks. -/
def compCfg (l : Option (CompΛ tm₁ tm₂)) (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg :=
  ⟨l, (v, s₂, rq, ra), compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta⟩

/-- The step function of `compMachine` run with the oracle `O` of the subroutine. -/
noncomputable def compStep : (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg →
    Option (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg :=
  oracleStep (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) (.inr (.inl kq₂)) (.inr (.inl ka₂))
    (.inr (.inl qs₂)) (.inr (.inl as₂)) O

/-- At a label of the calling machine other than its query state, `compMachine` carries out the
statement of the label. -/
theorem compStep_inl_of_ne {l : tm₁.Λ} (h : l ≠ qs₁) (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inl l)) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg ((TM2.stepAux (tm₁.m l) v S₁).l.map .inl)
        (TM2.stepAux (tm₁.m l) v S₁).var s₂ rq ra (TM2.stepAux (tm₁.m l) v S₁).stk S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O (l := .inl l)
    nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inl l)) _ _ = _
  simp only [compProg, if_neg h]
  exact TM2.stepAux_lift _ _ _ _ _

/-- At the query state of the calling machine, `compMachine` starts a subroutine call. -/
theorem compStep_inl_query (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inl qs₁)) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .unload))) v s₂ rq ra S₁ S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O (l := .inl qs₁)
    nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inl qs₁)) _ _ = _
  simp only [compProg, if_true]
  rfl

/-- Unloading: a letter of the query is translated and moved to the first spare stack. -/
theorem compStep_unload_cons (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    {γ : tm₁.Γ kq₁} {x : List (tm₁.Γ kq₁)} (hx : S₁ kq₁ = γ :: x) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .unload))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .unload))) v s₂ (some (qmap γ)) ra
        (Function.update S₁ kq₁ x) S₂ (qmap γ :: Tq) Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .unload)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .unload))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inl kq₁) = γ :: x := hx
  simp only [compProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some,
    update_compStk_inl]
  refine (TM2.stepAux_pushCases_some (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr false))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.1) _ _ (γ := qmap γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm₂.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_compStk_false]
  rfl

/-- Unloading ends when the query stack is exhausted. -/
theorem compStep_unload_nil (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (hx : S₁ kq₁ = []) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .unload))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .reload))) v s₂ none ra
        (Function.update S₁ kq₁ []) S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .unload)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .unload))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inl kq₁) = [] := hx
  simp only [compProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none,
    update_compStk_inl]
  refine (TM2.stepAux_pushCases_none (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr false))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.1) _ _ _ rfl _).trans ?_
  rfl

/-- Reloading: a letter of the first spare stack is moved to the input stack of the
subroutine. -/
theorem compStep_reload_cons (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (γ : tm₂.Γ tm₂.k₀) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .reload))) v s₂ rq ra S₁ S₂ (γ :: Tq) Ta) =
      some (compCfg (some (.inr (.inr .reload))) v s₂ (some γ) ra S₁
        (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)) Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .reload)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .reload))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ (γ :: Tq) Ta (.inr (.inr false)) = γ :: Tq := rfl
  simp only [compProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_compStk_false]
  refine (TM2.stepAux_pushCases_some (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inl tm₂.k₀))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.1) _ _ (γ := γ) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm₂.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_compStk_inr_inl]
  rfl

/-- Reloading ends when the first spare stack is exhausted. -/
theorem compStep_reload_nil (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Ta : List (tm₁.Γ ka₁)) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .reload))) v s₂ rq ra S₁ S₂ [] Ta) =
      some (compCfg (some (.inr (.inr .clear))) v s₂ none ra S₁ S₂ [] Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .reload)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .reload))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ [] Ta (.inr (.inr false)) = [] := rfl
  simp only [compProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_compStk_false]
  refine (TM2.stepAux_pushCases_none (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inl tm₂.k₀))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.1) _ _ _ rfl _).trans ?_
  rfl

/-- Clearing: a letter of the old answer is removed. -/
theorem compStep_clear_cons (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    {γ : tm₁.Γ ka₁} {a : List (tm₁.Γ ka₁)} (ha : S₁ ka₁ = γ :: a) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .clear))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .clear))) v s₂ rq (some γ)
        (Function.update S₁ ka₁ a) S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .clear)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .clear))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inl ka₁) = γ :: a := ha
  simp only [compProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_compStk_inl,
    Option.isSome_some, cond_true]
  rfl

/-- Clearing ends when the answer stack is empty: the subroutine starts. -/
theorem compStep_clear_nil (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (ha : S₁ ka₁ = []) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .clear))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inl tm₂.main))) v s₂ rq none
        (Function.update S₁ ka₁ []) S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .clear)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .clear))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inl ka₁) = [] := ha
  simp only [compProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_compStk_inl,
    Option.isSome_none, cond_false]
  rfl

/-- Fetching: a letter of the output of the subroutine is translated and moved to the second
spare stack. -/
theorem compStep_fetch_cons (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    {γ : tm₂.Γ tm₂.k₁} {u : List (tm₂.Γ tm₂.k₁)} (hu : S₂ tm₂.k₁ = γ :: u) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .fetch))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .fetch))) v s₂ rq (some (amap γ)) S₁
        (Function.update S₂ tm₂.k₁ u) Tq (amap γ :: Ta)) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .fetch)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .fetch))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inr (.inl tm₂.k₁)) = γ :: u := hu
  simp only [compProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some,
    update_compStk_inr_inl]
  refine (TM2.stepAux_pushCases_some (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr true))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.2) _ _ (γ := amap γ) rfl
    ((Finset.mem_toList).2 (Finset.mem_univ _)) _).trans ?_
  simp only [TM2.stepAux, update_compStk_true]
  rfl

/-- Fetching ends when the output stack of the subroutine is exhausted. -/
theorem compStep_fetch_nil (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (hu : S₂ tm₂.k₁ = []) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .fetch))) v s₂ rq ra S₁ S₂ Tq Ta) =
      some (compCfg (some (.inr (.inr .write))) v s₂ rq none S₁
        (Function.update S₂ tm₂.k₁ []) Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .fetch)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .fetch))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta (.inr (.inl tm₂.k₁)) = [] := hu
  simp only [compProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none,
    update_compStk_inr_inl]
  refine (TM2.stepAux_pushCases_none (Γ := compΓ tm₁ ka₁ tm₂) (.inr (.inr true))
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.2) _ _ _ rfl _).trans ?_
  rfl

/-- Writing: a letter of the second spare stack is moved to the answer stack. -/
theorem compStep_write_cons (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (γ : tm₁.Γ ka₁) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .write))) v s₂ rq ra S₁ S₂ Tq (γ :: Ta)) =
      some (compCfg (some (.inr (.inr .write))) v s₂ rq (some γ)
        (Function.update S₁ ka₁ (γ :: S₁ ka₁)) S₂ Tq Ta) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .write)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .write))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq (γ :: Ta) (.inr (.inr true)) = γ :: Ta := rfl
  simp only [compProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_compStk_true]
  refine (TM2.stepAux_pushCases_some (Γ := compΓ tm₁ ka₁ tm₂) (.inl ka₁)
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.2) _ _ (γ := γ) rfl
    ((Finset.mem_toList).2 (Finset.mem_univ _)) _).trans ?_
  simp only [TM2.stepAux, update_compStk_inl]
  rfl

/-- Writing ends when the second spare stack is exhausted: control passes to the answer
state of the calling machine. -/
theorem compStep_write_nil (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compCfg (some (.inr (.inr .write))) v s₂ rq ra S₁ S₂ Tq []) =
      some (compCfg (some (.inl as₁)) v s₂ rq none S₁ S₂ Tq []) := by
  refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
    (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
    (l := .inr (.inr .write)) nofun _ _).trans (congrArg some ?_)
  change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inr .write))) _ _ = _
  have hS : compStk tm₁ ka₁ tm₂ S₁ S₂ Tq [] (.inr (.inr true)) = [] := rfl
  simp only [compProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_compStk_true]
  refine (TM2.stepAux_pushCases_none (Γ := compΓ tm₁ ka₁ tm₂) (.inl ka₁)
    (fun s : Compσ tm₁ ka₁ tm₂ => s.2.2.2) _ _ _ rfl _).trans ?_
  rfl

/-- The configuration of `compMachine` during a run of the subroutine called at the label `l`:
the subroutine is in the configuration `c`; where it has halted, `compMachine` is about to fetch
its output. -/
def compSubCfg (v : tm₁.σ) (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁))
    (S₁ : ∀ k, List (tm₁.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁))
    (c : tm₂.Cfg) : (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg :=
  compCfg (some (c.l.elim (.inr (.inr .fetch)) fun l' => .inr (.inl l'))) v c.var rq ra S₁
    c.stk Tq Ta

/-- A step of the subroutine, with its oracle, is a step of `compMachine`. -/
theorem compStep_sub (v : tm₁.σ) (rq : Option (tm₂.Γ tm₂.k₀))
    (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀))
    (Ta : List (tm₁.Γ ka₁)) {c c' : tm₂.Cfg} (h : oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O c = some c') :
    compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
        (compSubCfg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap v rq ra S₁ Tq Ta c) =
      some (compSubCfg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap v rq ra S₁ Tq Ta c') := by
  obtain ⟨_ | l₂, s₂, S₂⟩ := c
  · cases h
  · by_cases hl : l₂ = qs₂
    · subst hl
      cases hO : O (S₂ kq₂) with
      | none =>
        rw [oracleStep_of_unanswered tm₂ kq₂ ka₂ l₂ as₂ O s₂ S₂ hO] at h
        obtain rfl := Option.some.inj h
        refine (oracleStep_of_unanswered (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
          (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl l₂)) (.inr (.inl as₂)) O
          _ _ hO).trans (congrArg some ?_)
        change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inl l₂))) _ _ = _
        exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _
      | some u =>
        rw [oracleStep_of_answered tm₂ kq₂ ka₂ l₂ as₂ O s₂ S₂ hO] at h
        obtain rfl := Option.some.inj h
        refine (oracleStep_of_answered (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
          (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl l₂)) (.inr (.inl as₂)) O
          _ _ (u := u) hO).trans (congrArg some ?_)
        have e : Function.update (Function.update (compStk tm₁ ka₁ tm₂ S₁ S₂ Tq Ta)
            (.inr (.inl kq₂)) []) (.inr (.inl ka₂)) u =
            compStk tm₁ ka₁ tm₂ S₁ (Function.update (Function.update S₂ kq₂ []) ka₂ u) Tq Ta := by
          rw [update_compStk_inr_inl, update_compStk_inr_inl]
        exact congrArg (fun R => (⟨some (.inr (.inl as₂)), (v, s₂, rq, ra), R⟩ :
          (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg)) e
    · rw [oracleStep_of_ne tm₂ kq₂ ka₂ qs₂ as₂ O hl s₂ S₂] at h
      obtain rfl := Option.some.inj h
      refine (oracleStep_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap)
        (.inr (.inl kq₂)) (.inr (.inl ka₂)) (.inr (.inl qs₂)) (.inr (.inl as₂)) O
        (l := .inr (.inl l₂)) (fun h => hl (Sum.inl.inj (Sum.inr.inj h))) _ _).trans
        (congrArg some ?_)
      change TM2.stepAux (compProg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap (.inr (.inl l₂))) _ _ = _
      exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- A run of the subroutine, with its oracle, is a run of `compMachine`. -/
theorem compStep_sub_stepsTo (v : tm₁.σ) (rq : Option (tm₂.Γ tm₂.k₀))
    (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀))
    (Ta : List (tm₁.Γ ka₁)) {n : ℕ} {c c' : tm₂.Cfg}
    (h : StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n c c') :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        n (compSubCfg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap v rq ra S₁ Tq Ta c)
      (compSubCfg tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap v rq ra S₁ Tq Ta c') :=
  h.map _ fun _ _ hab => compStep_sub tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v rq ra S₁
    Tq Ta hab

/-- The unloading loop moves the whole query, translated and mirrored, to the first spare
stack. -/
theorem compStep_unload_stepsTo (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        ((S₁ kq₁).length + 1)
      (compCfg (some (.inr (.inr .unload))) v s₂ rq ra S₁ S₂ Tq Ta)
      (compCfg (some (.inr (.inr .reload))) v s₂ none ra (Function.update S₁ kq₁ []) S₂
        (((S₁ kq₁).map qmap).reverse ++ Tq) Ta) := by
  generalize hx : S₁ kq₁ = x
  induction x generalizing S₁ rq Tq with
  | nil =>
    exact StepsTo.single (compStep_unload_nil tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta hx)
  | cons γ x ih =>
    have h := StepsTo.head (compStep_unload_cons tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta hx)
      (ih (some (qmap γ)) (Function.update S₁ kq₁ x) (qmap γ :: Tq) (Function.update_self _ _ _))
    simpa using h

/-- The reloading loop moves the first spare stack, mirrored, to the input stack of the
subroutine. -/
theorem compStep_reload_stepsTo (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        (Tq.length + 1)
      (compCfg (some (.inr (.inr .reload))) v s₂ rq ra S₁ S₂ Tq Ta)
      (compCfg (some (.inr (.inr .clear))) v s₂ none ra S₁
        (Function.update S₂ tm₂.k₀ (Tq.reverse ++ S₂ tm₂.k₀)) [] Ta) := by
  induction Tq generalizing S₂ rq with
  | nil =>
    have h := StepsTo.single (compStep_reload_nil tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Ta)
    simpa using h
  | cons γ t ih =>
    have h := StepsTo.head (compStep_reload_cons tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ t Ta γ)
      (ih (some γ) (Function.update S₂ tm₂.k₀ (γ :: S₂ tm₂.k₀)))
    simpa using h

/-- The clearing loop empties the answer stack and starts the subroutine. -/
theorem compStep_clear_stepsTo (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        ((S₁ ka₁).length + 1)
      (compCfg (some (.inr (.inr .clear))) v s₂ rq ra S₁ S₂ Tq Ta)
      (compCfg (some (.inr (.inl tm₂.main))) v s₂ rq none (Function.update S₁ ka₁ []) S₂ Tq
        Ta) := by
  generalize ha : S₁ ka₁ = a
  induction a generalizing S₁ ra with
  | nil =>
    exact StepsTo.single (compStep_clear_nil tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta ha)
  | cons γ a ih =>
    have h := StepsTo.head (compStep_clear_cons tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta ha)
      (ih (some γ) (Function.update S₁ ka₁ a) (Function.update_self _ _ _))
    simpa using h

/-- The fetching loop moves the output of the subroutine, translated and mirrored, to the
second spare stack. -/
theorem compStep_fetch_stepsTo (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        ((S₂ tm₂.k₁).length + 1)
      (compCfg (some (.inr (.inr .fetch))) v s₂ rq ra S₁ S₂ Tq Ta)
      (compCfg (some (.inr (.inr .write))) v s₂ rq none S₁ (Function.update S₂ tm₂.k₁ []) Tq
        (((S₂ tm₂.k₁).map amap).reverse ++ Ta)) := by
  generalize hu : S₂ tm₂.k₁ = u
  induction u generalizing S₂ ra Ta with
  | nil =>
    exact StepsTo.single (compStep_fetch_nil tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta hu)
  | cons γ u ih =>
    have h := StepsTo.head (compStep_fetch_cons tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq Ta hu)
      (ih (some (amap γ)) (Function.update S₂ tm₂.k₁ u) (amap γ :: Ta)
        (Function.update_self _ _ _))
    simpa using h

/-- The writing loop moves the second spare stack, mirrored, to the answer stack, and passes
to the answer state of the calling machine. -/
theorem compStep_write_stepsTo (v : tm₁.σ) (s₂ : tm₂.σ)
    (rq : Option (tm₂.Γ tm₂.k₀)) (ra : Option (tm₁.Γ ka₁)) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (Tq : List (tm₂.Γ tm₂.k₀)) (Ta : List (tm₁.Γ ka₁)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
        (Ta.length + 1)
      (compCfg (some (.inr (.inr .write))) v s₂ rq ra S₁ S₂ Tq Ta)
      (compCfg (some (.inl as₁)) v s₂ rq none (Function.update S₁ ka₁ (Ta.reverse ++ S₁ ka₁)) S₂
        Tq []) := by
  induction Ta generalizing S₁ ra with
  | nil =>
    have h := StepsTo.single (compStep_write_nil tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq)
    simpa using h
  | cons γ t ih =>
    have h := StepsTo.head (compStep_write_cons tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O
      v s₂ rq ra S₁ S₂ Tq t γ)
      (ih (some γ) (Function.update S₁ ka₁ (γ :: S₁ ka₁)))
    simpa using h

/-- A query of the calling machine, answered by a run of the subroutine: if the subroutine, called
with the translated query, returns `u₂` after `n₂` steps, then `compMachine` passes from the query
label to the configuration that the calling machine reaches when the oracle answers the translation
of `u₂`. The call takes `n₂` steps and the time to move the words. -/
theorem compStep_query_stepsTo (hk₀ : ka₂ ≠ tm₂.k₀) (hk₁ : ka₂ ≠ tm₂.k₁) (v : tm₁.σ)
    (S₁ : ∀ k, List (tm₁.Γ k)) {J J' : List (tm₂.Γ ka₂)} {u₂ : List (tm₂.Γ tm₂.k₁)} {n₂ : ℕ}
    (hrun : StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n₂
      (callCfg tm₂ ka₂ J ((S₁ kq₁).map qmap)) (returnCfg tm₂ ka₂ J' u₂)) :
    StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
      (2 * (S₁ kq₁).length + (Function.update S₁ kq₁ [] ka₁).length + 2 * u₂.length + n₂ + 6)
      (compCfg (some (.inl qs₁)) v tm₂.initialState none none S₁
        (Function.update (fun _ => []) ka₂ J) [] [])
      (compCfg (some (.inl as₁)) v tm₂.initialState none none
        (Function.update (Function.update S₁ kq₁ []) ka₁ (u₂.map amap))
        (Function.update (fun _ => []) ka₂ J') [] []) := by
  have h₁ := compStep_inl_query tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none S₁ (Function.update (fun _ => []) ka₂ J) [] []
  have h₂ := compStep_unload_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none S₁ (Function.update (fun _ => []) ka₂ J) [] []
  have h₃ := compStep_reload_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none (Function.update S₁ kq₁ []) (Function.update (fun _ => []) ka₂ J)
    (((S₁ kq₁).map qmap).reverse ++ []) []
  have h₄ := compStep_clear_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none (Function.update S₁ kq₁ [])
    (Function.update (Function.update (fun _ => []) ka₂ J) tm₂.k₀ ((S₁ kq₁).map qmap)) [] []
  have h₅ := compStep_sub_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v none none
    (Function.update (Function.update S₁ kq₁ []) ka₁ []) [] [] hrun
  have h₆ := compStep_fetch_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none (Function.update (Function.update S₁ kq₁ []) ka₁ [])
    (Function.update (Function.update (fun _ => []) ka₂ J') tm₂.k₁ u₂) [] []
  have h₇ := compStep_write_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O v
    tm₂.initialState none none (Function.update (Function.update S₁ kq₁ []) ka₁ [])
    (Function.update (fun _ => []) ka₂ J') [] ((u₂.map amap).reverse ++ [])
  have e₀ : Function.update (fun _ => [] : ∀ k, List (tm₂.Γ k)) ka₂ J tm₂.k₀ = [] :=
    Function.update_of_ne hk₀.symm _ _
  have e₁ : Function.update (Function.update (fun _ => [] : ∀ k, List (tm₂.Γ k)) ka₂ J') tm₂.k₁ [] =
      Function.update (fun _ => []) ka₂ J' := by
    rw [Function.update_comm hk₁,
      Function.update_eq_self tm₂.k₁ (fun _ => [] : ∀ k, List (tm₂.Γ k))]
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map,
    Function.update_self, Function.update_idem, e₀, e₁] at h₂ h₃ h₆ h₇
  have H := StepsTo.head h₁ (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))
  convert H using 1
  omega

/-- The configuration of `compMachine` that stands for a configuration of the calling machine
outside a call: the subroutine is at rest, with its stacks empty but for what the last call has
left on its answer stack, and the registers and the spare stacks are empty. -/
def compEmb (J : List (tm₂.Γ ka₂)) (c : tm₁.Cfg) :
    (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap).Cfg :=
  compCfg (c.l.map .inl) c.var tm₂.initialState none none c.stk
    (Function.update (fun _ => []) ka₂ J) [] []

/-- The initial configurations of `compMachine` are those of the calling machine. -/
theorem compEmb_initList (w : List (tm₁.Γ tm₁.k₀)) :
    compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap [] (initList tm₁ w) =
      initList (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w := by
  have h : compStk tm₁ ka₁ tm₂ (initList tm₁ w).stk (fun _ => []) [] [] =
      (initList (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w).stk := by
    funext k
    rcases k with k | k | b
    · by_cases h : k = tm₁.k₀
      · subst h
        exact (FinTM2.initList_stk_k₀ tm₁ w).trans
          (FinTM2.initList_stk_k₀ (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w).symm
      · exact (FinTM2.initList_stk_of_ne tm₁ w h).trans
          (FinTM2.initList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w
            fun h' => h (Sum.inl.inj h')).symm
    · exact (FinTM2.initList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w
        (k := (Sum.inr (Sum.inl k) : tm₁.K ⊕ (tm₂.K ⊕ Bool))) Sum.inr_ne_inl).symm
    · refine Eq.trans ?_ (FinTM2.initList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w
        (k := (Sum.inr (Sum.inr b) : tm₁.K ⊕ (tm₂.K ⊕ Bool))) Sum.inr_ne_inl).symm
      cases b <;> rfl
  unfold compEmb compCfg
  rw [Function.update_eq_self ka₂ (fun _ => [] : ∀ k, List (tm₂.Γ k)), h]
  rfl

/-- The halting configurations of `compMachine` are those of the calling machine, when the
subroutine has left nothing on its answer stack. -/
theorem compEmb_haltList (u : List (tm₁.Γ tm₁.k₁)) :
    compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap [] (haltList tm₁ u) =
      haltList (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u := by
  have h : compStk tm₁ ka₁ tm₂ (haltList tm₁ u).stk (fun _ => []) [] [] =
      (haltList (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u).stk := by
    funext k
    rcases k with k | k | b
    · by_cases h : k = tm₁.k₁
      · subst h
        exact (FinTM2.haltList_stk_k₁ tm₁ u).trans
          (FinTM2.haltList_stk_k₁ (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u).symm
      · exact (FinTM2.haltList_stk_of_ne tm₁ u h).trans
          (FinTM2.haltList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u
            fun h' => h (Sum.inl.inj h')).symm
    · exact (FinTM2.haltList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u
        (k := (Sum.inr (Sum.inl k) : tm₁.K ⊕ (tm₂.K ⊕ Bool))) Sum.inr_ne_inl).symm
    · refine Eq.trans ?_ (FinTM2.haltList_stk_of_ne (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) u
        (k := (Sum.inr (Sum.inr b) : tm₁.K ⊕ (tm₂.K ⊕ Bool))) Sum.inr_ne_inl).symm
      cases b <;> rfl
  unfold compEmb compCfg
  rw [Function.update_eq_self ka₂ (fun _ => [] : ∀ k, List (tm₂.Γ k)), h]
  rfl

/-- One step of the calling machine, run by the strict step with an oracle whose answer to the
present query is computed by the subroutine within `t` steps and has at most `B` letters, is
simulated by `compMachine`; a step in which the calling machine is blocked at an unanswered query
is simulated by no step at all. -/
theorem compEmb_strictOracleStep (hk₀ : ka₂ ≠ tm₂.k₀) (hk₁ : ka₂ ≠ tm₂.k₁)
    {O₁ : List (tm₁.Γ kq₁) → Option (List (tm₁.Γ ka₁))}
    {c c' : tm₁.Cfg} (h : strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁ O₁ c = some c') {t B : ℕ}
    {P : List (tm₂.Γ ka₂) → Prop} {J : List (tm₂.Γ ka₂)} (hJ : P J)
    (hO : ∀ u, O₁ (c.stk kq₁) = some u →
      ∃ (u₂ : List (tm₂.Γ tm₂.k₁)) (n₂ : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧
        u₂.map amap = u ∧ n₂ ≤ t ∧ u₂.length ≤ B ∧
          StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n₂
            (callCfg tm₂ ka₂ J ((c.stk kq₁).map qmap)) (returnCfg tm₂ ka₂ J' u₂)) :
    ∃ (N : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧
      N ≤ 2 * (c.stk kq₁).length + (c.stk ka₁).length + 2 * B + t + 6 ∧
      StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
          N (compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap J c)
        (compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap J' c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · by_cases hl : l = qs₁
    · subst hl
      cases hO₁ : O₁ (S kq₁) with
      | none =>
        have h' : strictOracleStep tm₁ kq₁ ka₁ l as₁ O₁ ⟨some l, v, S⟩ = some ⟨some l, v, S⟩ := by
          simp [strictOracleStep, hO₁]
        obtain rfl := Option.some.inj (h'.symm.trans h)
        exact ⟨0, J, hJ, Nat.zero_le _, StepsTo.refl _ _⟩
      | some u =>
        obtain ⟨u₂, n₂, J', hJ', rfl, hn₂, hu₂, hrun⟩ := hO u hO₁
        rw [strictOracleStep_of_answered tm₁ kq₁ ka₁ l as₁ O₁ v S hO₁] at h
        obtain rfl := Option.some.inj h
        refine ⟨_, J', hJ', ?_, compStep_query_stepsTo tm₁ kq₁ ka₁ l as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap
          amap O hk₀ hk₁ v S hrun⟩
        have h₁ : (Function.update S kq₁ [] ka₁).length ≤ (S ka₁).length := by
          by_cases e : ka₁ = kq₁
          · subst e
            simp
          · rw [Function.update_of_ne e]
        change 2 * (S kq₁).length + (Function.update S kq₁ [] ka₁).length + 2 * u₂.length + n₂ + 6 ≤
          2 * (S kq₁).length + (S ka₁).length + 2 * B + t + 6
        omega
    · rw [strictOracleStep_of_ne tm₁ kq₁ ka₁ qs₁ as₁ O₁ hl v S] at h
      obtain rfl := Option.some.inj h
      exact ⟨1, J, hJ, by omega, StepsTo.single (compStep_inl_of_ne tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂
        qs₂ as₂ qmap amap O hl v tm₂.initialState none none S
        (Function.update (fun _ => []) ka₂ J) [] [])⟩

/-- A run of the calling machine by the strict step, with an oracle whose answers the subroutine
computes, is simulated by `compMachine`. Here `L` bounds the lengths of the stacks other than
the answer stack during the run, `t L` the running time of the subroutine on queries of length
at most `L`, and `B` the lengths of its outputs; `P` is what is known of the words that the
subroutine leaves on its answer stack. -/
theorem compEmb_stepsTo {O₁ : List (tm₁.Γ kq₁) → Option (List (tm₁.Γ ka₁))} (hqa : kq₁ ≠ ka₁)
    (hk₀ : ka₂ ≠ tm₂.k₀) (hk₁ : ka₂ ≠ tm₂.k₁) {t : ℕ → ℕ} (ht : Monotone t)
    {P : List (tm₂.Γ ka₂) → Prop}
    (hO : ∀ x u, O₁ x = some u → ∀ J, P J →
      ∃ (u₂ : List (tm₂.Γ tm₂.k₁)) (n₂ : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧
        u₂.map amap = u ∧ n₂ ≤ t x.length ∧
          StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n₂ (callCfg tm₂ ka₂ J (x.map qmap))
            (returnCfg tm₂ ka₂ J' u₂))
    {L B : ℕ} (hB : L + TM2.opsBound tm₂ * t L ≤ B) {n : ℕ} {c c' : tm₁.Cfg}
    {J : List (tm₂.Γ ka₂)} (hJ : P J)
    (h : StepsTo (strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁ O₁) n c c')
    (h₁ : ∀ k, k ≠ ka₁ → (c.stk k).length + TM2.opsBound tm₁ * n ≤ L)
    (h₂ : (c.stk ka₁).length + TM2.opsBound tm₁ * n ≤ L + B)
    (h₃ : TM2.opsBound tm₁ * n ≤ L) :
    ∃ (N : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧ N ≤ n * (3 * L + 3 * B + t L + 6) ∧
      StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
          N (compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap J c)
        (compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap J' c') := by
  induction n generalizing c J with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact ⟨0, J, hJ, by simp, StepsTo.refl _ _⟩
  | succ n ih =>
    obtain ⟨b, hb, hbc⟩ := stepsTo_succ.1 h
    rw [Nat.mul_succ] at h₁ h₂ h₃
    have hq : (c.stk kq₁).length ≤ L := by
      have := h₁ kq₁ hqa
      omega
    -- the answers to the present query
    have hO' : ∀ u, O₁ (c.stk kq₁) = some u →
        ∃ (u₂ : List (tm₂.Γ tm₂.k₁)) (n₂ : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧
          u₂.map amap = u ∧ n₂ ≤ t L ∧ u₂.length ≤ B ∧
            StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n₂
              (callCfg tm₂ ka₂ J ((c.stk kq₁).map qmap)) (returnCfg tm₂ ka₂ J' u₂) := by
      intro u hu
      obtain ⟨u₂, n₂, J', hJ', rfl, hn₂, hrun⟩ := hO _ u hu J hJ
      have hn₂' : n₂ ≤ t L := hn₂.trans (ht hq)
      refine ⟨u₂, n₂, J', hJ', rfl, hn₂', ?_, hrun⟩
      have h₄ := length_le_of_stepsTo_oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O hrun hk₁.symm
      have h₅ : TM2.opsBound tm₂ * n₂ ≤ TM2.opsBound tm₂ * t L := Nat.mul_le_mul_left _ hn₂'
      have h₆ : ((returnCfg tm₂ ka₂ J' u₂).stk tm₂.k₁).length = u₂.length :=
        congrArg List.length (Function.update_self _ _ _)
      have h₇ : ((callCfg tm₂ ka₂ J ((c.stk kq₁).map qmap)).stk tm₂.k₁).length ≤
          (c.stk kq₁).length :=
        (length_callCfg_stk_le tm₂ hk₁ J _).trans_eq (List.length_map _)
      omega
    obtain ⟨N₁, J₁, hJ₁, hN₁, hrun₁⟩ := compEmb_strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂
      qs₂ as₂ qmap amap O hk₀ hk₁ hb hJ hO'
    -- the stacks after the step
    have hb₁ : ∀ k, k ≠ ka₁ → (b.stk k).length + TM2.opsBound tm₁ * n ≤ L := by
      intro k hk
      have := length_strictOracleStep_le tm₁ kq₁ ka₁ qs₁ as₁ O₁ hb hk
      have := h₁ k hk
      omega
    have hb₂ : (b.stk ka₁).length + TM2.opsBound tm₁ * n ≤ L + B := by
      have h₄ := length_strictOracleStep_answer_le tm₁ kq₁ ka₁ qs₁ as₁ O₁ hb (B := B) fun u hu => by
        obtain ⟨u₂, n₂, J', -, rfl, -, hu₂, -⟩ := hO' u hu
        simpa using hu₂
      rcases le_total (c.stk ka₁).length B with h₅ | h₅
      · rw [max_eq_right h₅] at h₄
        omega
      · rw [max_eq_left h₅] at h₄
        omega
    obtain ⟨N₂, J₂, hJ₂, hN₂, hrun₂⟩ := ih hJ₁ hbc hb₁ hb₂ (by omega)
    refine ⟨N₁ + N₂, J₂, hJ₂, ?_, hrun₁.trans hrun₂⟩
    have h₆ : N₁ ≤ 3 * L + 3 * B + t L + 6 := by omega
    rw [Nat.succ_mul]
    omega

/-- **Composition of oracle machines.** Let the calling machine `tm₁`, run by the strict step with
an oracle `O₁`, pass in `n` steps from the input `w` to the configuration `c`, so that every query
it asks is answered, and let the subroutine `tm₂`, with its oracle `O`, compute every answer of
`O₁` (up to the translations `qmap` of queries and `amap` of answers) in at most `t m` steps on
queries of length `m`. Here a call may find a word with the property `P` on the answer stack of
`tm₂`, and leaves such a word there. Then `compMachine`, with the oracle `O`, passes from `w` to the
configuration that stands for `c`, after at most `n * (3 * L + 3 * B + t L + 6)` steps, where
`L = |w| + opsBound tm₁ * n` and `B = L + opsBound tm₂ * t L`. -/
theorem compMachine_stepsTo {O₁ : List (tm₁.Γ kq₁) → Option (List (tm₁.Γ ka₁))} (hqa : kq₁ ≠ ka₁)
    (hk₀ : ka₂ ≠ tm₂.k₀) (hk₁ : ka₂ ≠ tm₂.k₁) {t : ℕ → ℕ} (ht : Monotone t)
    {P : List (tm₂.Γ ka₂) → Prop}
    (hO : ∀ x u, O₁ x = some u → ∀ J, P J →
      ∃ (u₂ : List (tm₂.Γ tm₂.k₁)) (n₂ : ℕ) (J' : List (tm₂.Γ ka₂)), P J' ∧
        u₂.map amap = u ∧ n₂ ≤ t x.length ∧
          StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ O) n₂ (callCfg tm₂ ka₂ J (x.map qmap))
            (returnCfg tm₂ ka₂ J' u₂))
    (hP : P []) {n : ℕ} {w : List (tm₁.Γ tm₁.k₀)} {c : tm₁.Cfg}
    (h : StepsTo (strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁ O₁) n (initList tm₁ w) c) :
    ∃ (N : ℕ) (J : List (tm₂.Γ ka₂)), P J ∧ N ≤ n * (3 * (w.length + TM2.opsBound tm₁ * n) +
          3 * (w.length + TM2.opsBound tm₁ * n +
            TM2.opsBound tm₂ * t (w.length + TM2.opsBound tm₁ * n)) +
          t (w.length + TM2.opsBound tm₁ * n) + 6) ∧
      StepsTo (compStep tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O)
          N (initList (compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap) w)
        (compEmb tm₁ kq₁ ka₁ qs₁ as₁ tm₂ ka₂ qmap amap J c) := by
  have hlen : ∀ k, ((initList tm₁ w).stk k).length ≤ w.length := by
    intro k
    rw [TM2.length_initList_stk]
    split_ifs <;> omega
  have key := compEmb_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap amap O hqa hk₀ hk₁ ht hO
    (L := w.length + TM2.opsBound tm₁ * n) (le_refl _) hP h
    (fun k _ => Nat.add_le_add_right (hlen k) _)
    ((Nat.add_le_add_right (hlen ka₁) _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  rw [compEmb_initList] at key
  exact key

end Steps

end Complexity
