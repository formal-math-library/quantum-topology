import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.TM2.Const

/-!
# Halting with the stacks empty

An oracle machine may stop with letters left on its stacks. `Complexity.cleanMachine` carries out
the same program and, where the old machine halts, puts a fixed word on the query stack, asks once
more through the same query state, a flag in the register marking this last query,
and then empties all stacks but the output stack, one letter of each stack in every step. A
query replaces the answer stack in one step, so the time of the cleaning does not depend on the
length of the answers received before (`Complexity.cleanMachine_stepsTo`).
-/

namespace Complexity

open Turing StateTransition

section Program

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The phases after the end of the old program. -/
inductive CleanLabel
  | drain | sweep

instance : Fintype CleanLabel :=
  ⟨⟨{.drain, .sweep}, by simp⟩, fun l => by cases l <;> simp⟩

/-- A statement of the old program inside the larger one: halting becomes a jump to `drain`. -/
def cleanLift : TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Λ ⊕ CleanLabel) (σ × Bool)
  | .push k f q => .push k (fun s => f s.1) (cleanLift q)
  | .peek k f q => .peek k (fun s o => (f s.1 o, s.2)) (cleanLift q)
  | .pop k f q => .pop k (fun s o => (f s.1 o, s.2)) (cleanLift q)
  | .load a q => .load (fun s => (a s.1, s.2)) (cleanLift q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (cleanLift q₁) (cleanLift q₂)
  | .goto g => .goto fun s => Sum.inl (g s.1)
  | .halt => .goto fun _ => Sum.inr .drain

/-- Pop each stack of a list once, noting in the second register whether a letter was found,
and go on with `q`. -/
def sweepPops (q : TM2.Stmt Γ (Λ ⊕ CleanLabel) (σ × Bool)) :
    List K → TM2.Stmt Γ (Λ ⊕ CleanLabel) (σ × Bool)
  | [] => q
  | k :: ks => .pop k (fun s o => (s.1, s.2 || o.isSome)) (sweepPops q ks)

variable [DecidableEq K]

/-- The lifted statement does what the old one does. -/
theorem stepAux_cleanLift (q : TM2.Stmt Γ Λ σ) (s : σ) (b : Bool) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (cleanLift q) (s, b) S =
      ⟨some ((TM2.stepAux q s S).l.elim (Sum.inr .drain) Sum.inl),
        ((TM2.stepAux q s S).var, b), (TM2.stepAux q s S).stk⟩ := by
  induction q generalizing s S with
  | push k f q ih => simp only [cleanLift, TM2.stepAux, ih]
  | peek k f q ih => simp only [cleanLift, TM2.stepAux, ih]
  | pop k f q ih => simp only [cleanLift, TM2.stepAux, ih]
  | load a q ih => simp only [cleanLift, TM2.stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ => cases hp : p s <;> simp [cleanLift, TM2.stepAux, hp, ih₁, ih₂]
  | goto g => rfl
  | halt => rfl

/-- Popping each stack of a list without repetition once takes the tail of each of them. -/
theorem stepAux_sweepPops (q : TM2.Stmt Γ (Λ ⊕ CleanLabel) (σ × Bool)) {ks : List K}
    (hks : ks.Nodup) (s : σ) (b : Bool) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (sweepPops q ks) (s, b) S =
      TM2.stepAux q (s, b || ks.any fun k => (S k).head?.isSome)
        (fun k => if k ∈ ks then (S k).tail else S k) := by
  induction ks generalizing b S with
  | nil => simp [sweepPops]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.1 hks
    simp only [sweepPops, TM2.stepAux, ih hks, List.any_cons, Bool.or_assoc]
    have h₁ : (ks.any fun j => (Function.update S k (S k).tail j).head?.isSome) =
        ks.any fun j => (S j).head?.isSome := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      exact exists_congr fun j => and_congr_right fun hj => by
        rw [Function.update_of_ne (fun e : j = k => hk (e ▸ hj))]
    rw [h₁]
    congr 1
    funext j
    by_cases e : j = k
    · subst e
      simp [hk]
    · simp [e]

end Program

/-- The stacks other than the output stack, each once. -/
noncomputable def otherStacks (tm : FinTM2) : List tm.K :=
  letI := tm.kFin
  letI := tm.kDecidableEq
  (Finset.univ.filter fun k => k ≠ tm.k₁).toList

/-- A stack is among the other stacks exactly when it is not the output stack. -/
theorem mem_otherStacks {tm : FinTM2} {k : tm.K} : k ∈ otherStacks tm ↔ k ≠ tm.k₁ := by
  simp [otherStacks]

/-- No stack is listed twice among the other stacks. -/
theorem nodup_otherStacks (tm : FinTM2) : (otherStacks tm).Nodup :=
  Finset.nodup_toList _

/-- The machine that runs `tm` and, where `tm` halts, empties the query stack, writes `w₀` on it,
sets the flag, goes to the query state `qs`, and at the next state, the flag being set, turns to
emptying every stack but the output stack. -/
noncomputable def cleanMachine (tm : FinTM2) (kq : tm.K) (qs : tm.Λ) (w₀ : List (tm.Γ kq)) :
    FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := tm.Γ
  Λ := tm.Λ ⊕ CleanLabel
  main := Sum.inl tm.main
  ΛFin := haveI := tm.ΛFin; inferInstance
  σ := tm.σ × Bool
  initialState := (tm.initialState, false)
  σFin := haveI := tm.σFin; inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m := fun l => match l with
    | Sum.inl l => .branch (fun s => s.2)
        (.load (fun s => (s.1, false)) (.goto fun _ => Sum.inr .sweep)) (cleanLift (tm.m l))
    | Sum.inr .drain => .pop kq (fun s o => (s.1, o.isSome))
        (.branch (fun s => s.2) (.goto fun _ => Sum.inr .drain)
          (TM2.Stmt.pushWord kq w₀
            (.load (fun s => (s.1, true)) (.goto fun _ => Sum.inl qs))))
    | Sum.inr .sweep => .load (fun s => (s.1, false))
        (sweepPops (.branch (fun s => s.2) (.goto fun _ => Sum.inr .sweep)
            (.load (fun _ => (tm.initialState, false)) .halt))
          (otherStacks tm))

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (w₀ : List (tm.Γ kq))
  (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))

/-- A configuration of the old machine inside the cleaning machine; a halted one waits at
`drain`. -/
def cleanCfg (c : tm.Cfg) : (cleanMachine tm kq qs w₀).Cfg :=
  ⟨some (c.l.elim (Sum.inr .drain) Sum.inl), (c.var, false), c.stk⟩

/-- The step function of the cleaning machine with the oracle `O`. -/
noncomputable def cleanStep :
    (cleanMachine tm kq qs w₀).Cfg → Option (cleanMachine tm kq qs w₀).Cfg :=
  oracleStep (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) (Sum.inl as) O

/-- A step of the old machine is a step of the cleaning machine. -/
theorem cleanStep_cleanCfg {c c' : tm.Cfg} (h : oracleStep tm kq ka qs as O c = some c') :
    cleanStep tm kq ka qs as w₀ O (cleanCfg tm kq qs w₀ c) =
      some (cleanCfg tm kq qs w₀ c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm kq ka l as O v S hO] at h
        obtain rfl : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
        exact (oracleStep_of_unanswered (cleanMachine tm kq l w₀) kq ka (Sum.inl l) _ O
          (v, false) S hO).trans (congrArg some (stepAux_cleanLift _ _ _ _))
      | some u =>
        rw [oracleStep_of_answered tm kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        exact oracleStep_of_answered (cleanMachine tm kq l w₀) kq ka (Sum.inl l) (Sum.inl as) O
          (v, false) S hO
    · rw [oracleStep_of_ne tm kq ka qs as O hl v S] at h
      obtain rfl : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
      exact (oracleStep_of_ne (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O
        (l := Sum.inl l) (fun h => hl (Sum.inl.inj h)) (v, false) S).trans
        (congrArg some (stepAux_cleanLift _ _ _ _))

/-- Draining: the letters of the query stack are removed one by one, `w₀` is written and the flag
is set at the query state. -/
theorem cleanStep_drain (s : tm.σ) (b : Bool) (S : ∀ k, List (tm.Γ k)) :
    StepsTo (cleanStep tm kq ka qs as w₀ O) ((S kq).length + 1)
      ⟨some (Sum.inr .drain), (s, b), S⟩
      ⟨some (Sum.inl qs), (s, true), Function.update S kq w₀⟩ := by
  generalize hn : (S kq).length = n
  induction n generalizing b S with
  | zero =>
    have hS : S kq = [] := List.length_eq_zero_iff.1 hn
    refine StepsTo.single ((oracleStep_of_ne (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O
      (l := Sum.inr .drain) nofun (s, b) S).trans (congrArg some ?_))
    simp only [cleanMachine, TM2.stepAux, hS, List.head?_nil, Option.isSome_none, cond_false,
      List.tail_nil]
    refine (TM2.stepAux_pushWord kq w₀ _ _ _).trans ?_
    simp only [TM2.stepAux]
    congr 1
    funext k
    by_cases hk : k = kq
    · subst hk
      refine (Function.update_self k _ _).trans ?_
      exact ((congrArg (w₀ ++ ·) (Function.update_self k [] S)).trans (List.append_nil _)).trans
        (Function.update_self k w₀ S).symm
    · exact ((Function.update_of_ne hk _ _).trans (Function.update_of_ne hk _ _)).trans
        (Function.update_of_ne hk _ _).symm
  | succ n ih =>
    obtain ⟨x, r, hS⟩ := List.exists_cons_of_length_eq_add_one hn
    have hb' := ih true (Function.update S kq r) (by rw [hS] at hn; simpa using hn)
    have e : Function.update (Function.update S kq r) kq w₀ = Function.update S kq w₀ :=
      Function.update_idem _ _ _
    refine StepsTo.head ((oracleStep_of_ne (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O
      (l := Sum.inr .drain) nofun (s, b) S).trans (congrArg some ?_)) (e ▸ hb')
    simp [cleanMachine, TM2.stepAux, hS]
    rfl

/-- The stacks after the last query, asked with `w₀` on the query stack. -/
def lastStacks (S : ∀ k, List (tm.Γ k)) : ∀ k, List (tm.Γ k) :=
  match O w₀ with
  | some u => Function.update (Function.update S kq []) ka u
  | none => Function.update S kq w₀

/-- At a state other than the query state, the flag being set, the cleaning machine turns to
sweeping. -/
theorem cleanStep_flagged {l : tm.Λ} (h : l ≠ qs) (s : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    cleanStep tm kq ka qs as w₀ O ⟨some (Sum.inl l), (s, true), S⟩ =
      some ⟨some (Sum.inr .sweep), (s, false), S⟩ :=
  oracleStep_of_ne (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O (l := Sum.inl l)
    (fun e => h (Sum.inl.inj e)) (s, true) S

/-- The last query takes at most two steps. -/
theorem cleanStep_query (hne : qs ≠ as) (s : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    ∃ m, m ≤ 2 ∧ StepsTo (cleanStep tm kq ka qs as w₀ O) m
      ⟨some (Sum.inl qs), (s, true), Function.update S kq w₀⟩
      ⟨some (Sum.inr .sweep), (s, false), lastStacks tm kq ka w₀ O S⟩ := by
  have hq : O (Function.update S kq w₀ kq) = O w₀ := congrArg O (Function.update_self kq w₀ S)
  cases hO : O w₀ with
  | none =>
    refine ⟨1, by omega, StepsTo.single ((oracleStep_of_unanswered (cleanMachine tm kq qs w₀) kq ka
      (Sum.inl qs) _ O (s, true) _ (hq.trans hO)).trans (congrArg some ?_))⟩
    simp [cleanMachine, lastStacks, hO, TM2.stepAux]
  | some u =>
    have e : Function.update (Function.update (Function.update S kq w₀) kq []) ka u =
        lastStacks tm kq ka w₀ O S := by
      simp [lastStacks, hO]
    refine ⟨2, le_rfl, StepsTo.head (oracleStep_of_answered (cleanMachine tm kq qs w₀) kq ka
      (Sum.inl qs) (Sum.inl as) O (s, true) _ (hq.trans hO)) (StepsTo.single ?_)⟩
    rw [← e]
    exact cleanStep_flagged tm kq ka qs as w₀ O hne.symm s _

/-- Sweeping: when no stack but the output stack is longer than `N`, all are empty after at most
`N + 1` steps and the machine halts. -/
theorem cleanStep_sweep (N : ℕ) (s : tm.σ) (b : Bool) (S : ∀ k, List (tm.Γ k))
    (hN : ∀ k, k ≠ tm.k₁ → (S k).length ≤ N) :
    ∃ m, m ≤ N + 1 ∧ StepsTo (cleanStep tm kq ka qs as w₀ O) m
      ⟨some (Sum.inr .sweep), (s, b), S⟩ (haltList (cleanMachine tm kq qs w₀) (S tm.k₁)) := by
  induction N generalizing s b S with
  | zero =>
    refine ⟨1, le_rfl, StepsTo.single ((oracleStep_of_ne (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O
      (l := Sum.inr .sweep) nofun (s, b) S).trans (congrArg some ?_))⟩
    have he : ∀ k, k ≠ tm.k₁ → S k = [] := fun k hk =>
      List.length_eq_zero_iff.1 (Nat.le_zero.1 (hN k hk))
    have hany : ((otherStacks tm).any fun k => (S k).head?.isSome) =
        false := by
      rw [List.any_eq_false]
      intro k hk
      rw [he k (mem_otherStacks.1 hk)]
      simp
    simp only [cleanMachine, TM2.stepAux]
    refine (stepAux_sweepPops _ (nodup_otherStacks tm) _ _ _).trans ?_
    simp only [TM2.stepAux, Bool.false_or, hany, cond_false]
    unfold haltList
    congr 1
    funext k
    by_cases hk : k = tm.k₁
    · subst hk
      simp [mem_otherStacks]
    · simp [hk, he k hk]
  | succ N ih =>
    by_cases hall : ∀ k, k ≠ tm.k₁ → (S k).length ≤ N
    · obtain ⟨m, hm, h⟩ := ih s b S hall
      exact ⟨m, hm.trans (Nat.le_succ _), h⟩
    · simp only [not_forall, not_le] at hall
      obtain ⟨k, hk, hlen⟩ := hall
      have hany : ((otherStacks tm).any fun k => (S k).head?.isSome) =
          true := by
        rw [List.any_eq_true]
        refine ⟨k, mem_otherStacks.2 hk, ?_⟩
        cases hS : S k with
        | nil => simp [hS] at hlen
        | cons x r => rfl
      obtain ⟨m, hm, h⟩ := ih s true
        (fun j => if j ∈ otherStacks tm then (S j).tail else S j)
        (fun j hj => by
          rw [if_pos (mem_otherStacks.2 hj), List.length_tail]
          have := hN j hj
          omega)
      rw [if_neg (fun e => mem_otherStacks.1 e rfl)] at h
      refine ⟨m + 1, Nat.succ_le_succ hm, StepsTo.head ((oracleStep_of_ne
        (cleanMachine tm kq qs w₀) kq ka (Sum.inl qs) _ O (l := Sum.inr .sweep) nofun (s, b) S).trans
          (congrArg some ?_)) h⟩
      simp only [cleanMachine, TM2.stepAux]
      refine (stepAux_sweepPops _ (nodup_otherStacks tm) _ _ _).trans ?_
      simp only [TM2.stepAux, Bool.false_or, hany, cond_true]

/-- A halting run of `tm`, in whatever configuration it ends, is prolonged by the cleaning
machine to a run into the halting configuration with the same output. The added time is bounded
by the query stack at the end and by the other stacks after the last query. -/
theorem cleanMachine_stepsTo (hne : qs ≠ as) (hq : kq ≠ tm.k₁) (ha : ka ≠ tm.k₁) {n N : ℕ}
    {l : List (tm.Γ tm.k₀)} {c : tm.Cfg}
    (h : StepsTo (oracleStep tm kq ka qs as O) n (initList tm l) c) (hc : c.l = none)
    (hN : ∀ k, k ≠ tm.k₁ → (lastStacks tm kq ka w₀ O c.stk k).length ≤ N) :
    ∃ m, m ≤ n + (c.stk kq).length + N + 4 ∧
      StepsTo (cleanStep tm kq ka qs as w₀ O) m (initList (cleanMachine tm kq qs w₀) l)
        (haltList (cleanMachine tm kq qs w₀) (c.stk tm.k₁)) := by
  have h₁ : StepsTo (cleanStep tm kq ka qs as w₀ O) n (initList (cleanMachine tm kq qs w₀) l)
      (cleanCfg tm kq qs w₀ c) :=
    h.map _ fun a b hab => cleanStep_cleanCfg tm kq ka qs as w₀ O hab
  have h₂ := cleanStep_drain tm kq ka qs as w₀ O c.var false c.stk
  obtain ⟨m₃, hm₃, h₃⟩ := cleanStep_query tm kq ka qs as w₀ O hne c.var c.stk
  obtain ⟨m, hm, h₄⟩ := cleanStep_sweep tm kq ka qs as w₀ O N c.var false _ hN
  have hout : lastStacks tm kq ka w₀ O c.stk tm.k₁ = c.stk tm.k₁ := by
    unfold lastStacks
    cases O w₀ <;> simp [Function.update_of_ne hq.symm, Function.update_of_ne ha.symm]
  rw [hout] at h₄
  have hcfg : cleanCfg tm kq qs w₀ c =
      ⟨some (Sum.inr .drain), (c.var, false), c.stk⟩ := by
    simp only [cleanCfg, hc]
    rfl
  rw [hcfg] at h₁
  exact ⟨n + ((c.stk kq).length + 1) + m₃ + m, by omega, ((h₁.trans h₂).trans h₃).trans h₄⟩

/-- The same for a machine without oracle: a halting run, in whatever configuration it ends, is
prolonged to a run into the halting configuration with the same output, which takes a polynomial
number of further steps. -/
theorem cleanMachine_step_stepsTo (hne : qs ≠ as) (hq : kq ≠ tm.k₁) (ha : ka ≠ tm.k₁)
    (hqa : kq ≠ ka) {n : ℕ} {l : List (tm.Γ tm.k₀)} {c : tm.Cfg}
    (h : StepsTo tm.step n (initList tm l) c) (hc : c.l = none) :
    ∃ m, m ≤ n + 2 * (l.length + TM2.opsBound tm * n) + 4 ∧
      StepsTo (cleanMachine tm kq qs []).step m (initList (cleanMachine tm kq qs []) l)
        (haltList (cleanMachine tm kq qs []) (c.stk tm.k₁)) := by
  have hlen : ∀ k, (c.stk k).length ≤ l.length + TM2.opsBound tm * n := fun k => by
    have hinit : ((initList tm l).stk k).length ≤ l.length := by
      rw [TM2.length_initList_stk]
      split_ifs <;> simp
    refine le_trans ?_ (Nat.add_le_add_right hinit _)
    by_cases hk : k = ka
    · subst hk
      exact length_le_of_stepsTo_oracleStep tm k kq qs as (fun _ => none)
        (by rwa [oracleStep_none]) hqa.symm
    · exact length_le_of_stepsTo_oracleStep tm kq ka qs as (fun _ => none)
        (by rwa [oracleStep_none]) hk
  obtain ⟨m, hm, hrun⟩ := cleanMachine_stepsTo tm kq ka qs as [] (fun _ => none) hne hq ha
    (by rwa [oracleStep_none]) hc (N := l.length + TM2.opsBound tm * n) fun k _ => by
      simp only [lastStacks]
      by_cases hk : k = kq
      · subst hk
        simp
      · rw [Function.update_of_ne hk]
        exact hlen k
  refine ⟨m, ?_, stepsTo_step_of_stepsTo_oracleStep_none (cleanMachine tm kq qs []) kq ka _ _ hrun⟩
  have := hlen kq
  omega

end Complexity
