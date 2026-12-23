import Canon.Lemmas.Complexity.OracleClean
import Canon.Lemmas.Complexity.OracleComp

/-!
# Oracle machines that can be called again

An oracle machine may stop with an answer left on its answer stack that is too long to be taken
off. The machine `Complexity.restartMachine` carries out the same program in such a way that it can
be started again with this answer still there. It has a spare stack, which serves as the answer
stack until the first query of the present run has been answered; so what the run before has left
on the answer stack is not looked at. When the old program halts, the new machine empties all
stacks but the output stack and the answer stack, one letter of each stack in every step. The time
for this does not depend on the lengths of the answers (`Complexity.restartMachine_stepsTo`).
-/

namespace Complexity

open Turing StateTransition

section Program

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- A statement of the old program inside the larger one. What it does on the answer stack `ka` is
done on the spare stack as long as the flag in the register is down, and halting becomes a jump
to `sweep`. -/
def spareLift (ka : K) :
    TM2.Stmt Γ Λ σ → TM2.Stmt (TM2.sumΓ Γ fun _ : Unit => Γ ka) (Λ ⊕ CleanLabel) ((σ × Bool) × Bool)
  | .push k f q =>
    if h : k = ka then
      .branch (fun s => s.1.2) (.push (.inl k) (fun s => f s.1.1) (spareLift ka q))
        (.push (.inr ()) (fun s => h ▸ f s.1.1) (spareLift ka q))
    else .push (.inl k) (fun s => f s.1.1) (spareLift ka q)
  | .peek k f q =>
    if h : k = ka then
      .branch (fun s => s.1.2)
        (.peek (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (spareLift ka q))
        (.peek (.inr ()) (fun s o => ((f s.1.1 (h ▸ o), s.1.2), s.2)) (spareLift ka q))
    else .peek (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (spareLift ka q)
  | .pop k f q =>
    if h : k = ka then
      .branch (fun s => s.1.2)
        (.pop (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (spareLift ka q))
        (.pop (.inr ()) (fun s o => ((f s.1.1 (h ▸ o), s.1.2), s.2)) (spareLift ka q))
    else .pop (.inl k) (fun s o => ((f s.1.1 o, s.1.2), s.2)) (spareLift ka q)
  | .load a q => .load (fun s => ((a s.1.1, s.1.2), s.2)) (spareLift ka q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1.1) (spareLift ka q₁) (spareLift ka q₂)
  | .goto g => .goto fun s => .inl (g s.1.1)
  | .halt => .goto fun _ => .inr .sweep

/-- The stacks of the larger machine when those of the old one would be `S`: the flag `b` tells
whether the old answer stack stands on the answer stack or on the spare stack, and `J` is the
content of the other one of the two. -/
def spareStk (ka : K) (b : Bool) (S : ∀ k, List (Γ k)) (J : List (Γ ka)) :
    ∀ k, List (TM2.sumΓ Γ (fun _ : Unit => Γ ka) k) :=
  if b then TM2.liftStk S fun _ => J else TM2.liftStk (Function.update S ka J) fun _ => S ka

/-- The lifted statement does what the old one does. -/
theorem stepAux_spareLift (ka : K) (q : TM2.Stmt Γ Λ σ) (s : σ) (b r : Bool)
    (S : ∀ k, List (Γ k)) (J : List (Γ ka)) :
    TM2.stepAux (spareLift ka q) ((s, b), r) (spareStk ka b S J) =
      ⟨some ((TM2.stepAux q s S).l.elim (.inr .sweep) .inl),
        (((TM2.stepAux q s S).var, b), r), spareStk ka b (TM2.stepAux q s S).stk J⟩ := by
  have upd : ∀ (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)), k ≠ ka →
      Function.update (spareStk ka b S J) (.inl k) l =
        spareStk ka b (Function.update S k l) J := by
    intro S k l hk
    cases b
    · simp [spareStk, Function.update_comm hk, Function.update_of_ne hk.symm]
    · simp [spareStk]
  have updt : ∀ (S : ∀ k, List (Γ k)) (l : List (Γ ka)),
      Function.update (spareStk ka true S J) (.inl ka) l =
        spareStk ka true (Function.update S ka l) J := by
    intro S l
    simp [spareStk]
  have updf : ∀ (S : ∀ k, List (Γ k)) (l : List (Γ ka)),
      Function.update (spareStk ka false S J) (.inr ()) l =
        spareStk ka false (Function.update S ka l) J := by
    intro S l
    have : Function.update (fun _ : Unit => S ka) () l = fun _ => l := funext fun _ => by simp
    simp [spareStk, this]
  have getk : ∀ (S : ∀ k, List (Γ k)) (k : K), k ≠ ka → spareStk ka b S J (.inl k) = S k := by
    intro S k hk
    cases b
    · simp [spareStk, Function.update_of_ne hk]
    · simp [spareStk]
  have gett : ∀ S : ∀ k, List (Γ k), spareStk ka true S J (.inl ka) = S ka := by
    intro S
    simp [spareStk]
  have getf : ∀ S : ∀ k, List (Γ k), spareStk ka false S J (.inr ()) = S ka := by
    intro S
    simp [spareStk]
  induction q generalizing s S with
  | push k f q ih =>
    by_cases h : k = ka
    · subst h
      cases b
      · simp only [spareLift, TM2.stepAux, dite_true, cond_false]
        rw [getf, updf, ih]
      · simp only [spareLift, TM2.stepAux, dite_true, cond_true]
        rw [gett, updt, ih]
    · simp only [spareLift, TM2.stepAux, dif_neg h]
      rw [getk _ _ h, upd _ _ _ h, ih]
  | peek k f q ih =>
    by_cases h : k = ka
    · subst h
      cases b
      · simp only [spareLift, TM2.stepAux, dite_true, cond_false]
        rw [getf, ih]
      · simp only [spareLift, TM2.stepAux, dite_true, cond_true]
        rw [gett, ih]
    · simp only [spareLift, TM2.stepAux, dif_neg h]
      rw [getk _ _ h, ih]
  | pop k f q ih =>
    by_cases h : k = ka
    · subst h
      cases b
      · simp only [spareLift, TM2.stepAux, dite_true, cond_false]
        rw [getf, updf, ih]
      · simp only [spareLift, TM2.stepAux, dite_true, cond_true]
        rw [gett, updt, ih]
    · simp only [spareLift, TM2.stepAux, dif_neg h]
      rw [getk _ _ h, upd _ _ _ h, ih]
  | load a q ih => simp only [spareLift, TM2.stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ => cases hp : p s <;> simp [spareLift, TM2.stepAux, hp, ih₁, ih₂]
  | goto g => rfl
  | halt => rfl

end Program

/-- The stacks that are emptied at the end: all but the output stack and the answer stack. -/
noncomputable def sweptStacks (tm : FinTM2) (ka : tm.K) : List (tm.K ⊕ Unit) :=
  letI := tm.kFin
  letI := tm.kDecidableEq
  (Finset.univ.filter fun k => k ≠ .inl tm.k₁ ∧ k ≠ .inl ka).toList

/-- A stack is emptied at the end exactly when it is neither the output stack nor the answer
stack. -/
theorem mem_sweptStacks {tm : FinTM2} {ka : tm.K} {k : tm.K ⊕ Unit} :
    k ∈ sweptStacks tm ka ↔ k ≠ .inl tm.k₁ ∧ k ≠ .inl ka := by
  simp [sweptStacks]

/-- No stack is listed twice among those that are emptied at the end. -/
theorem nodup_sweptStacks (tm : FinTM2) (ka : tm.K) : (sweptStacks tm ka).Nodup :=
  Finset.nodup_toList _

/-- The machine that runs `tm`, with a spare stack in place of the answer stack `ka` until a query
has been answered, and where `tm` halts empties every stack but the output stack and the answer
stack. An answered query leads to the label `drain`, where the flag is raised. -/
noncomputable def restartMachine (tm : FinTM2) (ka : tm.K) (as : tm.Λ) : FinTM2 where
  K := tm.K ⊕ Unit
  kDecidableEq := haveI := tm.kDecidableEq; inferInstance
  kFin := haveI := tm.kFin; inferInstance
  k₀ := .inl tm.k₀
  k₁ := .inl tm.k₁
  Γ := TM2.sumΓ tm.Γ fun _ => tm.Γ ka
  Λ := tm.Λ ⊕ CleanLabel
  main := .inl tm.main
  ΛFin := haveI := tm.ΛFin; inferInstance
  σ := (tm.σ × Bool) × Bool
  initialState := ((tm.initialState, false), false)
  σFin := haveI := tm.σFin; inferInstance
  Γk₀Fin := tm.Γk₀Fin
  m := fun l => match l with
    | .inl l => spareLift ka (tm.m l)
    | .inr .drain => .load (fun s => ((s.1.1, true), s.2)) (.goto fun _ => .inl as)
    | .inr .sweep => .load (fun s => (s.1, false))
        (sweepPops (.branch (fun s => s.2) (.goto fun _ => .inr .sweep)
            (.load (fun _ => ((tm.initialState, false), false)) .halt))
          (sweptStacks tm ka))

variable (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ)
  (O : List (tm.Γ kq) → Option (List (tm.Γ ka)))

/-- The step function of the machine that can be started again, with the oracle `O`. -/
noncomputable def restartStep :
    (restartMachine tm ka as).Cfg → Option (restartMachine tm ka as).Cfg :=
  oracleStep (restartMachine tm ka as) (.inl kq) (.inl ka) (.inl qs) (.inr .drain) O

/-- A configuration of the old machine inside the new one; a halted one waits at `sweep`. -/
def restartCfg (b : Bool) (J : List (tm.Γ ka)) (c : tm.Cfg) : (restartMachine tm ka as).Cfg :=
  ⟨some (c.l.elim (.inr .sweep) .inl), ((c.var, b), false), spareStk ka b c.stk J⟩

/-- The length of the word on the spare stack. -/
def spareLength (b : Bool) (J : List (tm.Γ ka)) (c : tm.Cfg) : ℕ :=
  if b then J.length else (c.stk ka).length

/-- A step of the old machine is one or two steps of the new one, and lengthens the word on the
spare stack by at most `opsBound tm` letters. -/
theorem restartStep_restartCfg (hqa : kq ≠ ka) {b : Bool} {J : List (tm.Γ ka)} {c c' : tm.Cfg}
    (h : oracleStep tm kq ka qs as O c = some c') :
    ∃ (m : ℕ) (b' : Bool) (J' : List (tm.Γ ka)), m ≤ 2 ∧
      spareLength tm ka b' J' c' ≤ spareLength tm ka b J c + TM2.opsBound tm ∧
      StepsTo (restartStep tm kq ka qs as O) m (restartCfg tm ka as b J c)
        (restartCfg tm ka as b' J' c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · -- a step that is no answered query
    have plain : TM2.stepAux (tm.m l) v S = c' →
        restartStep tm kq ka qs as O (restartCfg tm ka as b J ⟨some l, v, S⟩) =
          some (TM2.stepAux ((restartMachine tm ka as).m (.inl l)) ((v, b), false)
            (spareStk ka b S J)) →
        ∃ (m : ℕ) (b' : Bool) (J' : List (tm.Γ ka)), m ≤ 2 ∧
          spareLength tm ka b' J' c' ≤
            spareLength tm ka b J ⟨some l, v, S⟩ + TM2.opsBound tm ∧
          StepsTo (restartStep tm kq ka qs as O) m (restartCfg tm ka as b J ⟨some l, v, S⟩)
            (restartCfg tm ka as b' J' c') := by
      rintro rfl hs
      refine ⟨1, b, J, by omega, ?_, StepsTo.single (hs.trans (congrArg some ?_))⟩
      · cases b
        · exact (TM2.length_stepAux_le _ _ _ _).trans
            (Nat.add_le_add_left (TM2.stackOps_le_opsBound tm l) _)
        · exact Nat.le_add_right _ _
      · exact stepAux_spareLift ka (tm.m l) v b false S J
    have hkq : spareStk ka b S J (.inl kq) = S kq := by
      cases b
      · simp [spareStk, Function.update_of_ne hqa]
      · simp [spareStk]
    by_cases hl : l = qs
    · subst hl
      cases hO : O (S kq) with
      | none =>
        rw [oracleStep_of_unanswered tm kq ka l as O v S hO] at h
        exact plain (Option.some.inj h) (oracleStep_of_unanswered (restartMachine tm ka as)
          (.inl kq) (.inl ka) (.inl l) (.inr .drain) O ((v, b), false) _
          ((congrArg O hkq).trans hO))
      | some u =>
        rw [oracleStep_of_answered tm kq ka l as O v S hO] at h
        obtain rfl := Option.some.inj h
        refine ⟨2, true, if b then J else S ka, le_rfl, ?_, StepsTo.head
          (oracleStep_of_answered (restartMachine tm ka as) (.inl kq) (.inl ka) (.inl l)
            (.inr .drain) O ((v, b), false) _ ((congrArg O hkq).trans hO)) (StepsTo.single ?_)⟩
        · cases b <;> simp [spareLength]
        · refine (oracleStep_of_ne (restartMachine tm ka as) (.inl kq) (.inl ka) (.inl l)
            (.inr .drain) O (l := .inr .drain) nofun _ _).trans (congrArg some ?_)
          have e : Function.update (Function.update (spareStk ka b S J) (.inl kq) []) (.inl ka) u =
              spareStk ka true (Function.update (Function.update S kq []) ka u)
                (if b then J else S ka) := by
            cases b
            · simp [spareStk, Function.update_comm hqa]
            · simp [spareStk]
          exact congrArg (fun R => (⟨some (.inl as), ((v, true), false), R⟩ :
            (restartMachine tm ka as).Cfg)) e
    · rw [oracleStep_of_ne tm kq ka qs as O hl v S] at h
      exact plain (Option.some.inj h) (oracleStep_of_ne (restartMachine tm ka as) (.inl kq)
        (.inl ka) (.inl qs) (.inr .drain) O (l := .inl l) (fun h => hl (Sum.inl.inj h))
        ((v, b), false) _)

/-- A run of the old machine is a run of the new one that is at most twice as long. -/
theorem restartStep_stepsTo (hqa : kq ≠ ka) {n : ℕ} {b : Bool} {J : List (tm.Γ ka)}
    {c c' : tm.Cfg} (h : StepsTo (oracleStep tm kq ka qs as O) n c c') :
    ∃ (m : ℕ) (b' : Bool) (J' : List (tm.Γ ka)), m ≤ 2 * n ∧
      spareLength tm ka b' J' c' ≤ spareLength tm ka b J c + TM2.opsBound tm * n ∧
      StepsTo (restartStep tm kq ka qs as O) m (restartCfg tm ka as b J c)
        (restartCfg tm ka as b' J' c') := by
  induction n generalizing b J c with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact ⟨0, b, J, by simp, by simp, StepsTo.refl _ _⟩
  | succ n ih =>
    obtain ⟨d, hd, hdc⟩ := stepsTo_succ.1 h
    obtain ⟨m₁, b₁, J₁, hm₁, hl₁, h₁⟩ :=
      restartStep_restartCfg tm kq ka qs as O hqa (b := b) (J := J) hd
    obtain ⟨m₂, b₂, J₂, hm₂, hl₂, h₂⟩ := ih (b := b₁) (J := J₁) hdc
    refine ⟨m₁ + m₂, b₂, J₂, by omega, ?_, h₁.trans h₂⟩
    rw [Nat.mul_succ]
    omega

/-- Sweeping: when none of the stacks that are to be emptied is longer than `N`, all are empty after
at most `N + 1` steps and the machine halts. -/
theorem restartStep_sweep (N : ℕ) (s : tm.σ × Bool) (r : Bool)
    (S : ∀ k, List (TM2.sumΓ tm.Γ (fun _ : Unit => tm.Γ ka) k))
    (hN : ∀ k, k ≠ .inl tm.k₁ → k ≠ .inl ka → (S k).length ≤ N) :
    ∃ m, m ≤ N + 1 ∧ StepsTo (restartStep tm kq ka qs as O) m
      ⟨some (.inr .sweep), (s, r), S⟩
      ⟨none, ((tm.initialState, false), false),
        fun k : tm.K ⊕ Unit => if k = .inl tm.k₁ ∨ k = .inl ka then S k else []⟩ := by
  induction N generalizing s r S with
  | zero =>
    have he : ∀ k ∈ sweptStacks tm ka, S k = [] := fun k hk =>
      List.length_eq_zero_iff.1 (Nat.le_zero.1 (hN k (mem_sweptStacks.1 hk).1
        (mem_sweptStacks.1 hk).2))
    have hany : ((sweptStacks tm ka).any fun k => (S k).head?.isSome) = false := by
      rw [List.any_eq_false]
      intro k hk
      rw [he k hk]
      simp
    refine ⟨1, le_rfl, StepsTo.single ((oracleStep_of_ne (restartMachine tm ka as) (.inl kq)
      (.inl ka) (.inl qs) (.inr .drain) O (l := .inr .sweep) nofun (s, r) S).trans
        (congrArg some ?_))⟩
    simp only [restartMachine, TM2.stepAux]
    refine (stepAux_sweepPops _ (nodup_sweptStacks tm ka) _ _ _).trans ?_
    simp only [TM2.stepAux, Bool.false_or, hany, cond_false]
    congr 1
    funext k
    by_cases hk : k ∈ sweptStacks tm ka
    · simp [hk, he k hk, (mem_sweptStacks.1 hk).1, (mem_sweptStacks.1 hk).2]
    · have hk' : k = .inl tm.k₁ ∨ k = .inl ka := by
        rw [mem_sweptStacks] at hk
        tauto
      simp [hk, hk']
  | succ N ih =>
    by_cases hall : ∀ k ∈ sweptStacks tm ka, (S k).length ≤ N
    · obtain ⟨m, hm, h⟩ := ih s r S fun k h₁ h₂ => hall k (mem_sweptStacks.2 ⟨h₁, h₂⟩)
      exact ⟨m, hm.trans (Nat.le_succ _), h⟩
    · simp only [not_forall, not_le] at hall
      obtain ⟨k, hk, hlen⟩ := hall
      have hany : ((sweptStacks tm ka).any fun k => (S k).head?.isSome) = true := by
        rw [List.any_eq_true]
        refine ⟨k, hk, ?_⟩
        cases hS : S k with
        | nil => simp [hS] at hlen
        | cons x r => rfl
      obtain ⟨m, hm, h⟩ := ih s true
        (fun j : tm.K ⊕ Unit => if j = .inl tm.k₁ ∨ j = .inl ka then S j else (S j).tail)
        (fun j h₁ h₂ => by
          rw [if_neg (by tauto), List.length_tail]
          have := hN j h₁ h₂
          omega)
      have e : (fun k : tm.K ⊕ Unit => if k = .inl tm.k₁ ∨ k = .inl ka then
          (if k = .inl tm.k₁ ∨ k = .inl ka then S k else (S k).tail) else []) =
          fun k => if k = .inl tm.k₁ ∨ k = .inl ka then S k else [] :=
        funext fun k => by split_ifs <;> rfl
      refine ⟨m + 1, Nat.succ_le_succ hm, StepsTo.head ((oracleStep_of_ne
        (restartMachine tm ka as) (.inl kq) (.inl ka) (.inl qs) (.inr .drain) O
          (l := .inr .sweep) nofun (s, r) S).trans (congrArg some ?_)) (e ▸ h)⟩
      simp only [restartMachine, TM2.stepAux]
      refine (stepAux_sweepPops _ (nodup_sweptStacks tm ka) _ _ _).trans ?_
      simp only [TM2.stepAux, Bool.false_or, hany, cond_true]
      congr 1
      funext j
      by_cases hj : j ∈ sweptStacks tm ka
      · simp [hj, (mem_sweptStacks.1 hj).1, (mem_sweptStacks.1 hj).2]
      · have hj' : j = .inl tm.k₁ ∨ j = .inl ka := by
          rw [mem_sweptStacks] at hj
          tauto
        simp [hj, hj']

/-- **Machines that can be called again.** Let the machine `tm` with the oracle `O` halt on the word
`w` after `n` steps, in whatever configuration it ends. Then `restartMachine`, called with `w`,
returns the same output, whatever the call before has left on the answer stack. The time depends on
the length of `w` and on `n` alone. -/
theorem restartMachine_stepsTo (hqa : kq ≠ ka) (hk₀ : ka ≠ tm.k₀) (hk₁ : ka ≠ tm.k₁) {n : ℕ}
    {w : List (tm.Γ tm.k₀)} {c : tm.Cfg}
    (h : StepsTo (oracleStep tm kq ka qs as O) n (initList tm w) c) (hc : c.l = none)
    (J : List (tm.Γ ka)) :
    ∃ (m : ℕ) (J' : List (tm.Γ ka)), m ≤ 2 * n + (w.length + TM2.opsBound tm * n) + 1 ∧
      StepsTo (restartStep tm kq ka qs as O) m (callCfg (restartMachine tm ka as) (.inl ka) J w)
        (returnCfg (restartMachine tm ka as) (.inl ka) J' (c.stk tm.k₁)) := by
  have hlen : ∀ k, ((initList tm w).stk k).length ≤ w.length := fun k => by
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  obtain ⟨m₁, b, J₁, hm₁, hl, h₁⟩ :=
    restartStep_stepsTo tm kq ka qs as O hqa (b := false) (J := J) h
  obtain ⟨m₂, hm₂, h₂⟩ := restartStep_sweep tm kq ka qs as O (w.length + TM2.opsBound tm * n)
    (c.var, b) false (spareStk ka b c.stk J₁) (fun k hk hk' => by
      rcases k with k | ⟨⟩
      · have hka : k ≠ ka := fun e => hk' (congrArg Sum.inl e)
        have e : spareStk ka b c.stk J₁ (.inl k) = c.stk k := by
          cases b
          · simp [spareStk, Function.update_of_ne hka]
          · simp [spareStk]
        rw [e]
        exact (length_le_of_stepsTo_oracleStep tm kq ka qs as O h hka).trans
          (Nat.add_le_add_right (hlen k) _)
      · have e : (spareStk ka b c.stk J₁ (.inr ())).length = spareLength tm ka b J₁ c := by
          cases b <;> simp [spareStk, spareLength]
        rw [e]
        exact hl.trans (Nat.add_le_add_right (hlen ka) _))
  -- the beginning and the end of the run
  have e₀ : (fun _ => [] : ∀ k, List (TM2.sumΓ tm.Γ (fun _ : Unit => tm.Γ ka) k)) =
      TM2.liftStk (fun _ => []) fun _ => [] := by
    funext k
    cases k <;> rfl
  have hw : (initList tm w).stk = Function.update (fun _ => []) tm.k₀ w := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      rw [FinTM2.initList_stk_k₀, Function.update_self]
    · rw [FinTM2.initList_stk_of_ne tm w hk, Function.update_of_ne hk]
  have e₁ : spareStk ka false (initList tm w).stk J =
      Function.update (Function.update (fun _ => [] :
        ∀ k, List (TM2.sumΓ tm.Γ (fun _ : Unit => tm.Γ ka) k)) (Sum.inl ka) J)
          (Sum.inl tm.k₀) w := by
    rw [hw, e₀]
    simp [spareStk, Function.update_comm hk₀, Function.update_of_ne hk₀]
  have e₂ : restartCfg tm ka as b J₁ c =
      ⟨some (.inr .sweep), ((c.var, b), false), spareStk ka b c.stk J₁⟩ := by
    simp only [restartCfg, hc]
    rfl
  have hout : spareStk ka b c.stk J₁ (.inl tm.k₁) = c.stk tm.k₁ := by
    cases b
    · simp [spareStk, Function.update_of_ne hk₁.symm]
    · simp [spareStk]
  have e₃ : (fun k : tm.K ⊕ Unit =>
      if k = .inl tm.k₁ ∨ k = .inl ka then spareStk ka b c.stk J₁ k else []) =
      Function.update (Function.update (fun _ => [] :
        ∀ k, List (TM2.sumΓ tm.Γ (fun _ : Unit => tm.Γ ka) k)) (Sum.inl ka)
          (spareStk ka b c.stk J₁ (.inl ka))) (Sum.inl tm.k₁) (c.stk tm.k₁) := by
    funext k
    by_cases h₁ : k = .inl tm.k₁
    · subst h₁
      simp [hout]
    · by_cases h₂ : k = .inl ka
      · subst h₂
        simp [Function.update_of_ne h₁]
      · simp [h₁, h₂]
  have c₁ : restartCfg tm ka as false J (initList tm w) =
      callCfg (restartMachine tm ka as) (.inl ka) J w :=
    congrArg (fun R => (⟨some (.inl tm.main), ((tm.initialState, false), false), R⟩ :
      (restartMachine tm ka as).Cfg)) e₁
  have c₂ : (⟨none, ((tm.initialState, false), false), fun k : tm.K ⊕ Unit =>
      if k = .inl tm.k₁ ∨ k = .inl ka then spareStk ka b c.stk J₁ k else []⟩ :
        (restartMachine tm ka as).Cfg) =
      returnCfg (restartMachine tm ka as) (.inl ka) (spareStk ka b c.stk J₁ (.inl ka))
        (c.stk tm.k₁) :=
    congrArg (fun R => (⟨none, ((tm.initialState, false), false), R⟩ :
      (restartMachine tm ka as).Cfg)) e₃
  refine ⟨m₁ + m₂, spareStk ka b c.stk J₁ (.inl ka), by omega, ?_⟩
  rw [← c₁, ← c₂]
  rw [e₂] at h₁
  exact h₁.trans h₂

end Complexity
