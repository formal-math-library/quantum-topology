/-
Every machine with several stacks is carried out by a machine with one tape.
-/
import Canon.Lemmas.Checks.OneTape.InputOutput
import Canon.Lemmas.Checks.OneTape.Machine
import Canon.Lemmas.TM2.Countable
import Canon.Complexity.Basic

/-!
# From several stacks to one tape

Every machine of `Complexity.InFP` is carried out by a machine with one tape, finitely many letters
and finitely many states, and the time grows at most polynomially.

## Main results

* `Checks.OneTape.exists_outputsWithin_cost`: the machine with one tape gives the same answers.
-/

namespace Checks.OneTape

open Turing StateTransition

section Restrict

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- A machine with one tape that stays in a set `S` of states can be read as a machine with the set
`S` of states. -/
theorem exists_restrict (M : TM0.Machine Γ Λ) {S : Set Λ} (hS : TM0.Supports M S) [Inhabited S]
    (h₀ : (default : S).1 = default) : ∃ M' : TM0.Machine Γ S, ∀ (l : List Γ) (n : ℕ)
      (c : TM0.Cfg Γ Λ), StepsTo (TM0.step M) n (TM0.init l) c → TM0.step M c = none →
        ∃ c', StepsTo (TM0.step M') n (TM0.init l) c' ∧ TM0.step M' c' = none ∧
          c'.Tape = c.Tape := by
  classical
  let r : Λ → S := fun q => if h : q ∈ S then ⟨q, h⟩ else default
  have hr : ∀ q (h : q ∈ S), r q = ⟨q, h⟩ := fun q h => dif_pos h
  let M' : TM0.Machine Γ S := fun q a => (M q.1 a).map (Prod.map r id)
  let F : TM0.Cfg Γ Λ → TM0.Cfg Γ S := fun c => ⟨r c.q, c.Tape⟩
  have hstep : ∀ c : TM0.Cfg Γ Λ, c.q ∈ S → TM0.step M' (F c) = (TM0.step M c).map F := by
    rintro ⟨q, T⟩ hq
    change ((M (r q).1 T.head).map (Prod.map r id)).map _ = ((M q T.head).map _).map F
    rw [hr q hq, Option.map_map, Option.map_map]
    rfl
  have hrun : ∀ n (c c' : TM0.Cfg Γ Λ), c.q ∈ S → StepsTo (TM0.step M) n c c' →
      StepsTo (TM0.step M') n (F c) (F c') ∧ c'.q ∈ S := by
    intro n
    induction n with
    | zero =>
      intro c c' hc h
      obtain rfl := stepsTo_zero.1 h
      exact ⟨.refl _ _, hc⟩
    | succ n ih =>
      intro c c' hc h
      obtain ⟨c₁, h₁, h₂⟩ := stepsTo_succ.1 h
      obtain ⟨h₃, h₄⟩ := ih c₁ c' (TM0.step_supports M hS h₁ hc) h₂
      exact ⟨.head (by rw [hstep c hc, h₁]; rfl) h₃, h₄⟩
  refine ⟨M', fun l n c h hc => ⟨F c, ?_, ?_, rfl⟩⟩
  · have h₁ : F (TM0.init l) = TM0.init l := by
      change (⟨r default, Tape.mk₁ l⟩ : TM0.Cfg Γ S) = ⟨default, Tape.mk₁ l⟩
      rw [hr _ hS.1]
      congr 1
      exact Subtype.ext h₀.symm
    exact h₁ ▸ (hrun n _ _ hS.1 h).1
  · rw [hstep c (hrun n _ _ hS.1 h).2, hc]
    rfl

end Restrict

section Supports

variable {K A Λ σ : Type} [DecidableEq K] [Inhabited σ]

/-- The statements that the machine with one tape meets on its way. -/
def reached (m : Λ → TM2.Stmt (fun _ : K => A) Λ σ) : Set (TM2.Stmt (fun _ : K => A) Λ σ) :=
  {.halt} ∪ ⋃ l, {q | q ∈ TM2.stmts₁ (m l)}

omit [DecidableEq K] [Inhabited σ] in
/-- With a statement the machine meets the statements in it. -/
theorem mem_reached {m : Λ → TM2.Stmt (fun _ : K => A) Λ σ} {q q' : TM2.Stmt (fun _ : K => A) Λ σ}
    (hq : q ∈ reached m) (h : q' ∈ TM2.stmts₁ q) : q' ∈ reached m := by
  obtain rfl | hq := hq
  · left
    simpa [TM2.stmts₁] using h
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hq
    exact Or.inr (Set.mem_iUnion.2 ⟨l, TM2.stmts₁_trans hl h⟩)

/-- The machine with one tape stays with the statements that it meets. -/
theorem supports_sim (m : Λ → TM2.Stmt (fun _ : K => A) Λ σ) (main : Λ) (v₀ : σ) :
    TM0.Supports (sim m main v₀ : TM0.Machine (Cell K A) (SimState K A Λ σ))
      {s | s.2.1 ∈ reached m} := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro ⟨p, q, v⟩ a ⟨p', q', v'⟩ s h hq
  have hm : ∀ l, m l ∈ reached m := fun l => Or.inr (Set.mem_iUnion.2 ⟨l, TM2.stmts₁_self⟩)
  replace hq : q ∈ reached m := hq
  change q' ∈ reached m
  rw [Option.mem_def] at h
  cases p <;> cases q <;> simp only [sim, reduceCtorEq] at h
  all_goals try split_ifs at h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    first
    | exact hq
    | exact hm _
    | refine mem_reached hq ?_
      rw [Bool.cond_eq_ite]
      split_ifs <;> simp [TM2.stmts₁, TM2.stmts₁_self]
    | exact mem_reached hq (by simp [TM2.stmts₁, TM2.stmts₁_self])

end Supports

section Normal

open TM2

variable {Γ₀ Γ₁ : Type}

/-- Every machine with several stacks has a normal form, in which all stacks have one finite
alphabet, with the same answers after the same number of steps. -/
theorem exists_normalForm [Finite Γ₁] (M : TM2ComputableAux Γ₀ Γ₁) :
    ∃ c : NormalForm Γ₀ Γ₁, Function.Injective c.emb₀ ∧ Function.Injective c.emb₁ ∧
      ∀ (w : List Γ₀) (v : List Γ₁) (n : ℕ),
        StepsTo M.tm.step n (initList M.tm (w.map M.inputAlphabet.invFun))
          (haltList M.tm (v.map M.outputAlphabet.invFun)) →
        StepsTo (step c.m) n ⟨some c.main, c.init, only c.k₀ (w.map c.emb₀)⟩
          ⟨none, c.init, only c.k₁ (v.map c.emb₁)⟩ := by
  classical
  obtain ⟨tm, e₀, e₁⟩ := M
  have := tm.kFin
  have := tm.ΛFin
  have := tm.σFin
  have := tm.Γk₀Fin
  have : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ e₁.symm
  let P : Set (Σ k, tm.Γ k) :=
    (Set.range (fun γ : tm.Γ tm.k₀ => (⟨tm.k₀, γ⟩ : Σ k, tm.Γ k)) ∪
      Set.range (fun γ : tm.Γ tm.k₁ => (⟨tm.k₁, γ⟩ : Σ k, tm.Γ k))) ∪ ⋃ l, (tm.m l).pushed
  have : Finite P := ((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_iUnion fun l => (tm.m l).finite_pushed)
  let eA : Option P ≃ Fin (Nat.card (Option P)) := Finite.equivFin _
  let enc : (Σ k, tm.Γ k) → Fin (Nat.card (Option P)) := fun x =>
    eA (if h : x ∈ P then some ⟨x, h⟩ else none)
  let dec : ∀ k, Fin (Nat.card (Option P)) → Option (tm.Γ k) := fun k a =>
    (eA.symm a).bind fun x => if h : x.1.1 = k then some (h ▸ x.1.2) else none
  have hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2 := fun x hx => by
    simp [dec, enc, hx]
  have henc : ∀ k, (∀ γ, (⟨k, γ⟩ : Σ k, tm.Γ k) ∈ P) →
      Function.Injective fun γ : tm.Γ k => enc ⟨k, γ⟩ := fun k hk γ γ' h =>
    Option.some.inj ((hdec _ (hk γ)).symm.trans ((congrArg (dec k) h).trans (hdec _ (hk γ'))))
  let eK : tm.K ≃ Fin (Nat.card tm.K) := Finite.equivFin _
  let eΛ : tm.Λ ≃ Fin (Nat.card tm.Λ) := Finite.equivFin _
  let eσ : tm.σ ≃ Fin (Nat.card tm.σ) := Finite.equivFin _
  have h₀ : ∀ γ, (⟨tm.k₀, γ⟩ : Σ k, tm.Γ k) ∈ P := fun γ => Or.inl (Or.inl ⟨γ, rfl⟩)
  have h₁ : ∀ γ, (⟨tm.k₁, γ⟩ : Σ k, tm.Γ k) ∈ P := fun γ => Or.inl (Or.inr ⟨γ, rfl⟩)
  refine ⟨⟨_, _, _, _, eK tm.k₀, eK tm.k₁, eΛ tm.main, eσ tm.initialState,
    fun l' => (tm.m (eΛ.symm l')).translate eK eΛ eσ enc dec,
    fun a => enc ⟨tm.k₀, e₀.symm a⟩, fun b => enc ⟨tm.k₁, e₁.symm b⟩⟩,
    (henc _ h₀).comp e₀.symm.injective, (henc _ h₁).comp e₁.symm.injective, fun w v n h => ?_⟩
  have hi : (initList tm (w.map e₀.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (w.map e₀.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      rw [FinTM2.initList_stk_k₀, Function.update_self]
    · rw [FinTM2.initList_stk_of_ne tm _ hk, Function.update_of_ne hk]
  have ho : (haltList tm (v.map e₁.invFun)).stk =
      Function.update (fun _ => []) tm.k₁ (v.map e₁.invFun) := by
    funext k
    by_cases hk : k = tm.k₁
    · subst hk
      rw [FinTM2.haltList_stk_k₁, Function.update_self]
    · rw [FinTM2.haltList_stk_of_ne tm _ hk, Function.update_of_ne hk]
  have hs := stepsTo_translate (eK := eK) (eΛ := eΛ) (eσ := eσ) (dec := dec) hdec tm.m
    (fun l => Set.subset_union_of_subset_right (Set.subset_iUnion (fun l => (tm.m l).pushed) l) _)
    (fun k γ hγ => ?_) h
  · have h₂ : (initList tm (w.map e₀.invFun)).translate eK eΛ eσ enc = ⟨some (eΛ tm.main),
        eσ tm.initialState, only (eK tm.k₀) (w.map fun a => enc ⟨tm.k₀, e₀.symm a⟩)⟩ := by
      unfold Cfg.translate
      rw [hi, translateStk_update, List.map_map]
      rfl
    have h₃ : (haltList tm (v.map e₁.invFun)).translate eK eΛ eσ enc = ⟨none,
        eσ tm.initialState, only (eK tm.k₁) (v.map fun b => enc ⟨tm.k₁, e₁.symm b⟩)⟩ := by
      unfold Cfg.translate
      rw [ho, translateStk_update, List.map_map]
      rfl
    rwa [h₂, h₃] at hs
  · by_cases hk : k = tm.k₀
    · subst hk
      exact h₀ γ
    · rw [FinTM2.initList_stk_of_ne tm _ hk] at hγ
      cases hγ

end Normal

/-- The bound on the time grows with the time. -/
theorem cost_mono (D a : ℕ) : Monotone (cost D a) := fun s t h => by
  have h₁ : D * s ≤ D * t := Nat.mul_le_mul_left _ h
  have h₂ : s * (D * (2 * (a + D * s) + 4)) ≤ t * (D * (2 * (a + D * t) + 4)) :=
    Nat.mul_le_mul h (Nat.mul_le_mul_left _ (by omega))
  rw [cost, cost]
  omega

/-- The bound on the time is a polynomial, if the time is. -/
theorem exists_eval_eq_cost (D : ℕ) (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ a, cost D a (p.eval a) = q.eval a :=
  ⟨.X + 1 + p * (.C D * (2 * (.X + .C D * p) + 4)) + (.X + .C D * p + 3), fun a => by simp [cost]⟩

variable {Γ₀ Γ₁ : Type}

/-- **Every machine with several stacks is carried out by a machine with one tape**, and the time
grows at most as `Checks.OneTape.cost`. -/
theorem exists_outputsWithin_cost [Finite Γ₁] (M : TM2ComputableAux Γ₀ Γ₁) :
    ∃ (M' : Machine Γ₀ Γ₁) (D : ℕ), ∀ (w : List Γ₀) (v : List Γ₁) (t : ℕ),
      Complexity.OutputsWithin M w v t → M'.OutputsWithin w v (cost D w.length t) := by
  obtain ⟨c, h₀, h₁, hc⟩ := exists_normalForm M
  let _ : Inhabited (Fin c.nσ) := ⟨c.init⟩
  let S : Set (SimState (Fin c.nK) (Fin c.nA) (Fin c.nΛ) (Fin c.nσ)) := {s | s.2.1 ∈ reached c.m}
  have hS : S.Finite := by
    have h : (reached c.m).Finite :=
      (Set.finite_singleton _).union (Set.finite_iUnion fun l => Finset.finite_toSet _)
    exact (Set.finite_univ.prod (h.prod Set.finite_univ)).subset fun s hs =>
      ⟨trivial, hs, trivial⟩
  have : Finite S := hS
  let _ : Inhabited S := ⟨default, Or.inl rfl⟩
  obtain ⟨P, hP⟩ := exists_restrict _ (supports_sim c.m c.main c.init) rfl
  refine ⟨{
    Letter := Cell (Fin c.nK) (Fin c.nA)
    State := S
    program := P
    input := letter c.k₀ ∘ c.emb₀
    input_injective := (letter_injective _).comp h₀
    input_ne := fun a => letter_ne _ _
    output := letter c.k₁ ∘ c.emb₁
    output_injective := (letter_injective _).comp h₁
    output_ne := fun a => letter_ne _ _ }, Finset.univ.sup fun l => depth (c.m l),
    fun w v t h => ?_⟩
  obtain ⟨n, hn, hs⟩ := FinTM2.nonempty_outputsInTime_iff.1 h
  obtain ⟨N, hN, T, hT, hs'⟩ := exists_stepsTo_sim (v₀ := c.init)
    (fun l => Finset.le_sup (f := fun l => depth (c.m l)) (Finset.mem_univ l)) (hc w v n hs)
  obtain ⟨d, hd, hd', hdT⟩ := hP _ _ _ hs' rfl
  refine ⟨N, hN.trans ((cost_mono _ _ hn).trans_eq' (by simp)), d, ?_, hd', 0, fun j => ?_⟩
  · rwa [List.map_map] at hd
  · rw [zero_add, hdT, hT, List.map_map]

end Checks.OneTape
