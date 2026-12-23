import Canon.Complexity.Basic
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Complexity.Window.Basic
import Canon.Lemmas.TM2.Run
import Mathlib.Data.Set.Finite.Lattice

/-!
# A stack machine is a window machine

A step of a multi-stack machine `Turing.FinTM2` carries out the statement of the current label.
The statement reads and changes only the top of every stack, down to a depth bounded by the
number of its pushes and pops, and the letters it can put on a stack are the finitely many
values of its push instructions. After numbering the stacks, the pairs of a label with an
internal state and the letters that can occur, the machine becomes a window machine
(`Complexity.WindowMachine`), plain data over natural numbers.

* `Complexity.TM2.stepAux_append`: carrying out a statement commutes with putting letters under
  stacks that are higher than the number of pushes and pops of the statement.
* `Complexity.TM2.pushed`, `Complexity.TM2.finite_pushed`: the letters that a statement can push,
  finitely many.
* `Complexity.TM2.windowMachine`, `Complexity.TM2.step_windowMachine`: the window machine of a
  program and of a numbering, and its steps on the codes of the configurations.
* `Complexity.exists_windowMachine`: every machine with input and output alphabets is simulated
  step by step by a valid window machine, which stays on the code of a halting configuration.
-/

namespace Complexity

namespace TM2

open Turing

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

/-- **Locality of a statement.** If every stack is either given in full or given down to a depth
larger than the number of pushes and pops of the statement, then the statement acts on the
stacks with any letters `R k` put under the deep ones as it acts on the given tops: same label,
same internal state, and the same new tops over `R k`. -/
theorem stepAux_append (q : TM2.Stmt Γ Λ σ) (v : σ) (T R : ∀ k, List (Γ k))
    (h : ∀ k, R k = [] ∨ stackOps q < (T k).length) :
    TM2.stepAux q v (fun k => T k ++ R k) =
      ⟨(TM2.stepAux q v T).l, (TM2.stepAux q v T).var,
        fun k => (TM2.stepAux q v T).stk k ++ R k⟩ := by
  induction q generalizing v T with
  | push k' f q ih =>
    simp only [TM2.stepAux]
    have e : Function.update (fun k => T k ++ R k) k' (f v :: (T k' ++ R k')) =
        fun k => Function.update T k' (f v :: T k') k ++ R k := by
      funext k
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rw [e]
    refine ih v _ fun k => ?_
    rcases h k with h | h
    · exact Or.inl h
    · right
      simp only [stackOps] at h
      by_cases hk : k = k'
      · subst hk; simp; omega
      · simp only [Function.update_of_ne hk]; omega
  | peek k' f q ih =>
    simp only [TM2.stepAux]
    have e : (T k' ++ R k').head? = (T k').head? := by
      rcases h k' with h | h
      · rw [h, List.append_nil]
      · cases hT : T k' with
        | nil => rw [hT] at h; simp at h
        | cons a l => rfl
    rw [e]
    exact ih _ _ fun k => by simpa only [stackOps] using h k
  | pop k' f q ih =>
    simp only [TM2.stepAux]
    have e : (T k' ++ R k').head? = (T k').head? := by
      rcases h k' with h | h
      · rw [h, List.append_nil]
      · cases hT : T k' with
        | nil => rw [hT] at h; simp at h
        | cons a l => rfl
    have e' : Function.update (fun k => T k ++ R k) k' (T k' ++ R k').tail =
        fun k => Function.update T k' (T k').tail k ++ R k := by
      funext k
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self]
        rcases h k with h | h
        · rw [h, List.append_nil, List.append_nil]
        · cases hT : T k with
          | nil => rw [hT] at h; simp at h
          | cons a l => rfl
      · simp [Function.update_of_ne hk]
    rw [e, e']
    refine ih _ _ fun k => ?_
    rcases h k with h | h
    · exact Or.inl h
    · right
      simp only [stackOps] at h
      by_cases hk : k = k'
      · subst hk; simp; omega
      · simp only [Function.update_of_ne hk]; omega
  | load a q ih =>
    simp only [TM2.stepAux]
    exact ih _ _ fun k => by simpa only [stackOps] using h k
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v T fun k => (h k).imp_right fun h => lt_of_le_of_lt (le_max_right _ _) h
    · exact ih₁ v T fun k => (h k).imp_right fun h => lt_of_le_of_lt (le_max_left _ _) h
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

/-- The letters that a statement can push, each with the index of its stack. -/
def pushed : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ∪ pushed q₂
  | .goto _ => ∅
  | .halt => ∅

omit [DecidableEq K] in
/-- A statement of a machine with finitely many internal states can push finitely many
letters. -/
theorem finite_pushed [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushed q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek k f q ih => exact ih
  | pop k f q ih => exact ih
  | load a q ih => exact ih
  | branch f q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- If a set of letters contains the letters that a statement can push and the letters of the
stacks, then it contains the letters of the stacks after the statement. -/
theorem mem_of_mem_stepAux_stk {L : Set (Σ k, Γ k)} (q : TM2.Stmt Γ Λ σ) (hq : pushed q ⊆ L)
    (v : σ) (S : ∀ k, List (Γ k)) (hS : ∀ k, ∀ x ∈ S k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) (k : K) :
    ∀ x ∈ (TM2.stepAux q v S).stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux]
    refine ih (fun p hp => hq (Or.inr hp)) _ _ fun j x hx => ?_
    by_cases hj : j = k'
    · subst hj
      rw [Function.update_self, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS j x hx
    · rw [Function.update_of_ne hj] at hx
      exact hS j x hx
  | peek k' f q ih =>
    simp only [TM2.stepAux]
    exact ih hq _ _ hS
  | pop k' f q ih =>
    simp only [TM2.stepAux]
    refine ih hq _ _ fun j x hx => ?_
    by_cases hj : j = k'
    · subst hj
      rw [Function.update_self] at hx
      exact hS j x (List.mem_of_mem_tail hx)
    · rw [Function.update_of_ne hj] at hx
      exact hS j x hx
  | load a q ih =>
    simp only [TM2.stepAux]
    exact ih hq _ _ hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ (fun p hp => hq (Or.inr hp)) v S hS
    · exact ih₁ (fun p hp => hq (Or.inl hp)) v S hS
  | goto f => exact hS k
  | halt => exact hS k

/-- The configuration after one step, or the configuration itself when the machine has
halted. -/
def next (m : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  (TM2.step m c).getD c

/-- The configuration after one step is the one that the step function gives. -/
theorem next_eq_of_step_eq_some {m : Λ → TM2.Stmt Γ Λ σ} {c c' : TM2.Cfg Γ Λ σ}
    (h : TM2.step m c = some c') : next m c = c' := by
  rw [next, h, Option.getD_some]

/-- A configuration without a successor stays as it is. -/
theorem next_eq_of_step_eq_none {m : Λ → TM2.Stmt Γ Λ σ} {c : TM2.Cfg Γ Λ σ}
    (h : TM2.step m c = none) : next m c = c := by
  rw [next, h, Option.getD_none]

/-- A run of `n` steps that ends in a configuration without a successor is found by `next`
after any number `t ≥ n` of steps. -/
theorem iterate_next_eq_of_stepsTo {m : Λ → TM2.Stmt Γ Λ σ} {n : ℕ} {c c' : TM2.Cfg Γ Λ σ}
    (h : StateTransition.StepsTo (TM2.step m) n c c') (hc' : TM2.step m c' = none) {t : ℕ}
    (hnt : n ≤ t) : (next m)^[t] c = c' := by
  induction n generalizing c t with
  | zero =>
    obtain rfl := StateTransition.stepsTo_zero.1 h
    exact Function.iterate_fixed (next_eq_of_step_eq_none hc') t
  | succ n ih =>
    obtain ⟨b, hb, hbc⟩ := StateTransition.stepsTo_succ.1 h
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply, next_eq_of_step_eq_some hb]
    exact ih hbc (by omega)

/-- **Locality of a step.** If every statement of the program carries out fewer than `s` pushes
and pops, then the next configuration is found from the top `s` letters of every stack: the
letters below stay where they are, under the new tops. -/
theorem next_eq_append_drop (m : Λ → TM2.Stmt Γ Λ σ) {s : ℕ} (hs : ∀ l, stackOps (m l) < s)
    (c : TM2.Cfg Γ Λ σ) :
    next m c =
      ⟨(next m ⟨c.l, c.var, fun k => (c.stk k).take s⟩).l,
        (next m ⟨c.l, c.var, fun k => (c.stk k).take s⟩).var,
        fun k => (next m ⟨c.l, c.var, fun k => (c.stk k).take s⟩).stk k ++ (c.stk k).drop s⟩ := by
  obtain ⟨l, v, S⟩ := c
  have e : S = fun k => (S k).take s ++ (S k).drop s := by
    funext k
    rw [List.take_append_drop]
  cases l with
  | none =>
    simp only [next, TM2.step, Option.getD_none]
    rw [← e]
  | some l =>
    simp only [next, TM2.step, Option.getD_some]
    conv_lhs => rw [e]
    refine stepAux_append _ _ _ _ fun k => ?_
    rcases Nat.lt_or_ge s (S k).length with h | h
    · right
      rw [List.length_take, Nat.min_eq_left h.le]
      exact hs l
    · exact Or.inl (List.drop_eq_nil_of_le h)

/-- If a set of letters contains the letters that the statements of the program can push and
the letters of a configuration, then it contains the letters of the next configuration. -/
theorem mem_of_mem_next_stk {L : Set (Σ k, Γ k)} {m : Λ → TM2.Stmt Γ Λ σ}
    (hm : ∀ l, pushed (m l) ⊆ L) {c : TM2.Cfg Γ Λ σ}
    (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) (k : K) :
    ∀ x ∈ (next m c).stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact hc k
  | some l => exact mem_of_mem_stepAux_stk (m l) (hm l) v S hc k

/-- If every statement of the program carries out fewer than `s` pushes and pops, then a stack
of the next configuration is less than `s` letters longer than before. -/
theorem length_next_stk_le {m : Λ → TM2.Stmt Γ Λ σ} {s : ℕ} (hs : ∀ l, stackOps (m l) < s)
    (c : TM2.Cfg Γ Λ σ) (k : K) : ((next m c).stk k).length ≤ (c.stk k).length + s := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact Nat.le_add_right _ _
  | some l =>
    exact (length_stepAux_le (m l) v S k).trans (Nat.add_le_add_left (hs l).le _)

/-- A letter of the set `L` for the stack `k` whose number is `c`, if there is one. -/
noncomputable def decodeLetter (L : Set (Σ k, Γ k)) (code : (Σ k, Γ k) → ℕ) (k : K) (c : ℕ) :
    Option (Γ k) :=
  open Classical in
  if h : ∃ x : Γ k, (⟨k, x⟩ : Σ k, Γ k) ∈ L ∧ code ⟨k, x⟩ = c then some h.choose else none

omit [DecidableEq K] in
/-- For a numbering that is injective on the set `L`, the letter of `L` with the number of a
letter of `L` is that letter. -/
theorem decodeLetter_code {L : Set (Σ k, Γ k)} {code : (Σ k, Γ k) → ℕ}
    (hcode : Set.InjOn code L) {k : K} {x : Γ k} (hx : (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    decodeLetter L code k (code ⟨k, x⟩) = some x := by
  have h : ∃ y : Γ k, (⟨k, y⟩ : Σ k, Γ k) ∈ L ∧ code ⟨k, y⟩ = code ⟨k, x⟩ := ⟨x, hx, rfl⟩
  rw [decodeLetter, dif_pos h]
  have e := hcode h.choose_spec.1 hx h.choose_spec.2
  rw [Sigma.mk.inj_iff] at e
  rw [eq_of_heq e.2]

omit [DecidableEq K] in
/-- A word of letters of the set `L` is read back from the numbers of its letters. -/
theorem filterMap_decodeLetter_map {L : Set (Σ k, Γ k)} {code : (Σ k, Γ k) → ℕ}
    (hcode : Set.InjOn code L) {k : K} {l : List (Γ k)}
    (hl : ∀ x ∈ l, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    (l.map fun x => code ⟨k, x⟩).filterMap (decodeLetter L code k) = l := by
  rw [List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := l)]
  exact List.filterMap_congr fun x hx => decodeLetter_code hcode (hl x hx)

/-- The code of a configuration for a list `ks` of stack indices, a numbering `code` of the
letters and a numbering `cq` of the pairs of a label and an internal state: the number of the
pair of the configuration, and the stacks in the order of the list, letter by letter. -/
def encCfg (ks : List K) (code : (Σ k, Γ k) → ℕ) (cq : Option Λ × σ → ℕ)
    (c : TM2.Cfg Γ Λ σ) : ℕ × List (List ℕ) :=
  (cq (c.l, c.var), ks.map fun k => (c.stk k).map fun x => code ⟨k, x⟩)

/-- The window machine of a program `m`, for a list `ks` of the stack indices, a depth `s`, a
set `L` of letters with a numbering `code` below `nSym`, and a numbering `cq` of the pairs of a
label and an internal state below `nQ` with a decoding `dq`. Its transition decodes the control
state and the top `s` letters of every stack, carries out one step of the program on them
(none on a halted configuration), and then replaces the top `s` letters of every stack by the
numbers of the letters of the new top. -/
noncomputable def windowMachine (m : Λ → TM2.Stmt Γ Λ σ) (ks : List K) (s nSym nQ : ℕ)
    (L : Set (Σ k, Γ k)) (code : (Σ k, Γ k) → ℕ) (cq : Option Λ × σ → ℕ)
    (dq : ℕ → Option Λ × σ) : WindowMachine where
  numStacks := ks.length
  numSymbols := nSym
  numStates := nQ
  window := 2 * s
  trans q u :=
    (cq ((next m ⟨(dq q).1, (dq q).2, fun k =>
        ((u.getD (ks.idxOf k) []).take s).filterMap (decodeLetter L code k)⟩).l,
      (next m ⟨(dq q).1, (dq q).2, fun k =>
        ((u.getD (ks.idxOf k) []).take s).filterMap (decodeLetter L code k)⟩).var),
    ks.map fun k => (s, ((next m ⟨(dq q).1, (dq q).2, fun k =>
        ((u.getD (ks.idxOf k) []).take s).filterMap (decodeLetter L code k)⟩).stk k).map
          fun x => code ⟨k, x⟩))

/-- The window machine of a program is valid as soon as every statement carries out fewer
pushes and pops than the depth and the numberings stay below their bounds. -/
theorem isValid_windowMachine {m : Λ → TM2.Stmt Γ Λ σ} (ks : List K) {s nSym nQ : ℕ}
    (hs : ∀ l, stackOps (m l) < s) (L : Set (Σ k, Γ k)) {code : (Σ k, Γ k) → ℕ}
    (hcode : ∀ p, code p < nSym) {cq : Option Λ × σ → ℕ} (hcq : ∀ x, cq x < nQ)
    (dq : ℕ → Option Λ × σ) : (windowMachine m ks s nSym nQ L code cq dq).IsValid := by
  intro q _ u _ _
  refine ⟨hcq _, List.length_map _, fun a ha => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  refine ⟨Nat.le_mul_of_pos_left s two_pos, ?_, fun γ hγ => ?_⟩
  · rw [List.length_map]
    refine (length_next_stk_le hs _ k).trans ?_
    have h1 := List.length_filterMap_le (decodeLetter L code k)
      ((u.getD (ks.idxOf k) []).take s)
    have h2 : ((u.getD (ks.idxOf k) []).take s).length ≤ s := by
      rw [List.length_take]
      exact Nat.min_le_left _ _
    change (List.filterMap _ _).length + s ≤ 2 * s
    omega
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hγ
    exact hcode _

/-- The member of `ks.map g` at the first place of `k` in the list `ks` is `g k`. -/
theorem getD_map_idxOf {β : Type*} {ks : List K} {k : K} (hk : k ∈ ks)
    (g : K → β) (d : β) : (ks.map g).getD (ks.idxOf k) d = g k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hk]
  rfl

/-- **The window machine follows the program.** On the code of a configuration whose letters
lie in `L`, one step of the window machine gives the code of the next configuration. -/
theorem step_windowMachine {m : Λ → TM2.Stmt Γ Λ σ} {ks : List K} (hks : ∀ k, k ∈ ks)
    {s : ℕ} (hs : ∀ l, stackOps (m l) < s) (nSym nQ : ℕ) {L : Set (Σ k, Γ k)}
    {code : (Σ k, Γ k) → ℕ} (hcode : Set.InjOn code L) {cq : Option Λ × σ → ℕ}
    {dq : ℕ → Option Λ × σ} (hdq : ∀ x, dq (cq x) = x) {c : TM2.Cfg Γ Λ σ}
    (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    (windowMachine m ks s nSym nQ L code cq dq).step (encCfg ks code cq c) =
      encCfg ks code cq (next m c) := by
  have hwin : ∀ k, (((((encCfg ks code cq c).2.map (List.take (2 * s))).getD
      (ks.idxOf k) []).take s).filterMap (decodeLetter L code k)) = (c.stk k).take s := by
    intro k
    simp only [encCfg, List.map_map]
    rw [getD_map_idxOf (hks k)]
    simp only [Function.comp_apply]
    rw [List.take_take, Nat.min_eq_left (Nat.le_mul_of_pos_left s two_pos), ← List.map_take]
    exact filterMap_decodeLetter_map hcode fun x hx => hc k x (List.mem_of_mem_take hx)
  have hcfg : (⟨(dq (cq (c.l, c.var))).1, (dq (cq (c.l, c.var))).2, fun k =>
      (((((encCfg ks code cq c).2.map (List.take (2 * s))).getD
        (ks.idxOf k) []).take s).filterMap (decodeLetter L code k))⟩ : TM2.Cfg Γ Λ σ) =
      ⟨c.l, c.var, fun k => (c.stk k).take s⟩ := by
    rw [hdq]
    congr 1
    funext k
    exact hwin k
  rw [next_eq_append_drop m hs c]
  simp only [WindowMachine.step, windowMachine]
  rw [show (encCfg ks code cq c).1 = cq (c.l, c.var) from rfl, hcfg]
  simp only [encCfg, List.zipWith_map, List.zipWith_self, List.map_append, List.map_drop]

/-- The window machine follows the program for any number of steps, halted configurations
staying as they are. -/
theorem iterate_step_windowMachine {m : Λ → TM2.Stmt Γ Λ σ} {ks : List K} (hks : ∀ k, k ∈ ks)
    {s : ℕ} (hs : ∀ l, stackOps (m l) < s) (nSym nQ : ℕ) {L : Set (Σ k, Γ k)}
    (hm : ∀ l, pushed (m l) ⊆ L) {code : (Σ k, Γ k) → ℕ} (hcode : Set.InjOn code L)
    {cq : Option Λ × σ → ℕ} {dq : ℕ → Option Λ × σ} (hdq : ∀ x, dq (cq x) = x) (t : ℕ)
    {c : TM2.Cfg Γ Λ σ} (hc : ∀ k, ∀ x ∈ c.stk k, (⟨k, x⟩ : Σ k, Γ k) ∈ L) :
    (windowMachine m ks s nSym nQ L code cq dq).step^[t] (encCfg ks code cq c) =
      encCfg ks code cq ((next m)^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      step_windowMachine hks hs nSym nQ hcode hdq hc]
    exact ih fun k => mem_of_mem_next_stk hm hc k

/-- A list without repetitions, mapped by a function that is constant off one point `a`, is
the constant list changed at the place of `a`. -/
theorem map_eq_set_replicate {β : Type*} {ks : List K} (hks : ks.Nodup) (g : K → β) (b : β)
    (a : K) (h : ∀ k, k ≠ a → g k = b) :
    ks.map g = (List.replicate ks.length b).set (ks.idxOf a) (g a) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < ks.length := by simpa using h₁
  rw [List.getElem_map, List.getElem_set, List.getElem_replicate]
  by_cases hia : ks[i] = a
  · rw [if_pos (by rw [← hia]; exact hks.idxOf_getElem i hi), hia]
  · rw [if_neg, h _ hia]
    intro hidx
    subst hidx
    exact hia (List.getElem_idxOf hi)

end TM2

/-- The members of a finite set can be numbered: some function to the natural numbers at most
`n` is injective on the set. -/
theorem exists_injOn_lt_of_finite {α : Type*} {L : Set α} (hL : L.Finite) :
    ∃ (n : ℕ) (code : α → ℕ), (∀ p, code p < n + 1) ∧ Set.InjOn code L := by
  classical
  have := hL.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨n, fun p => if h : p ∈ L then (e ⟨p, h⟩ : ℕ) else n, fun p => ?_,
    fun p hp p' hp' h => ?_⟩
  · by_cases h : p ∈ L
    · simp only [dif_pos h]
      exact (e ⟨p, h⟩).is_lt.trans (Nat.lt_succ_self n)
    · simp only [dif_neg h]
      exact Nat.lt_succ_self n
  · simp only [dif_pos hp, dif_pos hp'] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))

open Turing in
/-- **A stack machine is a window machine.** For every multi-stack machine with input alphabet
`Γ₀` and output alphabet `Γ₁` there are a valid window machine, two of its stacks, one of its
control states and injective numberings of the two alphabets by letters of the window machine
such that, whenever the stack machine halts within `t` steps on the word `w` with output `v`,
the window machine, started in that control state with the numbers of the letters of `w` on the
first of the two stacks and all other stacks empty, has the numbers of the letters of `v` on
the second one after exactly `t` steps. -/
theorem exists_windowMachine {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁]
    (M : Turing.TM2ComputableAux Γ₀ Γ₁) :
    ∃ (W : WindowMachine) (i₀ i₁ q₀ : ℕ) (ι : Γ₀ → ℕ) (o : Γ₁ → ℕ),
      W.IsValid ∧ i₀ < W.numStacks ∧ i₁ < W.numStacks ∧ q₀ < W.numStates ∧
      (∀ a, ι a < W.numSymbols) ∧ Function.Injective ι ∧
      (∀ b, o b < W.numSymbols) ∧ Function.Injective o ∧
      ∀ (w : List Γ₀) (v : List Γ₁) (t : ℕ), OutputsWithin M w v t →
        ((W.step^[t] (q₀, (List.replicate W.numStacks []).set i₀ (w.map ι))).2.getD i₁ []) =
          v.map o := by
  classical
  have := M.tm.ΛFin
  have := M.tm.σFin
  have := M.tm.kFin
  have : Finite (M.tm.Γ M.tm.k₀) := Finite.of_equiv Γ₀ M.inputAlphabet.symm
  have : Finite (M.tm.Γ M.tm.k₁) := Finite.of_equiv Γ₁ M.outputAlphabet.symm
  -- the letters that can occur, and their numbers
  obtain ⟨L, hL⟩ : ∃ L : Set (Σ k, M.tm.Γ k), L = (⋃ l, TM2.pushed (M.tm.m l)) ∪
      (Set.range (Sigma.mk M.tm.k₀) ∪ Set.range (Sigma.mk M.tm.k₁)) := ⟨_, rfl⟩
  have hLfin : L.Finite := by
    rw [hL]
    exact (Set.finite_iUnion fun l => TM2.finite_pushed (M.tm.m l)).union
      ((Set.finite_range _).union (Set.finite_range _))
  have hm : ∀ l, TM2.pushed (M.tm.m l) ⊆ L := fun l p hp => by
    rw [hL]
    exact Or.inl (Set.mem_iUnion.2 ⟨l, hp⟩)
  have h₀ : ∀ x : M.tm.Γ M.tm.k₀, (⟨M.tm.k₀, x⟩ : Σ k, M.tm.Γ k) ∈ L := fun x => by
    rw [hL]
    exact Or.inr (Or.inl ⟨x, rfl⟩)
  have h₁ : ∀ x : M.tm.Γ M.tm.k₁, (⟨M.tm.k₁, x⟩ : Σ k, M.tm.Γ k) ∈ L := fun x => by
    rw [hL]
    exact Or.inr (Or.inr ⟨x, rfl⟩)
  obtain ⟨n, code, hcode, hinj⟩ := exists_injOn_lt_of_finite hLfin
  -- the numbers of the pairs of a label and an internal state
  obtain ⟨nQ, cq, hcq, hcqinj⟩ :=
    exists_injOn_lt_of_finite (Set.finite_univ (α := Option M.tm.Λ × M.tm.σ))
  have hdq : ∀ x, Function.invFun cq (cq x) = x :=
    Function.leftInverse_invFun (Set.injOn_univ.1 hcqinj)
  have hs : ∀ l, TM2.stackOps (M.tm.m l) < TM2.opsBound M.tm + 1 := fun l =>
    Nat.lt_succ_of_le (TM2.stackOps_le_opsBound M.tm l)
  have hks : ∀ k : M.tm.K, k ∈ (Finset.univ : Finset M.tm.K).toList := fun k =>
    Finset.mem_toList.2 (Finset.mem_univ k)
  refine ⟨TM2.windowMachine M.tm.m (Finset.univ : Finset M.tm.K).toList
      (TM2.opsBound M.tm + 1) (n + 1) (nQ + 1) L code cq (Function.invFun cq),
    (Finset.univ : Finset M.tm.K).toList.idxOf M.tm.k₀,
    (Finset.univ : Finset M.tm.K).toList.idxOf M.tm.k₁,
    cq (some M.tm.main, M.tm.initialState),
    fun a => code ⟨M.tm.k₀, M.inputAlphabet.invFun a⟩,
    fun b => code ⟨M.tm.k₁, M.outputAlphabet.invFun b⟩,
    TM2.isValid_windowMachine _ hs L hcode hcq _,
    List.idxOf_lt_length_iff.2 (hks _), List.idxOf_lt_length_iff.2 (hks _), hcq _,
    fun a => hcode _, fun a a' h => ?_, fun b => hcode _, fun b b' h => ?_,
    fun w v t hwv => ?_⟩
  · have e := hinj (h₀ _) (h₀ _) h
    rw [Sigma.mk.inj_iff] at e
    exact M.inputAlphabet.symm.injective (eq_of_heq e.2)
  · have e := hinj (h₁ _) (h₁ _) h
    rw [Sigma.mk.inj_iff] at e
    exact M.outputAlphabet.symm.injective (eq_of_heq e.2)
  · obtain ⟨j, hjt, hrun⟩ := Turing.FinTM2.nonempty_outputsInTime_iff.1 hwv
    have hinit : (cq (some M.tm.main, M.tm.initialState),
        (List.replicate (Finset.univ : Finset M.tm.K).toList.length []).set
          ((Finset.univ : Finset M.tm.K).toList.idxOf M.tm.k₀)
          (w.map fun a => code ⟨M.tm.k₀, M.inputAlphabet.invFun a⟩)) =
        TM2.encCfg (Finset.univ : Finset M.tm.K).toList code cq
          (initList M.tm (w.map M.inputAlphabet.invFun)) := by
      refine Prod.ext rfl ?_
      change _ = List.map _ _
      rw [TM2.map_eq_set_replicate (Finset.nodup_toList _) _ [] M.tm.k₀ fun k hk => by
        rw [Turing.FinTM2.initList_stk_of_ne _ _ hk, List.map_nil]]
      rw [Turing.FinTM2.initList_stk_k₀, List.map_map]
      rfl
    have hletters : ∀ k, ∀ x ∈ (initList M.tm (w.map M.inputAlphabet.invFun)).stk k,
        (⟨k, x⟩ : Σ k, M.tm.Γ k) ∈ L := by
      intro k x hx
      by_cases hk : k = M.tm.k₀
      · subst hk
        exact h₀ x
      · rw [Turing.FinTM2.initList_stk_of_ne _ _ hk] at hx
        simp at hx
    change ((TM2.windowMachine M.tm.m _ _ _ _ L code cq _).step^[t] (cq _,
      (List.replicate (Finset.univ : Finset M.tm.K).toList.length []).set _ _)).2.getD _ [] = _
    rw [hinit, TM2.iterate_step_windowMachine hks hs _ _ hm hinj hdq t hletters,
      TM2.iterate_next_eq_of_stepsTo hrun (Turing.FinTM2.step_haltList _ _) hjt]
    change (List.map _ _).getD _ [] = _
    rw [TM2.getD_map_idxOf (hks _), Turing.FinTM2.haltList_stk_k₁, List.map_map]
    rfl

end Complexity
