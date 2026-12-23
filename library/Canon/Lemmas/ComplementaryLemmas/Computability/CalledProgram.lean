import Canon.Lemmas.ComplementaryLemmas.Computability.StructuredCode
import Mathlib.Tactic.Ring

/-!
# Programs that are called by other programs

Structured code that runs a program `P` in a part of the memory (`ComplementaryLemmas.RandRAM.Code.run`)
gives the same expected values as `P` on its own.

## Main definitions

* `ComplementaryLemmas.RandRAM.Frame b old μ m`: in the memory `m`, a called program has the memory `μ`,
  which begins at the cell `b`, and the cells before `b` are still as in the memory `old`.

## Main results

* `ComplementaryLemmas.RandRAM.exists_den_exec`: one instruction of the called program.
* `ComplementaryLemmas.RandRAM.den_run`: the whole run of the called program.
-/

open scoped ENNReal
open Computability Computability.RandRAM Function

namespace ComplementaryLemmas.RandRAM

open Code

/-! ### Operands -/

@[simp] theorem eval_const (m : ℕ → ℤ) (k : ℤ) : (RAM.Operand.const k).eval m = some k := rfl

@[simp] theorem eval_reg (m : ℕ → ℤ) (r : ℕ) : (reg r).eval m = some (m r) := rfl

theorem eval_ref {m : ℕ → ℤ} {r k : ℕ} (h : m r = k) : (ref r).eval m = some (m k) := by
  simp [ref, RAM.Operand.eval, RAM.Dest.addr, h]

theorem addr_indirect {m : ℕ → ℤ} {r k : ℕ} (h : m r = k) :
    (RAM.Dest.indirect r).addr m = some k := by
  simp [RAM.Dest.addr, h]

/-! ### Blocks and assignments -/

section block

variable {g K : (ℕ → ℤ) → ℝ≥0∞} {m : ℕ → ℤ}

theorem den_block_nil : den g (block []) K = K := rfl

theorem den_block_singleton (c : Code) : den g (block [c]) K = den g c K := rfl

theorem den_block_cons (c : Code) (l : List Code) :
    den g (block (c :: l)) K = den g c (den g (block l) K) := rfl

theorem den_block_append (l l' : List Code) :
    den g (block (l ++ l')) K = den g (block l) (den g (block l') K) := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.cons_append, den_block_cons, den_block_cons, ih]

theorem den_set {r : ℕ} {α β : RAM.Operand} {x y : ℤ} (hα : α.eval m = some x)
    (hβ : β.eval m = some y) : den g (set r α β) K m = K (update m r (x + y)) := by
  simp [Code.set, den_arith, assign, hα, hβ, RAM.Dest.addr, RAM.ArithOp.apply]

theorem den_set' {r : ℕ} {α : RAM.Operand} {x : ℤ} (hα : α.eval m = some x) :
    den g (set r α) K m = K (update m r x) := by
  rw [den_set hα (eval_const m 0), add_zero]

theorem den_put {r k : ℕ} {α : RAM.Operand} {x : ℤ} (hr : m r = k) (hα : α.eval m = some x) :
    den g (put r α) K m = K (update m k x) := by
  simp [Code.put, den_arith, assign, hα, addr_indirect hr, RAM.ArithOp.apply]

/-- Marking the cell `m[6]` as used. -/
theorem den_use {t c : ℕ} (h0 : m 0 = t) (h6 : m 6 = c) :
    den g use K m = K (update m 0 ((max t (c + 1) : ℕ) : ℤ)) := by
  rw [use, den_ite]
  by_cases h : c < t
  · have hc : compare .lt (reg 6) (reg 0) m = some true := by simp [compare, h0, h6, h]
    rw [hc, max_eq_left (by omega), ← h0, update_eq_self]
    rfl
  · have hc : compare .lt (reg 6) (reg 0) m = some false := by simp [compare, h0, h6]; omega
    rw [hc, max_eq_right (by omega)]
    simp only [Option.elim, cond_false]
    rw [den_set (eval_reg m 6) (eval_const m 1), h6]
    push_cast
    rfl

end block

/-! ### The memory of the called program -/

/-- In the memory `m`, the called program has the memory `μ`, which begins at the cell `b`. -/
structure At (b : ℕ) (μ m : ℕ → ℤ) : Prop where
  le : 7 ≤ b
  base : m 2 = b
  cell : ∀ a, m (b + a) = μ a

theorem At.update {b : ℕ} {μ m : ℕ → ℤ} (h : At b μ m) {r : ℕ} (hr : r < 7) (hr' : r ≠ 2) (v : ℤ) :
    At b μ (update m r v) :=
  ⟨h.le, by rw [update_of_ne hr'.symm, h.base], fun a => by
    have := h.le
    rw [update_of_ne (by omega), h.cell]⟩

/-- In the memory `m`, a program has been called on the memory `old` and now has the memory `μ`,
which begins at the cell `b`. -/
structure Frame (b : ℕ) (old μ m : ℕ → ℤ) : Prop extends At b μ m where
  arg : m 1 = old 1
  below : ∀ a, 7 ≤ a → a < b → m a = old a
  free : ∃ t : ℕ, m 0 = t ∧ b ≤ t ∧ ∀ a, t ≤ a → m a = 0

theorem Frame.update {b : ℕ} {old μ m : ℕ → ℤ} (h : Frame b old μ m) {r : ℕ} (hr : 3 ≤ r)
    (hr' : r < 7) (v : ℤ) : Frame b old μ (update m r v) where
  toAt := h.toAt.update hr' (by omega) v
  arg := by rw [update_of_ne (by omega), h.arg]
  below a ha hab := by rw [update_of_ne (by omega), h.below a ha hab]
  free := by
    obtain ⟨t, ht, hbt, hz⟩ := h.free
    refine ⟨t, by rw [update_of_ne (by omega), ht], hbt, fun a ha => ?_⟩
    have := h.le
    rw [update_of_ne (by omega), hz a ha]

/-- The called program writes into one of its cells, which is marked as used. -/
theorem Frame.write {b t k : ℕ} {old μ m : ℕ → ℤ} (h : Frame b old μ m) (ht : m 0 = t) (v : ℤ) :
    Frame b old (Function.update μ k v)
      (Function.update (Function.update m 0 ((max t (b + k + 1) : ℕ) : ℤ)) (b + k) v) := by
  have hb := h.le
  refine ⟨⟨hb, ?_, fun a => ?_⟩, ?_, fun a ha hab => ?_, max t (b + k + 1), ?_, ?_, fun a ha => ?_⟩
  · rw [update_of_ne (by omega), update_of_ne (by omega), h.base]
  · by_cases hak : a = k
    · rw [hak, update_self, update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), h.cell, update_of_ne hak]
  · rw [update_of_ne (by omega), update_of_ne (by omega), h.arg]
  · rw [update_of_ne (by omega), update_of_ne (by omega), h.below a ha hab]
  · rw [update_of_ne (by omega), update_self]
  · omega
  · obtain ⟨t', ht', hbt, hz⟩ := h.free
    have : t' = t := by exact_mod_cast ht'.symm.trans ht
    rw [update_of_ne (by omega), update_of_ne (by omega), hz a (by omega)]

/-! ### One instruction of the called program -/

section exec

variable {g : (ℕ → ℤ) → ℝ≥0∞} {b : ℕ} {old μ m : ℕ → ℤ} {P : List Instr}

/-- The number of a cell that the called program names. -/
theorem exists_den_locate (h : At b μ m) (stop : Code) {r : ℕ} (hr : r = 4 ∨ r = 5 ∨ r = 6)
    (γ : RAM.Dest) : ∃ v, ∀ (c : Code) (K : (ℕ → ℤ) → ℝ≥0∞), den g (locate stop r γ c) K m =
      (γ.addr μ).elim (den g stop K (update m r v)) fun k =>
        den g c K (update m r ((b + k : ℕ) : ℤ)) := by
  have hr2 : (2 : ℕ) ≠ r := by omega
  cases γ with
  | direct a =>
    refine ⟨0, fun c K => ?_⟩
    rw [locate, den_block_cons, den_set (eval_reg m 2) (eval_const m _), h.base]
    push_cast
    rfl
  | indirect a =>
    refine ⟨μ a, fun c K => ?_⟩
    rw [locate, den_block_cons, den_set (eval_reg m 2) (eval_const m _), den_block_cons,
      den_set' (eval_ref (k := b + a) (by rw [update_self, h.base]; push_cast; rfl)), update_idem,
      update_of_ne (by have := h.le; omega), h.cell, den_block_cons, den_ite]
    by_cases ha : 0 ≤ μ a
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le ha
      have hc : compare .lt (reg r) (.const 0) (update m r (μ a)) = some false := by
        simp [compare, ha]
      rw [hc]
      simp only [Option.elim, cond_false, RAM.Dest.addr, ha, if_true]
      rw [den_block_cons, den_set (eval_reg _ 2) (eval_reg _ r), update_idem, update_of_ne hr2,
        update_self, h.base, hk]
      rfl
    · have hc : compare .lt (reg r) (.const 0) (update m r (μ a)) = some true := by
        simp [compare]; omega
      rw [hc]
      simp only [Option.elim, cond_true, RAM.Dest.addr, ha, if_false]
      rfl

/-- The value of an operand of the called program. -/
theorem exists_den_fetch (h : At b μ m) (stop : Code) {r : ℕ} (hr : r = 4 ∨ r = 5 ∨ r = 6)
    (α : RAM.Operand) : ∃ v, ∀ (c : Code) (K : (ℕ → ℤ) → ℝ≥0∞), den g (fetch stop r α c) K m =
      (α.eval μ).elim (den g stop K (update m r v)) fun x => den g c K (update m r x) := by
  cases α with
  | const k =>
    refine ⟨0, fun c K => ?_⟩
    rw [fetch, den_block_cons, den_set' (eval_const m k)]
    rfl
  | cell γ =>
    obtain ⟨v, hv⟩ := exists_den_locate h stop hr γ (g := g)
    refine ⟨v, fun c K => ?_⟩
    rw [fetch, hv]
    simp only [RAM.Operand.eval]
    cases γ.addr μ with
    | none => rfl
    | some k =>
      simp only [Option.elim, Option.map_some]
      rw [den_block_cons, den_set' (eval_ref (k := b + k) (by rw [update_self])), update_idem,
        update_of_ne (by have := h.le; omega), h.cell]
      rfl

/-- The state after a step of the program `P`, where a halt leads to the end of the program. -/
def next (P : List Instr) (c : Bool) (s : RAM.State) : RAM.State :=
  (step P c s).getD ⟨P.length, s.mem⟩

/-- In the memory `m`, the called program is in the state `s`. -/
def Rel (b : ℕ) (old : ℕ → ℤ) (s : RAM.State) (m : ℕ → ℤ) : Prop :=
  Frame b old s.mem m ∧ m 3 = s.pc

theorem step_halt {i : ℕ} (hI : P[i]? = some (.base .halt)) (c : Bool) :
    step P c ⟨i, μ⟩ = none := by
  have h' : (P.map Instr.toRAM)[i]? = some .halt := by rw [List.getElem?_map, hI]; rfl
  rw [step_base c hI, RAM.step, RAM.State.instr?, h']
  rfl

/-- **One instruction of the called program.** The code that carries it out leads from the memory
`m` to one of two memories, according to the random bit, and these belong to the next states of the
called program. -/
theorem exists_den_exec {i : ℕ} (h : Rel b old ⟨i, μ⟩ m) {I : Instr} (hI : P[i]? = some I) :
    ∃ m' : Bool → ℕ → ℤ, (∀ K, den g (exec (Code.set 3 (.const P.length)) I) K m =
      ∑ c : Bool, 2⁻¹ * K (m' c)) ∧ ∀ c, Rel b old (next P c ⟨i, μ⟩) (m' c) := by
  obtain ⟨hF, h3⟩ := h
  dsimp only at hF h3
  have hb := hF.le
  set S : Code := Code.set 3 (.const P.length)
  have stop (m : ℕ → ℤ) (hm : Frame b old μ m) (hs : ∀ c, step P c ⟨i, μ⟩ = none) :
      ∃ m' : Bool → ℕ → ℤ, (∀ K, den g S K m = ∑ c : Bool, 2⁻¹ * K (m' c)) ∧
        ∀ c, Rel b old (next P c ⟨i, μ⟩) (m' c) := by
    refine ⟨fun _ => update m 3 P.length, fun K => ?_, fun c => ?_⟩
    · rw [den_set' (eval_const m _), sum_half]
    · rw [next, hs]
      exact ⟨hm.update le_rfl (by omega) _, update_self ..⟩
  rcases I with (⟨op, γ, α, β⟩ | ⟨r, α, β, j⟩ | _) | γ
  · have hstep (c : Bool) := step_arith c μ hI
    obtain ⟨v, hv⟩ := exists_den_fetch hF.toAt S (r := 4) (by omega) α (g := g)
    simp only [exec, hv]
    rcases hx : α.eval μ with _ | x
    · exact stop _ (hF.update (by omega) (by omega) _) fun c => by simp [hstep, assign, hx]
    have hF₁ := hF.update (r := 4) (by omega) (by omega) x
    obtain ⟨v', hv'⟩ := exists_den_fetch hF₁.toAt S (r := 5) (by omega) β (g := g)
    simp only [Option.elim_some, hv']
    rcases hy : β.eval μ with _ | y
    · exact stop _ (hF₁.update (by omega) (by omega) _) fun c => by simp [hstep, assign, hx, hy]
    have hF₂ := hF₁.update (r := 5) (by omega) (by omega) y
    obtain ⟨v'', hv''⟩ := exists_den_locate hF₂.toAt S (r := 6) (by omega) γ (g := g)
    simp only [Option.elim_some, hv'']
    rcases hk : γ.addr μ with _ | k
    · exact stop _ (hF₂.update (by omega) (by omega) _) fun c => by
        simp [hstep, assign, hx, hy, hk]
    have hF₃ := hF₂.update (r := 6) (by omega) (by omega) ((b + k : ℕ) : ℤ)
    obtain ⟨m₃, h₃⟩ : ∃ m₃, m₃ = update (update (update m 4 x) 5 y) 6 ((b + k : ℕ) : ℤ) := ⟨_, rfl⟩
    simp only [Option.elim_some, ← h₃]
    rw [← h₃] at hF₃
    obtain ⟨t, ht, -, -⟩ := hF₃.free
    have fin (w : ℤ) (hw : op.apply x y = some w) : ∃ m' : Bool → ℕ → ℤ,
        (∀ K, den g (block [use, arith op (.indirect 6) (reg 4) (reg 5),
          Code.set 3 (reg 3) (.const 1)]) K m₃ = ∑ c : Bool, 2⁻¹ * K (m' c)) ∧
            ∀ c, Rel b old (next P c ⟨i, μ⟩) (m' c) := by
      refine ⟨fun _ => update (update (update m₃ 0 ((max t (b + k + 1) : ℕ) : ℤ)) (b + k) w) 3
        (i + 1 : ℕ), fun K => ?_, fun c => ?_⟩
      · have ha : assign op (.indirect 6) (reg 4) (reg 5)
            (update m₃ 0 ((max t (b + k + 1) : ℕ) : ℤ)) =
              some (update (update m₃ 0 ((max t (b + k + 1) : ℕ) : ℤ)) (b + k) w) := by
          rw [assign, addr_indirect (k := b + k)
            (by rw [update_of_ne (by omega), h₃, update_self])]
          simp [h₃, hw]
        rw [sum_half, den_block_cons, den_use ht (by rw [h₃, update_self]), den_block_cons,
          den_arith, ha, Option.elim_some, den_block_cons, den_set (eval_reg _ 3) (eval_const _ 1),
          update_of_ne (by omega), update_of_ne (by omega), h₃, update_of_ne (by omega),
          update_of_ne (by omega), update_of_ne (by omega), h3]
        push_cast; rfl
      · rw [next, hstep, assign, hx, hy, hk]
        simp only [Option.bind_some, hw, Option.map_some, Option.getD_some]
        exact ⟨(hF₃.write ht _).update le_rfl (by omega) _, update_self ..⟩
    rcases op with _ | _ | _ | _
    · exact fin _ rfl
    · exact fin _ rfl
    · exact fin _ rfl
    · have hc : compare .eq (reg 5) (.const 0) m₃ = some (decide (y = 0)) := by
        simp [compare, h₃]
      simp only [den_ite, hc, Option.elim_some]
      by_cases h0 : y = 0
      · simp only [h0, decide_true, cond_true]
        exact stop _ hF₃ fun c => by simp [hstep, assign, hx, hy, hk, h0, RAM.ArithOp.apply]
      · simp only [h0, decide_false, cond_false]
        exact fin (x.fdiv y) (if_neg h0)
  · have hstep (c : Bool) := step_branch c μ hI
    obtain ⟨v, hv⟩ := exists_den_fetch hF.toAt S (r := 4) (by omega) α (g := g)
    simp only [exec, hv]
    rcases hx : α.eval μ with _ | x
    · exact stop _ (hF.update (by omega) (by omega) _) fun c => by simp [hstep, compare, hx]
    have hF₁ := hF.update (r := 4) (by omega) (by omega) x
    obtain ⟨v', hv'⟩ := exists_den_fetch hF₁.toAt S (r := 5) (by omega) β (g := g)
    simp only [Option.elim_some, hv']
    rcases hy : β.eval μ with _ | y
    · exact stop _ (hF₁.update (by omega) (by omega) _) fun c => by simp [hstep, compare, hx, hy]
    have hF₂ := hF₁.update (r := 5) (by omega) (by omega) y
    have hc : compare r (reg 4) (reg 5) (update (update m 4 x) 5 y) = compare r α β μ := by
      simp [compare, hx, hy]
    obtain ⟨t, ht⟩ : ∃ t, compare r α β μ = some t := by simp [compare, hx, hy]
    refine ⟨fun _ => update (update (update m 4 x) 5 y) 3 (cond t j (i + 1) : ℕ), fun K => ?_,
      fun c => ?_⟩
    · rw [sum_half, Option.elim_some, den_ite, hc, ht]
      cases t
      · simp only [Option.elim_some, cond_false]
        rw [den_set (eval_reg _ 3) (eval_const _ 1), update_of_ne (by omega),
          update_of_ne (by omega), h3]
        push_cast; rfl
      · exact den_set' (eval_const _ (j : ℤ))
    · rw [next, hstep, ht]
      exact ⟨hF₂.update le_rfl (by omega) _, update_self ..⟩
  · exact stop m hF (step_halt hI)
  · have hstep (c : Bool) := step_rand c μ hI
    obtain ⟨v, hv⟩ := exists_den_locate hF.toAt S (r := 6) (by omega) γ (g := g)
    simp only [exec, hv]
    rcases hk : γ.addr μ with _ | k
    · exact stop _ (hF.update (by omega) (by omega) _) fun c => by simp [hstep, hk]
    have hF₁ := hF.update (r := 6) (by omega) (by omega) ((b + k : ℕ) : ℤ)
    obtain ⟨t, ht, -, -⟩ := hF₁.free
    refine ⟨fun c => update (update (update (update m 6 ((b + k : ℕ) : ℤ)) 0
      ((max t (b + k + 1) : ℕ) : ℤ)) (b + k) (c.toNat : ℤ)) 3 (i + 1 : ℕ), fun K => ?_, fun c => ?_⟩
    · simp only [Option.elim_some]
      rw [den_block_cons, den_use ht (update_self ..), den_block_cons, den_rand,
        addr_indirect (k := b + k) (by rw [update_of_ne (by omega), update_self])]
      simp only [Option.elim_some]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [den_block_cons, den_set (eval_reg _ 3) (eval_const _ 1), update_of_ne (by omega),
        update_of_ne (by omega), update_of_ne (by omega), h3]
      push_cast; rfl
    · rw [next, hstep, hk]
      exact ⟨(hF₁.write ht _).update le_rfl (by omega) _, update_self ..⟩

/-! ### The run of the called program -/

/-- The code finds the instruction of the called program that comes next. -/
theorem den_dispatch {K : (ℕ → ℤ) → ℝ≥0∞} (stop : Code) {i j : ℕ} {l : List Instr} {I : Instr}
    (hI : l[j]? = some I) (h3 : m 3 = (i + j : ℕ)) :
    den g (dispatch stop i l) K m = den g (exec stop I) K m := by
  induction l generalizing i j with
  | nil => simp at hI
  | cons J l ih =>
    have hc : compare .eq (reg 3) (.const i) m = some (decide (j = 0)) := by simp [compare, h3]
    rw [dispatch, den_ite, hc, Option.elim_some]
    cases j with
    | zero => rw [List.getElem?_cons_zero, Option.some_inj] at hI; rw [hI]; rfl
    | succ j => exact ih hI (h3.trans (by congr 1; omega))

theorem pathSum_next (G : (ℕ → ℤ) → ℝ≥0∞) (s : RAM.State) (c : Bool) :
    pathSum P G (next P c s) = (step P c s).elim (G s.mem) (pathSum P G) := by
  rw [next]
  cases step P c s with
  | none => exact pathSum_of_halt (step_of_length_le le_rfl)
  | some s' => rfl

/-- The loop that runs the called program. -/
theorem den_loop_run {K G : (ℕ → ℤ) → ℝ≥0∞} (hK : ∀ μ m, Frame b old μ m → K m = G μ)
    {s : RAM.State} (h : Rel b old s m) :
    den g (loop .lt (reg 3) (.const P.length) (dispatch (Code.set 3 (.const P.length)) 0 P)) K m =
      pathSum P G s := by
  set S : Code := Code.set 3 (.const P.length)
  set L : Code := loop .lt (reg 3) (.const P.length) (dispatch S 0 P)
  have hc {s : RAM.State} {m : ℕ → ℤ} (h : Rel b old s m) :
      compare .lt (reg 3) (.const P.length) m = some (decide (s.pc < P.length)) := by
    simp [compare, h.2]
  have hbody {s : RAM.State} {m : ℕ → ℤ} (h : Rel b old s m) (hs : s.pc < P.length) :
      ∃ m' : Bool → ℕ → ℤ, (∀ K, den g (dispatch S 0 P) K m = ∑ c : Bool, 2⁻¹ * K (m' c)) ∧
        ∀ c, Rel b old (next P c s) (m' c) := by
    have hI : P[s.pc]? = some P[s.pc] := List.getElem?_eq_getElem hs
    obtain ⟨m', h₁, h₂⟩ := exists_den_exec (g := g) h hI
    exact ⟨m', fun K => (den_dispatch S hI (by rw [h.2, zero_add])).trans (h₁ K), h₂⟩
  refine le_antisymm ?_ ?_
  · refine (den_loop_le g K m .lt (reg 3) (.const P.length) (dispatch S 0 P)
      (fun m => ⨅ (s) (_ : Rel b old s m), pathSum P G s) fun m => ?_).trans (iInf₂_le s h)
    refine le_iInf₂ fun s h => ?_
    rw [hc h, Option.elim_some]
    by_cases hs : s.pc < P.length
    · obtain ⟨m', h₁, h₂⟩ := hbody h hs
      rw [decide_eq_true hs, cond_true, h₁, pathSum_eq]
      gcongr with c
      rw [← pathSum_next]
      exact iInf₂_le (next P c s) (h₂ c)
    · rw [decide_eq_false hs, cond_false, hK _ _ h.1,
        pathSum_of_halt (step_of_length_le (not_lt.1 hs))]
  · refine (pathSum_le (I := Set.univ) (F := fun s => ⨅ (m) (_ : Rel b old s m), den g L K m)
      (fun _ _ _ _ _ => trivial) (fun s _ => le_iInf₂ fun m h => ?_) trivial).trans (iInf₂_le m h)
    rw [den_loop, hc h, Option.elim_some]
    by_cases hs : s.pc < P.length
    · obtain ⟨m', h₁, h₂⟩ := hbody h hs
      rw [decide_eq_true hs, cond_true, h₁]
      gcongr with c
      have h₃ := h₂ c
      rw [next] at h₃
      cases hstep : step P c s with
      | none =>
        rw [hstep] at h₃
        rw [Option.elim_none, den_loop, hc h₃, Option.elim_some]
        simp [hK _ _ h₃.1]
      | some s' =>
        rw [hstep] at h₃
        exact iInf₂_le (m' c) h₃
    · rw [decide_eq_false hs, cond_false, hK _ _ h.1]
      simp only [step_of_length_le (not_lt.1 hs), Option.elim_none, sum_half, le_refl]

/-- **The called program runs in its part of the memory as it would on its own.** -/
theorem den_run {K G : (ℕ → ℤ) → ℝ≥0∞} (hK : ∀ μ m, Frame b old μ m → K m = G μ)
    (h : Frame b old μ m) : den g (run P) K m = pathSum P G ⟨0, μ⟩ := by
  rw [run, den_block_cons, den_set' (eval_const m 0), den_block_cons]
  exact den_loop_run hK ⟨h.update le_rfl (by omega) _, update_self ..⟩

end exec

end ComplementaryLemmas.RandRAM
