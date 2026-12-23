import Canon.Lemmas.ComplementaryLemmas.Computability.CalledProgram

/-!
# The laws of composed programs

The expected value of a function of the output, for the serial composition of two programs, for the
conditional and for the loop.

## Main definitions

* `ComplementaryLemmas.RandRAM.law P G x`: the expected value of `G` at the output of `P` on the value `x`.
* `ComplementaryLemmas.RandRAM.outputProb P x y`: the probability of the output `y`.

## Main results

* `ComplementaryLemmas.RandRAM.law_serial`, `ComplementaryLemmas.RandRAM.law_cond`,
  `ComplementaryLemmas.RandRAM.law_whileLoop`: the laws of the composed programs.
* `ComplementaryLemmas.RandRAM.law_eq_tsum`: the expected value as a sum over the outputs.
-/

open scoped ENNReal
open Computability Computability.RandRAM Function

namespace ComplementaryLemmas.RandRAM

open Code

/-! ### Code that uses no random bits -/

/-- The code leads from the memory `m` to the memory `m'`. -/
def Leads (g : (ℕ → ℤ) → ℝ≥0∞) (c : Code) (m m' : ℕ → ℤ) : Prop := ∀ K, den g c K m = K m'

section leads

variable {g : (ℕ → ℤ) → ℝ≥0∞} {m m' m'' : ℕ → ℤ}

theorem Leads.nil : Leads g (block []) m m := fun _ => rfl

theorem Leads.cons {c : Code} {l : List Code} (h : Leads g c m m') (h' : Leads g (block l) m' m'') :
    Leads g (block (c :: l)) m m'' := fun K => (h _).trans (h' K)

theorem Leads.set {r : ℕ} {α β : RAM.Operand} {x y : ℤ} (hα : α.eval m = some x)
    (hβ : β.eval m = some y) : Leads g (Code.set r α β) m (update m r (x + y)) :=
  fun _ => den_set hα hβ

theorem Leads.put {r k : ℕ} {α : RAM.Operand} {x : ℤ} (hr : m r = k) (hα : α.eval m = some x) :
    Leads g (Code.put r α) m (update m k x) := fun _ => den_put hr hα

theorem Leads.append {l l' : List Code} (h : Leads g (block l) m m')
    (h' : Leads g (block l') m' m'') : Leads g (block (l ++ l')) m m'' := fun K => by
  rw [den_block_append, h, h']

/-- Pieces of code for the numbers below `n`, one after the other. -/
theorem exists_leads_range {f : ℕ → List Code} {I : ℕ → (ℕ → ℤ) → Prop} {n : ℕ}
    (hI : ∀ k m, k < n → I k m → ∃ m', Leads g (block (f k)) m m' ∧ I (k + 1) m') (h : I 0 m) :
    ∃ m', Leads g (block ((List.range n).flatMap f)) m m' ∧ I n m' := by
  induction n with
  | zero => exact ⟨m, .nil, h⟩
  | succ n ih =>
    obtain ⟨m₁, h₁, hn⟩ := ih fun k m hk => hI k m (by omega)
    obtain ⟨m₂, h₂, hn'⟩ := hI n m₁ (by omega) hn
    refine ⟨m₂, ?_, hn'⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact h₁.append h₂

/-- A loop that runs through its piece `n` times. -/
theorem exists_leads_loop {r : RAM.Cmp} {α β : RAM.Operand} {c : Code} {I : ℕ → (ℕ → ℤ) → Prop}
    {n : ℕ} (hc : ∀ k m, k ≤ n → I k m → compare r α β m = some (decide (k < n)))
    (hI : ∀ k m, k < n → I k m → ∃ m', Leads g c m m' ∧ I (k + 1) m') (h : I 0 m) :
    ∃ m', Leads g (loop r α β c) m m' ∧ I n m' := by
  suffices H : ∀ j k m, k + j = n → I k m → ∃ m', Leads g (loop r α β c) m m' ∧ I n m' from
    H n 0 m (zero_add n) h
  intro j
  induction j with
  | zero =>
    rintro k m rfl hk
    exact ⟨m, fun K => by rw [den_loop, hc k m le_rfl hk]; simp, hk⟩
  | succ j ih =>
    intro k m hkn hk
    obtain ⟨m₁, h₁, hk₁⟩ := hI k m (by omega) hk
    obtain ⟨m₂, h₂, hn⟩ := ih (k + 1) m₁ (by omega) hk₁
    refine ⟨m₂, fun K => ?_, hn⟩
    rw [den_loop, hc k m (by omega) hk, decide_eq_true (by omega), Option.elim_some, cond_true, h₁,
      h₂]

end leads

/-! ### Values -/

/-- The memory `m` holds the current value `x`. -/
def Value (x : List ℤ) (m : ℕ → ℤ) : Prop :=
  ∃ p t : ℕ, m 1 = p ∧ m 0 = t ∧ 7 ≤ p ∧ (∀ a, t ≤ a → m a = 0) ∧
    RAM.readOutput (fun a => m (p + a)) = x

/-- The memory that holds the value `x` and nothing else. -/
def start (x : List ℤ) : ℕ → ℤ := (RAM.initState (x.length :: x)).mem

/-- The list that is read off a memory. -/
theorem readOutput_eq_iff {μ : ℕ → ℤ} {x : List ℤ} :
    RAM.readOutput μ = x ↔ (μ 0).toNat = x.length ∧ ∀ i < x.length, μ (i + 1) = x.getD i 0 := by
  constructor
  · rintro rfl
    simp +contextual [RAM.readOutput, List.getD_eq_getElem?_getD]
  · rintro ⟨h, h'⟩
    refine List.ext_getElem (by simp [RAM.readOutput, h]) fun i h₁ h₂ => ?_
    have := h' i h₂
    simpa [RAM.readOutput, h₂] using this

/-- The first entry of the list that is read off a memory, or `0`. -/
theorem headD_readOutput (μ : ℕ → ℤ) :
    (RAM.readOutput μ).headD 0 = if 0 < μ 0 then μ 1 else 0 := by
  rcases h : (μ 0).toNat with _ | n
  · rw [if_neg (by omega), RAM.readOutput, h]; rfl
  · rw [if_pos (by omega), RAM.readOutput, h, List.range_succ_eq_map]; rfl

theorem start_zero (x : List ℤ) : start x 0 = x.length := rfl

theorem start_succ (x : List ℤ) (i : ℕ) : start x (i + 1) = x.getD i 0 := rfl

/-- Beyond the value there are zeros. -/
theorem start_eq_zero {x : List ℤ} {a : ℕ} (h : x.length < a) : start x a = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [start_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem readOutput_start (x : List ℤ) : RAM.readOutput (start x) = x :=
  readOutput_eq_iff.2 ⟨by simp [start_zero], fun _ _ => rfl⟩

section value

variable {g : (ℕ → ℤ) → ℝ≥0∞} {m : ℕ → ℤ} {x : List ℤ}

/-- **Copying the current value** to unused cells. The cells from `7` on that come before the copy
stay as they are, and as long as this is so, they hold the value. -/
theorem exists_leads_copy (h : Value x m) : ∃ b m', Leads g copy m m' ∧ Frame b m (start x) m' ∧
    ∃ p : ℕ, m 1 = p ∧ 7 ≤ p ∧ p + x.length < b ∧
      ∀ m' : ℕ → ℤ, (∀ a, 7 ≤ a → a < b → m' a = m a) →
        RAM.readOutput (fun a => m' (p + a)) = x := by
  obtain ⟨p, t, h1, h0, hp, hz, hx⟩ := h
  rw [readOutput_eq_iff, add_zero] at hx
  obtain ⟨hl, hx⟩ := hx
  set n := x.length with hn
  obtain ⟨b, hb⟩ : ∃ b, b = max t (p + n + 1) := ⟨_, rfl⟩
  have h₁ : Leads g (Code.set 4 (ref 1)) m (update m 4 (m p)) := fun K => den_set' (eval_ref h1)
  have h₂ : Leads g (ite .lt (reg 4) (.const 0) (Code.set 4 (.const 0)) skip) (update m 4 (m p))
      (update m 4 n) := fun K => by
    have hc : compare .lt (reg 4) (.const 0) (update m 4 (m p)) = some (decide (m p < 0)) := by
      simp [compare]
    rw [den_ite, hc, Option.elim_some]
    by_cases hp0 : m p < 0
    · rw [decide_eq_true hp0, cond_true, den_set' (eval_const _ 0), update_idem]
      congr 2; omega
    · rw [decide_eq_false hp0, cond_false, den_skip]
      congr 2; omega
  have h₃ : Leads g (Code.set 6 (reg 1) (reg 4)) (update m 4 n)
      (update (update m 4 n) 6 ((p + n : ℕ) : ℤ)) := fun K => by
    rw [den_set (eval_reg _ 1) (eval_reg _ 4)]; simp [h1]
  have h₄ : Leads g use (update (update m 4 n) 6 ((p + n : ℕ) : ℤ))
      (update (update (update m 4 n) 6 ((p + n : ℕ) : ℤ)) 0 b) := fun K =>
    (den_use (t := t) (c := p + n) (by simp [h0]) (by simp)).trans (by rw [hb])
  set m₄ := update (update (update m 4 n) 6 ((p + n : ℕ) : ℤ)) 0 b with hm₄
  have h₅ : Leads g (Code.set 2 (reg 0)) m₄ (update m₄ 2 b) := fun K => by
    rw [den_set' (eval_reg _ 0)]; simp [m₄]
  have h₆ : Leads g (Code.put 0 (reg 4)) (update m₄ 2 b) (update (update m₄ 2 b) b n) := fun K => by
    rw [den_put (k := b) (by simp [m₄]) (eval_reg _ 4)]; simp [m₄]
  have h₇ : Leads g (Code.set 5 (reg 1)) (update (update m₄ 2 b) b n)
      (update (update (update m₄ 2 b) b n) 5 p) := fun K => by
    rw [den_set' (eval_reg _ 1), update_of_ne (by omega)]; simp [m₄, h1]
  set m₇ := update (update (update m₄ 2 b) b n) 5 p with hm₇
  obtain ⟨m₈, h₈, i1, i2, i0, -, -, ib, ic, iz⟩ : ∃ m₈, Leads g (loop .gt (reg 4) (.const 0)
      (block [Code.set 5 (reg 5) (.const 1), Code.set 0 (reg 0) (.const 1), Code.put 0 (ref 5),
        Code.set 4 (reg 4) (.const (-1))])) m₇ m₈ ∧ m₈ 1 = p ∧ m₈ 2 = b ∧ m₈ 0 = (b + n : ℕ) ∧
      m₈ 4 = n - n ∧ m₈ 5 = (p + n : ℕ) ∧ (∀ a, 7 ≤ a → a < b → m₈ a = m a) ∧
      (∀ a ≤ n, m₈ (b + a) = start x a) ∧ ∀ a, b + n < a → m₈ a = 0 := by
    refine exists_leads_loop (I := fun k m' => m' 1 = p ∧ m' 2 = b ∧ m' 0 = (b + k : ℕ) ∧
      m' 4 = n - k ∧ m' 5 = (p + k : ℕ) ∧ (∀ a, 7 ≤ a → a < b → m' a = m a) ∧
      (∀ a ≤ k, m' (b + a) = start x a) ∧ ∀ a, b + k < a → m' a = 0) ?_ ?_ ?_
    · rintro k m' hk ⟨-, -, -, h, -⟩
      simp [compare, h]
    · rintro k m' hk ⟨i1, i2, i0, i4, i5, ib, ic, iz⟩
      refine ⟨_, .cons (.set (eval_reg _ 5) (eval_const _ 1)) <|
        .cons (.set (eval_reg _ 0) (eval_const _ 1)) <| .cons (.put (k := b + k + 1)
          (by simp [i0]) (eval_ref (k := p + k + 1) (by simp [i5]))) <|
        .cons (.set (eval_reg _ 4) (eval_const _ (-1))) .nil, ?_, ?_, ?_, ?_, ?_,
          fun a ha hab => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · simp (disch := omega) only [update_of_ne, i1]
      · simp (disch := omega) only [update_of_ne, i2]
      · simp (disch := omega) only [update_of_ne, update_self, i0]; omega
      · simp (disch := omega) only [update_of_ne, update_self, i4]; omega
      · simp (disch := omega) only [update_of_ne, update_self, i5]; omega
      · simp (disch := omega) only [update_of_ne, ib]
      · rcases Nat.lt_or_ge k a with hka | hka
        · obtain rfl : a = k + 1 := by omega
          simp (disch := omega) only [update_of_ne, update_self, ← add_assoc, ib]
          rw [start_succ, ← hx k hk, add_assoc]
        · simp (disch := omega) only [update_of_ne, ic]
      · simp (disch := omega) only [update_of_ne, iz]
    · refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha hab => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · simp (disch := omega) only [m₇, m₄, update_of_ne, h1]
      · simp (disch := omega) only [m₇, m₄, update_of_ne, update_self]
      · simp (disch := omega) only [m₇, m₄, update_of_ne, update_self, add_zero]
      · simp (disch := omega) only [m₇, m₄, update_of_ne, update_self, Nat.cast_zero, sub_zero]
      · simp only [m₇, update_self, add_zero]
      · simp (disch := omega) only [m₇, m₄, update_of_ne]
      · obtain rfl : a = 0 := by omega
        simp (disch := omega) only [m₇, m₄, update_of_ne, update_self, start_zero, add_zero, hn]
      · simp (disch := omega) only [m₇, m₄, update_of_ne, hz]
  refine ⟨b, _, .cons h₁ <| .cons h₂ <| .cons h₃ <| .cons h₄ <| .cons h₅ <| .cons h₆ <| .cons h₇ <|
    .cons h₈ <| .cons (.set (eval_reg _ 0) (eval_const _ 1)) .nil, ⟨⟨?_, ?_, fun a => ?_⟩, ?_,
      fun a ha hab => ?_, b + n + 1, ?_, ?_, fun a ha => ?_⟩, p, h1, hp, by omega,
      fun m' hm' => ?_⟩
  · omega
  · simp (disch := omega) only [update_of_ne, i2]
  · rcases Nat.lt_or_ge n a with hna | hna
    · simp (disch := omega) only [update_of_ne, iz, start_eq_zero]
    · simp (disch := omega) only [update_of_ne, ic]
  · simp (disch := omega) only [update_of_ne, i1, h1]
  · simp (disch := omega) only [update_of_ne, ib]
  · simp (disch := omega) only [update_self, i0]; omega
  · omega
  · simp (disch := omega) only [update_of_ne, iz]
  · refine readOutput_eq_iff.2 ⟨?_, fun i hi => ?_⟩
    · simp (disch := omega) only [add_zero, hm', hl, hn]
    · simp (disch := omega) only [hm', hx]

/-- The expected value of `G` at the output of the program `P` on the value `x`, where the runs that
do not halt count as zero. -/
noncomputable def law (P : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) : ℝ≥0∞ :=
  pathSum P (fun μ => G (RAM.readOutput μ)) ⟨0, start x⟩

variable {K : (ℕ → ℤ) → ℝ≥0∞} {G : List ℤ → ℝ≥0∞}

/-- Running a program on the current value, which is replaced by the output. -/
theorem den_apply (P : List Instr) (hK : ∀ y m', Value y m' → K m' = G y) (h : Value x m) :
    den g (Code.apply P) K m = law P G x := by
  obtain ⟨b, m', hc, hF, -⟩ := exists_leads_copy h (g := g)
  rw [Code.apply, den_block_cons, hc, den_block_cons]
  refine den_run (fun μ m'' h' => ?_) hF
  rw [den_block_cons, den_set' (eval_reg _ 2), den_block_nil, h'.base]
  have hb := h'.le
  obtain ⟨t, ht, hbt, hz⟩ := h'.free
  refine hK _ _ ⟨b, t, update_self .., ?_, hb, fun a ha => ?_, ?_⟩
  · simp (disch := omega) only [update_of_ne, ht]
  · simp (disch := omega) only [update_of_ne, hz]
  · congr 1
    ext a
    simp (disch := omega) only [update_of_ne, h'.cell]

/-- Running a test on the current value, which is kept. -/
theorem den_test (P : List Instr) {T : ℤ → ℝ≥0∞} (hK : ∀ m', Value x m' → K m' = T (m' 4))
    (h : Value x m) : den g (test P) K m = law P (fun y => T (y.headD 0)) x := by
  obtain ⟨b, m', hc, hF, p, h1, hp, -, hx⟩ := exists_leads_copy h (g := g)
  rw [test, den_block_cons, hc, den_block_cons]
  refine den_run (fun μ m'' h' => ?_) hF
  have hb := h'.le
  suffices H : den g (block [Code.set 4 (ref 2), ite .gt (reg 4) (.const 0)
      (block [Code.set 4 (reg 2) (.const 1), Code.set 4 (ref 4)]) (Code.set 4 (.const 0))]) K m'' =
        K (update m'' 4 ((RAM.readOutput μ).headD 0)) by
    obtain ⟨t, ht, hbt, hz⟩ := h'.free
    refine H.trans ((hK _ ⟨p, t, ?_, ?_, hp, fun a ha => ?_, hx _ fun a ha hab => ?_⟩).trans
      (by rw [update_self]))
    · simp (disch := omega) only [update_of_ne, h'.arg, h1]
    · simp (disch := omega) only [update_of_ne, ht]
    · simp (disch := omega) only [update_of_ne, hz]
    · simp (disch := omega) only [update_of_ne, h'.below]
  have hc : compare .gt (reg 4) (.const 0) (update m'' 4 (μ 0)) = some (decide (0 < μ 0)) := by
    simp [compare]
  rw [den_block_cons, den_set' (eval_ref h'.base), den_block_cons, ← add_zero b, h'.cell, den_ite,
    hc, Option.elim_some, den_block_nil]
  rw [headD_readOutput]
  by_cases h0 : 0 < μ 0
  · rw [decide_eq_true h0, cond_true, if_pos h0, den_block_cons,
      den_set (eval_reg _ 2) (eval_const _ 1), den_block_cons, den_set' (eval_ref (k := b + 1) ?_),
      den_block_nil, update_idem, update_idem]
    · simp (disch := omega) only [update_of_ne, h'.cell]
    · simp (disch := omega) only [update_of_ne, update_self, h'.base]; omega
  · rw [decide_eq_false h0, cond_false, if_neg h0, den_set' (eval_const _ 0), update_idem]

/-- The beginning of a composed program. -/
theorem exists_leads_enter (x : List ℤ) : ∃ m, Leads g enter (start x) m ∧ Value x m := by
  set n := x.length with hn
  obtain ⟨m₁, h₁, i0, i1, ic, iz⟩ : ∃ m₁, Leads g (block ((List.range 6).flatMap fun i =>
      [Code.set 0 (reg 0) (.const 1), Code.put 0 (reg (i + 1))]))
        (update (start x) 0 ((n + 7 : ℕ) : ℤ)) m₁ ∧ m₁ 0 = (n + 7 + 6 : ℕ) ∧
        (∀ a, 1 ≤ a → a ≤ n + 7 → m₁ a = start x a) ∧
        (∀ a, 1 ≤ a → a ≤ 6 → m₁ (n + 7 + a) = start x a) ∧ ∀ a, n + 7 + 6 < a → m₁ a = 0 := by
    refine exists_leads_range (I := fun k m => m 0 = (n + 7 + k : ℕ) ∧
      (∀ a, 1 ≤ a → a ≤ n + 7 → m a = start x a) ∧
      (∀ a, 1 ≤ a → a ≤ k → m (n + 7 + a) = start x a) ∧ ∀ a, n + 7 + k < a → m a = 0) ?_ ?_
    · rintro k m hk ⟨i0, i1, ic, iz⟩
      refine ⟨_, .cons (.set (eval_reg _ 0) (eval_const _ 1)) <| .cons (.put (k := n + 7 + k + 1)
        (by simp [i0]) (eval_reg _ (k + 1))) .nil, ?_, fun a ha han => ?_, fun a ha hak => ?_,
          fun a ha => ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self, i0]; omega
      · simp (disch := omega) only [update_of_ne, i1]
      · rcases Nat.lt_or_ge k a with hka | hka
        · obtain rfl : a = k + 1 := by omega
          simp (disch := omega) only [update_of_ne, update_self, ← add_assoc, i1]
        · simp (disch := omega) only [update_of_ne, ic]
      · simp (disch := omega) only [update_of_ne, iz]
    · refine ⟨update_self .., fun a ha han => ?_, fun a ha hak => ?_, fun a ha => ?_⟩
      · simp (disch := omega) only [update_of_ne]
      · omega
      · simp (disch := omega) only [update_of_ne, start_eq_zero]
  obtain ⟨m₂, h₂, j0, j1, -, -, -, jn, jc, jz⟩ : ∃ m₂, Leads g (loop .le (reg 5) (reg 4)
      (block [Code.set 0 (reg 0) (.const 1), Code.put 0 (ref 5), Code.set 5 (reg 5) (.const 1)]))
        (update (update (update (update m₁ 1 (n + 7 : ℕ)) 4 n) (n + 7) n) 5 7) m₂ ∧
        m₂ 0 = (n + 13 + (n - 6) : ℕ) ∧ m₂ 1 = (n + 7 : ℕ) ∧ m₂ 4 = n ∧
        m₂ 5 = (7 + (n - 6) : ℕ) ∧ (∀ a, 7 ≤ a → a ≤ n → m₂ a = start x a) ∧ m₂ (n + 7) = n ∧
        (∀ a, 1 ≤ a → a ≤ 6 + (n - 6) → m₂ (n + 7 + a) = start x a) ∧
        ∀ a, n + 13 + (n - 6) < a → m₂ a = 0 := by
    refine exists_leads_loop (I := fun k m => m 0 = (n + 13 + k : ℕ) ∧ m 1 = (n + 7 : ℕ) ∧ m 4 = n ∧
      m 5 = (7 + k : ℕ) ∧ (∀ a, 7 ≤ a → a ≤ n → m a = start x a) ∧ m (n + 7) = n ∧
      (∀ a, 1 ≤ a → a ≤ 6 + k → m (n + 7 + a) = start x a) ∧ ∀ a, n + 13 + k < a → m a = 0) ?_ ?_ ?_
    · rintro k m hk ⟨-, -, j4, j5, -⟩
      simp only [compare, eval_reg, Option.bind_some, Option.map_some, j4, j5, Nat.cast_le]
      congr 2
      simp only [eq_iff_iff]; omega
    · rintro k m hk ⟨j0, j1, j4, j5, ja, jn, jc, jz⟩
      refine ⟨_, .cons (.set (eval_reg _ 0) (eval_const _ 1)) <| .cons (.put (k := n + 13 + k + 1)
        (by simp [j0]) (eval_ref (k := 7 + k) (by simp [j5]))) <|
          .cons (.set (eval_reg _ 5) (eval_const _ 1)) .nil, ?_, ?_, ?_, ?_, fun a ha han => ?_, ?_,
            fun a ha hak => ?_, fun a ha => ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self, j0]; omega
      · simp (disch := omega) only [update_of_ne, j1]
      · simp (disch := omega) only [update_of_ne, j4]
      · simp (disch := omega) only [update_of_ne, update_self, j5]; omega
      · simp (disch := omega) only [update_of_ne, ja]
      · simp (disch := omega) only [update_of_ne, jn]
      · rcases Nat.lt_or_ge (6 + k) a with hka | hka
        · obtain rfl : a = 7 + k := by omega
          rw [show n + 7 + (7 + k) = n + 13 + k + 1 by omega]
          simp (disch := omega) only [update_of_ne, update_self, ja]
        · simp (disch := omega) only [update_of_ne, jc]
      · simp (disch := omega) only [update_of_ne, jz]
    · refine ⟨?_, ?_, ?_, ?_, fun a ha han => ?_, ?_, fun a ha hak => ?_, fun a ha => ?_⟩
      · simp (disch := omega) only [update_of_ne, i0]
      · simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, update_self]
      · simp only [update_self]; rfl
      · simp (disch := omega) only [update_of_ne, i1]
      · simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, ic]
      · simp (disch := omega) only [update_of_ne, iz]
  have h₀ : Leads g (Code.set 0 (reg 0) (.const 7)) (start x)
      (update (start x) 0 ((n + 7 : ℕ) : ℤ)) := fun K => den_set (eval_reg _ 0) (eval_const _ 7)
  have h₃ : Leads g (Code.set 1 (reg 0) (.const (-6))) m₁ (update m₁ 1 (n + 7 : ℕ)) := fun K => by
    rw [den_set (eval_reg _ 0) (eval_const _ (-6)), i0]; congr 2; omega
  have h₄ : Leads g (Code.set 4 (reg 1) (.const (-7))) (update m₁ 1 (n + 7 : ℕ))
      (update (update m₁ 1 (n + 7 : ℕ)) 4 n) := fun K => by
    rw [den_set (eval_reg _ 1) (eval_const _ (-7)), update_self]; congr 2; omega
  have h₅ : Leads g (Code.put 1 (reg 4)) (update (update m₁ 1 (n + 7 : ℕ)) 4 n)
      (update (update (update m₁ 1 (n + 7 : ℕ)) 4 n) (n + 7) n) := fun K => by
    rw [den_put (k := n + 7) (by simp (disch := omega) only [update_of_ne, update_self])
      (eval_reg _ 4), update_self]
  refine ⟨_, (Leads.cons h₀ h₁).append <| .cons h₃ <| .cons h₄ <| .cons h₅ <|
    .cons (.set (eval_const _ 7) (eval_const _ 0)) <| .cons h₂ <|
      .cons (.set (eval_reg _ 0) (eval_const _ 1)) .nil, n + 7, n + 13 + (n - 6) + 1, ?_, ?_,
        by omega, fun a ha => ?_, readOutput_eq_iff.2 ⟨?_, fun i hi => ?_⟩⟩
  · simp (disch := omega) only [update_of_ne, j1]
  · simp (disch := omega) only [update_self, j0]; omega
  · simp (disch := omega) only [update_of_ne, jz]
  · simp (disch := omega) only [update_of_ne, add_zero, jn, Int.toNat_natCast]; rfl
  · simp (disch := omega) only [update_of_ne, jc, start_succ]

/-- The end of a composed program. -/
theorem exists_leads_leave (h : Value x m) : ∃ m', Leads g leave m m' ∧ RAM.readOutput m' = x := by
  obtain ⟨b, m₁, h₁, hF, p, h1, hp, hpb, -⟩ := exists_leads_copy h (g := g)
  set n := x.length with hn
  have hb := hF.le
  have h₂ : Leads g (Code.set 4 (ref 2)) m₁ (update m₁ 4 n) := fun K => by
    rw [den_set' (eval_ref hF.base), ← add_zero b, hF.cell]; rfl
  obtain ⟨m₂, h₃, i2, -, -, -, ib, ic⟩ : ∃ m₂, Leads g (loop .le (reg 5) (reg 4)
      (block [Code.put 5 (ref 6), Code.set 5 (reg 5) (.const 1), Code.set 6 (reg 6) (.const 1)]))
        (update (update (update m₁ 4 n) 5 7) 6 ((b + 7 : ℕ) : ℤ)) m₂ ∧ m₂ 2 = b ∧ m₂ 4 = n ∧
        m₂ 5 = (7 + (n - 6) : ℕ) ∧ m₂ 6 = (b + (7 + (n - 6)) : ℕ) ∧ (∀ a, m₂ (b + a) = start x a) ∧
        ∀ a, 7 ≤ a → a < 7 + (n - 6) → m₂ a = start x a := by
    refine exists_leads_loop (I := fun k m => m 2 = b ∧ m 4 = n ∧ m 5 = (7 + k : ℕ) ∧
      m 6 = (b + (7 + k) : ℕ) ∧ (∀ a, m (b + a) = start x a) ∧
        ∀ a, 7 ≤ a → a < 7 + k → m a = start x a) ?_ ?_ ?_
    · rintro k m hk ⟨-, i4, i5, -⟩
      simp only [compare, eval_reg, Option.bind_some, Option.map_some, i4, i5, Nat.cast_le]
      congr 2
      simp only [eq_iff_iff]; omega
    · rintro k m hk ⟨i2, i4, i5, i6, ib, ic⟩
      refine ⟨_, .cons (.put (k := 7 + k) i5 (eval_ref i6)) <|
        .cons (.set (eval_reg _ 5) (eval_const _ 1)) <|
          .cons (.set (eval_reg _ 6) (eval_const _ 1)) .nil, ?_, ?_, ?_, ?_, fun a => ?_,
            fun a ha hak => ?_⟩
      · simp (disch := omega) only [update_of_ne, i2]
      · simp (disch := omega) only [update_of_ne, i4]
      · simp (disch := omega) only [update_of_ne, update_self, i5]; omega
      · simp (disch := omega) only [update_of_ne, update_self, i6]; omega
      · simp (disch := omega) only [update_of_ne, ib]
      · rcases Nat.lt_or_ge a (7 + k) with hka | hka
        · simp (disch := omega) only [update_of_ne, ic]
        · obtain rfl : a = 7 + k := by omega
          simp (disch := omega) only [update_of_ne, update_self, ib]
    · refine ⟨?_, ?_, ?_, ?_, fun a => ?_, fun a ha hak => by omega⟩
      · simp (disch := omega) only [update_of_ne, hF.base]
      · simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, update_self]; rfl
      · rw [update_self]
      · simp (disch := omega) only [update_of_ne, hF.cell]
  obtain ⟨m₃, h₄, j6, jb, jc, ja⟩ : ∃ m₃, Leads g (block ((List.range 6).flatMap fun i =>
      [Code.set i (ref 6), Code.set 6 (reg 6) (.const 1)])) (update m₂ 6 b) m₃ ∧
        m₃ 6 = (b + 6 : ℕ) ∧ (∀ a, m₃ (b + a) = start x a) ∧ (∀ a < 6, m₃ a = start x a) ∧
        ∀ a, 7 ≤ a → a < 7 + (n - 6) → m₃ a = start x a := by
    refine exists_leads_range (I := fun k m => m 6 = (b + k : ℕ) ∧ (∀ a, m (b + a) = start x a) ∧
      (∀ a < k, m a = start x a) ∧ ∀ a, 7 ≤ a → a < 7 + (n - 6) → m a = start x a) ?_ ?_
    · rintro k m hk ⟨j6, jb, jc, ja⟩
      refine ⟨_, .cons (.set (eval_ref j6) (eval_const _ 0)) <|
        .cons (.set (eval_reg _ 6) (eval_const _ 1)) .nil, ?_, fun a => ?_, fun a ha => ?_,
          fun a ha hak => ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self, j6]; omega
      · simp (disch := omega) only [update_of_ne, jb]
      · rcases Nat.lt_or_ge a k with hka | hka
        · simp (disch := omega) only [update_of_ne, jc]
        · obtain rfl : a = k := by omega
          simp (disch := omega) only [update_of_ne, update_self, jb, add_zero]
      · simp (disch := omega) only [update_of_ne, ja]
    · refine ⟨by rw [update_self, add_zero], fun a => ?_, fun a ha => by omega, fun a ha hak => ?_⟩
      · simp (disch := omega) only [update_of_ne, ib]
      · simp (disch := omega) only [update_of_ne, ic]
  have h₂' : Leads g (Code.set 6 (reg 2) (.const 7)) (update (update m₁ 4 n) 5 7)
      (update (update (update m₁ 4 n) 5 7) 6 ((b + 7 : ℕ) : ℤ)) := fun K => by
    rw [den_set (eval_reg _ 2) (eval_const _ 7)]
    simp (disch := omega) only [update_of_ne, hF.base]; rfl
  have h₅ : Leads g (Code.set 6 (reg 2)) m₂ (update m₂ 6 b) := fun K => by
    rw [den_set' (eval_reg _ 2), i2]
  have h₆ : Leads g (Code.set 6 (ref 6)) m₃ (update m₃ 6 (start x 6)) := fun K => by
    rw [den_set' (eval_ref j6), jb]
  have key (a : ℕ) (ha : a ≤ n) : update m₃ 6 (start x 6) a = start x a := by
    rcases lt_trichotomy a 6 with h6 | rfl | h6
    · simp (disch := omega) only [update_of_ne, jc]
    · rw [update_self]
    · simp (disch := omega) only [update_of_ne, ja]
  refine ⟨_, (Leads.cons h₁ <| .cons h₂ <| .cons (.set (eval_const _ 7) (eval_const _ 0)) <|
    .cons h₂' <| .cons h₃ <| .cons h₅ h₄).append <| .cons h₆ .nil,
      readOutput_eq_iff.2 ⟨?_, fun i hi => key _ hi⟩⟩
  rw [key 0 (Nat.zero_le n), start_zero, Int.toNat_natCast]

/-- The expected value for a program that is the translation of structured code. -/
theorem law_eq_den (c : Code) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (c.compile 0) G x = den (fun μ => G (RAM.readOutput μ)) c (fun μ => G (RAM.readOutput μ))
      (start x) := pathSum_compile _ c _

/-- The value of a function of the output at the end of a composed program. -/
theorem den_leave (h : Value x m) :
    den g (block [leave]) (fun μ => G (RAM.readOutput μ)) m = G x := by
  obtain ⟨m', h', hx⟩ := exists_leads_leave h (g := g)
  rw [den_block_cons, h', den_block_nil, hx]

/-- **Serial composition**: the output of `A` is the input of `B`. -/
theorem law_serial (A B : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (serial A B) G x = law A (law B G) x := by
  obtain ⟨m, h, hx⟩ := exists_leads_enter x (g := fun μ => G (RAM.readOutput μ))
  rw [serial, law_eq_den, den_block_cons, h, den_block_cons]
  refine den_apply A (fun y m' hy => ?_) hx
  rw [den_block_cons]
  exact den_apply B (fun z m'' hz => den_leave hz) hy

/-- **The conditional**: the branch that `A` chooses gets the input itself. -/
theorem law_cond (A B C : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (RandRAM.cond A B C) G x =
      law A (fun b => if b.headD 0 ≠ 0 then law B G x else law C G x) x := by
  obtain ⟨m, h, hx⟩ := exists_leads_enter x (g := fun μ => G (RAM.readOutput μ))
  rw [RandRAM.cond, law_eq_den, den_block_cons, h, den_block_cons]
  refine den_test A (T := fun v => if v ≠ 0 then law B G x else law C G x) (fun m' hm => ?_) hx
  have hc : compare .ne (reg 4) (.const 0) m' = some (decide (m' 4 ≠ 0)) := by simp [compare]
  rw [den_block_cons, den_ite, hc, Option.elim_some]
  by_cases h0 : m' 4 ≠ 0
  · rw [decide_eq_true h0, cond_true, if_pos h0]
    exact den_apply B (fun z m'' hz => den_leave hz) hm
  · rw [decide_eq_false h0, cond_false, if_neg h0]
    exact den_apply C (fun z m'' hz => den_leave hz) hm

/-- The current value is determined by the memory. -/
theorem Value.unique {y : List ℤ} (hx : Value x m) (hy : Value y m) : x = y := by
  obtain ⟨p, -, hp, -, -, -, rfl⟩ := hx
  obtain ⟨q, -, hq, -, -, -, rfl⟩ := hy
  obtain rfl : p = q := by exact_mod_cast hp.symm.trans hq
  rfl

/-- The expected value grows with the function. -/
theorem law_mono (P : List Instr) : Monotone (law P) :=
  fun _ _ h _ => pathSum_mono P (fun _ => h _) _

/-- One round of the loop `while A(x) do x ← B(x)`, after which the value is `F x`, or `G x` if the
loop ends. -/
noncomputable def turn (A B : List Instr) (G : List ℤ → ℝ≥0∞) :
    (List ℤ → ℝ≥0∞) →o (List ℤ → ℝ≥0∞) :=
  ⟨fun F x => law A (fun b => if b.headD 0 ≠ 0 then law B F x else G x) x, fun _ _ h x =>
    law_mono A (fun b => by dsimp only; split_ifs; exacts [law_mono B h x, le_rfl]) x⟩

/-- A lower bound for the run of a program on the current value. -/
theorem le_den_apply (P : List Instr) (hK : ∀ y m', Value y m' → G y ≤ K m') (h : Value x m) :
    law P G x ≤ den g (Code.apply P) K m := by
  have hG (y : List ℤ) (m' : ℕ → ℤ) (hy : Value y m') : ⨆ (z) (_ : Value z m'), G z = G y :=
    le_antisymm (iSup₂_le fun z hz => by rw [hz.unique hy]) (le_iSup₂ (f := fun z _ => G z) y hy)
  rw [← den_apply P hG h]
  exact (den g _).monotone (fun m' => iSup₂_le fun y hy => hK y m' hy) m

/-- A lower bound for the run of a test on the current value. -/
theorem le_den_test (P : List Instr) {T : ℤ → ℝ≥0∞} (hK : ∀ m', Value x m' → T (m' 4) ≤ K m')
    (h : Value x m) : law P (fun y => T (y.headD 0)) x ≤ den g (test P) K m := by
  have hT (m' : ℕ → ℤ) (hm : Value x m') : ⨆ (_ : Value x m'), T (m' 4) = T (m' 4) :=
    iSup_pos hm
  rw [← den_test P hT h]
  exact (den g _).monotone (fun m' => iSup_le fun hm => hK m' hm) m

/-- The loop, from the first test on. -/
theorem den_while (A B : List Instr) (hK : ∀ x m', Value x m' → K m' = G x) (hx : Value x m) :
    den g (test A) (den g (loop .ne (reg 4) (.const 0) (block [Code.apply B, test A])) K) m =
      (turn A B G).lfp x := by
  set F := (turn A B G).lfp with hF
  have hc (m : ℕ → ℤ) : compare .ne (reg 4) (.const 0) m = some (decide (m 4 ≠ 0)) := by
    simp [compare]
  refine le_antisymm ?_ ?_
  · set W : (ℕ → ℤ) → ℝ≥0∞ := fun m => ⨅ (x) (_ : Value x m), if m 4 ≠ 0 then law B F x else G x
    have hW (x : List ℤ) (m : ℕ → ℤ) (hx : Value x m) :
        W m = if m 4 ≠ 0 then law B F x else G x :=
      le_antisymm (iInf₂_le (f := fun x _ => if m 4 ≠ 0 then law B F x else G x) x hx)
        (le_iInf₂ fun y hy => by rw [hy.unique hx])
    have hT (x : List ℤ) (m : ℕ → ℤ) (hx : Value x m) : den g (test A) W m = F x :=
      (den_test A (T := fun v => if v ≠ 0 then law B F x else G x) (hW x) hx).trans
        (congrFun (OrderHom.map_lfp (turn A B G)) x)
    rw [← hT x m hx]
    refine (den g _).monotone (fun m => ?_) m
    refine den_loop_le g K m .ne (reg 4) (.const 0) _ W fun m => le_iInf₂ fun x hx => ?_
    rw [hc, Option.elim_some]
    by_cases h0 : m 4 ≠ 0
    · rw [decide_eq_true h0, cond_true, if_pos h0, den_block_cons, den_block_singleton]
      exact (den_apply B hT hx).le
    · rw [decide_eq_false h0, cond_false, if_neg h0]
      exact (hK x m hx).le
  · set L : Code := loop .ne (reg 4) (.const 0) (block [Code.apply B, test A]) with hL
    set F' : List ℤ → ℝ≥0∞ := fun x => ⨅ (m) (_ : Value x m), den g (test A) (den g L K) m
    have hF' (x : List ℤ) (m : ℕ → ℤ) (hx : Value x m) :
        F' x ≤ den g (test A) (den g L K) m := iInf₂_le m hx
    refine (OrderHom.lfp_le (turn A B G) (a := F') (fun x => le_iInf₂ fun m hx => ?_) x).trans
      (hF' x m hx)
    refine le_den_test A (T := fun v => if v ≠ 0 then law B F' x else G x) (fun m' hm => ?_) hx
    rw [hL, den_loop, hc, Option.elim_some, ← hL]
    by_cases h0 : m' 4 ≠ 0
    · rw [decide_eq_true h0, cond_true, if_pos h0, den_block_cons, den_block_singleton]
      exact le_den_apply B hF' hm
    · rw [decide_eq_false h0, cond_false, if_neg h0]
      exact (hK x m' hm).ge

/-- **The loop**: its law is the least fixed point of one round. -/
theorem law_whileLoop (A B : List Instr) (G : List ℤ → ℝ≥0∞) :
    law (whileLoop A B) G = (turn A B G).lfp := by
  ext x
  obtain ⟨m, h, hx⟩ := exists_leads_enter x (g := fun μ => G (RAM.readOutput μ))
  rw [whileLoop, law_eq_den, den_block_cons, h, den_block_cons, den_block_cons]
  exact den_while A B (fun y m' hy => den_leave hy) hx

/-- The first round of the loop. -/
theorem law_whileLoop_eq (A B : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (whileLoop A B) G x =
      law A (fun b => if b.headD 0 ≠ 0 then law B (law (whileLoop A B) G) x else G x) x := by
  rw [law_whileLoop]
  exact (congrFun (OrderHom.map_lfp (turn A B G)) x).symm

/-- A program that halts at once leaves its input as it is. -/
theorem law_of_halt {P : List Instr} {x : List ℤ} (h : ∀ b, step P b ⟨0, start x⟩ = none) :
    law P G x = G x := by
  rw [law, pathSum_of_halt h, readOutput_start]

/-- If no other output has a positive probability, every run that halts has the output `y`. -/
theorem readOutput_eq_of_law {P : List Instr} {x y : List ℤ}
    (h : law P (fun z => if z = y then 0 else 1) x = 0) {u : List Bool} {b : Bool} {s : RAM.State}
    (hu : drive P u (RAM.initState (x.length :: x)) = some s) (hs : step P b s = none) :
    RAM.readOutput s.mem = y := by
  have h' := ENNReal.tsum_eq_zero.1 h (u, b)
  by_contra hy
  have e : drive P u ⟨0, start x⟩ = some s := hu
  simp [pathTerm, pathWeight, e, hs, hy] at h'

end value

/-! ### The probability of an output -/

/-- The probability that the program `P` halts on the value `x` with the output `y`. -/
noncomputable def outputProb (P : List Instr) (x y : List ℤ) : ℝ≥0∞ :=
  ∑' w : {w // ∃ u b s, w = u ++ [b] ∧ drive P u (RAM.initState (x.length :: x)) = some s ∧
    step P b s = none ∧ RAM.readOutput s.mem = y}, pathWeight w.1

theorem outputProb_eq_law (P : List Instr) (x y : List ℤ) :
    outputProb P x y = law P (fun z => if z = y then 1 else 0) x :=
  (pathSum_ite P (fun m => RAM.readOutput m = y) _).symm.trans
    (congrArg (fun f => pathSum P f _) (funext fun _ => by congr))

/-- The expected value as a sum over the outputs. -/
theorem law_eq_tsum (P : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law P G x = ∑' y, outputProb P x y * G y := by
  rw [law, ← tsum_mul_pathSum_ite]
  refine tsum_congr fun y => ?_
  rw [mul_comm, outputProb_eq_law, law]
  exact congrArg (fun f => pathSum P f _ * G y) (funext fun _ => by congr)

end ComplementaryLemmas.RandRAM
