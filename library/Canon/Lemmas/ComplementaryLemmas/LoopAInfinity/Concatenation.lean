import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Path

/-!
# Loops one after the other, with given widths

`concat n w g` runs through the loops `g 0, …, g (n - 1)` one after the other, each during a part of
the unit interval proportional to its width `w p > 0`. It depends continuously on the widths and the
loops (`continuous_concat`), and it is the only path whose restrictions to these parts are the given
loops (`eq_concat`).
-/

noncomputable section

namespace ComplementaryLemmas.LoopAInfinity

open Finset unitInterval

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The sequences of positive widths. -/
abbrev Widths : Type :=
  {w : ℕ → ℝ // ∀ p, 0 < w p}

/-- The loops `g 0, …, g (n - 1)` one after the other, the loop `g p` during the time `w p`. -/
def chain (w : Widths) (g : ℕ → Path x x) : ℕ → ℝ → X
  | 0, _ => x
  | n + 1, r =>
    if r ≤ ∑ p ∈ range n, w.1 p then chain w g n r
    else (g n).extend ((r - ∑ p ∈ range n, w.1 p) / w.1 n)

/-- The chain of loops ends in the base point and stays there. -/
theorem chain_of_le (w : Widths) (g : ℕ → Path x x) {n : ℕ} {r : ℝ}
    (h : ∑ p ∈ range n, w.1 p ≤ r) : chain w g n r = x := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [sum_range_succ] at h
    have hw := w.2 n
    rw [chain, if_neg (by linarith)]
    exact (g n).extend_of_one_le ((one_le_div hw).2 (by linarith))

/-- The chain of loops begins in the base point. -/
theorem chain_zero (w : Widths) (g : ℕ → Path x x) (n : ℕ) : chain w g n 0 = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, if_pos (sum_nonneg fun p _ => (w.2 p).le), ih]

/-- The chain of loops depends continuously on widths, loops and time. -/
theorem continuous_chain (n : ℕ) :
    Continuous fun p : Widths × (ℕ → Path x x) × ℝ => chain p.1 p.2.1 n p.2.2 := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hw (p : ℕ) : Continuous fun q : Widths × (ℕ → Path x x) × ℝ => q.1.1 p :=
      (continuous_apply p).comp (continuous_subtype_val.comp continuous_fst)
    have hs : Continuous fun q : Widths × (ℕ → Path x x) × ℝ => ∑ p ∈ range n, q.1.1 p :=
      continuous_finsetSum _ fun p _ => hw p
    have hr : Continuous fun q : Widths × (ℕ → Path x x) × ℝ => q.2.2 :=
      continuous_snd.comp continuous_snd
    refine ih.if_le (Continuous.pathExtend (γ := fun q : Widths × (ℕ → Path x x) × ℝ => q.2.1 n)
      ?_ ((hr.sub hs).div (hw n) fun q => (q.1.2 n).ne')) hr hs fun q h => ?_
    · exact Path.continuous_uncurry_iff.2 ((continuous_apply n).comp
        (continuous_fst.comp continuous_snd))
    · rw [chain_of_le _ _ h.ge, h, sub_self, zero_div, Path.extend_zero]

/-- During its time the chain runs through the loop `g p`. -/
theorem chain_apply (w : Widths) (g : ℕ → Path x x) {n p : ℕ} (hp : p < n) (t : I) :
    chain w g n (∑ q ∈ range p, w.1 q + w.1 p * t) = g p t := by
  induction n with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ n ih =>
    have hwp := w.2 p
    rcases (Nat.lt_succ_iff.1 hp).lt_or_eq with h | rfl
    · have hle : ∑ q ∈ range p, w.1 q + w.1 p * t ≤ ∑ q ∈ range n, w.1 q := by
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.succ_le_of_lt h)) fun q _ _ => (w.2 q).le)
        rw [sum_range_succ]
        have := mul_le_of_le_one_right hwp.le t.2.2
        linarith
      rw [chain, if_pos hle, ih h]
    · by_cases ht : (t : ℝ) = 0
      · obtain rfl : t = 0 := Subtype.ext ht
        rw [chain, if_pos (by simp), chain_of_le _ _ (by simp), Path.source]
      · have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        have := mul_pos hwp h0
        rw [chain, if_neg (by linarith), add_sub_cancel_left, mul_div_cancel_left₀ _ hwp.ne',
          Path.extend_extends']

/-- Every time belongs to one of the loops. -/
theorem exists_eq_time (w : Widths) {n : ℕ} (hn : n ≠ 0) {r : ℝ} (h0 : 0 ≤ r)
    (h : r ≤ ∑ p ∈ range n, w.1 p) :
    ∃ p < n, ∃ t : I, r = ∑ q ∈ range p, w.1 q + w.1 p * t := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    by_cases hr : n ≠ 0 ∧ r ≤ ∑ p ∈ range n, w.1 p
    · obtain ⟨p, hp, t, ht⟩ := ih hr.1 hr.2
      exact ⟨p, hp.trans n.lt_succ_self, t, ht⟩
    · have hle : ∑ p ∈ range n, w.1 p ≤ r := by
        by_cases hn : n = 0
        · subst hn
          simpa using h0
        · exact (not_le.1 fun h' => hr ⟨hn, h'⟩).le
      have hw := w.2 n
      rw [sum_range_succ] at h
      refine ⟨n, n.lt_succ_self, ⟨(r - ∑ p ∈ range n, w.1 p) / w.1 n, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) hw.le
      · exact (div_le_one hw).2 (by linarith)
      · rw [mul_div_cancel₀ _ hw.ne']
        ring

/-- The loops `g 0, …, g (n - 1)` one after the other, each during a part of the unit interval
proportional to its width. -/
def concat (n : ℕ) (w : Widths) (g : ℕ → Path x x) : Path x x where
  toFun t := chain w g n (t * ∑ p ∈ range n, w.1 p)
  continuous_toFun := (continuous_chain n).comp (by fun_prop :
    Continuous fun t : I => ((w, g, (t : ℝ) * ∑ p ∈ range n, w.1 p) :
      Widths × (ℕ → Path x x) × ℝ))
  source' := by simp [chain_zero]
  target' := chain_of_le _ _ (by simp)

/-- The loops one after the other depend continuously on the widths and on the loops. -/
theorem continuous_concat (n : ℕ) :
    Continuous fun p : Widths × (ℕ → Path x x) => concat n p.1 p.2 := by
  refine Path.continuous_uncurry_iff.1 ((continuous_chain n).comp (f := fun
    q : (Widths × (ℕ → Path x x)) × I => (q.1.1, q.1.2, (q.2 : ℝ) * ∑ p ∈ range n, q.1.1.1 p)) ?_)
  have (p : ℕ) : Continuous fun q : (Widths × (ℕ → Path x x)) × I => q.1.1.1 p :=
    (continuous_apply p).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  fun_prop

/-- During its part of the unit interval the concatenation runs through the loop `g p`. -/
theorem concat_apply (w : Widths) (g : ℕ → Path x x) {n p : ℕ} (hp : p < n) (t s : I)
    (h : s * ∑ q ∈ range n, w.1 q = ∑ q ∈ range p, w.1 q + w.1 p * t) :
    concat n w g s = g p t :=
  (congrArg (chain w g n) h).trans (chain_apply w g hp t)

/-- A path that runs through each of the loops during its part of the unit interval is the
concatenation of the loops. -/
theorem eq_concat {n : ℕ} (hn : n ≠ 0) (w : Widths) (g : ℕ → Path x x) (γ : Path x x)
    (h : ∀ p < n, ∀ t s : I,
      s * ∑ q ∈ range n, w.1 q = ∑ q ∈ range p, w.1 q + w.1 p * t → γ s = g p t) :
    γ = concat n w g := by
  refine Path.ext (funext fun s => ?_)
  have hs : 0 ≤ ∑ q ∈ range n, w.1 q := sum_nonneg fun q _ => (w.2 q).le
  obtain ⟨p, hp, t, ht⟩ := exists_eq_time w hn (mul_nonneg s.2.1 hs)
    (mul_le_of_le_one_left hs s.2.2)
  rw [h p hp t s ht, concat_apply w g hp t s ht]

/-- Only the first `n` loops matter. -/
theorem concat_congr {n : ℕ} (w : Widths) {g g' : ℕ → Path x x} (h : ∀ p < n, g p = g' p) :
    concat n w g = concat n w g' := by
  have key (r : ℝ) : chain w g n r = chain w g' n r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [chain, chain, ih fun p hp => h p (hp.trans n.lt_succ_self),
        h n n.lt_succ_self]
  exact Path.ext (funext fun t => key _)

/-- A single loop. -/
theorem concat_one (w : Widths) (g : ℕ → Path x x) : concat 1 w g = g 0 := by
  refine (eq_concat one_ne_zero w g (g 0) fun p hp t s h => ?_).symm
  obtain rfl : p = 0 := by omega
  rw [sum_range_one, range_zero, sum_empty, zero_add, mul_comm] at h
  rw [Subtype.ext (mul_left_cancel₀ (w.2 0).ne' h)]

/-- Two loops of the same width. -/
theorem concat_two (w : Widths) (g : ℕ → Path x x) (h : w.1 0 = w.1 1) :
    concat 2 w g = (g 0).trans (g 1) := by
  have h0 := w.2 0
  refine (eq_concat two_ne_zero w g _ fun p hp t s hs => ?_).symm
  rw [sum_range_succ, sum_range_one, ← h] at hs
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · have hst : 2 * (s : ℝ) = t := mul_left_cancel₀ h0.ne' (by
      rw [range_zero, sum_empty] at hs
      linarith)
    rw [Path.trans_apply, dif_pos (by linarith [t.2.2])]
    exact congrArg (g 0) (Subtype.ext hst)
  · have hst : 2 * (s : ℝ) - 1 = t := mul_left_cancel₀ h0.ne' (by
      rw [sum_range_one, ← h] at hs
      linarith)
    rw [Path.trans_apply]
    split_ifs with h'
    · have h1 : (⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, h'⟩⟩ : I) = 1 :=
        Subtype.ext (by change 2 * (s : ℝ) = 1; linarith [t.2.1])
      have h2 : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
      rw [h1, h2, Path.target, Path.source]
    · exact congrArg (g 1) (Subtype.ext hst)

/-- Loops one after the other, taken together in the blocks of letters from `φ q` to `φ (q + 1)`. -/
theorem concat_blocks {φ : ℕ → ℕ} (hφ : Monotone φ) (h0 : φ 0 = 0) {m : ℕ} (hm : m ≠ 0)
    (w w' : Widths) (hw : ∀ q < m, w'.1 q = ∑ p ∈ range (φ (q + 1) - φ q), w.1 (φ q + p))
    (g : ℕ → Path x x) (v : ℕ → Widths) (c : ℕ → ℝ)
    (hv : ∀ q < m, ∀ p < φ (q + 1) - φ q, w.1 (φ q + p) = c q * (v q).1 p) :
    concat (φ m) w g =
      concat m w' fun q => concat (φ (q + 1) - φ q) (v q) fun p => g (φ q + p) := by
  have hs {q : ℕ} (hq : q ≤ m) : ∑ p ∈ range (φ q), w.1 p = ∑ r ∈ range q, w'.1 r := by
    induction q with
    | zero => simp [h0]
    | succ q ih =>
      rw [sum_range_succ, ← ih (by omega), hw q hq, ← sum_range_add,
        Nat.add_sub_cancel' (hφ q.le_succ)]
  refine eq_concat hm w' _ _ fun q hq t s h => ?_
  have hlt : φ q ≤ φ (q + 1) := hφ q.le_succ
  have hw' : w'.1 q = c q * ∑ p ∈ range (φ (q + 1) - φ q), (v q).1 p := by
    rw [hw q hq, mul_sum]
    exact sum_congr rfl fun p hp => hv q hq p (mem_range.1 hp)
  have hn : φ (q + 1) - φ q ≠ 0 := fun h' => by
    rw [h', range_zero, sum_empty, mul_zero] at hw'
    exact (w'.2 q).ne' hw'
  have hnonneg : 0 ≤ ∑ p ∈ range (φ (q + 1) - φ q), (v q).1 p :=
    sum_nonneg fun p _ => ((v q).2 p).le
  obtain ⟨p, hp, τ, hτ⟩ := exists_eq_time (v q) hn (mul_nonneg t.2.1 hnonneg)
    (mul_le_of_le_one_left hnonneg t.2.2)
  have hpm : φ q + p < φ m := by
    have := hφ (show q + 1 ≤ m from hq)
    omega
  refine (concat_apply w g hpm τ s ?_).trans
    (concat_apply (v q) (fun p => g (φ q + p)) hp τ t hτ).symm
  rw [hs le_rfl, h, sum_range_add, hs hq.le, add_assoc, hw', hv q hq p hp,
    sum_congr rfl fun r hr => hv q hq r ((mem_range.1 hr).trans hp), ← mul_sum]
  linear_combination c q * hτ

end ComplementaryLemmas.LoopAInfinity
