/-
The elementary windows of band configurations.
-/
import Canon.Lemmas.Burau.BandConfiguration
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-!
# The elementary windows

Starting from the staggered intervals `[a, n + a)`, whose form is strictly lower triangular with
all entries `1`, two windows change the form by `± E_aa` and by `± (E_ab + E_ba)`.

## Main results

* `Burau.BandConfig.exists_isGood_lowerOnes`: the staggered intervals.
* `Burau.BandConfig.exists_isGood_add_single`: changing a diagonal entry.
* `Burau.BandConfig.exists_isGood_add_single_add_single`: changing two symmetric entries.
-/

open scoped Matrix

namespace Burau.BandConfig

variable {n : ℕ} {κ : Type} [Fintype κ]

/-- The crossing of a band that reaches beyond an interval. -/
theorem intervalCrossing_of_lt {x L l h : ℕ} (hl : l < h) (hh : h < L) :
    intervalCrossing x L l h = (if x ≤ h then 1 else 0) - if x ≤ l then 1 else 0 := by
  simp only [intervalCrossing]
  split_ifs <;> omega

/-- The crossing of an interval and a band that reaches beyond it. -/
theorem intervalCrossing_of_le {l h x L : ℕ} (hh : h ≤ L) :
    intervalCrossing l h x L = -if l ≤ x ∧ x < h then 1 else 0 := by
  simp only [intervalCrossing]
  split_ifs <;> omega

/-- The form, with the sums over the open pieces evaluated. -/
theorem form_apply [DecidableEq κ] {c : BandConfig n κ} (hc : c.IsGood) (i j : Fin n) :
    c.form i j =
      ((∑ k, ∑ l, if c.rank l < c.rank k then
          c.val k i * c.val l j * intervalCrossing (c.lo k) (c.hi k) (c.lo l) (c.hi l) else 0) +
        ∑ k, if 3 * j.val < c.rank k then
          c.val k i * -(if c.lo k ≤ c.start j ∧ c.start j < c.hi k then (1 : ℤ) else 0) else 0) +
      ((∑ l, if c.rank l < 3 * i.val then
          c.val l j * ((if c.start i ≤ c.hi l then 1 else 0) -
            if c.start i ≤ c.lo l then 1 else 0) else 0) +
        if j < i then 1 - (if c.start i ≤ c.start j then (1 : ℤ) else 0) else 0) := by
  have hp : ∀ (x : Fin n → ℤ) (y : Fin n),
      (∑ d, (Pi.single d (1 : ℤ) : Fin n → ℤ) y * x d) = x y :=
    fun x y => by simp [Pi.single_apply]
  simp only [form, Matrix.of_apply, Fintype.sum_sum_type, allRank, allVal, allLo, allHi, cross,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [add_add_add_comm]
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (hp (fun d => if 3 * d.val < c.rank k then
      c.val k i * -(if c.lo k ≤ c.start d ∧ c.start d < c.hi k then (1 : ℤ) else 0) else 0) j)
    rw [intervalCrossing_of_le (Nat.le_add_right_of_le (hc.hi_lt k).le)]
    by_cases h : 3 * d.val < c.rank k <;> simp [h] <;> ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (hp (fun d => if c.rank l < 3 * d.val then
      c.val l j * ((if c.start d ≤ c.hi l then 1 else 0) - if c.start d ≤ c.lo l then 1 else 0)
      else 0) i)
    rw [intervalCrossing_of_lt (hc.lo_lt_hi l) (Nat.lt_add_right _ (hc.hi_lt l))]
    by_cases h : c.rank l < 3 * d.val <;> simp [h] <;> ring
  · refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
      ((hp (fun d => ∑ e, (Pi.single e (1 : ℤ) : Fin n → ℤ) j * if e < d then
        1 - (if c.start d ≤ c.start e then (1 : ℤ) else 0) else 0) i).trans (hp _ j))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 := hc.start_lt d
    have h2 := hc.start_lt e
    by_cases he : e.val < d.val
    · simp [he, Fin.lt_def, show 3 * e.val < 3 * d.val by omega, intervalCrossing]
      split_ifs <;> first | omega | ring
    · simp [he, Fin.lt_def, show ¬ 3 * e.val < 3 * d.val by omega]

/-- The staggered intervals. -/
theorem exists_isGood_lowerOnes (n : ℕ) : ∃ c : BandConfig n (Fin 0), c.IsGood ∧
    c.form = Matrix.of fun i j => if j < i then (1 : ℤ) else 0 := by
  let c : BandConfig n (Fin 0) :=
    ⟨n, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.val⟩
  have hc : c.IsGood := by
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun a => a.isLt, ?_, fun i => i.elim0, fun i => i.elim0, by simp⟩
    rintro (i | a) (k | b) hne hr
    iterate 3 exact (Fin.elim0 ‹Fin 0›)
    simp only [allRank, Sum.elim_inr] at hr
    exact absurd (congrArg Sum.inr (Fin.ext (by omega))) hne
  refine ⟨c, hc, ?_⟩
  ext i j
  rw [form_apply hc]
  simp only [c, Matrix.of_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.lt_def]
  split_ifs <;> omega

/-- The window that changes the entry `(a, a)` by `s`; for `s = 1` take `p = 5`, for `s = -1`
take `p = 3`. -/
def diagWindow (a : Fin n) (s : ℤ) (p : ℕ) : BandConfig n (Fin 2) where
  bound := 13
  rank := ![3 * a.val, 3 * n]
  lo := ![0, p]
  hi := ![6, p + 4]
  val := ![Pi.single a 1, Pi.single a s]
  flo := ![2, 4]
  fhi := ![12, 8]
  start d := if d = a then 10 else 0

/-- The window that changes a diagonal entry is good. -/
theorem isGood_diagWindow (a : Fin n) {s : ℤ} {p : ℕ} (h : s = 1 ∧ p = 5 ∨ s = -1 ∧ p = 3) :
    (diagWindow a s p).IsGood := by
  have := a.isLt
  refine ⟨?_, ?_, ?_, ?_, fun d => ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [diagWindow]
  · intro i; fin_cases i <;> rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [diagWindow]
  · intro f; fin_cases f <;> simp [diagWindow]
  · intro f; fin_cases f <;> simp [diagWindow]
  · by_cases hd : d = a <;> simp [diagWindow, hd]
  · rintro (i | d) (k | e) hne hr
    · fin_cases i <;> fin_cases k <;> simp_all [allRank, diagWindow] <;> omega
    · fin_cases i <;> simp [allRank, diagWindow] at hr
      · obtain rfl : e = a := Fin.ext (by omega)
        simp [cross, allLo, allHi, diagWindow, intervalCrossing] <;> omega
      · omega
    · fin_cases k <;> simp [allRank, diagWindow] at hr
      · obtain rfl : d = a := Fin.ext (by omega)
        simp [cross, allLo, allHi, diagWindow, intervalCrossing]
      · omega
    · simp [allRank] at hr
      exact absurd (congrArg Sum.inr (Fin.ext hr)) hne
  · intro f g hne
    fin_cases f <;> fin_cases g <;> simp_all [diagWindow, intervalCrossing]
  · intro f i
    have hsum : ∑ d, (Pi.single d (1 : ℤ) : Fin n → ℤ) i *
        (diagWindow a s p).fcross (Sum.inr d) f = (diagWindow a s p).fcross (Sum.inr i) f := by
      simp [Pi.single_apply]
    rw [Fintype.sum_sum_type]
    simp only [allVal, Sum.elim_inl, Sum.elim_inr, hsum, Fin.sum_univ_two]
    by_cases hi : i = a <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases f <;>
      simp [fcross, allLo, allHi, diagWindow, intervalCrossing, hi] <;> split_ifs <;> omega
  · rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [Matrix.det_fin_two, fcross, allLo, allHi, diagWindow, intervalCrossing]

/-- The window changes only the entry `(a, a)`. -/
theorem form_diagWindow (a : Fin n) {s : ℤ} {p : ℕ} (h : s = 1 ∧ p = 5 ∨ s = -1 ∧ p = 3) :
    (diagWindow a s p).form = Matrix.single a a s := by
  ext i j
  rw [form_apply (isGood_diagWindow a h)]
  have := i.isLt
  have := j.isLt
  have hi' : a = i ↔ i = a := eq_comm
  have hj' : a = j ↔ j = a := eq_comm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [diagWindow, Fin.sum_univ_two, intervalCrossing, hi, hj, hi',
      hj'] <;>
    omega

/-- The window that changes two symmetric entries by `∓ 1`: `(p, q) = (4, 12)` subtracts, and
`(p, q) = (12, 4)` adds. -/
def offDiagWindow (a b : Fin n) (p q : ℕ) : BandConfig n (Fin 4) where
  bound := 31
  rank := ![3 * a.val, 3 * a.val + 2, 3 * b.val, 3 * a.val + 1]
  lo := ![0, p + 1, 0, q + 1]
  hi := ![p - 1, p + 15, q - 1, q + 15]
  val := ![Pi.single a 1, Pi.single a 1, Pi.single b 1, Pi.single b 1]
  flo := ![p - 2, p + 14, q - 2, q + 14]
  fhi := ![p + 2, p + 18, q + 2, q + 18]
  start d := if d = a then p + 17 else if d = b then q + 17 else 0

/-- The window that changes two symmetric entries is good. -/
theorem isGood_offDiagWindow {a b : Fin n} (hab : a < b) {p q : ℕ}
    (h : p = 4 ∧ q = 12 ∨ p = 12 ∧ q = 4) : (offDiagWindow a b p q).IsGood := by
  have hb := b.isLt
  have hne : a ≠ b := hab.ne
  rw [Fin.lt_def] at hab
  refine ⟨?_, ?_, ?_, ?_, fun d => ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [offDiagWindow]
  · intro i; fin_cases i <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [offDiagWindow]
  · intro f; fin_cases f <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [offDiagWindow]
  · intro f; fin_cases f <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [offDiagWindow]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [offDiagWindow] <;> split_ifs <;> omega
  · rintro (i | d) (k | e) hne' hr
    · fin_cases i <;> fin_cases k <;> simp_all [allRank, offDiagWindow] <;> omega
    · fin_cases i <;> simp [allRank, offDiagWindow] at hr <;> try omega
      · obtain rfl : e = a := Fin.ext (by omega)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [cross, allLo, allHi, offDiagWindow, intervalCrossing] <;> omega
      · obtain rfl : e = b := Fin.ext (by omega)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [cross, allLo, allHi, offDiagWindow, intervalCrossing, hne.symm] <;> omega
    · fin_cases k <;> simp [allRank, offDiagWindow] at hr <;> try omega
      · obtain rfl : d = a := Fin.ext (by omega)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [cross, allLo, allHi, offDiagWindow, intervalCrossing]
      · obtain rfl : d = b := Fin.ext (by omega)
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [cross, allLo, allHi, offDiagWindow, intervalCrossing, hne.symm]
    · simp [allRank] at hr
      exact absurd (congrArg Sum.inr (Fin.ext hr)) hne'
  · intro f g hfg
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases f <;> fin_cases g <;>
      simp_all [offDiagWindow, intervalCrossing]
  · intro f i
    have hsum : ∑ d, (Pi.single d (1 : ℤ) : Fin n → ℤ) i *
        (offDiagWindow a b p q).fcross (Sum.inr d) f =
        (offDiagWindow a b p q).fcross (Sum.inr i) f := by
      simp [Pi.single_apply]
    rw [Fintype.sum_sum_type]
    simp only [allVal, Sum.elim_inl, Sum.elim_inr, hsum, Fin.sum_univ_four]
    obtain hi | hi | ⟨hia, hib⟩ : i = a ∨ i = b ∨ i ≠ a ∧ i ≠ b := by tauto
    all_goals
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases f <;>
      simp [fcross, allLo, allHi, offDiagWindow, intervalCrossing, *, hne.symm] <;>
      split_ifs <;> omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, fcross, allLo, allHi,
        offDiagWindow, intervalCrossing]

/-- The window changes only the entries `(a, b)` and `(b, a)`. -/
theorem form_offDiagWindow {a b : Fin n} (hab : a < b) {s : ℤ} {p q : ℕ}
    (h : s = -1 ∧ p = 4 ∧ q = 12 ∨ s = 1 ∧ p = 12 ∧ q = 4) :
    (offDiagWindow a b p q).form = Matrix.single a b s + Matrix.single b a s := by
  ext i j
  rw [form_apply (isGood_offDiagWindow hab (by omega))]
  have hne : a ≠ b := hab.ne
  rw [Fin.lt_def] at hab
  obtain hi | hi | ⟨hia, hib⟩ : i = a ∨ i = b ∨ i ≠ a ∧ i ≠ b := by tauto
  all_goals
    obtain hj | hj | ⟨hja, hjb⟩ : j = a ∨ j = b ∨ j ≠ a ∧ j ≠ b := by tauto
  all_goals
    try rw [hi]
    try rw [hj]
    try (have hai := hia.symm; have hbi := hib.symm)
    try (have haj := hja.symm; have hbj := hjb.symm)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [offDiagWindow, Fin.sum_univ_four, intervalCrossing,
        *, hne.symm] <;>
      omega

variable [DecidableEq κ] {c : BandConfig n κ}

/-- Changing a diagonal entry of the form by `± 1`. -/
theorem exists_isGood_add_single (hc : c.IsGood) (a : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ c' : BandConfig n (κ ⊕ Fin 2), c'.IsGood ∧ c'.form = c.form + Matrix.single a a s := by
  obtain ⟨p, h⟩ : ∃ p, s = 1 ∧ p = 5 ∨ s = -1 ∧ p = 3 :=
    hs.elim (fun e => ⟨5, .inl ⟨e, rfl⟩⟩) fun e => ⟨3, .inr ⟨e, rfl⟩⟩
  have hp : p ≠ 0 := by omega
  have hw : (diagWindow a s p).IsWindow (fun d => if d = a then .inl 0 else .inr d)
      (Sum.elim (fun _ => a) id) := by
    refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, ?_, fun f => ?_⟩
    · by_cases hd : d = a <;> simp [hd, allLo, diagWindow]
    · by_cases hd : d = a <;> simp [hd, allRank, diagWindow]
    · by_cases hd : d = a <;> simp [hd, allVal, diagWindow]
    · rintro (i | d) hj
      · fin_cases i <;> simp_all [allLo, diagWindow]
      · simp_all [allLo, diagWindow]
    · fin_cases f <;> simp [diagWindow]
  exact ⟨_, hc.glue (isGood_diagWindow a h) hw,
    by rw [form_glue hc (isGood_diagWindow a h) hw, form_diagWindow a h]⟩

/-- Changing two symmetric entries of the form by `± 1`. -/
theorem exists_isGood_add_single_add_single (hc : c.IsGood) {a b : Fin n} (hab : a < b) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : ∃ c' : BandConfig n (κ ⊕ Fin 4), c'.IsGood ∧
      c'.form = c.form + (Matrix.single a b s + Matrix.single b a s) := by
  obtain ⟨p, q, h⟩ : ∃ p q, s = -1 ∧ p = 4 ∧ q = 12 ∨ s = 1 ∧ p = 12 ∧ q = 4 :=
    hs.elim (fun e => ⟨12, 4, .inr ⟨e, rfl, rfl⟩⟩) fun e => ⟨4, 12, .inl ⟨e, rfl, rfl⟩⟩
  have hpq : p = 4 ∧ q = 12 ∨ p = 12 ∧ q = 4 := by omega
  have hne : a ≠ b := hab.ne
  have hw : (offDiagWindow a b p q).IsWindow
      (fun d => if d = a then .inl 0 else if d = b then .inl 2 else .inr d)
      (Sum.elim (![a, a, b, b]) id) := by
    refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, ?_, fun f => ?_⟩
    · by_cases hd : d = a <;> by_cases hd' : d = b <;>
        simp_all [allLo, offDiagWindow]
    · by_cases hd : d = a <;> by_cases hd' : d = b <;> simp_all [allRank, offDiagWindow]
    · by_cases hd : d = a <;> by_cases hd' : d = b <;> simp_all [allVal, offDiagWindow]
    · rintro (i | d) hj
      · fin_cases i <;> simp_all [allLo, offDiagWindow, hne.symm]
      · by_cases hd : d = a <;> by_cases hd' : d = b <;> simp_all [allLo, offDiagWindow]
    · fin_cases f <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [offDiagWindow]
  exact ⟨_, hc.glue (isGood_offDiagWindow hab hpq) hw,
    by rw [form_glue hc (isGood_offDiagWindow hab hpq) hw, form_offDiagWindow hab h]⟩

end Burau.BandConfig
