import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Widths of the letters of a bracketed word

The letters of a word are numbered by `0, 1, …`, and the interval `(i, j)` holds the letters `p`
with `i ≤ p < j`. Let every interval have a length `k i j` between `0` and `1`, such that intervals
of positive length do not cross. Then each letter gets a width `share k i j p` in the interval
`(i, j)`, continuous in `k`: all letters of a word without brackets have the same width, and the
letters of a bracket of length one have together the width of one letter
(`IsBlockSequence.share_eq`).
-/

noncomputable section

namespace ComplementaryLemmas.LoopAInfinity

open Finset

/-- The intervals strictly inside `(i, j)` that hold the letter `p`. -/
def around (i j p : ℕ) : Finset (ℕ × ℕ) :=
  (Icc i j ×ˢ Icc i j).filter fun e => e.1 ≤ p ∧ p < e.2 ∧ e.2 - e.1 < j - i

/-- The conditions on the ends of such an interval. -/
theorem mem_around {i j p : ℕ} {e : ℕ × ℕ} :
    e ∈ around i j p ↔ i ≤ e.1 ∧ e.1 ≤ p ∧ p < e.2 ∧ e.2 ≤ j ∧ e.2 - e.1 < j - i := by
  simp only [around, mem_filter, mem_product, mem_Icc]
  omega

/-- The factor by which the bracket `(i, j)` changes the widths of its letters. -/
def factor (k : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  1 - k i j + k i j / ∑ p ∈ Ico i j, ∏ e ∈ (around i j p).attach, factor k e.1.1 e.1.2
termination_by j - i
decreasing_by exact (mem_around.1 e.2).2.2.2.2

/-- The width of the letter `p` in the interval `(i, j)`. -/
def share (k : ℕ → ℕ → ℝ) (i j p : ℕ) : ℝ :=
  ∏ e ∈ around i j p, factor k e.1 e.2

/-- The width of all letters of the interval `(i, j)` together. -/
def mass (k : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ p ∈ Ico i j, share k i j p

variable {k : ℕ → ℕ → ℝ}

/-- The factor of a bracket in terms of its length and the width of its letters. -/
theorem factor_eq (k : ℕ → ℕ → ℝ) (i j : ℕ) :
    factor k i j = 1 - k i j + k i j / mass k i j := by
  rw [factor]
  simp only [mass, share, prod_attach (around i j _) fun e => factor k e.1 e.2]

/-- The factors are positive. -/
theorem factor_pos (hk : ∀ i j, k i j ∈ Set.Icc 0 1) {i j : ℕ} (h : i < j) : 0 < factor k i j := by
  induction hm : j - i using Nat.strong_induction_on generalizing i j with
  | _ m ih =>
    subst hm
    have hm : 0 < mass k i j := sum_pos (fun p _ => prod_pos fun e he => by
      have := mem_around.1 he
      exact ih _ this.2.2.2.2 (by omega) rfl) (nonempty_Ico.2 h)
    rw [factor_eq]
    rcases (hk i j).2.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (hk i j).1 hm.le)
    · rw [h1]
      simpa using hm

/-- The width of a letter is positive. -/
theorem share_pos (hk : ∀ i j, k i j ∈ Set.Icc 0 1) (i j p : ℕ) : 0 < share k i j p :=
  prod_pos fun e he => factor_pos hk (by have := mem_around.1 he; omega)

/-- The width of an interval is positive. -/
theorem mass_pos (hk : ∀ i j, k i j ∈ Set.Icc 0 1) {i j : ℕ} (h : i < j) : 0 < mass k i j :=
  sum_pos (fun _ _ => share_pos hk _ _ _) (nonempty_Ico.2 h)

/-- The factors are continuous in the lengths. -/
theorem continuous_factor {K : Type*} [TopologicalSpace K] {k : K → ℕ → ℕ → ℝ}
    (hk : ∀ s i j, k s i j ∈ Set.Icc 0 1) (hc : ∀ i j, Continuous fun s => k s i j) {i j : ℕ}
    (h : i < j) : Continuous fun s => factor (k s) i j := by
  induction hm : j - i using Nat.strong_induction_on generalizing i j with
  | _ m ih =>
    subst hm
    simp only [factor_eq]
    refine (continuous_const.sub (hc i j)).add ((hc i j).div ?_ fun s => (mass_pos (hk s) h).ne')
    refine continuous_finsetSum _ fun p _ => continuous_finsetProd _ fun e he => ?_
    have := mem_around.1 he
    exact ih _ this.2.2.2.2 (by omega) rfl

/-- The widths are continuous in the lengths. -/
theorem continuous_share {K : Type*} [TopologicalSpace K] {k : K → ℕ → ℕ → ℝ}
    (hk : ∀ s i j, k s i j ∈ Set.Icc 0 1) (hc : ∀ i j, Continuous fun s => k s i j) (i j p : ℕ) :
    Continuous fun s => share (k s) i j p :=
  continuous_finsetProd _ fun e he => continuous_factor hk hc (by have := mem_around.1 he; omega)

/-- A letter outside the interval has the width one. -/
theorem share_of_le (k : ℕ → ℕ → ℝ) {i j p : ℕ} (h : j ≤ p) : share k i j p = 1 :=
  prod_eq_one fun e he => by
    have := mem_around.1 he
    omega

/-- A single letter has the width one. -/
theorem share_succ (k : ℕ → ℕ → ℝ) (i : ℕ) : share k i (i + 1) i = 1 :=
  prod_eq_one fun e he => by
    have := mem_around.1 he
    omega

/-- The width of a single letter as an interval is one. -/
theorem mass_succ (k : ℕ → ℕ → ℝ) (i : ℕ) : mass k i (i + 1) = 1 := by
  rw [mass, Nat.Ico_succ_singleton, sum_singleton, share_succ]

/-- The factor of a single letter is one. -/
theorem factor_succ (k : ℕ → ℕ → ℝ) (i : ℕ) : factor k i (i + 1) = 1 := by
  rw [factor_eq, mass_succ, div_one, sub_add_cancel]

/-- The blocks `(φ q, φ (q + 1))` of a strictly increasing sequence, for `q < m`, are brackets of
length one or single letters, and every other bracket consists of blocks. -/
structure IsBlockSequence (k : ℕ → ℕ → ℝ) (φ : ℕ → ℕ) (m : ℕ) : Prop where
  strictMono : StrictMono φ
  block (q : ℕ) : q < m → φ (q + 1) = φ q + 1 ∨ k (φ q) (φ (q + 1)) = 1
  exists_eq (e : ℕ × ℕ) : φ 0 ≤ e.1 → e.1 < e.2 → e.2 ≤ φ m → k e.1 e.2 ≠ 0 →
    (∃ q < m, φ q ≤ e.1 ∧ e.2 ≤ φ (q + 1)) ∨ ∃ i j, (φ i, φ j) = e

/-- A sum over an interval of blocks is the sum of the sums over the blocks. -/
theorem sum_Ico_blocks {φ : ℕ → ℕ} (hφ : Monotone φ) (F : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ p ∈ Ico (φ i) (φ j), F p = ∑ q ∈ Ico i j, ∑ p ∈ Ico (φ q) (φ (q + 1)), F p := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [sum_Ico_succ_top h, ← ih, sum_Ico_consecutive _ (hφ h) (hφ j.le_succ)]

namespace IsBlockSequence

variable {φ : ℕ → ℕ} {m : ℕ} (H : IsBlockSequence k φ m) (hk : ∀ i j, k i j ∈ Set.Icc 0 1)
include H hk

/-- A block has the width one. -/
theorem mass_mul_factor {q : ℕ} (hq : q < m) :
    mass k (φ q) (φ (q + 1)) * factor k (φ q) (φ (q + 1)) = 1 := by
  rcases H.block q hq with h | h
  · rw [h, mass_succ, factor_succ, mul_one]
  · rw [factor_eq, h, sub_self, zero_add,
      mul_one_div_cancel (mass_pos hk (H.strictMono q.lt_succ_self)).ne']

/-- The width of a letter in a word of blocks: it is the part of the letter in its block, times the
width of the block as a letter. -/
theorem share_eq {k' : ℕ → ℕ → ℝ}
    (hk' : ∀ i j, i + 2 ≤ j → j ≤ m → j - i < m → k' i j = k (φ i) (φ j)) {i j q p : ℕ}
    (hi : i ≤ q) (hj : q < j) (hij : i + 2 ≤ j) (hm : j ≤ m) (hp : φ q ≤ p) (hp' : p < φ (q + 1)) :
    share k (φ i) (φ j) p =
      share k (φ q) (φ (q + 1)) p * factor k (φ q) (φ (q + 1)) * share k' i j q := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j q p with
  | _ n ih =>
    subst hn
    have hφ := H.strictMono
    have hmass {i' j' : ℕ} (h : j' - i' < j - i) (hij : i' + 2 ≤ j') (hm : j' ≤ m) :
        mass k (φ i') (φ j') = mass k' i' j' := by
      rw [mass, sum_Ico_blocks hφ.monotone _ (by omega), mass]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_Ico] at hq
      rw [sum_congr rfl fun p hp => ih _ h hq.1 hq.2 hij hm (mem_Ico.1 hp).1 (mem_Ico.1 hp).2 rfl,
        ← sum_mul, ← sum_mul]
      exact (congrArg (· * _) (H.mass_mul_factor hk (by omega))).trans (one_mul _)
    have hfactor {e : ℕ × ℕ} (he : e ∈ (around i j q).erase (q, q + 1)) :
        factor k (φ e.1) (φ e.2) = factor k' e.1 e.2 := by
      have h := mem_around.1 (mem_of_mem_erase he)
      have h2 : e.1 + 2 ≤ e.2 := by
        by_contra h'
        exact ne_of_mem_erase he (Prod.ext (by omega) (by omega))
      rw [factor_eq, factor_eq, hmass h.2.2.2.2 h2 (by omega), hk' _ _ h2 (by omega) (by omega)]
    have hle {a b : ℕ} (h : a ≤ b) : φ a ≤ φ b := hφ.monotone h
    let B := insert (φ q, φ (q + 1)) (around (φ q) (φ (q + 1)) p)
    let O := ((around i j q).erase (q, q + 1)).image (Prod.map φ φ)
    have hB {e : ℕ × ℕ} : e ∈ B ↔ φ q ≤ e.1 ∧ e.1 ≤ p ∧ p < e.2 ∧ e.2 ≤ φ (q + 1) := by
      rw [mem_insert, mem_around, Prod.ext_iff]
      dsimp only
      omega
    have hlt {a b : ℕ} : φ a < φ b ↔ a < b := hφ.lt_iff_lt
    have hBO : Disjoint B O := disjoint_left.2 fun e he he' => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he'
      have h := hB.1 he
      have h' := mem_around.1 (mem_of_mem_erase ha)
      have h1 := (hφ.le_iff_le (a := q) (b := a.1)).1 h.1
      have h2 := (hφ.le_iff_le (a := a.2) (b := q + 1)).1 h.2.2.2
      exact ne_of_mem_erase ha (Prod.ext (by omega) (by omega))
    have hsub : B ∪ O ⊆ around (φ i) (φ j) p := union_subset (fun e he => by
      have h := hB.1 he
      have h1 := hle hi
      have h2 := hle (show q + 1 ≤ j from hj)
      have h3 : φ i < φ q ∨ φ (q + 1) < φ j := by rw [hlt, hlt]; omega
      exact mem_around.2 (by omega)) fun e he => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 he
        have h := mem_around.1 (mem_of_mem_erase ha)
        have h1 := hle h.1
        have h2 := hle h.2.1
        have h3 := hle (show q + 1 ≤ a.2 from h.2.2.1)
        have h4 := hle h.2.2.2.1
        have h5 : φ i < φ a.1 ∨ φ a.2 < φ j := by rw [hlt, hlt]; omega
        refine mem_around.2 ?_
        dsimp only [Prod.map]
        omega
    have hone (e : ℕ × ℕ) (he : e ∈ around (φ i) (φ j) p) (he' : e ∉ B ∪ O) :
        factor k e.1 e.2 = 1 := by
      have h := mem_around.1 he
      suffices k e.1 e.2 = 0 by rw [factor_eq, this, zero_div, sub_zero, add_zero]
      by_contra hke
      rcases H.exists_eq e ((hle i.zero_le).trans h.1) (by omega) (h.2.2.2.1.trans (hle hm))
        hke with ⟨r, -, h1, h2⟩ | ⟨a, b, rfl⟩
      · have h3 : r < q + 1 := hlt.1 (by omega)
        have h4 : q < r + 1 := hlt.1 (by omega)
        obtain rfl : r = q := by omega
        exact he' (mem_union_left _ (hB.2 (by omega)))
      · dsimp only at h
        have h1 := (hφ.le_iff_le (a := i) (b := a)).1 h.1
        have h2 : a < q + 1 := hlt.1 (by omega)
        have h3 : q < b := hlt.1 (by omega)
        have h4 := (hφ.le_iff_le (a := b) (b := j)).1 h.2.2.2.1
        have h5 : ¬ (a = i ∧ b = j) := by
          rintro ⟨rfl, rfl⟩
          omega
        by_cases hab : (a, b) = (q, q + 1)
        · rw [Prod.mk_inj] at hab
          obtain ⟨rfl, rfl⟩ := hab
          exact he' (mem_union_left _ (hB.2 (by omega)))
        · exact he' (mem_union_right _ (mem_image.2 ⟨(a, b), mem_erase.2 ⟨hab, mem_around.2
            (by dsimp only; omega)⟩, rfl⟩))
    rw [share, ← prod_subset hsub hone, prod_union hBO, prod_insert fun h => by
      have := mem_around.1 h
      omega, prod_image ((Prod.map_injective.2 ⟨hφ.injective, hφ.injective⟩).injOn),
      mul_comm (factor k _ _)]
    exact congrArg _ ((prod_congr rfl fun e he => hfactor he).trans
      (prod_erase _ (factor_succ k' q)))

end IsBlockSequence

end ComplementaryLemmas.LoopAInfinity
