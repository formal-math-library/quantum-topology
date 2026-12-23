/-
Gluing the cells of a developed rectangle of a nice pair.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDiscCell
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Mathlib.Topology.LocallyFinite

/-!
# Gluing cells over a rectangle

A grid is a developed rectangle of corners, its vertices distinct, possibly folded by the half
turn about its centre, as at a bigon.  Cell maps of its squares fit together to one map of the
rectangle, which is one to one but for this half turn.

## Main results

* `FloerAnalysis.Cells.CurvePair.exists_gridMap`: the map of the rectangle.
-/

noncomputable section

open Set Metric Topology Surface
open scoped Real

namespace FloerAnalysis.Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- Darts at the positions of an `L` by `n` rectangle that develop eastwards and northwards, are
distinct, and agree after a half turn only for opposite positions of a folded rectangle. -/
structure IsGrid (a : ℕ → ℕ → P.Dart) (L n : ℕ) (turn : Prop) : Prop where
  /-- The rectangle has a square. -/
  width_pos : 0 < L
  /-- The rectangle has a square. -/
  height_pos : 0 < n
  /-- The step east. -/
  east : ∀ j < L, ∀ s ≤ n, P.dartMap.east (a j s) = a (j + 1) s
  /-- The step north. -/
  north : ∀ j ≤ L, ∀ s < n, P.dartMap.north (a j s) = a j (s + 1)
  /-- The positions are different. -/
  injective : ∀ j j' s s', j ≤ L → j' ≤ L → s ≤ n → s' ≤ n → a j s = a j' s' → j = j' ∧ s = s'
  /-- Only opposite positions of a folded rectangle agree after a half turn. -/
  of_rot_rot : ∀ j j' s s', j ≤ L → j' ≤ L → s ≤ n → s' ≤ n →
    a j s = P.dartMap.rot (P.dartMap.rot (a j' s')) → turn ∧ j + j' = L ∧ s + s' = n
  /-- Opposite positions of a folded rectangle agree after a half turn. -/
  opposite : turn → ∀ j ≤ L, ∀ s ≤ n, a (L - j) (n - s) = P.dartMap.rot (P.dartMap.rot (a j s))

/-- The centre of the cell `(j, s)` in an `L` by `n` rectangle about the origin with squares of
width two. -/
def cellCentre (L n j s : ℕ) : ℂ := ⟨2 * j + 1 - L, 2 * s + 1 - n⟩

variable {P} {a : ℕ → ℕ → P.Dart} {L n : ℕ} {turn : Prop} (hA : P.IsGrid a L n turn)

include hA

/-- All positions have one colour. -/
theorem IsGrid.colour_eq : ∀ {j s : ℕ}, j ≤ L → s ≤ n →
    P.dartMap.colour (a j s) = P.dartMap.colour (a 0 0)
  | 0, 0, _, _ => rfl
  | j + 1, 0, hj, hs => by
    rw [← hA.east j hj 0 hs, P.dartMap.colour_east]
    exact IsGrid.colour_eq (Nat.le_of_succ_le hj) hs
  | j, s + 1, hj, hs => by
    rw [← hA.north j hj s hs, P.dartMap.colour_north]
    exact IsGrid.colour_eq hj (Nat.le_of_succ_le hs)

/-- The corners of the square at a position. -/
theorem IsGrid.next_eq {j s : ℕ} (hj : j < L) (hs : s < n) :
    P.dartMap.next (a j s) = P.dartMap.rot (a (j + 1) s) ∧
    P.dartMap.next (P.dartMap.next (a j s)) =
      P.dartMap.rot (P.dartMap.rot (a (j + 1) (s + 1))) ∧
    P.dartMap.rot (P.dartMap.rot (a (j + 1) (s + 1))) = P.dartMap.flip (a j (s + 1)) ∧
    P.dartMap.next (P.dartMap.next (P.dartMap.next (a j s))) =
      P.dartMap.rot (P.dartMap.rot (P.dartMap.rot (a j (s + 1)))) ∧
    P.dartMap.rot (P.dartMap.rot (P.dartMap.rot (a j (s + 1)))) =
      P.dartMap.flip (P.dartMap.rot (a j s)) ∧
    P.dartMap.next (P.dartMap.next (P.dartMap.next (P.dartMap.next (a j s)))) = a j s := by
  have h1 : P.dartMap.next (a j s) = P.dartMap.rot (a (j + 1) s) := by
    rw [DartMap.next_eq_rot_east, hA.east j hj s hs.le]
  have h2 : P.dartMap.next (P.dartMap.next (a j s)) =
      P.dartMap.rot (P.dartMap.rot (a (j + 1) (s + 1))) := by
    rw [h1, ← hA.north (j + 1) hj s hs, DartMap.next_apply, DartMap.north_apply]
  have h3 : P.dartMap.rot (P.dartMap.rot (a (j + 1) (s + 1))) = P.dartMap.flip (a j (s + 1)) := by
    rw [← hA.east j hj (s + 1) hs, DartMap.east_apply, P.dartMap.rot_four]
  have h4 : P.dartMap.next (P.dartMap.next (P.dartMap.next (a j s))) =
      P.dartMap.rot (P.dartMap.rot (P.dartMap.rot (a j (s + 1)))) := by
    rw [h2, h3, DartMap.next_apply, P.dartMap.flip_flip]
  have h5 : P.dartMap.rot (P.dartMap.rot (P.dartMap.rot (a j (s + 1)))) =
      P.dartMap.flip (P.dartMap.rot (a j s)) := by
    rw [← hA.north j hj.le s hs, DartMap.north_apply, P.dartMap.rot_four]
  exact ⟨h1, h2, h3, h4, h5, by rw [h4, h5, DartMap.next_apply, P.dartMap.flip_flip,
    P.dartMap.rot_four]⟩

/-- Two positions at one crossing are equal or opposite in a folded rectangle. -/
theorem IsGrid.eq_of_fst_eq {j j' s s' : ℕ} (hj : j ≤ L) (hj' : j' ≤ L) (hs : s ≤ n)
    (hs' : s' ≤ n) (h : (a j s).1 = (a j' s').1) :
    (j = j' ∧ s = s') ∨ (turn ∧ j + j' = L ∧ s + s' = n) := by
  have hc := (hA.colour_eq hj hs).trans (hA.colour_eq hj' hs').symm
  rcases P.atVertex_of_fst_eq h with e | e | e | e
  · exact Or.inl (hA.injective _ _ _ _ hj hj' hs hs' e)
  · rw [e, P.dartMap.colour_rot] at hc; simp at hc
  · exact Or.inr (hA.of_rot_rot _ _ _ _ hj hj' hs hs' e)
  · rw [e, P.dartMap.colour_rot, P.dartMap.colour_rot, P.dartMap.colour_rot] at hc; simp at hc

/-- The corner orbit of the square at a position has two or four members at distinct crossings. -/
theorem IsGrid.orbit {j s : ℕ} (hj : j < L) (hs : s < n) :
    ∃ m, (m = 2 ∨ m = 4) ∧ (∀ k : ℕ, (⇑P.dartMap.next)^[k] (a j s) = a j s ↔ m ∣ k) ∧
      ∀ k < m, ∀ l < m, ((⇑P.dartMap.next)^[k] (a j s)).1 = ((⇑P.dartMap.next)^[l] (a j s)).1 →
        k = l := by
  obtain ⟨h1, h2, -, h3, -, h4⟩ := hA.next_eq hj hs
  set N := (⇑P.dartMap.next)
  have hodd : ∀ k : ℕ, N^[k] (a j s) = a j s → Even k := fun k e => by
    by_contra hk
    have hc : ∀ k, P.dartMap.colour (N^[k] (a j s)) =
        if Even k then P.dartMap.colour (a j s) else !P.dartMap.colour (a j s) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', DartMap.colour_next, ih]
        by_cases hk : Even k <;> simp [Nat.even_add_one, hk]
    have := hc k
    rw [e, if_neg hk] at this
    simp at this
  have hmod : ∀ k : ℕ, N^[k % 4] (a j s) = N^[k] (a j s) := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed (show N^[4] (a j s) = a j s from h4)]
  -- adjacent vertices of a square are different crossings
  have f01 : (a j s).1 ≠ (N (a j s)).1 := fun e => by
    rw [h1] at e
    rcases hA.eq_of_fst_eq hj.le (show j + 1 ≤ L from hj) hs.le hs.le e with ⟨e', -⟩ | ⟨ht, e', e''⟩
    · omega
    · have := hA.opposite ht j hj.le s hs.le
      rw [show L - j = j + 1 by omega, show n - s = s by omega, ← hA.east j hj s hs.le,
        DartMap.east_apply] at this
      exact P.dartMap.flip_ne _ (P.dartMap.rot.injective (P.dartMap.rot.injective this))
  have f03 : (a j s).1 ≠ (N (N (N (a j s)))).1 := fun e => by
    rw [h3] at e
    rcases hA.eq_of_fst_eq hj.le hj.le hs.le (show s + 1 ≤ n from hs) e with ⟨-, e'⟩ | ⟨ht, e', e''⟩
    · omega
    · have := hA.opposite ht j hj.le s hs.le
      rw [show L - j = j by omega, show n - s = s + 1 by omega, ← hA.north j hj.le s hs,
        DartMap.north_apply] at this
      exact P.dartMap.flip_ne _ (P.dartMap.rot.injective this)
  by_cases hb : N (N (a j s)) = a j s
  · refine ⟨2, Or.inl rfl, fun k => ⟨fun e => even_iff_two_dvd.1 (hodd k e), ?_⟩, fun k hk l hl e => ?_⟩
    · rintro ⟨i, rfl⟩
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hb _
    · interval_cases k <;> interval_cases l
      exacts [rfl, absurd e f01, absurd e.symm f01, rfl]
  · refine ⟨4, Or.inr rfl, fun k => ⟨fun e => ?_, ?_⟩, ?_⟩
    · rw [← hmod] at e
      obtain ⟨i, hi⟩ := hodd _ e
      have := Nat.mod_lt k (show 4 > 0 by norm_num)
      by_contra hk
      rw [show k % 4 = 2 by omega] at e
      exact hb e
    · rintro ⟨i, rfl⟩
      rw [Function.iterate_mul]
      exact Function.iterate_fixed h4 _
    · have f02 : (a j s).1 ≠ (N (N (a j s))).1 := fun e => by
        rw [h2] at e
        rcases hA.eq_of_fst_eq hj.le (show j + 1 ≤ L from hj) hs.le (show s + 1 ≤ n from hs) e with
          ⟨e', -⟩ | ⟨ht, e', e''⟩
        · omega
        · refine hb ?_
          have := hA.opposite ht (j + 1) hj (s + 1) hs
          rw [show L - (j + 1) = j by omega, show n - (s + 1) = s by omega] at this
          rw [h2, this]
      have f13 : (N (a j s)).1 ≠ (N (N (N (a j s)))).1 := fun e => by
        rw [h3, h1] at e
        rcases hA.eq_of_fst_eq (show j + 1 ≤ L from hj) hj.le hs.le (show s + 1 ≤ n from hs) e with
          ⟨e', -⟩ | ⟨ht, e', e''⟩
        · omega
        · refine hb ?_
          have := hA.opposite ht (j + 1) hj (s + 1) hs
          rw [show L - (j + 1) = j by omega, show n - (s + 1) = s by omega] at this
          rw [h2, this]
      have f12 : (N (a j s)).1 ≠ (N (N (a j s))).1 := fun e => by
        rw [h2, h1] at e
        rcases hA.eq_of_fst_eq (show j + 1 ≤ L from hj) (show j + 1 ≤ L from hj) hs.le
          (show s + 1 ≤ n from hs) e with ⟨-, e'⟩ | ⟨ht, e', e''⟩
        · omega
        · have := hA.opposite ht (j + 1) hj s hs.le
          rw [show L - (j + 1) = j + 1 by omega, show n - s = s + 1 by omega,
            ← hA.north (j + 1) hj s hs, DartMap.north_apply] at this
          exact P.dartMap.flip_ne _ (P.dartMap.rot.injective this)
      have f23 : (N (N (a j s))).1 ≠ (N (N (N (a j s)))).1 := fun e => by
        rw [h3, h2] at e
        rcases hA.eq_of_fst_eq (show j + 1 ≤ L from hj) hj.le (show s + 1 ≤ n from hs)
          (show s + 1 ≤ n from hs) e with ⟨e', -⟩ | ⟨ht, e', e''⟩
        · omega
        · have := hA.opposite ht j hj.le (s + 1) hs
          rw [show L - j = j + 1 by omega, show n - (s + 1) = s + 1 by omega,
            ← hA.east j hj (s + 1) hs, DartMap.east_apply] at this
          exact P.dartMap.flip_ne _ (P.dartMap.rot.injective (P.dartMap.rot.injective this))
      intro k hk l hl e
      interval_cases k <;> interval_cases l
      exacts [rfl, absurd e f01, absurd e f02, absurd e f03, absurd e.symm f01, rfl, absurd e f12,
        absurd e f13, absurd e.symm f02, absurd e.symm f12, rfl, absurd e f23, absurd e.symm f03,
        absurd e.symm f13, absurd e.symm f23, rfl]

/-- The opposite square of a folded rectangle is the square seen from the opposite corner. -/
theorem IsGrid.opposite_square (ht : turn) {j s : ℕ} (hj : j < L) (hs : s < n) :
    a (L - 1 - j) (n - 1 - s) = P.dartMap.next (P.dartMap.next (a j s)) := by
  rw [(hA.next_eq hj hs).2.1, ← hA.opposite ht (j + 1) hj (s + 1) hs,
    show L - (j + 1) = L - 1 - j by omega, show n - (s + 1) = n - 1 - s by omega]

/-- Cell maps of a folded rectangle can be chosen to respect the fold. -/
theorem IsGrid.exists_cellMaps (hQ : ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q) :
    ∃ Q : ℕ → ℕ → ℂ → S, (∀ j < L, ∀ s < n, P.IsCellMap (a j s) (Q j s)) ∧
      (turn → ∀ j < L, ∀ s < n, ∀ v ∈ box 1 1, Q (L - 1 - j) (n - 1 - s) v = Q j s (-v)) := by
  classical
  have : Nonempty S := ⟨(a 0 0).1⟩
  choose! Q₀ hQ₀ using hQ
  set keep : ℕ → ℕ → Prop := fun j s => turn → 2 * (s * L + j) + 1 ≤ n * L
  set Q : ℕ → ℕ → ℂ → S := fun j s =>
    if keep j s then Q₀ j s else fun v => Q₀ (L - 1 - j) (n - 1 - s) (-v)
  have hidx : ∀ j < L, ∀ s < n,
      (n - 1 - s) * L + (L - 1 - j) + (s * L + j) + 1 = n * L := fun j hj s hs => by
    obtain ⟨r, rfl⟩ : ∃ r, n = s + 1 + r := ⟨n - 1 - s, by omega⟩
    rw [show s + 1 + r - 1 - s = r by omega, Nat.add_mul, Nat.add_mul, one_mul]
    omega
  refine ⟨Q, fun j hj s hs => ?_, fun ht j hj s hs v hv => ?_⟩
  · by_cases hk : keep j s
    · rw [show Q j s = Q₀ j s from if_pos hk]; exact hQ₀ j hj s hs
    · have ht : turn := by_contra fun h => hk fun h' => absurd h' h
      rw [show Q j s = _ from if_neg hk]
      have h := (hQ₀ (L - 1 - j) (by omega) (n - 1 - s) (by omega)).opposite
      rwa [hA.opposite_square ht hj hs,
        show P.dartMap.next (P.dartMap.next (P.dartMap.next (P.dartMap.next (a j s)))) = a j s from
          (hA.next_eq hj hs).2.2.2.2.2] at h
  · have hjj : L - 1 - (L - 1 - j) = j := by omega
    have hss : n - 1 - (n - 1 - s) = s := by omega
    have h1 := hidx j hj s hs
    by_cases hk : keep j s
    · by_cases hk' : keep (L - 1 - j) (n - 1 - s)
      · have e1 := hk ht
        have e2 := hk' ht
        have hmid : s * L + j = (n - 1 - s) * L + (L - 1 - j) := by omega
        have ej : j = L - 1 - j := by
          have := congrArg (· % L) hmid
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hj,
            Nat.mod_eq_of_lt (show L - 1 - j < L by omega)] using this
        have es : s = n - 1 - s :=
          Nat.eq_of_mul_eq_mul_right hA.width_pos (by omega : s * L = (n - 1 - s) * L)
        have hb : P.dartMap.next (P.dartMap.next (a j s)) = a j s := by
          rw [← hA.opposite_square ht hj hs, ← ej, ← es]
        rw [← ej, ← es, show Q j s = Q₀ j s from if_pos hk, (hQ₀ j hj s hs).apply_neg hb v hv]
      · rw [show Q (L - 1 - j) (n - 1 - s) = _ from if_neg hk', show Q j s = Q₀ j s from if_pos hk,
          hjj, hss]
    · rw [show Q j s = _ from if_neg hk]
      have hk' : keep (L - 1 - j) (n - 1 - s) := fun _ => by
        have : ¬ 2 * (s * L + j) + 1 ≤ n * L := fun h => hk fun _ => h
        omega
      rw [show Q (L - 1 - j) (n - 1 - s) = Q₀ _ _ from if_pos hk']
      simp only [neg_neg]

omit hA in
/-- Every point of the rectangle lies in a cell. -/
theorem exists_cell (hL : 0 < L) (hn : 0 < n) {z : ℂ} (hz : z ∈ box L n) :
    ∃ j < L, ∃ s < n, z - cellCentre L n j s ∈ box 1 1 := by
  have key : ∀ (M : ℕ) (x : ℝ), 0 < M → |x| ≤ M → ∃ j < M, |x - (2 * j + 1 - M)| ≤ 1 := by
    intro M x hM hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    have h0 : 0 ≤ (x + M) / 2 := by linarith
    by_cases hlt : ⌊(x + M) / 2⌋₊ < M
    · refine ⟨_, hlt, abs_le.2 ⟨?_, ?_⟩⟩
      · linarith [Nat.floor_le h0]
      · linarith [Nat.lt_floor_add_one ((x + M) / 2)]
    · have h3 : (M : ℝ) ≤ (x + M) / 2 :=
        le_trans (by exact_mod_cast not_lt.1 hlt) (Nat.floor_le h0)
      refine ⟨M - 1, by omega, ?_⟩
      rw [Nat.cast_sub (show 1 ≤ M by omega), abs_le]
      push_cast
      constructor <;> linarith
  obtain ⟨j, hj, h1⟩ := key L z.re hL (mem_box.1 hz).1
  obtain ⟨s, hs, h2⟩ := key n z.im hn (mem_box.1 hz).2
  exact ⟨j, hj, s, hs, mem_box.2 ⟨by simpa [cellCentre] using h1, by simpa [cellCentre] using h2⟩⟩

omit hA in
/-- A cell lies in the rectangle. -/
theorem mem_box_of_cell {j s : ℕ} (hj : j < L) (hs : s < n) {z : ℂ}
    (hz : z - cellCentre L n j s ∈ box 1 1) : z ∈ box L n := by
  simp only [mem_box, cellCentre, Complex.sub_re, Complex.sub_im, abs_le] at hz ⊢
  have h1 : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  have h2 : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs
  have := Nat.cast_nonneg (α := ℝ) j
  have := Nat.cast_nonneg (α := ℝ) s
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- Cells with a common point give it one value. -/
theorem IsGrid.cellMap_agree {Q : ℕ → ℕ → ℂ → S}
    (hQ : ∀ j < L, ∀ s < n, P.IsCellMap (a j s) (Q j s)) {z : ℂ} {j j' s s' : ℕ}
    (hj : j < L) (hj' : j' < L) (hs : s < n) (hs' : s' < n)
    (hz : z - cellCentre L n j s ∈ box 1 1) (hz' : z - cellCentre L n j' s' ∈ box 1 1) :
    Q j s (z - cellCentre L n j s) = Q j' s' (z - cellCentre L n j' s') := by
  have hor : ∀ j s, j + 1 < L → s < n → z - cellCentre L n j s ∈ box 1 1 →
      z - cellCentre L n (j + 1) s ∈ box 1 1 →
      Q j s (z - cellCentre L n j s) = Q (j + 1) s (z - cellCentre L n (j + 1) s) := by
    intro j s hj hs hz hz'
    simp only [mem_box, cellCentre, Complex.sub_re, Complex.sub_im, abs_le] at hz hz'
    push_cast at hz'
    set y := z.im - (2 * s + 1 - n)
    have hy : y ∈ Icc (-1 : ℝ) 1 := hz.2
    have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hre : z.re = 2 * j + 2 - L := by linarith [hz.1.2, hz'.1.1]
    have e1 : z - cellCentre L n j s = squareSide 1 y := by
      rw [(squareSide_eq y).2.1]; exact Complex.ext (by simp [cellCentre, hre]; ring) rfl
    have e2 : z - cellCentre L n (j + 1) s = squareSide 3 (-y) := by
      rw [(squareSide_eq _).2.2.2, neg_neg]
      exact Complex.ext (by simp [cellCentre, hre]; ring) rfl
    obtain ⟨n1, -, -, -, -, -⟩ := hA.next_eq (j := j) (by omega) hs
    obtain ⟨-, -, -, n3, n3', -⟩ := hA.next_eq hj hs
    rw [e1, e2, (hQ j (by omega) s hs).apply_squareSide 1 y hy,
      (hQ (j + 1) hj s hs).apply_squareSide 3 _ hy', sideTime_neg]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [n1, n3, n3', P.dartMap_flip, P.edgePath_flipDart, sub_sub_cancel]
  have ver : ∀ j s, j < L → s + 1 < n → z - cellCentre L n j s ∈ box 1 1 →
      z - cellCentre L n j (s + 1) ∈ box 1 1 →
      Q j s (z - cellCentre L n j s) = Q j (s + 1) (z - cellCentre L n j (s + 1)) := by
    intro j s hj hs hz hz'
    simp only [mem_box, cellCentre, Complex.sub_re, Complex.sub_im, abs_le] at hz hz'
    push_cast at hz'
    set y := z.re - (2 * j + 1 - L)
    have hy : y ∈ Icc (-1 : ℝ) 1 := hz.1
    have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have him : z.im = 2 * s + 2 - n := by linarith [hz.2.2, hz'.2.1]
    have e1 : z - cellCentre L n j s = squareSide 2 (-y) := by
      rw [(squareSide_eq _).2.2.1, neg_neg]
      exact Complex.ext rfl (by simp [cellCentre, him]; ring)
    have e2 : z - cellCentre L n j (s + 1) = squareSide 0 y := by
      rw [(squareSide_eq y).1]; exact Complex.ext rfl (by simp [cellCentre, him]; ring)
    obtain ⟨-, n2, n2', -, -, -⟩ := hA.next_eq hj (s := s) (by omega)
    rw [e1, e2, (hQ j hj s (by omega)).apply_squareSide 2 _ hy',
      (hQ j hj (s + 1) hs).apply_squareSide 0 y hy, sideTime_neg]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [n2, n2', P.dartMap_flip, P.edgePath_flipDart, sub_sub_cancel]
  simp only [mem_box, cellCentre, Complex.sub_re, Complex.sub_im, abs_le] at hz hz'
  have hzm : z - cellCentre L n j' s ∈ box 1 1 :=
    mem_box.2 ⟨by simpa [cellCentre, abs_le] using hz'.1, by simpa [cellCentre, abs_le] using hz.2⟩
  have hjj : j' ≤ j + 1 ∧ j ≤ j' + 1 := by
    constructor
    · exact_mod_cast (show (j' : ℝ) ≤ j + 1 by linarith [hz.1.2, hz'.1.1])
    · exact_mod_cast (show (j : ℝ) ≤ j' + 1 by linarith [hz.1.1, hz'.1.2])
  have hss : s' ≤ s + 1 ∧ s ≤ s' + 1 := by
    constructor
    · exact_mod_cast (show (s' : ℝ) ≤ s + 1 by linarith [hz.2.2, hz'.2.1])
    · exact_mod_cast (show (s : ℝ) ≤ s' + 1 by linarith [hz.2.1, hz'.2.2])
  have hz1 : z - cellCentre L n j s ∈ box 1 1 :=
    mem_box.2 ⟨by simpa [cellCentre, abs_le] using hz.1, by simpa [cellCentre, abs_le] using hz.2⟩
  have hz2 : z - cellCentre L n j' s' ∈ box 1 1 :=
    mem_box.2 ⟨by simpa [cellCentre, abs_le] using hz'.1, by simpa [cellCentre, abs_le] using hz'.2⟩
  refine Eq.trans (b := Q j' s (z - cellCentre L n j' s)) ?_ ?_
  · obtain rfl | rfl | rfl : j' = j ∨ j' = j + 1 ∨ j = j' + 1 := by omega
    exacts [rfl, hor j s hj' hs hz1 hzm, (hor j' s hj hs hzm hz1).symm]
  · obtain rfl | rfl | rfl : s' = s ∨ s' = s + 1 ∨ s = s' + 1 := by omega
    exacts [rfl, ver j' s hj' hs' hzm hz2, (ver j' s' hj' hs hz2 hzm).symm]

/-- The kinds of a point of the rectangle: inside a cell, inside a horizontal or a vertical edge,
or a vertex. -/
theorem IsGrid.point_cases {Q : ℕ → ℕ → ℂ → S}
    (hQ : ∀ j < L, ∀ s < n, P.IsCellMap (a j s) (Q j s)) {j s : ℕ} (hj : j < L) (hs : s < n)
    {z : ℂ} (hz : z - cellCentre L n j s ∈ box 1 1) :
    z - cellCentre L n j s ∈ interior (box 1 1) ∨
    (∃ j' < L, ∃ s' ≤ n, ∃ y ∈ Ioo (-1 : ℝ) 1, z = ⟨2 * j' + 1 - L + y, 2 * s' - n⟩ ∧
      Q j s (z - cellCentre L n j s) = P.edgePath (a j' s') (sideTime y)) ∨
    (∃ j' ≤ L, ∃ s' < n, ∃ y ∈ Ioo (-1 : ℝ) 1, z = ⟨2 * j' - L, 2 * s' + 1 - n + y⟩ ∧
      Q j s (z - cellCentre L n j s) = P.edgePath (P.dartMap.rot (a j' s')) (sideTime y)) ∨
    ∃ j' ≤ L, ∃ s' ≤ n, z = ⟨2 * j' - L, 2 * s' - n⟩ ∧
      Q j s (z - cellCentre L n j s) = ((a j' s').1 : S) := by
  by_cases hi : z - cellCentre L n j s ∈ interior (box 1 1)
  · exact Or.inl hi
  right
  obtain ⟨n1, n2, n2', n3, n3', n4⟩ := hA.next_eq hj hs
  obtain ⟨k, hk, y, hy, hky⟩ := exists_squareSide_eq
    (show z - cellCentre L n j s ∈ frontier (box 1 1) by
      rw [frontier, isCompact_box.isClosed.closure_eq]; exact ⟨hz, hi⟩)
  have hzz : z = cellCentre L n j s + squareSide k y := by rw [hky]; ring
  have hval := (hQ j hj s hs).apply_squareSide k y hy
  rw [hky] at hval
  obtain ⟨q0, q1, q2, q3⟩ := squareSide_eq y
  rcases eq_or_lt_of_le hy.1 with rfl | hy1
  · right; right
    simp only [sideTime_neg_one, P.edgePath_zero] at hval
    interval_cases k <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hval
    · exact ⟨j, hj.le, s, hs.le, hzz.trans (by
        rw [q0]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)), hval⟩
    · exact ⟨j + 1, hj, s, hs.le, hzz.trans (by
        rw [q1]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n1]; rfl⟩
    · exact ⟨j + 1, hj, s + 1, hs, hzz.trans (by
        rw [q2]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n2]; rfl⟩
    · exact ⟨j, hj.le, s + 1, hs, hzz.trans (by
        rw [q3]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n3]; rfl⟩
  rcases eq_or_lt_of_le hy.2 with rfl | hy2
  · right; right
    simp only [sideTime_one, edgePath_one_eq_next, P.edgePath_zero] at hval
    interval_cases k <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hval
    · exact ⟨j + 1, hj, s, hs.le, hzz.trans (by
        rw [q0]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n1]; rfl⟩
    · exact ⟨j + 1, hj, s + 1, hs, hzz.trans (by
        rw [q1]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n2]; rfl⟩
    · exact ⟨j, hj.le, s + 1, hs, hzz.trans (by
        rw [q2]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n3]; rfl⟩
    · exact ⟨j, hj.le, s, hs.le, hzz.trans (by
        rw [q3]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre]; ring)),
        by rw [hval, n4]⟩
  have hneg : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  interval_cases k <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hval
  · exact Or.inl ⟨j, hj, s, hs.le, y, ⟨hy1, hy2⟩, hzz.trans (by
      rw [q0]; exact Complex.ext (by simp [cellCentre]) (by simp [cellCentre]; ring)), hval⟩
  · exact Or.inr (Or.inl ⟨j + 1, hj, s, hs, y, ⟨hy1, hy2⟩, hzz.trans (by
      rw [q1]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre])),
      by rw [hval, n1]⟩)
  · refine Or.inl ⟨j, hj, s + 1, hs, -y, hneg, hzz.trans (by
      rw [q2]; exact Complex.ext (by simp [cellCentre]) (by simp [cellCentre]; ring)), ?_⟩
    rw [hval, n2, n2', P.dartMap_flip, P.edgePath_flipDart, sideTime_neg]
  · refine Or.inr (Or.inl ⟨j, hj.le, s, hs, -y, hneg, hzz.trans (by
      rw [q3]; exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre])), ?_⟩)
    rw [hval, n3, n3', P.dartMap_flip, P.edgePath_flipDart, sideTime_neg]

/-- **The map of the rectangle**: cell maps of the squares of a grid in a nice pair glue to a map
of the rectangle onto the union of the closed regions, one to one but for the fold, with the
edges along the lines. -/
theorem IsGrid.exists_gridMap [CompactSpace S]
    (hdisc : ∀ j < L, ∀ s < n, Nonempty (P.cornerRegion (a j s) ≃ₜ ball (0 : ℂ) 1))
    (hQ : ∀ j < L, ∀ s < n, ∃ Q, P.IsCellMap (a j s) Q) :
    ∃ G : ℂ → S, ContinuousOn G (box L n) ∧
      G '' box L n = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) ∧
      (turn → ∀ z ∈ box L n, G (-z) = G z) ∧
      (∀ z ∈ box L n, ∀ w ∈ box L n, G z = G w → w = z ∨ (turn ∧ w = -z)) ∧
      (∀ j < L, ∀ s ≤ n, ∀ y ∈ Icc (-1 : ℝ) 1,
        G ⟨2 * j + 1 - L + y, 2 * s - n⟩ = P.edgePath (a j s) (sideTime y)) ∧
      (∀ j ≤ L, ∀ s < n, ∀ y ∈ Icc (-1 : ℝ) 1,
        G ⟨2 * j - L, 2 * s + 1 - n + y⟩ = P.edgePath (P.dartMap.rot (a j s)) (sideTime y)) := by
  classical
  obtain ⟨Q, hQ, hsym⟩ := hA.exists_cellMaps hQ
  set G : ℂ → S := fun z =>
    if h : ∃ j < L, ∃ s < n, z - cellCentre L n j s ∈ box 1 1 then
      Q h.choose h.choose_spec.2.choose
        (z - cellCentre L n h.choose h.choose_spec.2.choose)
    else ((a 0 0).1 : S)
  have hG : ∀ j < L, ∀ s < n, ∀ z, z - cellCentre L n j s ∈ box 1 1 →
      G z = Q j s (z - cellCentre L n j s) := fun j hj s hs z hz => by
    have h : ∃ j < L, ∃ s < n, z - cellCentre L n j s ∈ box 1 1 := ⟨j, hj, s, hs, hz⟩
    simp only [G, dif_pos h]
    exact hA.cellMap_agree hQ h.choose_spec.1 hj h.choose_spec.2.choose_spec.1 hs
      h.choose_spec.2.choose_spec.2 hz
  have hval : ∀ z ∈ box (L : ℝ) n, ∃ j < L, ∃ s < n, z - cellCentre L n j s ∈ box 1 1 ∧
      G z = Q j s (z - cellCentre L n j s) := fun z hz => by
    obtain ⟨j, hj, s, hs, h⟩ := exists_cell hA.width_pos hA.height_pos hz
    exact ⟨j, hj, s, hs, h, hG j hj s hs z h⟩
  have hcover : box (L : ℝ) n =
      ⋃ p : Fin L × Fin n, (· - cellCentre L n p.1 p.2) ⁻¹' box 1 1 := by
    ext z
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun hz => ?_, fun ⟨p, hp⟩ => mem_box_of_cell p.1.2 p.2.2 hp⟩
    obtain ⟨j, hj, s, hs, h⟩ := exists_cell hA.width_pos hA.height_pos hz
    exact ⟨(⟨j, hj⟩, ⟨s, hs⟩), h⟩
  have hcont : ContinuousOn G (box L n) := by
    rw [hcover]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun p => isCompact_box.isClosed.preimage (continuous_sub_right _)) fun p => ?_
    exact ((hQ _ p.1.2 _ p.2.2).continuousOn.comp (continuous_sub_right _).continuousOn
      fun z hz => hz).congr fun z hz => hG _ p.1.2 _ p.2.2 z hz
  have hsymG : turn → ∀ z ∈ box (L : ℝ) n, G (-z) = G z := fun ht z hz => by
    obtain ⟨j, hj, s, hs, h, e⟩ := hval z hz
    have hc : -z - cellCentre L n (L - 1 - j) (n - 1 - s) = -(z - cellCentre L n j s) := by
      apply Complex.ext <;>
        simp [cellCentre, Nat.cast_sub (show j ≤ L - 1 by omega),
          Nat.cast_sub (show s ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ L from hA.width_pos),
          Nat.cast_sub (show 1 ≤ n from hA.height_pos)] <;> ring
    rw [hG (L - 1 - j) (by omega) (n - 1 - s) (by omega) (-z) (by rw [hc]; exact neg_mem_box h), hc, e,
      hsym ht j hj s hs _ (neg_mem_box h), neg_neg]
  have himg : G '' box L n = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨j, hj, s, hs, h, e⟩ := hval z hz
      rw [e]
      refine closure_mono ?_ ((hQ j hj s hs).image_box ▸ mem_image_of_mem (Q j s) h)
      intro q hq
      exact mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨s, hs, hq⟩⟩
    · refine closure_minimal ?_ (isCompact_box.image_of_continuousOn hcont).isClosed
      intro q hq
      simp only [mem_iUnion] at hq
      obtain ⟨j, hj, s, hs, hq⟩ := hq
      rw [← (hQ j hj s hs).image_interior] at hq
      obtain ⟨v, hv, rfl⟩ := hq
      have hzv : cellCentre L n j s + v - cellCentre L n j s = v := add_sub_cancel_left _ _
      exact ⟨cellCentre L n j s + v,
        mem_box_of_cell hj hs (hzv.symm ▸ interior_subset hv),
        by rw [hG j hj s hs _ (hzv.symm ▸ interior_subset hv), hzv]⟩
  have hoff : ∀ j < L, ∀ s < n, ∀ v ∈ interior (box (1 : ℝ) 1), Q j s v ∈ P.off :=
    fun j hj s hs v hv => connectedComponentIn_subset _ _
      ((hQ j hj s hs).image_interior ▸ mem_image_of_mem _ hv)
  have hcr : ∀ e : P.Dart, (e.1 : S) ∉ P.off := fun e h => ((P.mem_off_iff).1 h false) e.1.2.1
  have hed : ∀ (e : P.Dart) (t : ℝ), P.edgePath e t ∉ P.off := fun e t h =>
    ((P.mem_off_iff).1 h _) (P.edgePath_mem_union e t)
  have hncr : ∀ (e : P.Dart) (f : P.Dart), ∀ y ∈ Ioo (-1 : ℝ) 1,
      P.edgePath e (sideTime y) ≠ (f.1 : S) := fun e f y hy h =>
    P.edgePath_not_mem_crossings e (sideTime_mem_Ioo hy) (h ▸ f.1.2)
  have hcol : ∀ j s j' s', j ≤ L → s ≤ n → j' ≤ L → s' ≤ n → ∀ t t' : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      t' ∈ Ioo (0 : ℝ) 1 → P.edgePath (a j s) t ≠ P.edgePath (P.dartMap.rot (a j' s')) t' := by
    intro j s j' s' hj hs hj' hs' t t' ht ht' h
    have e := (hA.colour_eq hj hs).trans (hA.colour_eq hj' hs').symm
    rcases P.eq_or_eq_flipDart_of_edgePath_eq ht ht' h with ⟨h', -⟩ | ⟨h', -⟩
    · have := congrArg P.dartMap.colour h'
      rw [P.dartMap.colour_rot, e] at this
      simp at this
    · have := congrArg P.dartMap.colour (h'.trans (P.dartMap_flip _).symm)
      rw [P.dartMap.colour_rot, P.dartMap.colour_flip, e] at this
      simp at this
  refine ⟨G, hcont, himg, hsymG, ?_, fun j hj s hs y hy => ?_, fun j hj s hs y hy => ?_⟩
  · intro z hz w hw hzw
    obtain ⟨j, hj, s, hs, hzc, ez⟩ := hval z hz
    obtain ⟨j', hj', s', hs', hwc, ew⟩ := hval w hw
    rw [ez, ew] at hzw
    have pz := hA.point_cases hQ hj hs hzc
    have pw := hA.point_cases hQ hj' hs' hwc
    rcases pz with hi | ⟨k, hk, r, hr, y, hy, hze, hve⟩ | ⟨k, hk, r, hr, y, hy, hze, hve⟩ |
      ⟨k, hk, r, hr, hze, hve⟩ <;>
    rcases pw with hi' | ⟨k', hk', r', hr', y', hy', hwe, hwv⟩ |
      ⟨k', hk', r', hr', y', hy', hwe, hwv⟩ | ⟨k', hk', r', hr', hwe, hwv⟩
    · -- two points inside cells
      have hreg : P.cornerRegion (a j' s') = P.cornerRegion (a j s) := by
        have h1 : Q j s (z - cellCentre L n j s) ∈ P.cornerRegion (a j s) :=
          (hQ j hj s hs).image_interior ▸ mem_image_of_mem _ hi
        have h2 : Q j' s' (w - cellCentre L n j' s') ∈ P.cornerRegion (a j' s') :=
          (hQ j' hj' s' hs').image_interior ▸ mem_image_of_mem _ hi'
        rw [← hzw] at h2
        exact (connectedComponentIn_eq h2).trans (connectedComponentIn_eq h1).symm
      have hsame := P.sameCycle_of_isDisc (x := P.cornerPoint (a j s)) (hdisc j hj s hs)
        (e := a j s) (e' := a j' s') rfl hreg
      obtain ⟨i, hi4⟩ := hsame.exists_pow_eq'
      replace hi4 := hi4.2
      rw [Equiv.Perm.coe_pow] at hi4
      obtain ⟨n1, n2, -, n3, -, n4⟩ := hA.next_eq hj hs
      rw [← Nat.mod_add_div i 4, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed (show (⇑P.dartMap.next)^[4] (a j s) = a j s from n4)] at hi4
      have hc := (hA.colour_eq hj'.le hs'.le).trans (hA.colour_eq hj.le hs.le).symm
      have hcell : ∀ u ∈ interior (box (1 : ℝ) 1), ∀ u' ∈ interior (box (1 : ℝ) 1),
          Q j s u = Q j s u' → cellCentre L n j s + u' = cellCentre L n j s + u ∨
            (turn ∧ cellCentre L n j s + u' = -(cellCentre L n j s + u)) := by
        intro u hu u' hu' he
        rcases (hQ j hj s hs).fibre u hu u' hu' he with e | ⟨hb, e⟩
        · exact Or.inl (by rw [e])
        · rw [n2] at hb
          obtain ⟨ht, e1, e2⟩ := hA.of_rot_rot j (j + 1) s (s + 1) hj.le hj hs.le hs hb.symm
          have hc0 : cellCentre L n j s = 0 := by
            apply Complex.ext <;> simp [cellCentre, ← e1, ← e2] <;> ring
          exact Or.inr ⟨ht, by rw [e, hc0]; simp⟩
      have := Nat.mod_lt i (show 4 > 0 by norm_num)
      interval_cases i % 4 <;>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hi4
      · obtain ⟨rfl, rfl⟩ := hA.injective _ _ _ _ hj.le hj'.le hs.le hs'.le hi4
        simpa using hcell _ hi _ hi' hzw
      · rw [← hi4, DartMap.colour_next] at hc; simp at hc
      · rw [n2] at hi4
        obtain ⟨ht, e1, e2⟩ :=
          hA.of_rot_rot j' (j + 1) s' (s + 1) hj'.le hj hs'.le hs hi4.symm
        obtain rfl : j' = L - 1 - j := by omega
        obtain rfl : s' = n - 1 - s := by omega
        rw [hsym ht j hj s hs _ hwc] at hzw
        have hcc : cellCentre L n (L - 1 - j) (n - 1 - s) = -cellCentre L n j s := by
          apply Complex.ext <;>
            simp [cellCentre, Nat.cast_sub (show j ≤ L - 1 by omega),
              Nat.cast_sub (show s ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ L from hA.width_pos),
              Nat.cast_sub (show 1 ≤ n from hA.height_pos)] <;> ring
        rw [hcc] at hzw hi'
        rcases hcell _ hi (-(w - -cellCentre L n j s))
            (by rw [mem_interior_box] at hi' ⊢; simpa only [Complex.neg_re, Complex.neg_im, abs_neg] using hi')
            hzw with e | ⟨-, e⟩
        · exact Or.inr ⟨ht, by linear_combination -e⟩
        · exact Or.inl (by linear_combination -e)
      · rw [← hi4, DartMap.colour_next, DartMap.colour_next, DartMap.colour_next] at hc
        simp at hc
    · exact absurd (hzw ▸ hoff j hj s hs _ hi) (by rw [hwv]; exact hed _ _)
    · exact absurd (hzw ▸ hoff j hj s hs _ hi) (by rw [hwv]; exact hed _ _)
    · exact absurd (hzw ▸ hoff j hj s hs _ hi) (by rw [hwv]; exact hcr _)
    · exact absurd (hzw ▸ hoff j' hj' s' hs' _ hi') (by rw [hve]; exact hed _ _)
    · -- two horizontal edges
      rw [hve, hwv] at hzw
      rcases P.eq_or_eq_flipDart_of_edgePath_eq (sideTime_mem_Ioo hy) (sideTime_mem_Ioo hy') hzw
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := hA.injective _ _ _ _ hk'.le hk.le hr' hr h1
        rw [hze, hwe, strictMono_sideTime.injective h2]
        exact Or.inl rfl
      · rw [← P.dartMap_flip, show P.dartMap.flip (a k r) =
            P.dartMap.rot (P.dartMap.rot (P.dartMap.east (a k r))) by
          rw [DartMap.east_apply, P.dartMap.rot_four], hA.east k hk r hr] at h1
        obtain ⟨ht, e1, e2⟩ := hA.of_rot_rot k' (k + 1) r' r hk'.le hk hr' hr h1
        have hyy : y' = -y := strictMono_sideTime.injective (by rw [h2, sideTime_neg])
        refine Or.inr ⟨ht, ?_⟩
        rw [hze, hwe, hyy]
        have c1 : (k' : ℝ) + k + 1 = L := by exact_mod_cast e1
        have c2 : (r' : ℝ) + r = n := by exact_mod_cast e2
        apply Complex.ext <;> simp <;> linarith
    · rw [hve, hwv] at hzw
      exact absurd hzw (hcol _ _ _ _ hk.le hr hk' hr'.le _ _ (sideTime_mem_Ioo hy)
        (sideTime_mem_Ioo hy'))
    · rw [hve, hwv] at hzw; exact absurd hzw (hncr _ _ y hy)
    · exact absurd (hzw ▸ hoff j' hj' s' hs' _ hi') (by rw [hve]; exact hed _ _)
    · rw [hve, hwv] at hzw
      exact absurd hzw.symm (hcol _ _ _ _ hk'.le hr' hk hr.le _ _ (sideTime_mem_Ioo hy')
        (sideTime_mem_Ioo hy))
    · -- two vertical edges
      rw [hve, hwv] at hzw
      rcases P.eq_or_eq_flipDart_of_edgePath_eq (sideTime_mem_Ioo hy) (sideTime_mem_Ioo hy') hzw
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ :=
          hA.injective _ _ _ _ hk' hk hr'.le hr.le (P.dartMap.rot.injective h1)
        rw [hze, hwe, strictMono_sideTime.injective h2]
        exact Or.inl rfl
      · have h3 : a k (r + 1) = P.dartMap.rot (P.dartMap.rot (a k' r')) := by
          rw [← hA.north k hk r hr, DartMap.north_apply, h1, P.dartMap_flip]
        obtain ⟨ht, e1, e2⟩ := hA.of_rot_rot k k' (r + 1) r' hk hk' hr hr'.le h3
        have hyy : y' = -y := strictMono_sideTime.injective (by rw [h2, sideTime_neg])
        refine Or.inr ⟨ht, ?_⟩
        rw [hze, hwe, hyy]
        have c1 : (k : ℝ) + k' = L := by exact_mod_cast e1
        have c2 : (r : ℝ) + 1 + r' = n := by exact_mod_cast e2
        apply Complex.ext <;> simp <;> linarith
    · rw [hve, hwv] at hzw; exact absurd hzw (hncr _ _ y hy)
    · exact absurd (hzw ▸ hoff j' hj' s' hs' _ hi') (by rw [hve]; exact hcr _)
    · rw [hve, hwv] at hzw; exact absurd hzw.symm (hncr _ _ y' hy')
    · rw [hve, hwv] at hzw; exact absurd hzw.symm (hncr _ _ y' hy')
    · -- two vertices
      rw [hve, hwv] at hzw
      rcases hA.eq_of_fst_eq hk hk' hr hr' (Subtype.ext hzw) with ⟨rfl, rfl⟩ | ⟨ht, e1, e2⟩
      · exact Or.inl (hwe.trans hze.symm)
      · refine Or.inr ⟨ht, ?_⟩
        rw [hze, hwe]
        have c1 : (k : ℝ) + k' = L := by exact_mod_cast e1
        have c2 : (r : ℝ) + r' = n := by exact_mod_cast e2
        apply Complex.ext <;> simp <;> linarith
  · rcases Nat.lt_or_ge s n with hs' | hs'
    · have e : (⟨2 * j + 1 - L + y, 2 * s - n⟩ : ℂ) - cellCentre L n j s = squareSide 0 y := by
        rw [(squareSide_eq y).1]
        exact Complex.ext (by simp [cellCentre]) (by simp [cellCentre])
      rw [hG j hj s hs' _ (e ▸ (isCompact_box.isClosed.frontier_subset
        (squareSide_mem_frontier 0 hy))), e, (hQ j hj s hs').apply_squareSide 0 y hy]
      rfl
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by have := hA.height_pos; omega⟩
      have e : (⟨2 * j + 1 - L + y, 2 * ((m + 1 : ℕ) : ℝ) - n⟩ : ℂ) -
          cellCentre L n j m = squareSide 2 (-y) := by
        rw [(squareSide_eq _).2.2.1, neg_neg]
        exact Complex.ext (by simp [cellCentre]) (by simp [cellCentre]; ring)
      have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      obtain ⟨-, n2, n2', -, -, -⟩ := hA.next_eq hj (s := m) (by omega)
      rw [hG j hj m (by omega) _ (e ▸ (isCompact_box.isClosed.frontier_subset
        (squareSide_mem_frontier 2 hy'))), e, (hQ j hj m (by omega)).apply_squareSide 2 _ hy']
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [n2, n2', P.dartMap_flip, P.edgePath_flipDart, sideTime_neg, sub_sub_cancel]
  · rcases Nat.lt_or_ge j L with hj' | hj'
    · have e : (⟨2 * j - L, 2 * s + 1 - n + y⟩ : ℂ) - cellCentre L n j s = squareSide 3 (-y) := by
        rw [(squareSide_eq _).2.2.2, neg_neg]
        exact Complex.ext (by simp [cellCentre]) (by simp [cellCentre])
      have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      obtain ⟨-, -, -, n3, n3', -⟩ := hA.next_eq hj' hs
      rw [hG j hj' s hs _ (e ▸ (isCompact_box.isClosed.frontier_subset
        (squareSide_mem_frontier 3 hy'))), e, (hQ j hj' s hs).apply_squareSide 3 _ hy']
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [n3, n3', P.dartMap_flip, P.edgePath_flipDart, sideTime_neg, sub_sub_cancel]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := hA.width_pos; omega⟩
      have e : (⟨2 * ((m + 1 : ℕ) : ℝ) - L, 2 * s + 1 - n + y⟩ : ℂ) -
          cellCentre L n m s = squareSide 1 y := by
        rw [(squareSide_eq y).2.1]
        exact Complex.ext (by simp [cellCentre]; ring) (by simp [cellCentre])
      rw [hG m (by omega) s hs _ (e ▸ (isCompact_box.isClosed.frontier_subset
        (squareSide_mem_frontier 1 hy))), e, (hQ m (by omega) s hs).apply_squareSide 1 y hy]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [(hA.next_eq (j := m) (by omega) hs).1]

end CurvePair

end FloerAnalysis.Cells
