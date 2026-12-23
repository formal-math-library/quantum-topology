/-
Young diagrams: row and column lengths from cells, one-row diagrams, and the diagrams that
differ from a given one by a single box.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Powerset

/-!
# Young diagrams that differ by one box

Supplementary lemmas on Mathlib's `YoungDiagram`, using Mathlib alone.

* `YoungDiagram.rowLen_le_iff`, `YoungDiagram.colLen_le_iff`, `YoungDiagram.rowLen_eq_succ`,
  `YoungDiagram.colLen_eq_succ`: row and column lengths read off from the cells.
* `YoungDiagram.hrow m`: the diagram with one row of `m` boxes.
* `YoungDiagram.exists_cell_of_le_of_card`: a diagram with one box more is obtained by adding
  a cell whose upper and left neighbours are present.
* `YoungDiagram.finite_setOf_oneBox`: only finitely many diagrams differ from a given one by
  adding or removing one box.
* `YoungDiagram.oneBox_bot_iff`, `YoungDiagram.oneBox_box_iff`,
  `YoungDiagram.oneBox_hrow_succ_iff`, `YoungDiagram.oneBox_hook_iff`: the diagrams one box
  away from the empty diagram, from the one-box diagram, from a row and from the hook with
  three boxes.
* `YoungDiagram.mem_ofRowLens_singleton`, `YoungDiagram.mem_ofRowLens_pair`: the cells of the
  diagrams with one and with two rows, with their row and column lengths.
* `YoungDiagram.card_transpose`: transposition preserves the number of boxes.
* `finsum_mem_and_triple`: a finite sum over the members of a set among three elements.
-/

namespace YoungDiagram

/-- Row `i` has at most `m` boxes exactly when the cell `(i, m)` is absent. -/
theorem rowLen_le_iff {μ : YoungDiagram} {i m : ℕ} : μ.rowLen i ≤ m ↔ (i, m) ∉ μ := by
  rw [mem_iff_lt_rowLen, not_lt]

/-- Column `j` has at most `m` boxes exactly when the cell `(m, j)` is absent. -/
theorem colLen_le_iff {μ : YoungDiagram} {j m : ℕ} : μ.colLen j ≤ m ↔ (m, j) ∉ μ := by
  rw [mem_iff_lt_colLen, not_lt]

/-- A row whose first cell is absent is empty. -/
theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (h : (i, 0) ∉ μ) : μ.rowLen i = 0 :=
  Nat.le_zero.mp (rowLen_le_iff.mpr h)

/-- A column whose first cell is absent is empty. -/
theorem colLen_eq_zero {μ : YoungDiagram} {j : ℕ} (h : (0, j) ∉ μ) : μ.colLen j = 0 :=
  Nat.le_zero.mp (colLen_le_iff.mpr h)

/-- Row `i` has `m + 1` boxes when the cell `(i, m)` is present and `(i, m + 1)` is absent. -/
theorem rowLen_eq_succ {μ : YoungDiagram} {i m : ℕ} (h₁ : (i, m) ∈ μ) (h₂ : (i, m + 1) ∉ μ) :
    μ.rowLen i = m + 1 :=
  le_antisymm (rowLen_le_iff.mpr h₂) (mem_iff_lt_rowLen.mp h₁)

/-- Column `j` has `m + 1` boxes when the cell `(m, j)` is present and `(m + 1, j)` is
absent. -/
theorem colLen_eq_succ {μ : YoungDiagram} {j m : ℕ} (h₁ : (m, j) ∈ μ) (h₂ : (m + 1, j) ∉ μ) :
    μ.colLen j = m + 1 :=
  le_antisymm (colLen_le_iff.mpr h₂) (mem_iff_lt_colLen.mp h₁)

/-- Every row of the empty diagram is empty. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  rowLen_eq_zero (notMem_bot _)

/-- Every column of the empty diagram is empty. -/
theorem colLen_bot (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
  colLen_eq_zero (notMem_bot _)

/-- Two diagrams with different sets of cells are different. -/
theorem ne_of_cells_ne {μ ν : YoungDiagram} (h : μ.cells ≠ ν.cells) : μ ≠ ν :=
  fun e => h (congrArg YoungDiagram.cells e)

/-- A diagram whose first column has at most `N` boxes and whose first row has at most `M`
boxes lies in the rectangle with `N` rows and `M` columns. -/
theorem cells_subset_of_colLen_le_of_rowLen_le {μ : YoungDiagram} {N M : ℕ}
    (hN : μ.colLen 0 ≤ N) (hM : μ.rowLen 0 ≤ M) :
    μ.cells ⊆ Finset.range N ×ˢ Finset.range M := by
  rintro ⟨i, j⟩ hij
  rw [mem_cells] at hij
  have hi : i < μ.colLen 0 :=
    lt_of_lt_of_le (mem_iff_lt_colLen.mp hij) (μ.colLen_anti 0 j (Nat.zero_le j))
  have hj : j < μ.rowLen 0 :=
    lt_of_lt_of_le (mem_iff_lt_rowLen.mp hij) (μ.rowLen_anti 0 i (Nat.zero_le i))
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- The row index of a cell of a diagram is less than the number of boxes. -/
theorem fst_lt_card_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : i < μ.card := by
  have hsub : (Finset.range (i + 1)).image (fun a => (a, 0)) ⊆ μ.cells := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    exact μ.up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (Nat.zero_le j) h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab),
    Finset.card_range] at hcard
  exact hcard

/-- The column index of a cell of a diagram is less than the number of boxes. -/
theorem snd_lt_card_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : j < μ.card := by
  have hsub : (Finset.range (j + 1)).image (fun a => (0, a)) ⊆ μ.cells := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    exact μ.up_left_mem (Nat.zero_le i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab),
    Finset.card_range] at hcard
  exact hcard

/-- A diagram contained in another one has at most as many boxes. -/
theorem card_le_card_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (cells_subset_iff.mpr h)

/-- The set of Young diagrams all of whose cells lie in a given finite set is finite. -/
theorem finite_setOf_cells_subset (T : Finset (ℕ × ℕ)) :
    {ν : YoungDiagram | ν.cells ⊆ T}.Finite := by
  have h : {ν : YoungDiagram | ν.cells ⊆ T} = YoungDiagram.cells ⁻¹' (↑T.powerset) := by
    ext ν
    simp
  rw [h]
  exact Set.Finite.preimage (fun μ _ ν _ hμν => YoungDiagram.ext hμν) (Finset.finite_toSet _)

/-- Only finitely many Young diagrams arise from a given one by adding one box or by removing
one box. -/
theorem finite_setOf_oneBox (μ : YoungDiagram) :
    {ν : YoungDiagram | (μ ≤ ν ∧ ν.card = μ.card + 1) ∨ (ν ≤ μ ∧ μ.card = ν.card + 1)}.Finite := by
  refine (finite_setOf_cells_subset
    (Finset.range (μ.card + 1) ×ˢ Finset.range (μ.card + 1))).subset ?_
  rintro ν (⟨-, hc⟩ | ⟨-, hc⟩) ⟨i, j⟩ hij
  · have hi := fst_lt_card_of_mem ((mem_cells _).mp hij)
    have hj := snd_lt_card_of_mem ((mem_cells _).mp hij)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · have hi := fst_lt_card_of_mem ((mem_cells _).mp hij)
    have hj := snd_lt_card_of_mem ((mem_cells _).mp hij)
    simp only [Finset.mem_product, Finset.mem_range]
    omega

/-- A diagram `ν` that contains `μ` and has one box more is `μ` with one cell added, and the
upper and the left neighbour of that cell, if any, lie in `μ`. -/
theorem exists_cell_of_le_of_card {μ ν : YoungDiagram} (h : μ ≤ ν) (hc : ν.card = μ.card + 1) :
    ∃ c : ℕ × ℕ, c ∉ μ ∧ ν.cells = insert c μ.cells ∧
      (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ) ∧ (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ) := by
  obtain ⟨c, hcμ, hins⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨cells_subset_iff.mpr h, hc.symm⟩
  have hcν : c ∈ ν := (mem_cells _).mp (hins ▸ Finset.mem_insert_self c μ.cells)
  refine ⟨c, fun hm => hcμ ((mem_cells _).mpr hm), hins.symm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos c.1 with h0 | hpos
    · exact Or.inl h0
    · right
      have hmem : (c.1 - 1, c.2) ∈ ν := ν.up_left_mem (Nat.sub_le _ _) le_rfl hcν
      rw [← mem_cells, ← hins, Finset.mem_insert] at hmem
      rcases hmem with heq | hmem
      · have := congrArg Prod.fst heq
        simp only at this
        omega
      · exact (mem_cells _).mp hmem
  · rcases Nat.eq_zero_or_pos c.2 with h0 | hpos
    · exact Or.inl h0
    · right
      have hmem : (c.1, c.2 - 1) ∈ ν := ν.up_left_mem le_rfl (Nat.sub_le _ _) hcν
      rw [← mem_cells, ← hins, Finset.mem_insert] at hmem
      rcases hmem with heq | hmem
      · have := congrArg Prod.snd heq
        simp only at this
        omega
      · exact (mem_cells _).mp hmem

/-- The Young diagram with a single row of `m` boxes. -/
def hrow (m : ℕ) : YoungDiagram where
  cells := {0} ×ˢ Finset.range m
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hmem
    simp only [Finset.coe_product, Finset.coe_singleton, Finset.coe_range, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iio] at hmem ⊢
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hle
    exact ⟨Nat.le_zero.mp (hmem.1 ▸ h1), lt_of_le_of_lt h2 hmem.2⟩

/-- A cell lies in the one-row diagram with `m` boxes when it is in row `0` and in a column
before `m`. -/
theorem mem_hrow {m : ℕ} {c : ℕ × ℕ} : c ∈ hrow m ↔ c.1 = 0 ∧ c.2 < m := by
  obtain ⟨i, j⟩ := c
  rw [← mem_cells]
  simp [hrow, eq_comm, and_comm]

/-- The one-row diagram with `m` boxes has `m` boxes. -/
theorem card_hrow (m : ℕ) : (hrow m).card = m := by
  simp [hrow, YoungDiagram.card]

/-- One-row diagrams are ordered by their number of boxes. -/
theorem hrow_le_hrow {a b : ℕ} : hrow a ≤ hrow b ↔ a ≤ b := by
  constructor
  · intro h
    have := card_le_card_of_le h
    rwa [card_hrow, card_hrow] at this
  · intro h c hc
    rw [mem_hrow] at hc ⊢
    exact ⟨hc.1, lt_of_lt_of_le hc.2 h⟩

/-- The one-row diagram without boxes is the empty diagram. -/
theorem hrow_zero : hrow 0 = ⊥ :=
  YoungDiagram.ext (by simp [hrow])

/-- The first row of the one-row diagram with `m` boxes has `m` boxes. -/
theorem rowLen_hrow (m : ℕ) : (hrow m).rowLen 0 = m := by
  refine le_antisymm (rowLen_le_iff.mpr fun h => ?_) ?_
  · exact lt_irrefl m (mem_hrow.mp h).2
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    · have : (0, m - 1) ∈ hrow m := mem_hrow.mpr ⟨rfl, Nat.sub_lt hm one_pos⟩
      have := mem_iff_lt_rowLen.mp this
      omega

/-- The first column of a one-row diagram has at most one box. -/
theorem colLen_hrow_le (m : ℕ) : (hrow m).colLen 0 ≤ 1 :=
  colLen_le_iff.mpr fun h => one_ne_zero (mem_hrow.mp h).1

/-- A Young diagram with at most one row is a one-row diagram. -/
theorem eq_hrow_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ = hrow (μ.rowLen 0) := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  obtain ⟨i, j⟩ := c
  rw [mem_cells, mem_cells, mem_hrow]
  constructor
  · intro hc
    have hi : i = 0 := by
      have h1 : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le j) hc
      have := mem_iff_lt_colLen.mp h1
      omega
    subst hi
    exact ⟨rfl, mem_iff_lt_rowLen.mp hc⟩
  · rintro ⟨hi, hj⟩
    simp only at hi hj
    subst hi
    exact mem_iff_lt_rowLen.mpr hj

/-- The one-row diagram with one box is the one-box diagram. -/
theorem hrow_one : hrow 1 = ofRowLens [1] (by decide) :=
  YoungDiagram.ext (by decide)

/-- A diagram with at most one row and at most one column is empty or the one-box diagram. -/
theorem eq_bot_or_eq_box_of_le_one {μ : YoungDiagram} (hc : μ.colLen 0 ≤ 1)
    (hr : μ.rowLen 0 ≤ 1) : μ = ⊥ ∨ μ = ofRowLens [1] (by decide) := by
  have h := eq_hrow_of_colLen_le_one hc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with h0 | h1
  · left
    rw [h, h0, hrow_zero]
  · right
    rw [h, h1, hrow_one]

/-- The diagrams one box away from the empty diagram: the one-box diagram alone. -/
theorem oneBox_bot_iff (ν : YoungDiagram) :
    ((⊥ ≤ ν ∧ ν.card = (⊥ : YoungDiagram).card + 1) ∨
      (ν ≤ ⊥ ∧ (⊥ : YoungDiagram).card = ν.card + 1)) ↔ ν = ofRowLens [1] (by decide) := by
  constructor
  · rintro (⟨hle, hc⟩ | ⟨-, hc⟩)
    · obtain ⟨c, -, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
      have hc1 : c.1 = 0 := h1.resolve_right (notMem_bot _)
      have hc2 : c.2 = 0 := h2.resolve_right (notMem_bot _)
      refine YoungDiagram.ext ?_
      rw [hins, cells_bot, show c = (0, 0) from Prod.ext hc1 hc2]
      decide
    · simp [YoungDiagram.card] at hc
  · rintro rfl
    exact Or.inl ⟨bot_le, by decide⟩

/-- The diagrams one box away from the one-box diagram: the empty diagram, the row of two
boxes and the column of two boxes. -/
theorem oneBox_box_iff (ν : YoungDiagram) :
    ((ofRowLens [1] (by decide) ≤ ν ∧ ν.card = (ofRowLens [1] (by decide)).card + 1) ∨
      (ν ≤ ofRowLens [1] (by decide) ∧ (ofRowLens [1] (by decide)).card = ν.card + 1)) ↔
    ν = ⊥ ∨ ν = ofRowLens [2] (by decide) ∨ ν = ofRowLens [1, 1] (by decide) := by
  have hbox : ∀ c : ℕ × ℕ, c ∈ ofRowLens [1] (by decide) ↔ c = (0, 0) := by
    intro c
    rw [← mem_cells, show (ofRowLens [1] (by decide)).cells = {(0, 0)} by decide,
      Finset.mem_singleton]
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · obtain ⟨c, hcμ, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
      obtain ⟨i, j⟩ := c
      simp only [hbox, Prod.mk.injEq] at hcμ h1 h2
      right
      rcases h1 with h1 | ⟨h1, h1'⟩
      · subst h1
        have hj : j = 1 := by
          rcases h2 with h2 | ⟨-, h2⟩
          · exact absurd ⟨rfl, h2⟩ hcμ
          · omega
        subst hj
        left
        refine YoungDiagram.ext ?_
        rw [hins]
        decide
      · subst h1'
        have hi : i = 1 := by omega
        subst hi
        right
        refine YoungDiagram.ext ?_
        rw [hins]
        decide
    · left
      have hc0 : ν.card = 0 := by
        have : (ofRowLens [1] (by decide)).card = 1 := by decide
        omega
      refine YoungDiagram.ext ?_
      rw [cells_bot]
      exact Finset.card_eq_zero.mp hc0
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨bot_le, by decide⟩
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩

/-- A list with one entry is weakly decreasing. -/
theorem sortedGE_singleton (m : ℕ) : [m].SortedGE :=
  List.Pairwise.sortedGE (List.pairwise_singleton _ _)

/-- A list with two entries, the second at most the first, is weakly decreasing. -/
theorem sortedGE_pair {a b : ℕ} (h : b ≤ a) : [a, b].SortedGE :=
  List.Pairwise.sortedGE (List.pairwise_pair.mpr h)

/-- A cell lies in the diagram with the single row length `m` when it is in row `0` and in a
column before `m`. -/
theorem mem_ofRowLens_singleton {m : ℕ} {h : [m].SortedGE} {c : ℕ × ℕ} :
    c ∈ ofRowLens [m] h ↔ c.1 = 0 ∧ c.2 < m := by
  obtain ⟨i, j⟩ := c
  rw [mem_ofRowLens]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at h1
    subst h1
    exact ⟨rfl, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    exact ⟨by simp, by simpa using h2⟩

/-- The diagram with the single row length `m` is the one-row diagram with `m` boxes. -/
theorem ofRowLens_singleton (m : ℕ) (h : [m].SortedGE) : ofRowLens [m] h = hrow m := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [mem_cells, mem_cells, mem_ofRowLens_singleton, mem_hrow]

/-- A cell lies in the diagram with row lengths `a` and `b` when it is in row `0` and in a
column before `a`, or in row `1` and in a column before `b`. -/
theorem mem_ofRowLens_pair {a b : ℕ} {h : [a, b].SortedGE} {c : ℕ × ℕ} :
    c ∈ ofRowLens [a, b] h ↔ (c.1 = 0 ∧ c.2 < a) ∨ (c.1 = 1 ∧ c.2 < b) := by
  obtain ⟨i, j⟩ := c
  rw [mem_ofRowLens]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [List.length_cons, List.length_nil] at h1
    rcases i with _ | _ | i
    · exact Or.inl ⟨rfl, by simpa using h2⟩
    · exact Or.inr ⟨rfl, by simpa using h2⟩
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only at h1 h2
      subst h1
      exact ⟨by simp, by simpa using h2⟩
    · simp only at h1 h2
      subst h1
      exact ⟨by simp, by simpa using h2⟩

/-- The first row of the diagram with the single row length `m` has `m` boxes. -/
theorem rowLen_zero_ofRowLens_singleton (m : ℕ) (h : [m].SortedGE) :
    (ofRowLens [m] h).rowLen 0 = m :=
  rowLen_ofRowLens (w := [m]) ⟨0, by simp⟩

/-- The diagram with a single row has no second row. -/
theorem rowLen_one_ofRowLens_singleton (m : ℕ) (h : [m].SortedGE) :
    (ofRowLens [m] h).rowLen 1 = 0 :=
  rowLen_eq_zero fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1

/-- The first column of the diagram with a single row has at most one box. -/
theorem colLen_zero_ofRowLens_singleton_le (m : ℕ) (h : [m].SortedGE) :
    (ofRowLens [m] h).colLen 0 ≤ 1 :=
  colLen_le_iff.mpr fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1

/-- The second column of the diagram with a single row has at most one box. -/
theorem colLen_one_ofRowLens_singleton_le (m : ℕ) (h : [m].SortedGE) :
    (ofRowLens [m] h).colLen 1 ≤ 1 :=
  colLen_le_iff.mpr fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1

/-- The first row of the diagram with row lengths `a` and `b` has `a` boxes. -/
theorem rowLen_zero_ofRowLens_pair (a b : ℕ) (h : [a, b].SortedGE) :
    (ofRowLens [a, b] h).rowLen 0 = a :=
  rowLen_ofRowLens (w := [a, b]) ⟨0, by simp⟩

/-- The second row of the diagram with row lengths `a` and `b` has `b` boxes. -/
theorem rowLen_one_ofRowLens_pair (a b : ℕ) (h : [a, b].SortedGE) :
    (ofRowLens [a, b] h).rowLen 1 = b :=
  rowLen_ofRowLens (w := [a, b]) ⟨1, by simp⟩

/-- The first column of the diagram with two rows has at most two boxes. -/
theorem colLen_zero_ofRowLens_pair_le (a b : ℕ) (h : [a, b].SortedGE) :
    (ofRowLens [a, b] h).colLen 0 ≤ 2 :=
  colLen_le_iff.mpr fun hc => by
    rcases mem_ofRowLens_pair.mp hc with h' | h'
    · exact two_ne_zero h'.1
    · exact absurd h'.1 (by decide)

/-- The first column of the diagram with row lengths `a + 1` and `1` has two boxes. -/
theorem colLen_zero_ofRowLens_pair_one (a : ℕ) (h : [a + 1, 1].SortedGE) :
    (ofRowLens [a + 1, 1] h).colLen 0 = 2 :=
  colLen_eq_succ (mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, Nat.one_pos⟩)) fun hc => by
    rcases mem_ofRowLens_pair.mp hc with h' | h'
    · exact two_ne_zero h'.1
    · exact absurd h'.1 (by decide)

/-- The second column of the diagram with row lengths `a` and `1` has at most one box. -/
theorem colLen_one_ofRowLens_pair_one_le (a : ℕ) (h : [a, 1].SortedGE) :
    (ofRowLens [a, 1] h).colLen 1 ≤ 1 :=
  colLen_le_iff.mpr fun hc => by
    rcases mem_ofRowLens_pair.mp hc with h' | h'
    · exact one_ne_zero h'.1
    · exact lt_irrefl 1 h'.2

/-- Transposition preserves the number of boxes. -/
theorem card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  refine Finset.card_bij (fun c _ => c.swap) ?_ ?_ ?_
  · intro c hc
    exact (mem_cells _).mpr (mem_transpose.mp ((mem_cells _).mp hc))
  · intro c _ c' _ h
    exact Prod.swap_injective h
  · intro c hc
    exact ⟨c.swap, (mem_cells _).mpr (mem_transpose.mpr (by simpa using (mem_cells _).mp hc)),
      by simp⟩

/-- The diagrams one box away from the row of `m + 1` boxes: the row of `m + 2` boxes, the
diagram with rows of `m + 1` boxes and of one box, and the row of `m` boxes. -/
theorem oneBox_hrow_succ_iff (m : ℕ) (ν : YoungDiagram) :
    ((hrow (m + 1) ≤ ν ∧ ν.card = (hrow (m + 1)).card + 1) ∨
      (ν ≤ hrow (m + 1) ∧ (hrow (m + 1)).card = ν.card + 1)) ↔
    ν = hrow (m + 2) ∨ ν = ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m)) ∨
      ν = hrow m := by
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · obtain ⟨c, hcμ, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
      obtain ⟨i, j⟩ := c
      simp only [mem_hrow] at hcμ h1 h2
      rcases h1 with h1 | ⟨h1, h1'⟩
      · left
        subst h1
        have hj : j = m + 1 := by
          rcases h2 with h2 | ⟨-, h2⟩
          · exact absurd ⟨rfl, by omega⟩ hcμ
          · have : ¬ j < m + 1 := fun hlt => hcμ ⟨rfl, hlt⟩
            omega
        subst hj
        refine YoungDiagram.ext (Finset.ext fun c => ?_)
        rw [hins, Finset.mem_insert, mem_cells, mem_cells, mem_hrow, mem_hrow]
        obtain ⟨a, b⟩ := c
        simp only [Prod.mk.injEq]
        omega
      · right; left
        have hi : i = 1 := by omega
        subst hi
        have hj : j = 0 := by
          rcases h2 with h2 | ⟨h2, -⟩
          · exact h2
          · omega
        subst hj
        refine YoungDiagram.ext (Finset.ext fun c => ?_)
        rw [hins, Finset.mem_insert, mem_cells, mem_cells, mem_hrow, mem_ofRowLens_pair]
        obtain ⟨a, b⟩ := c
        simp only [Prod.mk.injEq]
        omega
    · right; right
      rw [card_hrow] at hc
      have hcol : ν.colLen 0 ≤ 1 :=
        colLen_le_iff.mpr fun h => one_ne_zero (mem_hrow.mp (hle h)).1
      have hν := eq_hrow_of_colLen_le_one hcol
      have hcard := congrArg YoungDiagram.card hν
      rw [card_hrow] at hcard
      rw [hν]
      congr 1
      omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨hrow_le_hrow.mpr (by omega), by rw [card_hrow, card_hrow]⟩
    · left
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [mem_hrow] at hc
        exact mem_ofRowLens_pair.mpr (Or.inl hc)
      · have hcells : (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).cells =
            insert (1, 0) (hrow (m + 1)).cells := by
          ext c
          rw [Finset.mem_insert, mem_cells, mem_cells, mem_hrow, mem_ofRowLens_pair]
          obtain ⟨a, b⟩ := c
          simp only [Prod.mk.injEq]
          omega
        unfold YoungDiagram.card
        rw [hcells, Finset.card_insert_of_notMem]
        rw [mem_cells, mem_hrow]
        simp
    · exact Or.inr ⟨hrow_le_hrow.mpr (by omega), by rw [card_hrow, card_hrow]⟩

/-- The diagrams one box away from the hook with three boxes: the diagrams with rows of three
boxes and of one box, with two rows of two boxes, and with rows of two boxes, of one box and
of one box, the row of two boxes and the column of two boxes. -/
theorem oneBox_hook_iff (ν : YoungDiagram) :
    ((ofRowLens [2, 1] (by decide) ≤ ν ∧ ν.card = (ofRowLens [2, 1] (by decide)).card + 1) ∨
      (ν ≤ ofRowLens [2, 1] (by decide) ∧
        (ofRowLens [2, 1] (by decide)).card = ν.card + 1)) ↔
    ν = ofRowLens [3, 1] (by decide) ∨ ν = ofRowLens [2, 2] (by decide) ∨
      ν = ofRowLens [2, 1, 1] (by decide) ∨ ν = ofRowLens [2] (by decide) ∨
      ν = ofRowLens [1, 1] (by decide) := by
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · obtain ⟨c, hcμ, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
      obtain ⟨i, j⟩ := c
      simp only [mem_ofRowLens_pair] at hcμ h1 h2
      have hij : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (YoungDiagram.ext (hins.trans (by decide)))
      · exact Or.inr (Or.inl (YoungDiagram.ext (hins.trans (by decide))))
      · exact Or.inr (Or.inr (Or.inl (YoungDiagram.ext (hins.trans (by decide)))))
    · obtain ⟨c, hcν, hins, -, -⟩ := exists_cell_of_le_of_card hle hc
      have hc' : c ∈ (ofRowLens [2, 1] (by decide) : YoungDiagram).cells := by
        rw [hins]
        exact Finset.mem_insert_self _ _
      have herase : ν.cells = (ofRowLens [2, 1] (by decide) : YoungDiagram).cells.erase c := by
        rw [hins, Finset.erase_insert fun h => hcν ((mem_cells _).mp h)]
      have hcases : c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
        rw [mem_cells, mem_ofRowLens_pair] at hc'
        obtain ⟨i, j⟩ := c
        simp only [Prod.mk.injEq]
        omega
      rcases hcases with rfl | rfl | rfl
      · exfalso
        have h01 : ((0, 1) : ℕ × ℕ) ∈ ν := by
          rw [← mem_cells, herase]
          decide
        exact hcν (ν.up_left_mem le_rfl (Nat.zero_le 1) h01)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (YoungDiagram.ext (herase.trans (by decide))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (YoungDiagram.ext (herase.trans (by decide))))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inr ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inr ⟨cells_subset_iff.mp (by decide), by decide⟩

end YoungDiagram

open scoped Classical in
/-- A finite sum over the members of a set among three distinct elements. -/
theorem finsum_mem_and_triple {α M : Type*} [AddCommMonoid M] (S : Set α) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : α → M) :
    ∑ᶠ a ∈ {a | a ∈ S ∧ (a = x ∨ a = y ∨ a = z)}, f a =
      (if x ∈ S then f x else 0) + (if y ∈ S then f y else 0) + (if z ∈ S then f z else 0) := by
  have h1 : ∑ᶠ a ∈ {a | a ∈ S ∧ (a = x ∨ a = y ∨ a = z)}, f a =
      ∑ᶠ a ∈ ({x, y, z} : Set α), (if a ∈ S then f a else 0) := by
    rw [finsum_mem_def, finsum_mem_def]
    refine finsum_congr fun a => ?_
    by_cases ha : a ∈ S
    · by_cases hT : a = x ∨ a = y ∨ a = z
      · rw [Set.indicator_of_mem (show a ∈ {a | a ∈ S ∧ (a = x ∨ a = y ∨ a = z)} from ⟨ha, hT⟩),
          Set.indicator_of_mem (show a ∈ ({x, y, z} : Set α) from hT), if_pos ha]
      · rw [Set.indicator_of_notMem (fun h => hT h.2),
          Set.indicator_of_notMem (show a ∉ ({x, y, z} : Set α) from hT)]
    · rw [Set.indicator_of_notMem (fun h => ha h.1)]
      by_cases hT : a ∈ ({x, y, z} : Set α)
      · rw [Set.indicator_of_mem hT, if_neg ha]
      · rw [Set.indicator_of_notMem hT]
  have hnot : x ∉ ({y, z} : Set α) := by
    rintro (h | h)
    · exact hxy h
    · exact hxz h
  rw [h1, finsum_mem_insert _ hnot (Set.toFinite _), finsum_mem_pair hyz, add_assoc]
