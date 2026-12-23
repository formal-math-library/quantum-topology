import Canon.Combinatorics.Young.Diagram
import Canon.Lemmas.ComplementaryLemmas.YoungSeparation
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

namespace YoungDiagram.Sanity

open YoungDiagram

/-- The single-row diagram `(n)` (the empty diagram for `n = 0`). -/
def rowDiagram (n : ℕ) : YoungDiagram :=
  ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))

/-- The single-column diagram `(1, …, 1)` with `n` rows. -/
def colDiagram (n : ℕ) : YoungDiagram :=
  ofRowLens (List.replicate n 1)
    (List.Pairwise.sortedGE (List.pairwise_replicate.2 (Or.inr le_rfl)))

/-- The hook diagram `(2, 1)`. -/
def hook21 : YoungDiagram :=
  ofRowLens [2, 1] (by decide)

/-- The hook diagram `(3, 1)`. -/
def hook31 : YoungDiagram :=
  ofRowLens [3, 1] (by decide)

theorem mem_rowDiagram {n : ℕ} {c : ℕ × ℕ} : c ∈ rowDiagram n ↔ c.1 = 0 ∧ c.2 < n := by
  rcases c with ⟨_ | i, j⟩ <;> simp [rowDiagram, mem_ofRowLens]

theorem mem_colDiagram {n : ℕ} {c : ℕ × ℕ} : c ∈ colDiagram n ↔ c.1 < n ∧ c.2 = 0 := by
  simp [colDiagram, mem_ofRowLens]

theorem mem_hook21 {c : ℕ × ℕ} : c ∈ hook21 ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
  rcases c with ⟨_ | _ | i, _ | _ | j⟩ <;> simp [hook21, mem_ofRowLens]

theorem card_rowDiagram (n : ℕ) : (rowDiagram n).cells.card = n := by
  have : (rowDiagram n).cells = ({0} : Finset ℕ) ×ˢ Finset.range n := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_rowDiagram, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
  simp only [this, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]

theorem card_colDiagram (n : ℕ) : (colDiagram n).cells.card = n := by
  have : (colDiagram n).cells = Finset.range n ×ˢ ({0} : Finset ℕ) := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_colDiagram, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
  simp only [this, Finset.card_product, Finset.card_singleton, Finset.card_range, mul_one]

theorem card_hook21 : hook21.cells.card = 3 := by
  have : hook21.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext c; simp [mem_hook21]
  rw [this]; decide

theorem mem_hook31 {c : ℕ × ℕ} :
    c ∈ hook31 ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (0, 2) ∨ c = (1, 0) := by
  rcases c with ⟨_ | _ | i, _ | _ | _ | j⟩ <;> simp [hook31, mem_ofRowLens]

theorem card_hook31 : hook31.cells.card = 4 := by
  have : hook31.cells = {(0, 0), (0, 1), (0, 2), (1, 0)} := by
    ext c; simp [mem_hook31]
  rw [this]; decide

theorem rowLen_eq {μ : YoungDiagram} {i k : ℕ} (H : ∀ j, (i, j) ∈ μ ↔ j < k) : μ.rowLen i = k :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen, H]

theorem colLen_eq {μ : YoungDiagram} {j k : ℕ} (H : ∀ i, (i, j) ∈ μ ↔ i < k) : μ.colLen j = k :=
  eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen, H]

/-- The row-reading enumeration is the unique lexicographically increasing enumeration. -/
theorem readingEquiv_eq {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n) (f : Fin n → ℕ × ℕ)
    (hf : ∀ a, f a ∈ μ) (hmono : StrictMono fun a => toLex (f a)) (a : Fin n) :
    ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ) = f a := by
  have key := Finset.orderEmbOfFin_unique ((Finset.card_map _).trans h)
    (s := μ.cells.map toLex.toEmbedding) (f := fun a => toLex (f a))
    (fun a => by simpa using hf a) hmono
  rw [readingEquiv, Finset.coe_orderIsoOfFin_apply, ← key]
  rfl

theorem reading_rowDiagram {n m : ℕ} (h : (rowDiagram n).cells.card = m) (a : Fin m) :
    ofLex ((rowDiagram n).readingEquiv h a : ℕ ×ₗ ℕ) = (0, (a : ℕ)) :=
  readingEquiv_eq h (fun a => (0, (a : ℕ)))
    (fun a => mem_rowDiagram.2 ⟨rfl, by have := a.isLt; have := card_rowDiagram n; omega⟩)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hab⟩)) a

theorem reading_colDiagram {n m : ℕ} (h : (colDiagram n).cells.card = m) (a : Fin m) :
    ofLex ((colDiagram n).readingEquiv h a : ℕ ×ₗ ℕ) = ((a : ℕ), 0) :=
  readingEquiv_eq h (fun a => ((a : ℕ), 0))
    (fun a => mem_colDiagram.2 ⟨by have := a.isLt; have := card_colDiagram n; omega, rfl⟩)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inl hab)) a

theorem reading_rowDiagram_transpose {n m : ℕ} (h : (rowDiagram n).transpose.cells.card = m)
    (a : Fin m) :
    ofLex ((rowDiagram n).transpose.readingEquiv h a : ℕ ×ₗ ℕ) = ((a : ℕ), 0) :=
  readingEquiv_eq h (fun a => ((a : ℕ), 0))
    (fun a => by
      have := a.isLt; have := card_rowDiagram n; rw [card_cells_transpose] at h
      simp [mem_rowDiagram]; omega)
    (fun _ _ hab => Prod.Lex.toLex_lt_toLex.2 (Or.inl hab)) a

/-- The partition `(n)` is the single row of `n` cells and `(1, …, 1)` (`n` ones) is
the single column of `n` cells. -/
theorem rowDiagram_colDiagram_cells (n : ℕ) :
    (∀ c, c ∈ rowDiagram n ↔ c.1 = 0 ∧ c.2 < n) ∧ (rowDiagram n).cells.card = n ∧
      (∀ c, c ∈ colDiagram n ↔ c.1 < n ∧ c.2 = 0) ∧ (colDiagram n).cells.card = n :=
  ⟨fun _ => mem_rowDiagram, card_rowDiagram n, fun _ => mem_colDiagram, card_colDiagram n⟩

/-- A cell is a corner exactly when it is a cell with no cell below it and none to its right. -/
theorem isCorner_iff {μ : YoungDiagram} {c : ℕ × ℕ} :
    μ.IsCorner c ↔ c ∈ μ ∧ (c.1 + 1, c.2) ∉ μ ∧ (c.1, c.2 + 1) ∉ μ := by
  obtain ⟨i, j⟩ := c
  constructor
  · rintro ⟨hc, hlow⟩
    refine ⟨hc, fun h => ?_, fun h => ?_⟩
    · have := hlow (Prod.mk_le_mk.2 ⟨Nat.le_succ i, le_rfl⟩)
        (show (i + 1, j) ∈ ((μ.cells.erase (i, j) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) by simp [h])
      simp at this
    · have := hlow (Prod.mk_le_mk.2 ⟨le_rfl, Nat.le_succ j⟩)
        (show (i, j + 1) ∈ ((μ.cells.erase (i, j) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) by simp [h])
      simp at this
  · rintro ⟨hc, h1, h2⟩
    refine ⟨hc, fun a b hba ha => ?_⟩
    simp only [Finset.mem_coe, Finset.mem_erase, mem_cells] at ha ⊢
    refine ⟨?_, μ.isLowerSet hba ha.2⟩
    rintro rfl
    obtain ⟨a1, a2⟩ := a
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hba
    by_cases hia : i < a1
    · exact h1 (μ.up_left_mem hia hj ha.2)
    · have hja : j < a2 := by
        by_contra hja
        exact ha.1 (Prod.ext (show a1 = i by omega) (show a2 = j by omega))
      exact h2 (μ.up_left_mem hi hja ha.2)

/-- The corners of `(2, 1)` are `(0, 1)` and `(1, 0)`; the cell `(0, 0)` is not a corner. -/
theorem isCorner_hook21 :
    hook21.IsCorner (0, 1) ∧ hook21.IsCorner (1, 0) ∧ ¬ hook21.IsCorner (0, 0) := by
  simp [isCorner_iff, mem_hook21]

/-- In `(2, 1)` the extreme rectangle of `(1, 0)` is the first column and that of `(0, 1)` the
first row, each including the cell itself. -/
theorem extremeRectangle_hook21 :
    hook21.extremeRectangle (1, 0) = {(0, 0), (1, 0)} ∧
      hook21.extremeRectangle (0, 1) = {(0, 0), (0, 1)} := by
  constructor <;> ext ⟨a, b⟩ <;>
    simp only [extremeRectangle, Finset.mem_filter, mem_cells, mem_hook21, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] <;> omega

/-- The cells `(0, j)` of the single row `(n)` have hook lengths `n, n − 1, …, 1`. -/
theorem hookLength_rowDiagram {n j : ℕ} (hj : j < n) :
    (rowDiagram n).hookLength (0, j) = n - j := by
  have h1 : (rowDiagram n).rowLen 0 = n := rowLen_eq fun k => by simp [mem_rowDiagram]
  have h2 : (rowDiagram n).colLen j = 1 := colLen_eq fun i => by simp [mem_rowDiagram, hj]
  simp only [hookLength, h1, h2]
  omega

/-- The hook lengths of `(2, 1)` are `3, 1, 1`, and the non-cell `(1, 1)` has hook length `0`. -/
theorem hookLength_hook21 :
    hook21.hookLength (0, 0) = 3 ∧ hook21.hookLength (0, 1) = 1 ∧
      hook21.hookLength (1, 0) = 1 ∧ hook21.hookLength (1, 1) = 0 := by
  have r0 : hook21.rowLen 0 = 2 := rowLen_eq fun k => by simp [mem_hook21]; omega
  have r1 : hook21.rowLen 1 = 1 := rowLen_eq fun k => by simp [mem_hook21]
  have c0 : hook21.colLen 0 = 2 := colLen_eq fun k => by simp [mem_hook21]; omega
  have c1 : hook21.colLen 1 = 1 := colLen_eq fun k => by simp [mem_hook21]
  simp [hookLength, r0, r1, c0, c1]

/-- The only standard tableau of shape `(1)` has entry `1`. -/
theorem standardYoungTableau_rowDiagram_one (T : StandardYoungTableau (rowDiagram 1)) :
    T.entry 0 0 = 1 := by
  have h := T.bijOn'.mapsTo
    (show ((0, 0) : ℕ × ℕ) ∈ (rowDiagram 1 : Set (ℕ × ℕ)) by simp [mem_rowDiagram])
  rw [card_rowDiagram] at h
  simp only [Set.mem_Icc] at h
  omega

/-- Every standard tableau of shape `(2)` is `1 2`. -/
theorem standardYoungTableau_rowDiagram_two (T : StandardYoungTableau (rowDiagram 2)) :
    T.entry 0 0 = 1 ∧ T.entry 0 1 = 2 := by
  have m0 : ((0, 0) : ℕ × ℕ) ∈ (rowDiagram 2 : Set (ℕ × ℕ)) := by simp [mem_rowDiagram]
  have m1 : ((0, 1) : ℕ × ℕ) ∈ (rowDiagram 2 : Set (ℕ × ℕ)) := by simp [mem_rowDiagram]
  have h0 := T.bijOn'.mapsTo m0
  have h1 := T.bijOn'.mapsTo m1
  have hne : T.entry 0 0 ≠ T.entry 0 1 := fun h => by
    have := T.bijOn'.injOn m0 m1 h
    simp at this
  have hle : T.entry 0 0 ≤ T.entry 0 1 := T.row_weak' (i := 0) zero_lt_one m1
  rw [card_rowDiagram] at h0 h1
  simp only [Set.mem_Icc] at h0 h1
  omega

/-- The row-reading enumeration of `(2, 1)` is `(0, 0), (0, 1), (1, 0)`. -/
theorem reading_hook21 (h : hook21.cells.card = 3) (a : Fin 3) :
    ofLex (hook21.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (1, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook21]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

/-- `T(λ)` puts the number `a + 1` in the `a`-th cell of the row-reading enumeration. -/
theorem rowReadingTableau_entry (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (a : Fin n) :
    (rowReadingTableau μ).entry (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).1
      (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).2 = a + 1 := by
  subst h
  have hc : ((ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).1,
      (ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).2) ∈ μ := by
    simpa using (μ.readingEquiv rfl a).2
  dsimp only [rowReadingTableau]
  simp only [dif_pos hc, Prod.mk.eta, toLex_ofLex, Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- `T((2, 1))` is `1 2 / 3`: it numbers along the rows, not down the columns. -/
theorem rowReadingTableau_hook21 :
    (rowReadingTableau hook21).entry 0 0 = 1 ∧ (rowReadingTableau hook21).entry 0 1 = 2 ∧
      (rowReadingTableau hook21).entry 1 0 = 3 := by
  have e := fun a : Fin 3 => rowReadingTableau_entry hook21 card_hook21 a
  have r := fun a : Fin 3 => reading_hook21 card_hook21 a
  refine ⟨?_, ?_, ?_⟩
  · have := e 0; rw [r] at this; simpa using this
  · have := e 1; rw [r] at this; simpa using this
  · have := e 2; rw [r] at this; simpa using this

/-- `R((2)) = S_2`: both numbers lie in the one row. -/
theorem rowStabilizer_rowDiagram_two (h : (rowDiagram 2).cells.card = 2) :
    (rowDiagram 2).rowStabilizer h = ⊤ := by
  refine eq_top_iff.2 fun σ _ => ?_
  show ∀ a, _ = _
  intro a
  rw [reading_rowDiagram, reading_rowDiagram]

/-- `R((1, 1)) = 1`: each row holds one number. -/
theorem rowStabilizer_colDiagram_two (h : (colDiagram 2).cells.card = 2) :
    (colDiagram 2).rowStabilizer h = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  rw [Subgroup.mem_bot]
  ext a
  have := (show ∀ a, _ = _ from hσ) a
  rw [reading_colDiagram, reading_colDiagram] at this
  simpa using this

/-- `π_λ` sends the cell numbered `a` in `T(λ)` to its transpose, numbered `π_λ(a)` in
`T(λ∨)`. -/
theorem transposeReading_spec (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) (a : Fin n) :
    ofLex (μ.transpose.readingEquiv ((card_cells_transpose μ).trans h)
        (μ.transposeReading h a) : ℕ ×ₗ ℕ) = (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).swap := by
  simp [transposeReading]

theorem reading_hook21_transpose (h : hook21.transpose.cells.card = 3) (a : Fin 3) :
    ofLex (hook21.transpose.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (1, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook21]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

/-- For `λ = (2, 1)`, `π_λ` sends `2` to `3` (0-indexed: `1 ↦ 2`), so it is not the identity:
transposing does not carry `T(λ)` to `T(λ∨)` as a relabelling. -/
theorem transposeReading_hook21 : hook21.transposeReading card_hook21 1 = 2 := by
  have h1 := transposeReading_spec hook21 card_hook21 1
  rw [reading_hook21_transpose, reading_hook21] at h1
  generalize hook21.transposeReading card_hook21 1 = b at h1
  fin_cases b <;> simp_all

/-- The identity separates `(2)` from `(1, 1)`. -/
theorem separates_rowDiagram_colDiagram (h : (rowDiagram 2).cells.card = 2)
    (h' : (colDiagram 2).cells.card = 2) : (rowDiagram 2).Separates (colDiagram 2) h h' 1 := by
  intro a b hab _
  rw [reading_colDiagram, reading_colDiagram]
  exact fun h => hab (Fin.ext h)

/-- `π_λ` separates `λ` from `λ∨`, for every `λ`. -/
theorem separates_transposeReading (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    μ.Separates μ.transpose h ((card_cells_transpose μ).trans h) (μ.transposeReading h) := by
  intro a b hab hrow hcol
  rw [transposeReading_spec, transposeReading_spec] at hcol
  apply hab
  apply (μ.readingEquiv h).injective
  apply Subtype.ext
  apply ofLex.injective
  exact Prod.ext hrow (by simpa using hcol)

/-- The identity does not separate `(2, 1)` from its conjugate `(2, 1)`. -/
theorem not_separates_hook21_one (h' : hook21.transpose.cells.card = 3) :
    ¬ hook21.Separates hook21.transpose card_hook21 h' 1 := by
  intro hs
  refine hs 0 1 (by decide) ?_ ?_
  · exact (congrArg Prod.fst (reading_hook21 card_hook21 0)).trans
      (congrArg Prod.fst (reading_hook21 card_hook21 1)).symm
  · exact (congrArg Prod.fst (reading_hook21_transpose h' 0)).trans
      (congrArg Prod.fst (reading_hook21_transpose h' 1)).symm

/-- `(2)` and `(2)` are inseparable. -/
theorem inseparable_rowDiagram_two : (rowDiagram 2).Inseparable (rowDiagram 2) := by
  refine ⟨rfl, fun {n} hμ hν π hs => ?_⟩
  obtain rfl : n = 2 := hμ.symm.trans (card_rowDiagram 2)
  refine hs 0 1 (by decide) ?_ ?_
  · rw [reading_rowDiagram, reading_rowDiagram]
  · rw [reading_rowDiagram, reading_rowDiagram]

/-- Diagrams of different sizes are not inseparable. -/
theorem not_inseparable_rowDiagram_one_two : ¬ (rowDiagram 1).Inseparable (rowDiagram 2) := by
  intro h
  have := h.1
  simp [card_rowDiagram] at this

/-- `(2)` and `(1, 1)` are not inseparable. -/
theorem not_inseparable_rowDiagram_colDiagram :
    ¬ (rowDiagram 2).Inseparable (colDiagram 2) :=
  fun h => h.2 (card_rowDiagram 2) (card_colDiagram 2) 1
    (separates_rowDiagram_colDiagram _ _)

/-- `(2)` is not just separable from `(2)` by `1`: nothing separates them, but `1 ∈ R 1 R`. -/
theorem not_justSeparates_rowDiagram_two (h : (rowDiagram 2).cells.card = 2) :
    ¬ (rowDiagram 2).JustSeparates (rowDiagram 2) h h 1 := by
  intro hJ
  have hmem : (1 : Equiv.Perm (Fin 2)) ∈ {π | (rowDiagram 2).Separates (rowDiagram 2) h h π} := by
    rw [hJ]
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  refine hmem 0 1 (by decide) ?_ ?_
  · rw [reading_rowDiagram, reading_rowDiagram]
  · rw [reading_rowDiagram, reading_rowDiagram]

/-- `(2)` is just separable from `(1, 1)`: every permutation separates them, and
`R((1, 1)) * π_λ * R((2)) = S_2`. -/
theorem isJustSeparable_rowDiagram_two : (rowDiagram 2).IsJustSeparable := by
  ext π
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro _
    refine ⟨1, Subgroup.one_mem _, ((rowDiagram 2).transposeReading rfl)⁻¹ * π, ?_,
      by simp only [one_mul, mul_inv_cancel_left]⟩
    show ∀ a, _ = _
    intro a
    rw [reading_rowDiagram, reading_rowDiagram]
  · intro _ a b hab _
    rw [reading_rowDiagram_transpose, reading_rowDiagram_transpose]
    exact fun h => hab (π.injective (Fin.ext h))

theorem reading_hook31 (h : hook31.cells.card = 4) (a : Fin 4) :
    ofLex (hook31.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (0, 2), (1, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook31]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

theorem reading_hook31_transpose (h : hook31.transpose.cells.card = 4) (a : Fin 4) :
    ofLex (hook31.transpose.readingEquiv h a : ℕ ×ₗ ℕ) = ![(0, 0), (0, 1), (1, 0), (2, 0)] a := by
  refine readingEquiv_eq h _ (fun a => by fin_cases a <;> simp [mem_hook31]) ?_ a
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

/-- For `λ = (3, 1)`, `π_λ` sends `4` to `2` (0-indexed: `3 ↦ 1`). -/
theorem transposeReading_hook31 : hook31.transposeReading card_hook31 3 = 1 := by
  have h1 := transposeReading_spec hook31 card_hook31 3
  rw [reading_hook31_transpose, reading_hook31] at h1
  generalize hook31.transposeReading card_hook31 3 = b at h1
  fin_cases b <;> simp_all

/-- Separation of `(3, 1)` from `(2, 1, 1)`, read off the two enumerations: `π` separates exactly
when it sends the number `4` (0-indexed `3`) into the first row `{1, 2}` of `T((2, 1, 1))`. -/
theorem separates_hook31_iff (π : Equiv.Perm (Fin 4)) :
    (∀ a b : Fin 4, a ≠ b → (![(0, 0), (0, 1), (0, 2), (1, 0)] a : ℕ × ℕ).1 =
      (![(0, 0), (0, 1), (0, 2), (1, 0)] b : ℕ × ℕ).1 →
      (![(0, 0), (0, 1), (1, 0), (2, 0)] (π a) : ℕ × ℕ).1 ≠
        (![(0, 0), (0, 1), (1, 0), (2, 0)] (π b) : ℕ × ℕ).1) ↔ π 3 = 0 ∨ π 3 = 1 := by
  revert π; decide

theorem justSeparates_hook31 {n : ℕ} (h : hook31.cells.card = n)
    (h' : hook31.transpose.cells.card = n) :
    hook31.JustSeparates hook31.transpose h h' (hook31.transposeReading h) := by
  obtain rfl : n = 4 := h.symm.trans card_hook31
  have hπ₀ : hook31.transposeReading h 3 = 1 := transposeReading_hook31
  ext π
  simp only [Set.mem_ofPred_eq]
  change (∀ a b, _) ↔ _
  simp only [reading_hook31, reading_hook31_transpose]
  rw [separates_hook31_iff]
  constructor
  · intro hπ
    let σ : Equiv.Perm (Fin 4) := if π 3 = 1 then 1 else Equiv.swap 0 1
    have hσ : σ⁻¹ (π 3) = 1 := by
      rcases hπ with hπ | hπ <;> simp [σ, hπ]
    refine ⟨σ, ?_, (hook31.transposeReading h)⁻¹ * σ⁻¹ * π, ?_,
      by simp only [mul_assoc, mul_inv_cancel_left]⟩
    · change ∀ a, _ = _
      intro a
      simp only [reading_hook31_transpose]
      by_cases h1 : π 3 = 1
      · simp [σ, h1]
      · simp only [σ, h1, if_false]
        fin_cases a <;> decide
    · change ∀ a, _ = _
      have h3 : ((hook31.transposeReading h)⁻¹ * σ⁻¹ * π) 3 = 3 := by
        simp only [Equiv.Perm.mul_apply, hσ, Equiv.Perm.inv_eq_iff_eq, hπ₀]
      intro a
      simp only [reading_hook31]
      have key : ((hook31.transposeReading h)⁻¹ * σ⁻¹ * π) a = 3 ↔ a = 3 :=
        ⟨fun e => Equiv.injective _ (e.trans h3.symm), fun e => e ▸ h3⟩
      generalize ((hook31.transposeReading h)⁻¹ * σ⁻¹ * π) a = b at key
      fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨σ, hσ, ρ, hρ, rfl⟩
    have hρ3 : ρ 3 = 3 := by
      have := hρ 3
      simp only [reading_hook31] at this
      generalize ρ 3 = b at this
      fin_cases b <;> simp_all
    have hσ1 := hσ 1
    simp only [reading_hook31_transpose] at hσ1
    simp only [Equiv.Perm.mul_apply, hρ3, hπ₀]
    generalize σ 1 = b at hσ1
    fin_cases b <;> simp_all

/-- `(3, 1)` is just separable from `(2, 1, 1)`. Here `R((3, 1))` and `R((2, 1, 1))` are both
nontrivial and differ, so this tells the product orders apart: the separating set is
`R((2, 1, 1)) * π_λ * R((3, 1))`, whereas every `ρ * π_λ * σ` with `ρ ∈ R((3, 1))`,
`σ ∈ R((2, 1, 1))` sends `2` to `3` (0-indexed `1 ↦ 2`) and `Equiv.swap 1 3` separates. -/
theorem isJustSeparable_hook31 : hook31.IsJustSeparable :=
  justSeparates_hook31 rfl _

/-- `(1, 1) <lex (2)`: the first rows have lengths `1 < 2`. -/
theorem lexLT_colDiagram_rowDiagram : (colDiagram 2).LexLT (rowDiagram 2) := by
  have r : (rowDiagram 2).rowLen 0 = 2 := rowLen_eq fun k => by simp [mem_rowDiagram]
  have c : (colDiagram 2).rowLen 0 = 1 := rowLen_eq fun k => by simp [mem_colDiagram]
  show Pi.Lex (· < ·) (· < ·) _ _
  refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  show (colDiagram 2).rowLen 0 < (rowDiagram 2).rowLen 0
  omega

/-- Not `(2) <lex (1, 1)`. -/
theorem not_lexLT_rowDiagram_colDiagram : ¬ (rowDiagram 2).LexLT (colDiagram 2) := by
  have r : (rowDiagram 2).rowLen 0 = 2 := rowLen_eq fun k => by simp [mem_rowDiagram]
  have c : (colDiagram 2).rowLen 0 = 1 := rowLen_eq fun k => by simp [mem_colDiagram]
  rintro ⟨i, hi, hlt⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have : (rowDiagram 2).rowLen 0 < (colDiagram 2).rowLen 0 := hlt
    omega
  · have : (rowDiagram 2).rowLen 0 = (colDiagram 2).rowLen 0 := hi 0 hpos
    omega

/-- The order is strict: no diagram is below itself. -/
theorem not_lexLT_self (μ : YoungDiagram) : ¬ μ.LexLT μ :=
  lt_irrefl (toLex μ.rowLen)

/-- The cells of `(2, 1)` as a set: `{(0, 0), (0, 1), (1, 0)}`. -/
theorem coe_hook21 : (hook21 : Set (ℕ × ℕ)) = {(0, 0), (0, 1), (1, 0)} := by
  ext c; simp [mem_hook21]

/-- The standard tableau `1 2 / 3` of shape `(2, 1)`: the source's row-reading tableau
`T((2, 1))` (its `T(λ)`, numbering the cells `1, …, n` along the rows), written with an explicit
entry function. A genuine model: two rows, three cells, entries a bijection onto `{1, 2, 3}`. -/
def hookTableau : StandardYoungTableau hook21 where
  entry i j := if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 0)
    else if i = 1 then (if j = 0 then 3 else 0) else 0
  row_weak' {i j1 j2} hj h2 := by
    rw [mem_hook21] at h2
    rcases h2 with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      try dsimp only
    all_goals split_ifs <;> omega
  col_strict' {i1 i2 j} hi h2 := by
    rw [mem_hook21] at h2
    rcases h2 with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact absurd hi (Nat.not_lt_zero _)
    · exact absurd hi (Nat.not_lt_zero _)
    · obtain rfl : i1 = 0 := by omega
      decide
  zeros' {i j} h := by
    rw [mem_hook21] at h
    try dsimp only
    split_ifs <;> simp_all
  bijOn' := by
    rw [coe_hook21, card_hook21]
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun m hm => ?_⟩
    · rcases hc with rfl | rfl | rfl <;> exact Set.mem_Icc.2 ⟨by decide, by decide⟩
    · rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first | rfl | exact absurd hcd (by decide)
    · obtain ⟨h1, h3⟩ := hm
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · exact ⟨(0, 0), by simp, by decide⟩
      · exact ⟨(0, 1), by simp, by decide⟩
      · exact ⟨(1, 0), by simp, by decide⟩

/-- The other standard tableau of shape `(2, 1)`: `1 3 / 2` (the hook shape has `f^λ = 2`
standard tableaux; this one is not the row-reading tableau). A second genuine model. -/
def hookTableau' : StandardYoungTableau hook21 where
  entry i j := if i = 0 then (if j = 0 then 1 else if j = 1 then 3 else 0)
    else if i = 1 then (if j = 0 then 2 else 0) else 0
  row_weak' {i j1 j2} hj h2 := by
    rw [mem_hook21] at h2
    rcases h2 with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      try dsimp only
    all_goals split_ifs <;> omega
  col_strict' {i1 i2 j} hi h2 := by
    rw [mem_hook21] at h2
    rcases h2 with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact absurd hi (Nat.not_lt_zero _)
    · exact absurd hi (Nat.not_lt_zero _)
    · obtain rfl : i1 = 0 := by omega
      decide
  zeros' {i j} h := by
    rw [mem_hook21] at h
    try dsimp only
    split_ifs <;> simp_all
  bijOn' := by
    rw [coe_hook21, card_hook21]
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun m hm => ?_⟩
    · rcases hc with rfl | rfl | rfl <;> exact Set.mem_Icc.2 ⟨by decide, by decide⟩
    · rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first | rfl | exact absurd hcd (by decide)
    · obtain ⟨h1, h3⟩ := hm
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · exact ⟨(0, 0), by simp, by decide⟩
      · exact ⟨(1, 0), by simp, by decide⟩
      · exact ⟨(0, 1), by simp, by decide⟩

/-- The single-box tableau of shape `(1)`, entry `1`: the DEGENERATE witness (one cell), the
row-reading tableau `T((1))`. -/
def boxTableau : StandardYoungTableau (rowDiagram 1) :=
  rowReadingTableau (rowDiagram 1)

/-- `hookTableau` is `1 2 / 3`. -/
theorem hookTableau_entries :
    hookTableau.entry 0 0 = 1 ∧ hookTableau.entry 0 1 = 2 ∧ hookTableau.entry 1 0 = 3 := by
  decide

/-- `hookTableau'` is `1 3 / 2`. -/
theorem hookTableau'_entries :
    hookTableau'.entry 0 0 = 1 ∧ hookTableau'.entry 0 1 = 3 ∧ hookTableau'.entry 1 0 = 2 := by
  decide

/-- The two standard tableaux of shape `(2, 1)` differ (at the cell `(0, 1)`), so the
structure has at least `f^{(2, 1)} = 2` distinct terms on this shape. -/
theorem hookTableau_ne : hookTableau ≠ hookTableau' := by
  intro h
  have h01 : hookTableau.entry 0 1 = hookTableau'.entry 0 1 := by rw [h]
  exact absurd h01 (by decide)

/-- `hookTableau` is the module's row-reading tableau `T((2, 1))`, cell by cell (the
source's `T(λ)` for `λ = (2, 1)`); off `μ` both vanish. -/
theorem hookTableau_eq_rowReading (i j : ℕ) :
    hookTableau.entry i j = (rowReadingTableau hook21).entry i j := by
  by_cases h : (i, j) ∈ hook21
  · rw [mem_hook21] at h
    obtain ⟨e0, e1, e2⟩ := rowReadingTableau_hook21
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · rw [e0]; decide
    · rw [e1]; decide
    · rw [e2]; decide
  · rw [hookTableau.zeros' h, (rowReadingTableau hook21).zeros' h]

/-- The single-box tableau has entry `1`. -/
theorem boxTableau_entry : boxTableau.entry 0 0 = 1 :=
  standardYoungTableau_rowDiagram_one boxTableau

/-- Mathlib agreement for the Young diagram of a partition: for `λ_1 ≥ ⋯ ≥ λ_k > 0`, given as
the list `w`, the diagram `ofRowLens w hw` has a cell at `(i, j)` (0-indexed) exactly when
`i < k` and `j < λ_{i+1}`; its `i`-th row has `λ_{i+1}` cells, its row lengths are `w`, it has
`|λ| = Σ λ_i` cells, and the partition `(0)` (the empty list) gives the empty diagram `⊥`.

Catalogue: qt-def-young-diagram. -/
theorem youngDiagram_agreement (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) :
    (∀ i j, (i, j) ∈ ofRowLens w hw ↔ ∃ h : i < w.length, j < w[i]) ∧
      (∀ i (h : i < w.length), (ofRowLens w hw).rowLen i = w[i]) ∧
      (ofRowLens w hw).rowLens = w ∧
      (ofRowLens w hw).cells.card = w.sum ∧
      (w = [] → ofRowLens w hw = (⊥ : YoungDiagram)) := by
  have key : ∀ v : List ℕ, (YoungDiagram.cellsOfRowLens v).card = v.sum := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_map, ih,
        Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul, List.sum_cons]
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_map] at h1 h2
      obtain ⟨⟨i', j'⟩, -, he⟩ := h2
      simp only [Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map,
        Prod.mk.injEq] at he
      omega
  refine ⟨fun i j => mem_ofRowLens, fun i h => ?_, rowLens_ofRowLens_eq_self hpos, key w, ?_⟩
  · simpa using rowLen_ofRowLens (hw := hw) ⟨i, h⟩
  · rintro rfl
    exact YoungDiagram.ext rfl

/-- Mathlib agreement for the conjugate `λ∨`: `YoungDiagram.transpose` has `(i, j) ∈ λ∨` exactly
when `(j, i) ∈ λ`, so the rows of `λ∨` are the columns of `λ`; and (0-indexed) the `j`-th row
of `λ∨` has `#{i : λ_i > j}` cells, i.e. `(λ∨)_j = #{i : λ_i ≥ j}` in the source's indexing.

Catalogue: qt-not-conjugate-partition. -/
theorem transpose_agreement (μ : YoungDiagram) :
    (∀ i j, (i, j) ∈ μ.transpose ↔ (j, i) ∈ μ) ∧
      (∀ j, μ.transpose.rowLen j = μ.colLen j) ∧
      (∀ j, μ.transpose.rowLen j =
        ((Finset.range (μ.colLen 0)).filter (fun i => j < μ.rowLen i)).card) := by
  refine ⟨fun i j => mem_transpose, rowLen_transpose μ, fun j => ?_⟩
  have hfilter : (Finset.range (μ.colLen 0)).filter (fun i => j < μ.rowLen i) =
      Finset.range (μ.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    exact ⟨And.right, fun h => ⟨h.trans_le (μ.colLen_anti 0 j (Nat.zero_le j)), h⟩⟩
  rw [rowLen_transpose, hfilter, Finset.card_range]

end YoungDiagram.Sanity

/-! ### The example `ν = (4, 2, 1)` of the source, and general laws -/

namespace ComplementaryLemmas.YoungReading

open YoungDiagram YoungDiagram.Sanity

/-- The cells of `ν = (4, 2, 1)` in the order of their numbers in `T(ν)`. -/
theorem reading_421 (h : (ofRowLens [4, 2, 1] (by decide)).cells.card = 7) (a : Fin 7) :
    ofLex ((ofRowLens [4, 2, 1] (by decide)).readingEquiv h a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0)] a := by
  refine readingEquiv_eq h _ (fun a => ?_) ?_ a
  · rw [mem_ofRowLens]
    revert a
    decide
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

/-- The cells of `ν∨ = (3, 2, 1, 1)` in the order of their numbers in `T(ν∨)`. -/
theorem reading_421_transpose (h : (ofRowLens [4, 2, 1] (by decide)).transpose.cells.card = 7)
    (a : Fin 7) :
    ofLex ((ofRowLens [4, 2, 1] (by decide)).transpose.readingEquiv h a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (3, 0)] a := by
  refine readingEquiv_eq h _ (fun a => ?_) ?_ a
  · rw [mem_transpose, mem_ofRowLens]
    revert a
    decide
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]

/-- The tableau `T(ν)` for `ν = (4, 2, 1)`, with `0` off the diagram. -/
theorem rowReadingTableau_421 (i : Fin 3) (j : Fin 4) :
    (rowReadingTableau (ofRowLens [4, 2, 1] (by decide))).entry i j =
      ![![1, 2, 3, 4], ![5, 6, 0, 0], ![7, 0, 0, 0]] i j := by
  have h : (ofRowLens [4, 2, 1] (by decide)).cells.card = 7 := rfl
  have e := fun a : Fin 7 => rowReadingTableau_entry _ h a
  have z : ∀ i j, (i, j) ∉ ofRowLens [4, 2, 1] (by decide) →
      (rowReadingTableau (ofRowLens [4, 2, 1] (by decide))).entry i j = 0 :=
    fun _ _ => (rowReadingTableau _).zeros'
  simp only [reading_421 h] at e
  fin_cases i <;> fin_cases j
  exacts [e 0, e 1, e 2, e 3, e 4, e 5, z _ _ (by simp [mem_ofRowLens]),
    z _ _ (by simp [mem_ofRowLens]), e 6, z _ _ (by simp [mem_ofRowLens]),
    z _ _ (by simp [mem_ofRowLens]), z _ _ (by simp [mem_ofRowLens])]

/-- For `ν = (4, 2, 1)` the permutation `π_ν` is the cycle `(2 4 7 3 6 5)`, here counted from
`0`. -/
theorem transposeReading_421 (h : (ofRowLens [4, 2, 1] (by decide)).cells.card = 7) :
    (ofRowLens [4, 2, 1] (by decide)).transposeReading h = [1, 3, 6, 2, 5, 4].formPerm := by
  refine Equiv.ext fun a => ((ofRowLens [4, 2, 1] (by decide)).transpose.readingEquiv
    ((card_cells_transpose _).trans h)).injective (Subtype.ext (ofLex.injective ?_))
  rw [transposeReading_spec, reading_421, reading_421_transpose]
  revert a
  decide

/-- The group `R(μ)` is generated by the transpositions `(i i+1)` of neighbours in a row of
`T(μ)`. -/
theorem rowStabilizer_generators (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    μ.rowStabilizer h = Subgroup.closure {π | ∃ a b : Fin n, (a : ℕ) + 1 = b ∧
      (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).1 = (ofLex (μ.readingEquiv h b : ℕ ×ₗ ℕ)).1 ∧
      π = Equiv.swap a b} :=
  YoungSeparation.rowStabilizer_eq_closure μ h

/-- For `ν = (4, 2, 1)` the group `R(ν)` is generated by `(1 2)`, `(2 3)`, `(3 4)` and `(5 6)`, here
counted from `0`. -/
theorem rowStabilizer_421 (h : (ofRowLens [4, 2, 1] (by decide)).cells.card = 7) :
    (ofRowLens [4, 2, 1] (by decide)).rowStabilizer h = Subgroup.closure
      {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 4 5} := by
  rw [rowStabilizer_generators]
  congr 1
  ext π
  simp only [reading_421, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, hab, hrow, rfl⟩
    revert a b
    decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, rfl, rfl, rfl⟩
    · exact ⟨1, 2, rfl, rfl, rfl⟩
    · exact ⟨2, 3, rfl, rfl, rfl⟩
    · exact ⟨4, 5, rfl, rfl, rfl⟩

/-- The permutations that separate `μ` from its conjugate are the products of `π_μ` with elements
of `R(μ)`, applied before it, and of `R(μ∨)`, applied after it. -/
theorem separates_transpose_iff (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n)
    (π : Equiv.Perm (Fin n)) :
    μ.Separates μ.transpose h ((card_cells_transpose μ).trans h) π ↔
      ∃ σ ∈ μ.transpose.rowStabilizer ((card_cells_transpose μ).trans h),
        ∃ ρ ∈ μ.rowStabilizer h, π = σ * μ.transposeReading h * ρ :=
  Set.ext_iff.1 (YoungSeparation.justSeparates_transposeReading μ h) π

/-- A Young diagram and the conjugate of a lexicographically smaller one of the same size are
inseparable (Lemma 3.1 of the source). -/
theorem inseparable_of_lexLT {μ ν : YoungDiagram} (hlt : ν.LexLT μ)
    (hcard : μ.cells.card = ν.cells.card) : μ.Inseparable ν.transpose :=
  YoungSeparation.inseparable_of_lexLT hlt hcard

/-- The hook length of a cell counts the cells to its right in its row, those below it in its column
and the cell itself. -/
theorem hookLength_eq_card {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.hookLength c =
      (μ.cells.filter fun d => d.1 = c.1 ∧ c.2 ≤ d.2 ∨ d.2 = c.2 ∧ c.1 < d.1).card := by
  obtain ⟨i, j⟩ := c
  have hi := mem_iff_lt_rowLen.1 hc
  have hj := mem_iff_lt_colLen.1 hc
  have hS : (μ.cells.filter fun d => d.1 = i ∧ j ≤ d.2 ∨ d.2 = j ∧ i < d.1) =
      {i} ×ˢ Finset.Ico j (μ.rowLen i) ∪ Finset.Ioo i (μ.colLen j) ×ˢ {j} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_cells, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_Ico, Finset.mem_Ioo]
    constructor
    · rintro ⟨hd, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
      · exact Or.inl ⟨rfl, hb, mem_iff_lt_rowLen.1 hd⟩
      · exact Or.inr ⟨⟨ha, mem_iff_lt_colLen.1 hd⟩, rfl⟩
    · rintro (⟨rfl, hb, hd⟩ | ⟨⟨ha, hd⟩, rfl⟩)
      · exact ⟨mem_iff_lt_rowLen.2 hd, Or.inl ⟨rfl, hb⟩⟩
      · exact ⟨mem_iff_lt_colLen.2 hd, Or.inr ⟨rfl, ha⟩⟩
  rw [hS, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, Nat.card_Ico, Nat.card_Ioo, hookLength]
  · dsimp only
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_Ioo] at h1 h2
    omega

/-- The hook lengths of the cells of `(4, 2, 1)`, with `0` off the diagram. -/
theorem hookLength_421 (i : Fin 3) (j : Fin 4) :
    (ofRowLens [4, 2, 1] (by decide)).hookLength (i, j) =
      ![![6, 4, 2, 1], ![3, 1, 0, 0], ![1, 0, 0, 0]] i j := by
  have r : ∀ i : Fin 3, (ofRowLens [4, 2, 1] (by decide)).rowLen i = ![4, 2, 1] i := fun i =>
    rowLen_eq fun k => by fin_cases i <;> simp [mem_ofRowLens]
  have c : ∀ j : Fin 4, (ofRowLens [4, 2, 1] (by decide)).colLen j = ![3, 2, 1, 1] j := fun j =>
    colLen_eq fun k => by
      rw [mem_ofRowLens]
      rcases k with _ | _ | _ | k <;> fin_cases j <;> simp
  simp only [hookLength, r, c]
  revert i j
  decide

end ComplementaryLemmas.YoungReading
