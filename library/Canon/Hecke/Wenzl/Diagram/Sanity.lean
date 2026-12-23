import Canon.Hecke.Wenzl.Diagram
import Canon.Skein.Hecke.MarkovTrace

/-!
# Tests for Wenzl's `(k, ℓ)`-diagrams

The diagrams `Λ^{(N, K + N)}` of the Andersen–Ueno construction are the `(N, N + K)`-diagrams.
A row of `n` boxes is one exactly for `n ≤ ℓ - k`, a column exactly for at most `k` boxes, every
rectangle with `k` rows is one, and the hook `(2, 1)` is a `(2, 3)`-diagram although the row
`(2)` inside it is none, so the diagrams are not closed under passing to smaller diagrams.
Among the diagrams with fewer than `k` rows those of at most `ℓ - k` columns are the
`(k, ℓ)`-diagrams, and attaching a column of `k` boxes keeps the condition.
-/

namespace YoungDiagram.WenzlDiagramSanity

/-- The `(N, N + K)`-diagrams are the admissible diagrams `Λ^{(N, K + N)}`. -/
theorem isWenzlDiagram_iff_mem_wenzlAdmissible (N K : ℕ) (μ : YoungDiagram) :
    μ.IsWenzlDiagram N (N + K) ↔ μ ∈ wenzlAdmissible N K := by
  simp only [IsWenzlDiagram, wenzlAdmissible, Set.mem_ofPred_eq]
  omega

/-- The rectangle with `r` rows of length `c`. -/
def rect (r c : ℕ) : YoungDiagram where
  cells := Finset.range r ×ˢ Finset.range c
  isLowerSet := fun a b hba ha => by
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha ⊢
    exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩

/-- The cells of a rectangle. -/
theorem mem_rect {r c i j : ℕ} : (i, j) ∈ rect r c ↔ i < r ∧ j < c := by
  rw [← mem_cells]; simp [rect]

/-- The length of a row of a rectangle. -/
theorem rowLen_rect (r c i : ℕ) : (rect r c).rowLen i = if i < r then c else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_rect]
  split_ifs with h <;> simp [h]

/-- The length of the first column of a rectangle. -/
theorem colLen_rect (r c : ℕ) : (rect r c).colLen 0 = if 0 < c then r else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_colLen, mem_rect]
  split_ifs with h <;> simp [h]

/-- The hook with rows of lengths `2` and `1`. -/
def hook : YoungDiagram where
  cells := {(0, 0), (0, 1), (1, 0)}
  isLowerSet := fun a b hba ha => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, Prod.mk_le_mk] at hba ha ⊢
    omega

/-- The cells of the hook. -/
theorem mem_hook {i j : ℕ} : (i, j) ∈ hook ↔ i + j ≤ 1 := by
  rw [← mem_cells]; simp [hook]; omega

/-- The rows of the hook. -/
theorem rowLen_hook (i : ℕ) : hook.rowLen i = 2 - i := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_hook]
  omega

/-- The first column of the hook. -/
theorem colLen_hook : hook.colLen 0 = 2 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_colLen, mem_hook]
  omega

/-- The empty diagram is a `(k, ℓ)`-diagram. -/
theorem isWenzlDiagram_rect_zero {k ℓ : ℕ} (h : k ≤ ℓ) : (rect 0 0).IsWenzlDiagram k ℓ := by
  simp [IsWenzlDiagram, rowLen_rect, colLen_rect, h]

/-- A row of `n` boxes is a `(k, ℓ)`-diagram exactly for `n ≤ ℓ - k`. -/
theorem isWenzlDiagram_row {k ℓ n : ℕ} (hk : 2 ≤ k) (h : k ≤ ℓ) :
    (rect 1 n).IsWenzlDiagram k ℓ ↔ n ≤ ℓ - k := by
  have h1 : ¬k - 1 < 1 := by omega
  simp only [IsWenzlDiagram, rowLen_rect, colLen_rect, if_neg h1, if_pos Nat.one_pos]
  split_ifs <;> omega

/-- A column of `n` boxes, for `ℓ > k`, is a `(k, ℓ)`-diagram exactly for `n ≤ k`. -/
theorem isWenzlDiagram_column {k ℓ n : ℕ} (h : k < ℓ) :
    (rect n 1).IsWenzlDiagram k ℓ ↔ n ≤ k := by
  simp only [IsWenzlDiagram, rowLen_rect, colLen_rect, if_pos Nat.one_pos]
  split_ifs <;> omega

/-- Every rectangle with `k` rows is a `(k, ℓ)`-diagram, so there are diagrams with any multiple of
`k` boxes. -/
theorem isWenzlDiagram_rect {k ℓ m : ℕ} (hk : 1 ≤ k) (h : k ≤ ℓ) :
    (rect k m).IsWenzlDiagram k ℓ := by
  simp only [IsWenzlDiagram, rowLen_rect, colLen_rect]
  split_ifs <;> omega

/-- The hook `(2, 1)` is a `(2, 3)`-diagram, as `2 - 1 ≤ 1`. -/
theorem isWenzlDiagram_hook : hook.IsWenzlDiagram 2 3 := by
  simp [IsWenzlDiagram, rowLen_hook, colLen_hook]

/-- The row of two boxes inside the hook is not a `(2, 3)`-diagram. -/
theorem not_isWenzlDiagram_row_two : ¬(rect 1 2).IsWenzlDiagram 2 3 := by
  rw [isWenzlDiagram_row le_rfl (by omega)]
  omega

/-- A diagram with fewer than `k` rows is a `(k, ℓ)`-diagram exactly when its first row has at most
`ℓ - k` boxes, that is when it is admissible. -/
theorem isWenzlDiagram_iff_mem_admissible (N K : ℕ) {μ : YoungDiagram} (h : μ.colLen 0 < N) :
    μ.IsWenzlDiagram N (N + K) ↔ μ ∈ admissible N K := by
  have h0 : μ.rowLen (N - 1) = 0 := Nat.eq_zero_of_not_pos fun hp => by
    have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hp)
    omega
  simp only [IsWenzlDiagram, admissible, Set.mem_ofPred_eq, h0]
  omega

/-- Attaching columns of `k` boxes on the left keeps a `(k, ℓ)`-diagram one: if every row of `ν`
among the first `k` is `l` boxes longer than that of `μ`. -/
theorem isWenzlDiagram_attach_columns {k ℓ l : ℕ} {μ ν : YoungDiagram} (hk : 1 ≤ k)
    (hμ : μ.IsWenzlDiagram k ℓ) (hc : ν.colLen 0 ≤ k)
    (hν : ∀ i < k, ν.rowLen i = μ.rowLen i + l) : ν.IsWenzlDiagram k ℓ := by
  obtain ⟨-, h⟩ := hμ
  refine ⟨hc, ?_⟩
  rw [hν 0 hk, hν (k - 1) (by omega)]
  omega

end YoungDiagram.WenzlDiagramSanity
