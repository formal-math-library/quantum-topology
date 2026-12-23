/-
Tests for the label sets of the orthogonal and symplectic fusion categories and for the
one-box rule.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.BoxRule.IsingRule
import Canon.Lemmas.BoxRule.ThreeThree
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.OrthogonalLabels
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.TambaraYamagami.Basic.Sanity
import Canon.TensorCat.Grothendieck.Sanity
import Canon.TensorCat.Ising

namespace TubaWenzl

open YoungDiagram

/-! ### The label sets -/

/-- The empty diagram belongs to every symplectic label set. -/
theorem bot_mem_symplecticLabels (N M : ℕ) : ⊥ ∈ symplecticLabels N M := by
  show (⊥ : YoungDiagram).colLen 0 ≤ N ∧ (⊥ : YoungDiagram).rowLen 0 ≤ M
  rw [colLen_bot, rowLen_bot]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The empty diagram belongs to every ortho-symplectic label set. -/
theorem bot_mem_orthoSymplecticLabels (N M : ℕ) : ⊥ ∈ orthoSymplecticLabels N M := by
  show (⊥ : YoungDiagram).colLen 0 + (⊥ : YoungDiagram).colLen 1 ≤ N ∧
    (⊥ : YoungDiagram).rowLen 0 ≤ M
  rw [colLen_bot, colLen_bot, rowLen_bot]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The empty diagram belongs to every orthogonal label set. -/
theorem bot_mem_orthogonalLabels (N M : ℕ) : ⊥ ∈ orthogonalLabels N M := by
  show (⊥ : YoungDiagram).colLen 0 + (⊥ : YoungDiagram).colLen 1 ≤ N ∧
    (⊥ : YoungDiagram).rowLen 0 + (⊥ : YoungDiagram).rowLen 1 ≤ M
  rw [colLen_bot, colLen_bot, rowLen_bot, rowLen_bot]
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The one-box diagram is a symplectic label exactly when `N` and `M` are positive. -/
theorem box_mem_symplecticLabels_iff (N M : ℕ) :
    ofRowLens [1] (by decide) ∈ symplecticLabels N M ↔ 1 ≤ N ∧ 1 ≤ M := by
  show (ofRowLens [1] _).colLen 0 ≤ N ∧ (ofRowLens [1] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (m := 0) (by decide) (by decide),
    rowLen_eq_succ (m := 0) (by decide) (by decide)]

/-- The row of three boxes has one row and three columns. -/
theorem row_three_mem_symplecticLabels_iff (N M : ℕ) :
    ofRowLens [3] (by decide) ∈ symplecticLabels N M ↔ 1 ≤ N ∧ 3 ≤ M := by
  show (ofRowLens [3] _).colLen 0 ≤ N ∧ (ofRowLens [3] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (m := 0) (by decide) (by decide),
    rowLen_eq_succ (m := 2) (by decide) (by decide)]

/-- The hook with three boxes has two rows and two columns. -/
theorem hook_mem_symplecticLabels_iff (N M : ℕ) :
    ofRowLens [2, 1] (by decide) ∈ symplecticLabels N M ↔ 2 ≤ N ∧ 2 ≤ M := by
  show (ofRowLens [2, 1] _).colLen 0 ≤ N ∧ (ofRowLens [2, 1] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (m := 1) (by decide) (by decide),
    rowLen_eq_succ (m := 1) (by decide) (by decide)]

/-- The column of three boxes has three rows and one column. -/
theorem col_three_mem_symplecticLabels_iff (N M : ℕ) :
    ofRowLens [1, 1, 1] (by decide) ∈ symplecticLabels N M ↔ 3 ≤ N ∧ 1 ≤ M := by
  show (ofRowLens [1, 1, 1] _).colLen 0 ≤ N ∧ (ofRowLens [1, 1, 1] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (m := 2) (by decide) (by decide),
    rowLen_eq_succ (m := 0) (by decide) (by decide)]

/-- The row of three boxes has two boxes in its first two columns and three in its first two
rows. -/
theorem row_three_mem_orthogonalLabels_iff (N M : ℕ) :
    ofRowLens [3] (by decide) ∈ orthogonalLabels N M ↔ 2 ≤ N ∧ 3 ≤ M := by
  show (ofRowLens [3] _).colLen 0 + (ofRowLens [3] _).colLen 1 ≤ N ∧
    (ofRowLens [3] _).rowLen 0 + (ofRowLens [3] _).rowLen 1 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 0) (by decide) (by decide),
    colLen_eq_succ (j := 1) (m := 0) (by decide) (by decide),
    rowLen_eq_succ (i := 0) (m := 2) (by decide) (by decide),
    rowLen_eq_zero (i := 1) (by decide)]

/-- The hook with three boxes has three boxes in its first two columns and three in its first
two rows. -/
theorem hook_mem_orthogonalLabels_iff (N M : ℕ) :
    ofRowLens [2, 1] (by decide) ∈ orthogonalLabels N M ↔ 3 ≤ N ∧ 3 ≤ M := by
  show (ofRowLens [2, 1] _).colLen 0 + (ofRowLens [2, 1] _).colLen 1 ≤ N ∧
    (ofRowLens [2, 1] _).rowLen 0 + (ofRowLens [2, 1] _).rowLen 1 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 1) (by decide) (by decide),
    colLen_eq_succ (j := 1) (m := 0) (by decide) (by decide),
    rowLen_eq_succ (i := 0) (m := 1) (by decide) (by decide),
    rowLen_eq_succ (i := 1) (m := 0) (by decide) (by decide)]

/-- The column of three boxes has three boxes in its first two columns and two in its first
two rows. -/
theorem col_three_mem_orthogonalLabels_iff (N M : ℕ) :
    ofRowLens [1, 1, 1] (by decide) ∈ orthogonalLabels N M ↔ 3 ≤ N ∧ 2 ≤ M := by
  show (ofRowLens [1, 1, 1] _).colLen 0 + (ofRowLens [1, 1, 1] _).colLen 1 ≤ N ∧
    (ofRowLens [1, 1, 1] _).rowLen 0 + (ofRowLens [1, 1, 1] _).rowLen 1 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 2) (by decide) (by decide),
    colLen_eq_zero (j := 1) (by decide),
    rowLen_eq_succ (i := 0) (m := 0) (by decide) (by decide),
    rowLen_eq_succ (i := 1) (m := 0) (by decide) (by decide)]

/-- The row of three boxes is an ortho-symplectic label when `2 ≤ N` and `3 ≤ M`. -/
theorem row_three_mem_orthoSymplecticLabels_iff (N M : ℕ) :
    ofRowLens [3] (by decide) ∈ orthoSymplecticLabels N M ↔ 2 ≤ N ∧ 3 ≤ M := by
  show (ofRowLens [3] _).colLen 0 + (ofRowLens [3] _).colLen 1 ≤ N ∧
    (ofRowLens [3] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 0) (by decide) (by decide),
    colLen_eq_succ (j := 1) (m := 0) (by decide) (by decide),
    rowLen_eq_succ (i := 0) (m := 2) (by decide) (by decide)]

/-- The hook with three boxes is an ortho-symplectic label when `3 ≤ N` and `2 ≤ M`. -/
theorem hook_mem_orthoSymplecticLabels_iff (N M : ℕ) :
    ofRowLens [2, 1] (by decide) ∈ orthoSymplecticLabels N M ↔ 3 ≤ N ∧ 2 ≤ M := by
  show (ofRowLens [2, 1] _).colLen 0 + (ofRowLens [2, 1] _).colLen 1 ≤ N ∧
    (ofRowLens [2, 1] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 1) (by decide) (by decide),
    colLen_eq_succ (j := 1) (m := 0) (by decide) (by decide),
    rowLen_eq_succ (i := 0) (m := 1) (by decide) (by decide)]

/-- The column of three boxes is an ortho-symplectic label when `3 ≤ N` and `1 ≤ M`. -/
theorem col_three_mem_orthoSymplecticLabels_iff (N M : ℕ) :
    ofRowLens [1, 1, 1] (by decide) ∈ orthoSymplecticLabels N M ↔ 3 ≤ N ∧ 1 ≤ M := by
  show (ofRowLens [1, 1, 1] _).colLen 0 + (ofRowLens [1, 1, 1] _).colLen 1 ≤ N ∧
    (ofRowLens [1, 1, 1] _).rowLen 0 ≤ M ↔ _
  rw [colLen_eq_succ (j := 0) (m := 2) (by decide) (by decide),
    colLen_eq_zero (j := 1) (by decide),
    rowLen_eq_succ (i := 0) (m := 0) (by decide) (by decide)]

/-- An orthogonal label is an ortho-symplectic label. -/
theorem orthogonalLabels_subset (N M : ℕ) :
    orthogonalLabels N M ⊆ orthoSymplecticLabels N M :=
  fun _ h => ⟨h.1, le_trans (Nat.le_add_right _ _) h.2⟩

/-- An ortho-symplectic label is a symplectic label. -/
theorem orthoSymplecticLabels_subset (N M : ℕ) :
    orthoSymplecticLabels N M ⊆ symplecticLabels N M :=
  fun _ h => ⟨le_trans (Nat.le_add_right _ _) h.1, h.2⟩

/-- Transposing a diagram exchanges the two parameters of the symplectic label sets. -/
theorem transpose_mem_symplecticLabels_iff (N M : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ symplecticLabels N M ↔ μ ∈ symplecticLabels M N := by
  show μ.transpose.colLen 0 ≤ N ∧ μ.transpose.rowLen 0 ≤ M ↔ μ.colLen 0 ≤ M ∧ μ.rowLen 0 ≤ N
  rw [colLen_transpose, rowLen_transpose, and_comm]

/-- Transposing a diagram exchanges the two parameters of the orthogonal label sets. -/
theorem transpose_mem_orthogonalLabels_iff (N M : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ orthogonalLabels N M ↔ μ ∈ orthogonalLabels M N := by
  show μ.transpose.colLen 0 + μ.transpose.colLen 1 ≤ N ∧
    μ.transpose.rowLen 0 + μ.transpose.rowLen 1 ≤ M ↔
    μ.colLen 0 + μ.colLen 1 ≤ M ∧ μ.rowLen 0 + μ.rowLen 1 ≤ N
  rw [colLen_transpose, colLen_transpose, rowLen_transpose, rowLen_transpose, and_comm]

/-- The symplectic label sets are finite. -/
theorem finite_symplecticLabels (N M : ℕ) : (symplecticLabels N M).Finite :=
  (finite_setOf_cells_subset (Finset.range N ×ˢ Finset.range M)).subset
    fun _ h => cells_subset_of_colLen_le_of_rowLen_le h.1 h.2

/-- The ortho-symplectic label sets are finite. -/
theorem finite_orthoSymplecticLabels (N M : ℕ) : (orthoSymplecticLabels N M).Finite :=
  (finite_symplecticLabels N M).subset (orthoSymplecticLabels_subset N M)

/-- The orthogonal label sets are finite. -/
theorem finite_orthogonalLabels (N M : ℕ) : (orthogonalLabels N M).Finite :=
  (finite_orthoSymplecticLabels N M).subset (orthogonalLabels_subset N M)

/-- With at most one row allowed, the symplectic labels are the one-row diagrams with at most
`M` boxes. -/
theorem symplecticLabels_one (M : ℕ) : symplecticLabels 1 M = hrow '' Set.Iic M := by
  ext μ
  constructor
  · intro h
    exact ⟨μ.rowLen 0, h.2, (eq_hrow_of_colLen_le_one h.1).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨colLen_hrow_le m, (rowLen_hrow m).le.trans hm⟩

/-- The symplectic label sets grow with both parameters. -/
theorem symplecticLabels_mono {N N' M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    symplecticLabels N M ⊆ symplecticLabels N' M' :=
  fun _ h => ⟨h.1.trans hN, h.2.trans hM⟩

/-- The ortho-symplectic label sets grow with both parameters. -/
theorem orthoSymplecticLabels_mono {N N' M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    orthoSymplecticLabels N M ⊆ orthoSymplecticLabels N' M' :=
  fun _ h => ⟨h.1.trans hN, h.2.trans hM⟩

/-- The orthogonal label sets grow with both parameters. -/
theorem orthogonalLabels_mono {N N' M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    orthogonalLabels N M ⊆ orthogonalLabels N' M' :=
  fun _ h => ⟨h.1.trans hN, h.2.trans hM⟩

/-- Without the restriction on the rows, the symplectic labels are the diagrams with at most
`N` rows, the permissible diagrams of the symplectic group of rank `N`. -/
theorem iUnion_symplecticLabels (N : ℕ) :
    ⋃ M, symplecticLabels N M = {μ : YoungDiagram | μ.colLen 0 ≤ N} := by
  ext μ
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨μ.rowLen 0, h, le_rfl⟩⟩

/-- Without the restriction on the rows, the ortho-symplectic labels are the diagrams with at
most `N` boxes in the first two columns, the permissible diagrams of the orthogonal group. -/
theorem iUnion_orthoSymplecticLabels (N : ℕ) :
    ⋃ M, orthoSymplecticLabels N M = {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ N} := by
  ext μ
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨μ.rowLen 0, h, le_rfl⟩⟩

/-- Without the restriction on the rows, the orthogonal labels are the diagrams with at most
`N` boxes in the first two columns, the permissible diagrams of the orthogonal group. -/
theorem iUnion_orthogonalLabels (N : ℕ) :
    ⋃ M, orthogonalLabels N M = {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ N} := by
  ext μ
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨μ.rowLen 0 + μ.rowLen 1, h, le_rfl⟩⟩

/-- A row of `n` boxes is a symplectic label exactly when it is empty, or one row and `n`
columns are allowed. -/
theorem row_mem_symplecticLabels_iff (N M n : ℕ) :
    ofRowLens [n + 1] (sortedGE_singleton _) ∈ symplecticLabels N M ↔ 1 ≤ N ∧ n + 1 ≤ M := by
  have e := rowLen_zero_ofRowLens_singleton (n + 1) (sortedGE_singleton _)
  have c : (ofRowLens [n + 1] (sortedGE_singleton _)).colLen 0 = 1 :=
    colLen_eq_succ (mem_ofRowLens_singleton.mpr ⟨rfl, Nat.succ_pos n⟩)
      fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
  show _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [e, c]

/-- A row of `n + 2` boxes has two boxes in its first two columns: it is an ortho-symplectic
label exactly when `2 ≤ N` and `n + 2 ≤ M`. -/
theorem row_mem_orthoSymplecticLabels_iff (N M n : ℕ) :
    ofRowLens [n + 2] (sortedGE_singleton _) ∈ orthoSymplecticLabels N M ↔
      2 ≤ N ∧ n + 2 ≤ M := by
  have e := rowLen_zero_ofRowLens_singleton (n + 2) (sortedGE_singleton _)
  have c : (ofRowLens [n + 2] (sortedGE_singleton _)).colLen 0 = 1 :=
    colLen_eq_succ (mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩)
      fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
  have d : (ofRowLens [n + 2] (sortedGE_singleton _)).colLen 1 = 1 :=
    colLen_eq_succ (mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩)
      fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
  show _ + _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [e, c, d]

/-- A row of `n + 2` boxes is an orthogonal label exactly when `2 ≤ N` and `n + 2 ≤ M`. -/
theorem row_mem_orthogonalLabels_iff (N M n : ℕ) :
    ofRowLens [n + 2] (sortedGE_singleton _) ∈ orthogonalLabels N M ↔ 2 ≤ N ∧ n + 2 ≤ M := by
  have e := rowLen_zero_ofRowLens_singleton (n + 2) (sortedGE_singleton _)
  have r := rowLen_one_ofRowLens_singleton (n + 2) (sortedGE_singleton _)
  have c : (ofRowLens [n + 2] (sortedGE_singleton _)).colLen 0 = 1 :=
    colLen_eq_succ (mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩)
      fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
  have d : (ofRowLens [n + 2] (sortedGE_singleton _)).colLen 1 = 1 :=
    colLen_eq_succ (mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩)
      fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
  show _ + _ ≤ _ ∧ _ + _ ≤ _ ↔ _
  rw [e, r, c, d]

/-- The diagram `[M, 1]` has `M + 1` boxes in its first two rows and so is no orthogonal label
for the parameter `M`. -/
theorem row_box_notMem_orthogonalLabels (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ofRowLens [M, 1] (sortedGE_pair hM) ∉ orthogonalLabels N M := by
  rintro ⟨-, hx⟩
  rw [rowLen_zero_ofRowLens_pair, rowLen_one_ofRowLens_pair] at hx
  omega

/-! ### Adding and removing a box -/

/-- The relation of differing by one box is symmetric. -/
theorem adjacent_symm {μ ν : YoungDiagram} (h : Adjacent μ ν) : Adjacent ν μ :=
  Or.symm h

/-- No diagram differs from itself by one box. -/
theorem not_adjacent_self (μ : YoungDiagram) : ¬ Adjacent μ μ := by
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega

/-- The only diagram one box away from the empty diagram is the one-box diagram. -/
theorem adjacent_bot_iff (ν : YoungDiagram) :
    Adjacent ⊥ ν ↔ ν = ofRowLens [1] (by decide) :=
  oneBox_bot_iff ν

/-- The diagrams one box away from the one-box diagram are the empty diagram, the row of two
boxes and the column of two boxes. -/
theorem adjacent_box_iff (ν : YoungDiagram) :
    Adjacent (ofRowLens [1] (by decide)) ν ↔
      ν = ⊥ ∨ ν = ofRowLens [2] (by decide) ∨ ν = ofRowLens [1, 1] (by decide) :=
  oneBox_box_iff ν

/-- Two one-row diagrams differ by one box exactly when their lengths differ by one. -/
theorem adjacent_hrow_iff (a b : ℕ) : Adjacent (hrow a) (hrow b) ↔ b = a + 1 ∨ a = b + 1 := by
  unfold Adjacent
  rw [hrow_le_hrow, hrow_le_hrow, card_hrow, card_hrow]
  omega

/-- Only finitely many diagrams differ from a given one by one box, so the sum in the one-box
rule is a finite sum. -/
theorem finite_setOf_adjacent (μ : YoungDiagram) : {ν | Adjacent μ ν}.Finite :=
  finite_setOf_oneBox μ


/-- For the one-row label sets, the sum of the one-box rule at the row of `m` boxes runs over
the rows with `m + 1` and `m - 1` boxes, as far as they are labels. -/
theorem finsum_adjacent_hrow {A : Type*} [AddCommMonoid A] (M m : ℕ) (f : YoungDiagram → A) :
    ∑ᶠ ν ∈ {ν | ν ∈ symplecticLabels 1 M ∧ Adjacent (hrow m) ν}, f ν =
      ∑ᶠ a ∈ {a | a ≤ M ∧ (a = m + 1 ∨ m = a + 1)}, f (hrow a) := by
  have hset : {ν | ν ∈ symplecticLabels 1 M ∧ Adjacent (hrow m) ν} =
      hrow '' {a | a ≤ M ∧ (a = m + 1 ∨ m = a + 1)} := by
    ext ν
    rw [symplecticLabels_one]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hadj⟩
      exact ⟨a, ⟨ha, (adjacent_hrow_iff m a).mp hadj⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hadj⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (adjacent_hrow_iff m a).mpr hadj⟩
  rw [hset]
  refine finsum_mem_image fun a _ a' _ haa' => ?_
  have := congrArg YoungDiagram.card haa'
  rwa [card_hrow, card_hrow] at this


/-- Transposing both diagrams preserves the relation of differing by one box. -/
theorem adjacent_transpose_transpose_iff (μ ν : YoungDiagram) :
    Adjacent μ.transpose ν.transpose ↔ Adjacent μ ν := by
  unfold Adjacent
  rw [transpose_le_iff, transpose_le_iff, card_transpose, card_transpose]

/-- The diagrams one box away from the column of `m + 1` boxes are the column of `m + 2`
boxes, the diagram with columns of `m + 1` boxes and of one box, and the column of `m`
boxes. -/
theorem adjacent_col_iff (m : ℕ) (ν : YoungDiagram) :
    Adjacent (ofRowLens [m + 1] (sortedGE_singleton _)).transpose ν ↔
      ν = (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ∨
      ν = (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∨
      ν = (ofRowLens [m] (sortedGE_singleton _)).transpose := by
  rw [← transpose_transpose ν, adjacent_transpose_transpose_iff, transpose_eq_iff, transpose_eq_iff,
    transpose_eq_iff, ofRowLens_singleton, ofRowLens_singleton, ofRowLens_singleton]
  exact oneBox_hrow_succ_iff m ν.transpose

/-- The column of `m + 2` boxes, the diagram with columns of `m + 1` boxes and of one box,
and the column of `m` boxes are three different diagrams. -/
theorem col_ne (m : ℕ) :
    (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ≠
        (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∧
      (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ≠
        (ofRowLens [m] (sortedGE_singleton _)).transpose ∧
      (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ≠
        (ofRowLens [m] (sortedGE_singleton _)).transpose := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := transpose_eq_iff.mp h
    have hmem : (0, m + 1) ∈ ofRowLens [m + 2] (sortedGE_singleton _) :=
      mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩
    rw [h', mem_ofRowLens_pair] at hmem
    simp at hmem
  · have h' := transpose_eq_iff.mp h
    have hmem : (0, m + 1) ∈ ofRowLens [m + 2] (sortedGE_singleton _) :=
      mem_ofRowLens_singleton.mpr ⟨rfl, by omega⟩
    rw [h', mem_ofRowLens_singleton] at hmem
    simp at hmem
  · have h' := transpose_eq_iff.mp h
    have hmem : (1, 0) ∈ ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m)) :=
      mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by decide⟩)
    rw [h', mem_ofRowLens_singleton] at hmem
    simp at hmem

/-- A column with at most `N` boxes is a symplectic label, if one column is allowed. -/
theorem col_mem_symplecticLabels {N M k : ℕ} (hk : k ≤ N) (hM : 1 ≤ M) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∈ symplecticLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  have c := colLen_zero_ofRowLens_singleton_le k (sortedGE_singleton _)
  rw [transpose_mem_symplecticLabels_iff]
  exact ⟨by omega, by omega⟩

/-- A column with more than `N` boxes is not a symplectic label. -/
theorem col_notMem_symplecticLabels {N M k : ℕ} (hk : N < k) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∉ symplecticLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  rw [transpose_mem_symplecticLabels_iff]
  rintro ⟨-, hx⟩
  omega

/-- The diagram `[2, 1^m]`, with columns of `m + 1` boxes and of one box, is a symplectic
label when `m + 1 ≤ N` and two columns are allowed. -/
theorem hook_col_mem_symplecticLabels {N M m : ℕ} (hm : m + 1 ≤ N) (hM : 2 ≤ M) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      symplecticLabels N M := by
  have e := rowLen_zero_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have c := colLen_zero_ofRowLens_pair_le (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  rw [transpose_mem_symplecticLabels_iff]
  exact ⟨by omega, by omega⟩

/-- A column with at most `N` boxes is an ortho-symplectic label, if one column is allowed. -/
theorem col_mem_orthoSymplecticLabels {N M k : ℕ} (hk : k ≤ N) (hM : 1 ≤ M) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∈ orthoSymplecticLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  have r := rowLen_one_ofRowLens_singleton k (sortedGE_singleton _)
  have c := colLen_zero_ofRowLens_singleton_le k (sortedGE_singleton _)
  show _ + _ ≤ _ ∧ _ ≤ _
  rw [colLen_transpose, colLen_transpose, rowLen_transpose]
  exact ⟨by omega, by omega⟩

/-- A column with more than `N` boxes is not an ortho-symplectic label. -/
theorem col_notMem_orthoSymplecticLabels {N M k : ℕ} (hk : N < k) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∉ orthoSymplecticLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  intro hx
  have hx' := hx.1
  rw [colLen_transpose, colLen_transpose] at hx'
  omega

/-- The diagram `[2, 1^m]` has `m + 2` boxes in its first two columns: it is an
ortho-symplectic label exactly when `m + 2 ≤ N` and two columns are allowed. -/
theorem hook_col_mem_orthoSymplecticLabels_iff (N M m : ℕ) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      orthoSymplecticLabels N M ↔ m + 2 ≤ N ∧ 2 ≤ M := by
  have e := rowLen_zero_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have r := rowLen_one_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have c := colLen_zero_ofRowLens_pair_one m (sortedGE_pair (Nat.le_add_left 1 m))
  show _ + _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [colLen_transpose, colLen_transpose, rowLen_transpose]
  omega

/-- A column with at most `N` boxes is an orthogonal label, if two boxes are allowed in the
first two rows. -/
theorem col_mem_orthogonalLabels {N M k : ℕ} (hk : k ≤ N) (hM : 2 ≤ M) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∈ orthogonalLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  have r := rowLen_one_ofRowLens_singleton k (sortedGE_singleton _)
  have c := colLen_zero_ofRowLens_singleton_le k (sortedGE_singleton _)
  have d := colLen_one_ofRowLens_singleton_le k (sortedGE_singleton _)
  rw [transpose_mem_orthogonalLabels_iff]
  exact ⟨by omega, by omega⟩

/-- A column with more than `N` boxes is not an orthogonal label. -/
theorem col_notMem_orthogonalLabels {N M k : ℕ} (hk : N < k) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∉ orthogonalLabels N M := by
  have e := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton _)
  have r := rowLen_one_ofRowLens_singleton k (sortedGE_singleton _)
  rw [transpose_mem_orthogonalLabels_iff]
  rintro ⟨-, hx⟩
  omega

/-- The diagram `[2, 1^m]` is an orthogonal label when `m + 2 ≤ N` and three boxes are
allowed in the first two rows. -/
theorem hook_col_mem_orthogonalLabels {N M m : ℕ} (hm : m + 2 ≤ N) (hM : 3 ≤ M) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      orthogonalLabels N M := by
  have e := rowLen_zero_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have r := rowLen_one_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have c := colLen_zero_ofRowLens_pair_le (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have d := colLen_one_ofRowLens_pair_one_le (m + 1) (sortedGE_pair (Nat.le_add_left 1 m))
  rw [transpose_mem_orthogonalLabels_iff]
  exact ⟨by omega, by omega⟩

/-- The diagram `[2, 1^m]` with more than `N` boxes in its first two columns is not an
orthogonal label. -/
theorem hook_col_notMem_orthogonalLabels {N M m : ℕ} (hm : N < m + 2) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∉
      orthogonalLabels N M := by
  have e := rowLen_zero_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  have r := rowLen_one_ofRowLens_pair (m + 1) 1 (sortedGE_pair (Nat.le_add_left 1 m))
  rw [transpose_mem_orthogonalLabels_iff]
  rintro ⟨-, hx⟩
  omega


/-- The diagrams one box away from the row of two boxes are the row of three boxes, the hook
with three boxes and the one-box diagram. -/
theorem adjacent_row_two_iff (ν : YoungDiagram) :
    Adjacent (ofRowLens [2] (by decide)) ν ↔
      ν = ofRowLens [3] (by decide) ∨ ν = ofRowLens [2, 1] (by decide) ∨
        ν = ofRowLens [1] (by decide) := by
  have h := oneBox_hrow_succ_iff 1 ν
  rw [← ofRowLens_singleton (1 + 1) (by decide), ← ofRowLens_singleton (1 + 2) (by decide),
    hrow_one] at h
  exact h

/-- The diagrams one box away from the column of two boxes are the column of three boxes, the
hook with three boxes and the one-box diagram. -/
theorem adjacent_col_two_iff (ν : YoungDiagram) :
    Adjacent (ofRowLens [1, 1] (by decide)) ν ↔
      ν = ofRowLens [1, 1, 1] (by decide) ∨ ν = ofRowLens [2, 1] (by decide) ∨
        ν = ofRowLens [1] (by decide) := by
  have h := adjacent_col_iff 1 ν
  rw [show (ofRowLens [1 + 1] (sortedGE_singleton _)).transpose = ofRowLens [1, 1] (by decide)
      from YoungDiagram.ext (by decide),
    show (ofRowLens [1 + 2] (sortedGE_singleton _)).transpose = ofRowLens [1, 1, 1] (by decide)
      from YoungDiagram.ext (by decide),
    show (ofRowLens [1 + 1, 1] (sortedGE_pair (Nat.le_add_left 1 1))).transpose =
      ofRowLens [2, 1] (by decide) from YoungDiagram.ext (by decide),
    show (ofRowLens [1] (sortedGE_singleton _)).transpose = ofRowLens [1] (by decide)
      from YoungDiagram.ext (by decide)] at h
  exact h


/-- The diagrams one box away from the row of three boxes are the row of four boxes, the
diagram with rows of three boxes and of one box, and the row of two boxes. -/
theorem adjacent_row_three_iff (ν : YoungDiagram) :
    Adjacent (ofRowLens [3] (by decide)) ν ↔
      ν = ofRowLens [4] (by decide) ∨ ν = ofRowLens [3, 1] (by decide) ∨
        ν = ofRowLens [2] (by decide) := by
  have h := oneBox_hrow_succ_iff 2 ν
  rw [← ofRowLens_singleton (2 + 1) (by decide), ← ofRowLens_singleton (2 + 2) (by decide),
    ← ofRowLens_singleton 2 (by decide)] at h
  exact h

/-- The hook with three boxes has five neighbours: three arise by adding a box, in the first
row, in the second row or in a third row, and two by removing a box, the row and the column of
two boxes. -/
theorem adjacent_hook_iff (ν : YoungDiagram) :
    Adjacent (ofRowLens [2, 1] (by decide)) ν ↔
      ν = ofRowLens [3, 1] (by decide) ∨ ν = ofRowLens [2, 2] (by decide) ∨
        ν = ofRowLens [2, 1, 1] (by decide) ∨ ν = ofRowLens [2] (by decide) ∨
        ν = ofRowLens [1, 1] (by decide) :=
  oneBox_hook_iff ν

/-! ### One more label for the orthogonal label sets

The diagram `[M, 1, …, 1]` with `N - 1` rows, the union of the row of `M` boxes and the column
of `N - 1` boxes, is the diagram of the orthogonal group for the representation of the row of
`M` boxes tensored with the determinant. It is not an orthogonal label. For `4 ≤ N` its only
neighbour among the orthogonal labels is the diagram `[M - 1, 1, …, 1]`; for `N = 3` it is
`[M, 1]`, a neighbour of the row of `M` boxes as well, and with it the orthogonal label set
becomes the ortho-symplectic one. The diagram `[M - 1, 2]` has the single neighbour
`[M - 1, 1]` among the orthogonal labels for `N = 3`. -/

/-- The cells of the union of the row of `M` boxes and the column of `K` boxes. -/
theorem mem_row_sup_col {M K : ℕ} {c : ℕ × ℕ} :
    c ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [K] (sortedGE_singleton K)).transpose ↔
      c.1 = 0 ∧ c.2 < M ∨ c.2 = 0 ∧ c.1 < K := by
  rw [mem_sup, mem_transpose, mem_ofRowLens_singleton, mem_ofRowLens_singleton]
  rfl

/-- For `3 ≤ N` the diagram `[M, 1, …, 1]` with `N - 1` rows is not an orthogonal label: its
first two rows have `M + 1` boxes. It is the diagram of the orthogonal group for the
representation of the row of `M` boxes twisted by the determinant. -/
theorem row_sup_col_notMem_orthogonalLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) :
    ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ∉ orthogonalLabels N M := by
  rintro ⟨-, h⟩
  have h0 : M - 1 < (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).rowLen 0 :=
    mem_iff_lt_rowLen.mp (mem_row_sup_col.mpr (Or.inl ⟨rfl, by simp only; omega⟩))
  have h1 : 1 ≤ (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).rowLen 1 :=
    mem_iff_lt_rowLen.mp (mem_row_sup_col.mpr (Or.inr ⟨rfl, by simp only; omega⟩))
  omega

/-- For `3 ≤ N` and `2 ≤ M` the diagram `[M, 1, …, 1]` with `N - 1` rows is an ortho-symplectic
label: its first two columns have `N` boxes and its first row has `M`. -/
theorem row_sup_col_mem_orthoSymplecticLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ∈
      orthoSymplecticLabels N M := by
  refine ⟨?_, rowLen_le_iff.mpr fun hc => ?_⟩
  · have h0 : (ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).colLen 0 ≤ N - 1 :=
      colLen_le_iff.mpr fun hc => by
        rcases mem_row_sup_col.mp hc with h | h
        · simp only at h; omega
        · exact lt_irrefl _ h.2
    have h1 : (ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).colLen 1 ≤ 1 :=
      colLen_le_iff.mpr fun hc => by
        rcases mem_row_sup_col.mp hc with h | h
        · exact one_ne_zero h.1
        · exact one_ne_zero h.1
    omega
  · rcases mem_row_sup_col.mp hc with h | h
    · exact lt_irrefl _ h.2
    · simp only at h; omega

/-- For `4 ≤ N` and `2 ≤ M` the diagram `[M, 1, …, 1]` with `N - 1` rows has a single
neighbour among the orthogonal labels, the diagram `[M - 1, 1, …, 1]` with `N - 1` rows. -/
theorem adjacent_row_sup_col_iff {N M : ℕ} (hN : 4 ≤ N) (hM : 2 ≤ M) {ν : YoungDiagram}
    (hν : ν ∈ orthogonalLabels N M) :
    Adjacent (ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose) ν ↔
      ν = ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose := by
  have hcells : (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells =
      insert (0, M - 1) (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells := by
    ext c
    rw [Finset.mem_insert, mem_cells, mem_cells, mem_row_sup_col, mem_row_sup_col,
      Prod.ext_iff]
    simp only
    omega
  have hnot : ((0, M - 1) : ℕ × ℕ) ∉ (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells := by
    rw [mem_cells, mem_row_sup_col]
    simp only
    omega
  have hcard : (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).card =
      (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).card + 1 := by
    unfold YoungDiagram.card
    rw [hcells, Finset.card_insert_of_notMem hnot]
  have h0 : ((0, M - 1) : ℕ × ℕ) ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose :=
    mem_row_sup_col.mpr (Or.inl ⟨rfl, by simp only; omega⟩)
  have h1 : ((1, 0) : ℕ × ℕ) ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose :=
    mem_row_sup_col.mpr (Or.inr ⟨rfl, by simp only; omega⟩)
  have h2 : ((2, 0) : ℕ × ℕ) ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose :=
    mem_row_sup_col.mpr (Or.inr ⟨rfl, by simp only; omega⟩)
  -- a label that contains the top cell of the first row has an empty second row
  have key : ((0, M - 1) : ℕ × ℕ) ∈ ν → ((1, 0) : ℕ × ℕ) ∉ ν := fun hc hc' => by
    have r0 : M - 1 < ν.rowLen 0 := mem_iff_lt_rowLen.mp hc
    have r1 : 0 < ν.rowLen 1 := mem_iff_lt_rowLen.mp hc'
    have := hν.2
    omega
  constructor
  · rintro (⟨hle, -⟩ | ⟨hle, hc⟩)
    · exact absurd (hle h1) (key (hle h0))
    · have hnotmem : ((0, M - 1) : ℕ × ℕ) ∉ ν := fun hc0 => by
        have h1' := key hc0
        have h2' : ((2, 0) : ℕ × ℕ) ∉ ν := fun h => h1' (ν.up_left_mem (by decide) le_rfl h)
        have hsub : ν.cells ⊆ ((ofRowLens [M] (sortedGE_singleton M) ⊔
            (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells.erase
              (1, 0)).erase (2, 0) := by
          intro c hc'
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, ?_⟩⟩
          · exact h2' (h ▸ (mem_cells c).mp hc')
          · exact h1' (h ▸ (mem_cells c).mp hc')
          · exact (mem_cells c).mpr (hle ((mem_cells c).mp hc'))
        have := Finset.card_le_card hsub
        have e1 := Finset.card_erase_add_one ((mem_cells _).mpr h1)
        have e2 := Finset.card_erase_add_one
          (Finset.mem_erase.mpr ⟨by decide, (mem_cells _).mpr h2⟩ :
            ((2, 0) : ℕ × ℕ) ∈ (ofRowLens [M] (sortedGE_singleton M) ⊔
              (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells.erase (1, 0))
        unfold YoungDiagram.card at hc
        omega
      have hsub : ν.cells ⊆ (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
          (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).cells := by
        intro c hc'
        have hmem := (mem_cells c).mpr (hle ((mem_cells c).mp hc'))
        rw [hcells, Finset.mem_insert] at hmem
        rcases hmem with rfl | h'
        · exact absurd ((mem_cells _).mp hc') hnotmem
        · exact h'
      refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub ?_)
      unfold YoungDiagram.card at hc hcard
      omega
  · rintro rfl
    refine Or.inr ⟨fun c hc' => ?_, hcard⟩
    have := (mem_cells c).mpr hc'
    exact (mem_cells c).mp (hcells ▸ Finset.mem_insert_of_mem this)

/-- For `N = 3` the diagram `[M, 1, …, 1]` with `N - 1` rows is the diagram `[M, 1]`. -/
theorem row_sup_col_two {M : ℕ} (hM : 1 ≤ M) :
    ofRowLens [M] (sortedGE_singleton M) ⊔ (ofRowLens [3 - 1] (sortedGE_singleton _)).transpose =
      ofRowLens [M, 1] (sortedGE_pair hM) := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [mem_cells, mem_cells, mem_row_sup_col, mem_ofRowLens_pair]
  omega

/-- The row of `M` boxes and the diagram `[M, 1]` differ by one box. -/
theorem adjacent_row_pair_one {M : ℕ} (hM : 1 ≤ M) :
    Adjacent (ofRowLens [M] (sortedGE_singleton M)) (ofRowLens [M, 1] (sortedGE_pair hM)) := by
  have hcells : (ofRowLens [M, 1] (sortedGE_pair hM)).cells =
      insert (1, 0) (ofRowLens [M] (sortedGE_singleton M)).cells := by
    ext c
    rw [Finset.mem_insert, mem_cells, mem_cells, mem_ofRowLens_pair, mem_ofRowLens_singleton,
      Prod.ext_iff]
    simp only
    omega
  have hnot : ((1, 0) : ℕ × ℕ) ∉ (ofRowLens [M] (sortedGE_singleton M)).cells := by
    rw [mem_cells, mem_ofRowLens_singleton]
    simp
  refine Or.inl ⟨fun c hc => ?_, ?_⟩
  · exact (mem_cells c).mp (hcells ▸ Finset.mem_insert_of_mem ((mem_cells c).mpr hc))
  · unfold YoungDiagram.card
    rw [hcells, Finset.card_insert_of_notMem hnot]

/-- For `N = 3` the orthogonal label set together with the diagram `[M, 1]` is the
ortho-symplectic label set with the same parameters. -/
theorem insert_orthogonalLabels_three {M : ℕ} (hM : 2 ≤ M) :
    insert (ofRowLens [M, 1] (sortedGE_pair (by omega))) (orthogonalLabels 3 M) =
      orthoSymplecticLabels 3 M := by
  ext μ
  constructor
  · rintro (rfl | h)
    · obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
      refine ⟨?_, ?_⟩
      · rw [colLen_zero_ofRowLens_pair_one]
        have := colLen_one_ofRowLens_pair_one_le (a + 1) (sortedGE_pair (by omega))
        omega
      · rw [rowLen_zero_ofRowLens_pair]
    · exact ⟨h.1, le_trans (Nat.le_add_right _ _) h.2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : μ.rowLen 0 + μ.rowLen 1 ≤ M
    · exact Or.inr ⟨h1, h⟩
    · left
      have h10 : (1, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
      have hc0 : 1 < μ.colLen 0 := mem_iff_lt_colLen.mp h10
      have h11 : (1, 1) ∉ μ := fun hc => by
        have := mem_iff_lt_colLen.mp hc
        omega
      have hr1 : μ.rowLen 1 = 1 := rowLen_eq_succ h10 h11
      have hr0 : μ.rowLen 0 = M := by omega
      have h01 : (0, 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
      have hc1 : 0 < μ.colLen 1 := mem_iff_lt_colLen.mp h01
      have h20 : (2, 0) ∉ μ := fun hc => by
        have := mem_iff_lt_colLen.mp hc
        omega
      refine YoungDiagram.ext (Finset.ext fun c => ?_)
      obtain ⟨i, j⟩ := c
      rw [mem_cells, mem_cells, mem_ofRowLens_pair, mem_iff_lt_rowLen]
      rcases i with _ | _ | i
      · rw [hr0]; simp
      · rw [hr1]; simp
      · have : μ.rowLen (i + 2) = 0 :=
          rowLen_eq_zero fun hc => h20 (μ.up_left_mem (by omega) le_rfl hc)
        rw [this]; simp

/-- For `3 ≤ M` the union of the row of `M - 1` boxes and the square of four boxes is the
diagram `[M - 1, 2]`. -/
theorem row_sup_square {M : ℕ} (hM : 3 ≤ M) :
    ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔ ofRowLens [2, 2] (by decide) =
      ofRowLens [M - 1, 2] (sortedGE_pair (by omega)) := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [mem_cells, mem_cells, mem_sup, mem_ofRowLens_singleton, mem_ofRowLens_pair,
    mem_ofRowLens_pair]
  omega

/-- The diagram `[M - 1, 2]` is not an orthogonal label for `N = 3`: its first two columns
have four boxes. -/
theorem row_sup_square_notMem_orthogonalLabels {M : ℕ} (hM : 3 ≤ M) :
    ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔ ofRowLens [2, 2] (by decide) ∉
      orthogonalLabels 3 M := by
  rw [row_sup_square hM]
  rintro ⟨h, -⟩
  have h0 : 2 ≤ (ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega))).colLen 0 :=
    mem_iff_lt_colLen.mp (mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by decide⟩))
  have h1 : 2 ≤ (ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega))).colLen 1 :=
    mem_iff_lt_colLen.mp (mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by decide⟩))
  omega

/-- Among the orthogonal labels for `N = 3`, the diagram `[M - 1, 2]` has the single
neighbour `[M - 1, 1]`. -/
theorem adjacent_row_sup_square_iff {M : ℕ} (hM : 3 ≤ M) {ν : YoungDiagram}
    (hν : ν ∈ orthogonalLabels 3 M) :
    Adjacent (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔ ofRowLens [2, 2] (by decide)) ν ↔
      ν = ofRowLens [M - 1, 1] (sortedGE_pair (by omega)) := by
  rw [row_sup_square hM]
  have hcells : (ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega))).cells =
      insert (1, 1) (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).cells := by
    ext c
    rw [Finset.mem_insert, mem_cells, mem_cells, mem_ofRowLens_pair, mem_ofRowLens_pair,
      Prod.ext_iff]
    simp only
    omega
  have hnot : ((1, 1) : ℕ × ℕ) ∉
      (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).cells := by
    rw [mem_cells, mem_ofRowLens_pair]
    simp
  have hcard : (ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega))).card =
      (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).card + 1 := by
    unfold YoungDiagram.card
    rw [hcells, Finset.card_insert_of_notMem hnot]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega)) :=
    mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by decide⟩)
  have h11 : ((1, 1) : ℕ × ℕ) ∈ ofRowLens [M - 1, 2] (sortedGE_pair (b := 2) (by omega)) :=
    mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by decide⟩)
  have key : ((1, 1) : ℕ × ℕ) ∉ ν := fun hc => by
    have h0 : 1 < ν.colLen 0 := mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (by decide) hc)
    have h1 : 1 < ν.colLen 1 := mem_iff_lt_colLen.mp hc
    have := hν.1
    omega
  constructor
  · rintro (⟨hle, -⟩ | ⟨hle, hc⟩)
    · exact absurd (hle h11) key
    · have hsub : ν.cells ⊆
          (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).cells := by
        intro c hc'
        have hmem := (mem_cells c).mpr (hle ((mem_cells c).mp hc'))
        rw [hcells, Finset.mem_insert] at hmem
        rcases hmem with rfl | h'
        · exact absurd ((mem_cells _).mp hc') key
        · exact h'
      refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub ?_)
      unfold YoungDiagram.card at hc hcard
      omega
  · rintro rfl
    refine Or.inr ⟨fun c hc' => ?_, hcard⟩
    have := (mem_cells c).mpr hc'
    exact (mem_cells c).mp (hcells ▸ Finset.mem_insert_of_mem this)

/-! ### The completed orthogonal label set

For `N` and `M` at least `3` the completed label set adds one diagram to the orthogonal labels,
`[M - 1, 2, 1, …, 1]` with `N - 1` rows. Like the diagram `[M, 1, …, 1]` above for `4 ≤ N`, it has
the single neighbour `[M - 1, 1, …, 1]`. -/

/-- The cells of the union of the row of `M` boxes, the column of `K` boxes and the square of
four boxes. -/
theorem mem_row_sup_col_sup_square {M K i j : ℕ} :
    (i, j) ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [K] (sortedGE_singleton K)).transpose ⊔ ofRowLens [2, 2] (by decide) ↔
      (i = 0 ∧ j < M ∨ j = 0 ∧ i < K) ∨ i < 2 ∧ j < 2 := by
  rw [mem_sup, mem_row_sup_col, mem_ofRowLens_pair]
  omega

/-- For `N` and `M` at least `3` the completed label set has exactly one diagram more than the
orthogonal one, `[M - 1, 2, 1, …, 1]` with `N - 1` rows. -/
theorem completedLabels_eq_insert_sup {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    completedLabels N M = insert (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ⊔ ofRowLens [2, 2] (by decide))
      (orthogonalLabels N M) := by
  ext μ
  rw [completedLabels, Set.mem_union, Set.mem_insert_iff, or_comm, Set.mem_ofPred_eq]
  refine or_congr ⟨fun ⟨c₀, c₁, r₀, r₁⟩ => ?_, ?_⟩ Iff.rfl
  · refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
    rw [mem_cells, mem_cells, mem_row_sup_col_sup_square]
    rcases i with _ | _ | i
    · rw [mem_iff_lt_rowLen, r₀]; omega
    · rw [mem_iff_lt_rowLen, r₁]; omega
    · rcases j with _ | j
      · rw [mem_iff_lt_colLen, c₀]; omega
      · refine iff_of_false (fun h => ?_) (by omega)
        have := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.le_add_left 1 j) h)
        omega
  · rintro rfl
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
    refine ⟨colLen_eq_succ (m := n + 1) ?_ ?_, colLen_eq_succ ?_ ?_,
      rowLen_eq_succ (m := m + 1) ?_ ?_, rowLen_eq_succ ?_ ?_⟩ <;>
      rw [mem_row_sup_col_sup_square] <;> omega

/-- The further diagram is not an orthogonal label. -/
theorem row_sup_col_sup_square_notMem_orthogonalLabels {N M : ℕ} (hN : 3 ≤ N) :
    ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ⊔ ofRowLens [2, 2] (by decide) ∉
      orthogonalLabels N M := by
  rintro ⟨h, -⟩
  have h0 := mem_iff_lt_colLen.1 ((mem_row_sup_col_sup_square (M := M - 1) (K := N - 1)
    (i := N - 2) (j := 0)).2 (by omega))
  have h1 := mem_iff_lt_colLen.1 ((mem_row_sup_col_sup_square (M := M - 1) (K := N - 1)
    (i := 1) (j := 1)).2 (by omega))
  omega

/-- For `N < 3` or `M < 3` nothing is added. -/
theorem completedLabels_of_lt {N M : ℕ} (h : N < 3 ∨ M < 3) :
    completedLabels N M = orthogonalLabels N M := by
  refine Set.union_eq_self_of_subset_right fun μ ⟨c₀, c₁, r₀, r₁⟩ => ?_
  have hc := μ.colLen_anti 0 1 (by omega)
  have hr := μ.rowLen_anti 0 1 (by omega)
  omega

/-- Among the completed labels, the further diagram has the single neighbour
`[M - 1, 1, …, 1]` with `N - 1` rows. -/
theorem adjacent_row_sup_col_sup_square_iff {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {ν : YoungDiagram} (hν : ν ∈ completedLabels N M) :
    Adjacent (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ⊔
        ofRowLens [2, 2] (by decide)) ν ↔
      ν = ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose := by
  set κ := ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
    (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose with hκ
  have hcells : (κ ⊔ ofRowLens [2, 2] (by decide)).cells = insert (1, 1) κ.cells := by
    ext ⟨i, j⟩
    rw [Finset.mem_insert, mem_cells, mem_cells, hκ, mem_row_sup_col_sup_square, mem_row_sup_col,
      Prod.mk.injEq]
    omega
  have hnot : ((1, 1) : ℕ × ℕ) ∉ κ.cells := by
    rw [mem_cells, hκ, mem_row_sup_col]
    simp
  have hcard : (κ ⊔ ofRowLens [2, 2] (by decide)).card = κ.card + 1 := by
    unfold YoungDiagram.card
    rw [hcells, Finset.card_insert_of_notMem hnot]
  constructor
  · intro hadj
    rw [completedLabels_eq_insert_sup hN hM] at hν
    rcases hν with rfl | ⟨hc, hr⟩
    · exact absurd hadj (not_adjacent_self _)
    -- a label that contains the second cell of the diagonal lacks two cells of the edge
    have key : ((1, 1) : ℕ × ℕ) ∈ ν → (N - 2, 0) ∉ ν ∧ (0, M - 2) ∉ ν := fun h => by
      have h0 := mem_iff_lt_colLen.1 h
      have h1 := mem_iff_lt_rowLen.1 h
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := mem_iff_lt_colLen.1 h'
        omega
      · have := mem_iff_lt_rowLen.1 h'
        omega
    have hmem : ∀ i j : ℕ, (i, j) ∈ κ ⊔ ofRowLens [2, 2] (by decide) ↔
        (i = 0 ∧ j < M - 1 ∨ j = 0 ∧ i < N - 1) ∨ i < 2 ∧ j < 2 :=
      fun _ _ => mem_row_sup_col_sup_square
    rcases hadj with ⟨hle, -⟩ | ⟨hle, hc'⟩
    · exact absurd (hle ((hmem _ _).2 (by omega))) (key (hle ((hmem _ _).2 (by omega)))).1
    · have h11 : ((1, 1) : ℕ × ℕ) ∉ ν := fun h => by
        obtain ⟨h0, h1⟩ := key h
        have hsub : ν.cells ⊆ ((κ ⊔ ofRowLens [2, 2] (by decide)).cells.erase
            (N - 2, 0)).erase (0, M - 2) := fun c hc => by
          refine Finset.mem_erase.2 ⟨fun e => h1 (e ▸ (mem_cells c).1 hc), Finset.mem_erase.2
            ⟨fun e => h0 (e ▸ (mem_cells c).1 hc), (mem_cells c).2 (hle ((mem_cells c).1 hc))⟩⟩
        have e := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem] at e
        · have := Finset.card_pos.2 ⟨_, (mem_cells _).2 h⟩
          unfold YoungDiagram.card at hc'
          omega
        · exact (mem_cells _).2 ((hmem _ _).2 (by omega))
        · refine Finset.mem_erase.2 ⟨fun e => ?_, (mem_cells _).2 ((hmem _ _).2 (by omega))⟩
          rw [Prod.mk.injEq] at e
          omega
      refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_)
      · have h := (mem_cells c).2 (hle ((mem_cells c).1 hc))
        rw [hcells, Finset.mem_insert] at h
        exact h.resolve_left fun e => h11 (e ▸ (mem_cells c).1 hc)
      · unfold YoungDiagram.card at hcard hc'
        omega
  · rintro rfl
    exact Or.inr ⟨le_sup_left, hcard⟩

/-- The completed label sets are finite. -/
theorem finite_completedLabels (N M : ℕ) : (completedLabels N M).Finite :=
  (finite_symplecticLabels N M).subset fun _ h => h.elim
    (fun h => orthoSymplecticLabels_subset N M (orthogonalLabels_subset N M h))
    fun ⟨c₀, _, r₀, _⟩ => ⟨c₀.trans_le (Nat.sub_le N 1), r₀.trans_le (Nat.sub_le M 1)⟩

/-- Transposing a diagram exchanges the two parameters of the completed label sets. -/
theorem transpose_mem_completedLabels_iff (N M : ℕ) (μ : YoungDiagram) :
    μ.transpose ∈ completedLabels N M ↔ μ ∈ completedLabels M N := by
  refine or_congr (transpose_mem_orthogonalLabels_iff N M μ) ?_
  show _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  rw [colLen_transpose, colLen_transpose, rowLen_transpose, rowLen_transpose]
  tauto

/-- A column with more than `N` boxes is not a completed label. -/
theorem col_notMem_completedLabels {N M k : ℕ} (hk : N < k) :
    (ofRowLens [k] (sortedGE_singleton _)).transpose ∉ completedLabels N M := by
  rintro (h | ⟨h, -⟩)
  · exact col_notMem_orthogonalLabels hk h
  · rw [colLen_transpose, rowLen_zero_ofRowLens_singleton] at h
    omega

/-- The diagram `[2, 1^m]` with more than `N` boxes in its first two columns is not a completed
label. -/
theorem hook_col_notMem_completedLabels {N M m : ℕ} (hm : N < m + 2) :
    (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∉
      completedLabels N M := by
  rintro (h | ⟨-, h, -⟩)
  · exact hook_col_notMem_orthogonalLabels hm h
  · rw [colLen_transpose, rowLen_one_ofRowLens_pair] at h
    omega

/-! ### Simple objects under the one-box rule -/

section Category

open CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {S : Set YoungDiagram} {X : YoungDiagram → C}

/-- Objects with different labels are not isomorphic. -/
theorem IsBoxRuleLabelling.eq_of_iso (h : IsBoxRuleLabelling S X) {μ ν : YoungDiagram}
    (hμ : μ ∈ S) (hν : ν ∈ S) (e : X μ ≅ X ν) : μ = ν := by
  obtain ⟨κ, -, hκ⟩ := h.2.2.2.2.1 (X μ) (h.2.2.2.1 μ hμ)
  exact (hκ μ ⟨hμ, ⟨Iso.refl _⟩⟩).trans (hκ ν ⟨hν, ⟨e⟩⟩).symm

/-- There are as many simple objects up to isomorphism as labels, so no simple object is without a
label. The vector spaces graded by a group of order four, for instance, have no labelling by two
diagrams. -/
theorem IsBoxRuleLabelling.rank_eq (h : IsBoxRuleLabelling S X) :
    TensorCat.rank C = Nat.card S := by
  refine (Nat.card_congr (Equiv.ofBijective (fun μ : S => Quotient.mk (TensorCat.simpleSetoid C)
    ⟨X μ, h.2.2.2.1 μ μ.2⟩) ⟨fun μ ν hμν => ?_, fun a => ?_⟩)).symm
  · exact (Quotient.exact hμν).elim fun e => Subtype.ext (h.eq_of_iso μ.2 ν.2 e)
  · induction a using Quotient.inductionOn with | h Z => ?_
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := h.2.2.2.2.1 Z.1 Z.2
    exact ⟨⟨μ, hμ⟩, Quotient.sound ⟨e.symm⟩⟩

/-- The object of the one-box diagram is not the unit object: tensoring with the unit object
changes nothing, while the one-box rule replaces every label by its neighbours. -/
theorem IsBoxRuleLabelling.isEmpty_box_iso_unit (h : IsBoxRuleLabelling S X) :
    IsEmpty (X (ofRowLens [1] (by decide)) ≅ 𝟙_ C) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨hb, ⟨f⟩⟩ := h.2.2.2.2.2 _ h.2.1
  have hs : ∀ j : {ν // ν ∈ S ∧ Adjacent (ofRowLens [1] (by decide)) ν}, Simple (X j) :=
    fun j => h.2.2.2.1 j j.2.1
  have := h.2.2.2.1 _ h.2.1
  obtain ⟨j, -, ⟨i⟩⟩ := Simple.exists_unique_of_iso_biproduct _
    ((ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫ f)
  have hj := j.2.2
  rw [← h.eq_of_iso h.2.1 j.2.1 i] at hj
  exact not_adjacent_self _ hj

/-- The unit object is simple. -/
theorem IsBoxRuleLabelling.simple_unit (h : IsBoxRuleLabelling S X) : Simple (𝟙_ C) := by
  obtain ⟨e⟩ := h.2.2.1
  have := h.2.2.2.1 ⊥ h.1
  exact Simple.of_iso e

/-- The empty diagram is the only label of the unit object. -/
theorem IsBoxRuleLabelling.eq_bot_of_iso_unit (h : IsBoxRuleLabelling S X) {μ : YoungDiagram}
    (hμ : μ ∈ S) (e : 𝟙_ C ≅ X μ) : μ = ⊥ := by
  obtain ⟨e0⟩ := h.2.2.1
  exact h.eq_of_iso hμ h.1 (e.symm ≪≫ e0)

/-- The clause on the unit object follows from the others as soon as the unit object is simple
and the hook with three boxes is a label: the object `Z` with `Z ⊗ X ≅ X` has a label whose
only neighbour among the labels is the one-box diagram, and the row and the column of two
boxes have the hook as a second neighbour. So a family with the one-box diagram and the hook
among its labels, simple members, every simple object met exactly once and the one-box rule is
a labelling. -/
theorem isBoxRuleLabelling_of_hook_mem [Simple (𝟙_ C)] (h1 : ofRowLens [1] (by decide) ∈ S)
    (h21 : ofRowLens [2, 1] (by decide) ∈ S) (hs : ∀ μ ∈ S, Simple (X μ))
    (hu : ∀ Z : C, Simple Z → ∃! μ, μ ∈ S ∧ Nonempty (Z ≅ X μ))
    (hr : ∀ μ ∈ S, ∃ _ : HasBiproduct fun ν : {ν // ν ∈ S ∧ Adjacent μ ν} => X ν,
      Nonempty (X μ ⊗ X (ofRowLens [1] (by decide)) ≅
        ⨁ fun ν : {ν // ν ∈ S ∧ Adjacent μ ν} => X ν)) :
    IsBoxRuleLabelling S X := by
  have hinj : ∀ {μ ν : YoungDiagram}, μ ∈ S → ν ∈ S → (X μ ≅ X ν) → μ = ν := by
    intro μ ν hμ hν e
    obtain ⟨κ, -, hκ⟩ := hu (X μ) (hs μ hμ)
    exact (hκ μ ⟨hμ, ⟨Iso.refl _⟩⟩).trans (hκ ν ⟨hν, ⟨e⟩⟩).symm
  obtain ⟨κ, ⟨hκ, ⟨e⟩⟩, -⟩ := hu (𝟙_ C) inferInstance
  obtain ⟨hb, ⟨f⟩⟩ := hr κ hκ
  have hs' : ∀ j : {ν // ν ∈ S ∧ Adjacent κ ν}, Simple (X j) := fun j => hs j j.2.1
  have := hs _ h1
  obtain ⟨j, hj, ⟨i⟩⟩ := Simple.exists_unique_of_iso_biproduct _
    ((λ_ _).symm ≪≫ whiskerRightIso e _ ≪≫ f)
  have hjbox : (j : YoungDiagram) = ofRowLens [1] (by decide) := (hinj h1 j.2.1 i).symm
  have hadj : Adjacent κ (ofRowLens [1] (by decide)) := hjbox ▸ j.2.2
  have hne : (ofRowLens [2, 1] (by decide) : YoungDiagram) ≠ ofRowLens [1] (by decide) :=
    ne_of_cells_ne (by decide)
  rcases (adjacent_box_iff κ).mp (adjacent_symm hadj) with rfl | rfl | rfl
  · exact ⟨hκ, h1, ⟨e⟩, hs, hu, hr⟩
  · have h1' := congrArg Subtype.val (hj ⟨ofRowLens [2, 1] (by decide), h21,
      (adjacent_row_two_iff _).mpr (Or.inr (Or.inl rfl))⟩)
    exact absurd (h1'.trans hjbox) hne
  · have h1' := congrArg Subtype.val (hj ⟨ofRowLens [2, 1] (by decide), h21,
      (adjacent_col_two_iff _).mpr (Or.inr (Or.inl rfl))⟩)
    exact absurd (h1'.trans hjbox) hne

/-- The unit object is a direct summand of the tensor square of the one-box object, the
starting point of the study of the tensor powers in the source: there are morphisms from the
unit object to `X ⊗ X` and back that compose to the identity. -/
theorem IsBoxRuleLabelling.exists_unit_retract (h : IsBoxRuleLabelling S X) :
    ∃ (ι : 𝟙_ C ⟶ X (ofRowLens [1] (by decide)) ⊗ X (ofRowLens [1] (by decide)))
      (π : X (ofRowLens [1] (by decide)) ⊗ X (ofRowLens [1] (by decide)) ⟶ 𝟙_ C),
      ι ≫ π = 𝟙 (𝟙_ C) := by
  obtain ⟨hb, ⟨f⟩⟩ := h.2.2.2.2.2 _ h.2.1
  obtain ⟨e⟩ := h.2.2.1
  let j : {ν // ν ∈ S ∧ Adjacent (ofRowLens [1] (by decide)) ν} :=
    ⟨⊥, h.1, (adjacent_box_iff _).mpr (Or.inl rfl)⟩
  refine ⟨e.hom ≫ biproduct.ι (fun ν : {ν // ν ∈ S ∧ Adjacent (ofRowLens [1] _) ν} => X ν) j ≫
    f.inv, f.hom ≫ biproduct.π _ j ≫ e.inv, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc, Iso.hom_inv_id]

/-- The rule does not tell rows from columns: if `X` is a labelling by `S`, the family
`μ ↦ X μᵀ` is a labelling by the set of the transposes of the diagrams of `S`. So a labelling
by a set that is closed under transposition, such as the set of all diagrams, is not unique:
the objects of the row and of the column of two boxes may be exchanged. -/
theorem IsBoxRuleLabelling.preimage_transpose (h : IsBoxRuleLabelling S X) :
    IsBoxRuleLabelling (YoungDiagram.transpose ⁻¹' S) fun μ => X μ.transpose := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := YoungDiagram.ext (by decide)
  have hbox : (ofRowLens [1] (by decide) : YoungDiagram).transpose = ofRowLens [1] (by decide) :=
    YoungDiagram.ext (by decide)
  refine ⟨?_, ?_, ?_, fun μ hμ => h.2.2.2.1 _ hμ, fun Z hZ => ?_, fun μ hμ => ?_⟩
  · show (⊥ : YoungDiagram).transpose ∈ S
    rw [hbot]
    exact h.1
  · show (ofRowLens [1] (by decide) : YoungDiagram).transpose ∈ S
    rw [hbox]
    exact h.2.1
  · dsimp only
    rw [hbot]
    exact h.2.2.1
  · obtain ⟨κ, ⟨hκ, hi⟩, huniq⟩ := h.2.2.2.2.1 Z hZ
    refine ⟨κ.transpose, ⟨?_, ?_⟩, ?_⟩
    · show κ.transpose.transpose ∈ S
      rwa [transpose_transpose]
    · dsimp only
      rwa [transpose_transpose]
    · rintro ν ⟨hν, hi'⟩
      rw [← huniq ν.transpose ⟨hν, hi'⟩, transpose_transpose]
  · obtain ⟨hb, ⟨f⟩⟩ := h.2.2.2.2.2 μ.transpose hμ
    dsimp only
    rw [hbox]
    exact exists_iso_biproduct_of_equiv _
      (fun κ : {κ // κ ∈ S ∧ Adjacent μ.transpose κ} => X κ)
      { toFun := fun ν => ⟨ν.1.transpose, ν.2.1, (adjacent_transpose_transpose_iff _ _).mpr ν.2.2⟩
        invFun := fun κ => ⟨κ.1.transpose,
          show κ.1.transpose.transpose ∈ S by rw [transpose_transpose]; exact κ.2.1,
          (adjacent_transpose_transpose_iff _ _).mp (by rw [transpose_transpose]; exact κ.2.2)⟩
        left_inv := fun ν => Subtype.ext (transpose_transpose _)
        right_inv := fun κ => Subtype.ext (transpose_transpose _) }
      (fun ν => rfl) (biproduct.bicone _) (biproduct.isBilimit _) f

end Category

/-! ### The one-box rule in the Grothendieck ring -/

section Grothendieck

open CategoryTheory MonoidalCategory Limits TensorCat GrothendieckRing

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasFiniteBiproducts C] {S : Set YoungDiagram} {X : YoungDiagram → C}

/-- In the Grothendieck ring the one-box rule reads: the product of the class of `X μ` with
the class of the object of the one-box diagram is the sum of the classes of the `X ν` over all
labels `ν` that arise from `μ` by adding or removing one box. -/
theorem IsBoxRuleLabelling.mk_mul_mk_box (h : IsBoxRuleLabelling S X) {μ : YoungDiagram}
    (hμ : μ ∈ S) :
    (mk (X μ) * mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      ∑ᶠ ν ∈ {ν | ν ∈ S ∧ Adjacent μ ν}, mk (X ν) := by
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 μ hμ
  have hfin : Finite {ν // ν ∈ S ∧ Adjacent μ ν} :=
    ((finite_setOf_adjacent μ).subset fun ν hν => hν.2).to_subtype
  rw [← mk_tensor, mk_eq_of_iso e, mk_biproduct]
  exact finsum_set_coe_eq_finsum_mem (f := fun ν => (mk (X ν) : GrothendieckRing C))
    {ν | ν ∈ S ∧ Adjacent μ ν}

/-- The rule `X ⊗ X ≅ X_[2] ⊕ X_[1²] ⊕ X_∅` in the Grothendieck ring, for a label set that
contains the row and the column of two boxes. -/
theorem IsBoxRuleLabelling.mk_box_mul_mk_box (h : IsBoxRuleLabelling S X)
    (h2 : ofRowLens [2] (by decide) ∈ S) (h11 : ofRowLens [1, 1] (by decide) ∈ S) :
    (mk (X (ofRowLens [1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) =
      mk (X (ofRowLens [2] (by decide))) + mk (X (ofRowLens [1, 1] (by decide))) +
        mk (X ⊥) := by
  rw [h.mk_mul_mk_box h.2.1]
  have hset : {ν | ν ∈ S ∧ Adjacent (ofRowLens [1] (by decide)) ν} =
      {⊥, ofRowLens [2] (by decide), ofRowLens [1, 1] (by decide)} := by
    ext ν
    simp only [Set.mem_ofPred_eq, adjacent_box_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun hν => hν.2
    · rintro (rfl | rfl | rfl)
      · exact ⟨h.1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr (Or.inl rfl)⟩
      · exact ⟨h11, Or.inr (Or.inr rfl)⟩
  have hne : (ofRowLens [2] (by decide) : YoungDiagram) ≠ ofRowLens [1, 1] (by decide) :=
    ne_of_cells_ne (by decide)
  have hnot : (⊥ : YoungDiagram) ∉
      ({ofRowLens [2] (by decide), ofRowLens [1, 1] (by decide)} : Set YoungDiagram) := by
    rintro (hb | hb)
    · exact ne_of_cells_ne (by decide) hb
    · exact ne_of_cells_ne (by decide) hb
  rw [hset, finsum_mem_insert _ hnot (Set.toFinite _), finsum_mem_pair hne]
  abel

/-- If the label set contains the row of two boxes but not the column of two boxes, the rule
reads `X ⊗ X ≅ X_[2] ⊕ X_∅`, as for the two-dimensional representation of `SL(2)`. -/
theorem IsBoxRuleLabelling.mk_box_mul_mk_box_of_notMem (h : IsBoxRuleLabelling S X)
    (h2 : ofRowLens [2] (by decide) ∈ S) (h11 : ofRowLens [1, 1] (by decide) ∉ S) :
    (mk (X (ofRowLens [1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) =
      mk (X (ofRowLens [2] (by decide))) + mk (X ⊥) := by
  rw [h.mk_mul_mk_box h.2.1]
  have hset : {ν | ν ∈ S ∧ Adjacent (ofRowLens [1] (by decide)) ν} =
      {⊥, ofRowLens [2] (by decide)} := by
    ext ν
    simp only [Set.mem_ofPred_eq, adjacent_box_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hν, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hν h11
    · rintro (rfl | rfl)
      · exact ⟨h.1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr (Or.inl rfl)⟩
  have hne : (⊥ : YoungDiagram) ≠ ofRowLens [2] (by decide) := ne_of_cells_ne (by decide)
  rw [hset, finsum_mem_pair hne]
  abel

/-- For the one-row label sets the one-box rule is the recursion of the Chebyshev polynomials
(the Clebsch–Gordan rule for the two-dimensional representation): below the top, the product
of the row of `m + 1` boxes with the box is the sum of the rows of `m + 2` and of `m` boxes. -/
theorem IsBoxRuleLabelling.mk_hrow_mul_mk_box {M : ℕ}
    (h : IsBoxRuleLabelling (symplecticLabels 1 M) X) {m : ℕ} (hm : m + 2 ≤ M) :
    (mk (X (hrow (m + 1))) * mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (hrow (m + 2))) + mk (X (hrow m)) := by
  have hmem : hrow (m + 1) ∈ symplecticLabels 1 M := by
    rw [symplecticLabels_one]
    exact ⟨m + 1, by simp only [Set.mem_Iic]; omega, rfl⟩
  rw [h.mk_mul_mk_box hmem, finsum_adjacent_hrow]
  have hset : {a | a ≤ M ∧ (a = m + 1 + 1 ∨ m + 1 = a + 1)} = {m + 2, m} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hset, finsum_mem_pair (by omega)]

/-- At the top of a one-row label set the rule is truncated: the product of the row of `M`
boxes with the box is the row of `M - 1` boxes alone. -/
theorem IsBoxRuleLabelling.mk_hrow_top_mul_mk_box {M : ℕ}
    (h : IsBoxRuleLabelling (symplecticLabels 1 (M + 1)) X) :
    (mk (X (hrow (M + 1))) * mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (hrow M)) := by
  have hmem : hrow (M + 1) ∈ symplecticLabels 1 (M + 1) := by
    rw [symplecticLabels_one]
    exact ⟨M + 1, by simp only [Set.mem_Iic]; omega, rfl⟩
  rw [h.mk_mul_mk_box hmem, finsum_adjacent_hrow]
  have hset : {a | a ≤ M + 1 ∧ (a = M + 1 + 1 ∨ M + 1 = a + 1)} = {M} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [hset, finsum_mem_singleton]

open scoped Classical in
/-- The product of the class of the column of `m + 1` boxes with the class of the one-box
object is the sum of the classes of those of its three neighbours that are labels: the column
of `m + 2` boxes, the diagram with columns of `m + 1` boxes and of one box, and the column of
`m` boxes. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_eq (h : IsBoxRuleLabelling S X) (m : ℕ)
    (hm : (ofRowLens [m + 1] (sortedGE_singleton _)).transpose ∈ S) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      (if (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ∈ S then
        mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) else 0) +
      (if (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈ S then
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) else 0) +
      (if (ofRowLens [m] (sortedGE_singleton _)).transpose ∈ S then
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) else 0) := by
  rw [h.mk_mul_mk_box hm]
  simp only [adjacent_col_iff]
  exact finsum_mem_and_triple S (col_ne m).1 (col_ne m).2.1 (col_ne m).2.2
    fun ν => (mk (X ν) : GrothendieckRing C)

/-- Formula (6.1) of the source for the symplectic label sets, in the Grothendieck ring: for
`1 ≤ m + 1 < N`, and at least two columns allowed, the product of the column of `m + 1` boxes
with the box is the sum of the column of `m + 2` boxes, the diagram `[2, 1^m]` and the column
of `m` boxes. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_symplectic {N M m : ℕ}
    (h : IsBoxRuleLabelling (symplecticLabels N M) X) (hm : m + 2 ≤ N) (hM : 2 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) +
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_symplecticLabels (by omega) (by omega)),
    if_pos (col_mem_symplecticLabels hm (by omega)),
    if_pos (hook_col_mem_symplecticLabels (by omega) hM),
    if_pos (col_mem_symplecticLabels (by omega) (by omega))]

/-- Formula (6.1) of the source at `m = N` in the symplectic case: the product of the column of
`N = m + 1` boxes with the box is the sum of the diagram `[2, 1^m]` and the column of `m`
boxes. -/
theorem IsBoxRuleLabelling.mk_col_top_mul_mk_box_symplectic {M m : ℕ}
    (h : IsBoxRuleLabelling (symplecticLabels (m + 1) M) X) (hM : 2 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_symplecticLabels le_rfl (by omega)),
    if_neg (col_notMem_symplecticLabels (by omega)),
    if_pos (hook_col_mem_symplecticLabels le_rfl hM),
    if_pos (col_mem_symplecticLabels (by omega) (by omega))]
  simp only [zero_add]

/-- Formula (6.1) of the source for the ortho-symplectic label sets, for `1 ≤ m + 1 < N` and at
least two columns allowed. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_orthoSymplectic {N M m : ℕ}
    (h : IsBoxRuleLabelling (orthoSymplecticLabels N M) X) (hm : m + 2 ≤ N) (hM : 2 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) +
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_orthoSymplecticLabels (by omega) (by omega)),
    if_pos (col_mem_orthoSymplecticLabels hm (by omega)),
    if_pos ((hook_col_mem_orthoSymplecticLabels_iff N M m).mpr ⟨hm, hM⟩),
    if_pos (col_mem_orthoSymplecticLabels (by omega) (by omega))]

/-- Formula (6.1) of the source at `m = N` in the orthogonal case, for the ortho-symplectic label
sets: the product of the column of `N = m + 1` boxes with the box is the column of `m` boxes
alone. -/
theorem IsBoxRuleLabelling.mk_col_top_mul_mk_box_orthoSymplectic {M m : ℕ}
    (h : IsBoxRuleLabelling (orthoSymplecticLabels (m + 1) M) X) (hM : 1 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_orthoSymplecticLabels le_rfl hM),
    if_neg (col_notMem_orthoSymplecticLabels (by omega)),
    if_neg fun hx => absurd ((hook_col_mem_orthoSymplecticLabels_iff _ _ _).mp hx).1 (by omega),
    if_pos (col_mem_orthoSymplecticLabels (by omega) hM)]
  simp only [zero_add]

/-- Formula (6.1) of the source for the orthogonal label sets, for `1 ≤ m + 1 < N` and at least
three boxes allowed in the first two rows. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_orthogonal {N M m : ℕ}
    (h : IsBoxRuleLabelling (orthogonalLabels N M) X) (hm : m + 2 ≤ N) (hM : 3 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) +
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_orthogonalLabels (by omega) (by omega)),
    if_pos (col_mem_orthogonalLabels hm (by omega)),
    if_pos (hook_col_mem_orthogonalLabels hm hM),
    if_pos (col_mem_orthogonalLabels (by omega) (by omega))]

/-- Formula (6.1) of the source at `m = N` in the orthogonal case, for the orthogonal label sets:
the product of the column of `N = m + 1` boxes with the box is the column of `m` boxes alone. -/
theorem IsBoxRuleLabelling.mk_col_top_mul_mk_box_orthogonal {M m : ℕ}
    (h : IsBoxRuleLabelling (orthogonalLabels (m + 1) M) X) (hM : 2 ≤ M) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  rw [h.mk_col_mul_mk_box_eq m (col_mem_orthogonalLabels le_rfl hM),
    if_neg (col_notMem_orthogonalLabels (by omega)),
    if_neg (hook_col_notMem_orthogonalLabels (by omega)),
    if_pos (col_mem_orthogonalLabels (by omega) hM)]
  simp only [zero_add]

/-- Formula (6.1) of the source for the orthogonal group `O(N)`, whose permissible diagrams
are those with at most `N` boxes in the first two columns: for `1 ≤ m + 1 < N` the product of
the column of `m + 1` boxes with the box is the sum of the column of `m + 2` boxes, the diagram
`[2, 1^m]` and the column of `m` boxes. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_orthogonalGroup {N m : ℕ}
    (h : IsBoxRuleLabelling {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ N} X)
    (hm : m + 2 ≤ N) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) +
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  have hS := iUnion_orthoSymplecticLabels N
  have hcol : ∀ k ≤ N, (ofRowLens [k] (sortedGE_singleton _)).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ N} := fun k hk => by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, col_mem_orthoSymplecticLabels hk (by omega)⟩
  have hhook : (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ N} := by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, (hook_col_mem_orthoSymplecticLabels_iff N 2 m).mpr ⟨hm, le_rfl⟩⟩
  rw [h.mk_col_mul_mk_box_eq m (hcol _ (by omega)), if_pos (hcol _ hm), if_pos hhook,
    if_pos (hcol _ (by omega))]

/-- Formula (6.1) of the source at `m = N` for the orthogonal group `O(N)`: the product of the
column of `N = m + 1` boxes, the determinant, with the box is the column of `m` boxes alone. -/
theorem IsBoxRuleLabelling.mk_col_top_mul_mk_box_orthogonalGroup {m : ℕ}
    (h : IsBoxRuleLabelling {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ m + 1} X) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  have hS := iUnion_orthoSymplecticLabels (m + 1)
  have hcol : ∀ k ≤ m + 1, (ofRowLens [k] (sortedGE_singleton _)).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ m + 1} := fun k hk => by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, col_mem_orthoSymplecticLabels hk (by omega)⟩
  have hncol : (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ∉
      {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ m + 1} := by
    rw [← hS, Set.mem_iUnion, not_exists]
    exact fun M => col_notMem_orthoSymplecticLabels (by omega)
  have hnhook : (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∉
      {μ : YoungDiagram | μ.colLen 0 + μ.colLen 1 ≤ m + 1} := by
    rw [← hS, Set.mem_iUnion, not_exists]
    exact fun M hx =>
      absurd ((hook_col_mem_orthoSymplecticLabels_iff _ _ _).mp hx).1 (by omega)
  rw [h.mk_col_mul_mk_box_eq m (hcol _ le_rfl), if_neg hncol, if_neg hnhook,
    if_pos (hcol _ (by omega))]
  simp only [zero_add]

/-- Formula (6.1) of the source for the symplectic group `Sp(N)`, whose permissible diagrams
are those with at most `N` rows: for `1 ≤ m + 1 < N` the product of the column of `m + 1` boxes
with the box is the sum of the column of `m + 2` boxes, the diagram `[2, 1^m]` and the column
of `m` boxes. -/
theorem IsBoxRuleLabelling.mk_col_mul_mk_box_symplecticGroup {N m : ℕ}
    (h : IsBoxRuleLabelling {μ : YoungDiagram | μ.colLen 0 ≤ N} X) (hm : m + 2 ≤ N) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 2] (sortedGE_singleton _)).transpose) +
        mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  have hS := iUnion_symplecticLabels N
  have hcol : ∀ k ≤ N, (ofRowLens [k] (sortedGE_singleton _)).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 ≤ N} := fun k hk => by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, col_mem_symplecticLabels hk (by omega)⟩
  have hhook : (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 ≤ N} := by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, hook_col_mem_symplecticLabels (by omega) le_rfl⟩
  rw [h.mk_col_mul_mk_box_eq m (hcol _ (by omega)), if_pos (hcol _ hm), if_pos hhook,
    if_pos (hcol _ (by omega))]

/-- Formula (6.1) of the source at `m = N` for the symplectic group `Sp(N)`: the product of the
column of `N = m + 1` boxes with the box is the sum of the diagram `[2, 1^m]` and the column of
`m` boxes. -/
theorem IsBoxRuleLabelling.mk_col_top_mul_mk_box_symplecticGroup {m : ℕ}
    (h : IsBoxRuleLabelling {μ : YoungDiagram | μ.colLen 0 ≤ m + 1} X) :
    (mk (X (ofRowLens [m + 1] (sortedGE_singleton _)).transpose) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose) +
        mk (X (ofRowLens [m] (sortedGE_singleton _)).transpose) := by
  have hS := iUnion_symplecticLabels (m + 1)
  have hcol : ∀ k ≤ m + 1, (ofRowLens [k] (sortedGE_singleton _)).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 ≤ m + 1} := fun k hk => by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, col_mem_symplecticLabels hk (by omega)⟩
  have hncol : (ofRowLens [m + 2] (sortedGE_singleton _)).transpose ∉
      {μ : YoungDiagram | μ.colLen 0 ≤ m + 1} := by
    rw [← hS, Set.mem_iUnion, not_exists]
    exact fun M => col_notMem_symplecticLabels (by omega)
  have hhook : (ofRowLens [m + 1, 1] (sortedGE_pair (Nat.le_add_left 1 m))).transpose ∈
      {μ : YoungDiagram | μ.colLen 0 ≤ m + 1} := by
    rw [← hS]
    exact Set.mem_iUnion.mpr ⟨2, hook_col_mem_symplecticLabels le_rfl le_rfl⟩
  rw [h.mk_col_mul_mk_box_eq m (hcol _ le_rfl), if_neg hncol, if_pos hhook,
    if_pos (hcol _ (by omega))]
  simp only [zero_add]

/-- The multiplicities of the simple objects in the third tensor power of the one-box object,
computed by applying the rule twice, for a label set that contains all diagrams with at most
three boxes: `X ⊗ X ⊗ X ≅ X_[3] ⊕ 2 X_[2,1] ⊕ X_[1³] ⊕ 3 X`. The multiplicity `3` of `X` is
the dimension of the space `Hom (X, X ⊗ X ⊗ X)` of the source. -/
theorem IsBoxRuleLabelling.mk_box_pow_three (h : IsBoxRuleLabelling S X)
    (h2 : ofRowLens [2] (by decide) ∈ S) (h11 : ofRowLens [1, 1] (by decide) ∈ S)
    (h3 : ofRowLens [3] (by decide) ∈ S) (h21 : ofRowLens [2, 1] (by decide) ∈ S)
    (h111 : ofRowLens [1, 1, 1] (by decide) ∈ S) :
    (mk (X (ofRowLens [1] (by decide))) ^ 3 : GrothendieckRing C) =
      mk (X (ofRowLens [3] (by decide))) + 2 • mk (X (ofRowLens [2, 1] (by decide))) +
        mk (X (ofRowLens [1, 1, 1] (by decide))) + 3 • mk (X (ofRowLens [1] (by decide))) := by
  classical
  have hrow : (mk (X (ofRowLens [2] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
      GrothendieckRing C) = mk (X (ofRowLens [3] (by decide))) +
        mk (X (ofRowLens [2, 1] (by decide))) + mk (X (ofRowLens [1] (by decide))) := by
    rw [h.mk_mul_mk_box h2]
    simp only [adjacent_row_two_iff]
    rw [finsum_mem_and_triple S (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) fun ν => (mk (X ν) : GrothendieckRing C), if_pos h3,
      if_pos h21, if_pos h.2.1]
  have hcol : (mk (X (ofRowLens [1, 1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
      GrothendieckRing C) = mk (X (ofRowLens [1, 1, 1] (by decide))) +
        mk (X (ofRowLens [2, 1] (by decide))) + mk (X (ofRowLens [1] (by decide))) := by
    rw [h.mk_mul_mk_box h11]
    simp only [adjacent_col_two_iff]
    rw [finsum_mem_and_triple S (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) fun ν => (mk (X ν) : GrothendieckRing C), if_pos h111,
      if_pos h21, if_pos h.2.1]
  have hbot : (mk (X ⊥) * mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [1] (by decide))) := by
    rw [h.mk_mul_mk_box h.1]
    have hset : {ν | ν ∈ S ∧ Adjacent ⊥ ν} = {ofRowLens [1] (by decide)} := by
      ext ν
      simp only [Set.mem_ofPred_eq, adjacent_bot_iff, Set.mem_singleton_iff]
      exact ⟨fun hν => hν.2, fun hν => ⟨hν ▸ h.2.1, hν⟩⟩
    rw [hset, finsum_mem_singleton]
  rw [pow_succ, pow_two, h.mk_box_mul_mk_box h2 h11, add_mul, add_mul, hrow, hcol, hbot]
  abel

/-- The one-box rule on the orthogonal label set with `N = 3` and `M = 3`, in the Grothendieck
ring. The diagrams with four boxes are not labels, so that only the neighbours with two boxes
are kept at the diagrams with three boxes: the products of the row and of the column of three
boxes with the box are the row and the column of two boxes, and the product of the hook with
the box is the sum of the row and of the column of two boxes. -/
theorem IsBoxRuleLabelling.mk_mul_mk_box_orthogonalLabels_three_three
    (h : IsBoxRuleLabelling (orthogonalLabels 3 3) X) :
    (mk (X (ofRowLens [2] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) =
      mk (X (ofRowLens [3] (by decide))) + mk (X (ofRowLens [2, 1] (by decide))) +
        mk (X (ofRowLens [1] (by decide))) ∧
    (mk (X (ofRowLens [1, 1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) =
      mk (X (ofRowLens [1, 1, 1] (by decide))) + mk (X (ofRowLens [2, 1] (by decide))) +
        mk (X (ofRowLens [1] (by decide))) ∧
    (mk (X (ofRowLens [3] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) = mk (X (ofRowLens [2] (by decide))) ∧
    (mk (X (ofRowLens [1, 1, 1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) = mk (X (ofRowLens [1, 1] (by decide))) ∧
    (mk (X (ofRowLens [2, 1] (by decide))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) =
      mk (X (ofRowLens [2] (by decide))) + mk (X (ofRowLens [1, 1] (by decide))) := by
  classical
  have h2 : ofRowLens [2] (by decide) ∈ orthogonalLabels 3 3 :=
    (row_mem_orthogonalLabels_iff 3 3 0).mpr ⟨by omega, by omega⟩
  have h11 : ofRowLens [1, 1] (by decide) ∈ orthogonalLabels 3 3 := by
    show (ofRowLens [1, 1] _).colLen 0 + (ofRowLens [1, 1] _).colLen 1 ≤ 3 ∧
      (ofRowLens [1, 1] _).rowLen 0 + (ofRowLens [1, 1] _).rowLen 1 ≤ 3
    rw [colLen_eq_succ (j := 0) (m := 1) (by decide) (by decide),
      colLen_eq_zero (j := 1) (by decide),
      rowLen_eq_succ (i := 0) (m := 0) (by decide) (by decide),
      rowLen_eq_succ (i := 1) (m := 0) (by decide) (by decide)]
    exact ⟨by omega, by omega⟩
  have h3 : ofRowLens [3] (by decide) ∈ orthogonalLabels 3 3 :=
    (row_three_mem_orthogonalLabels_iff 3 3).mpr ⟨by omega, le_rfl⟩
  have h21 : ofRowLens [2, 1] (by decide) ∈ orthogonalLabels 3 3 :=
    (hook_mem_orthogonalLabels_iff 3 3).mpr ⟨le_rfl, le_rfl⟩
  have h111 : ofRowLens [1, 1, 1] (by decide) ∈ orthogonalLabels 3 3 :=
    (col_three_mem_orthogonalLabels_iff 3 3).mpr ⟨le_rfl, by omega⟩
  have h4 : ofRowLens [4] (by decide) ∉ orthogonalLabels 3 3 := fun hx =>
    absurd ((row_mem_orthogonalLabels_iff 3 3 2).mp hx).2 (by omega)
  have h31 : ofRowLens [3, 1] (by decide) ∉ orthogonalLabels 3 3 := by
    rintro ⟨-, hx⟩
    rw [rowLen_zero_ofRowLens_pair, rowLen_one_ofRowLens_pair] at hx
    omega
  have h22 : ofRowLens [2, 2] (by decide) ∉ orthogonalLabels 3 3 := by
    rintro ⟨-, hx⟩
    rw [rowLen_zero_ofRowLens_pair, rowLen_one_ofRowLens_pair] at hx
    omega
  have h211 : ofRowLens [2, 1, 1] (by decide) ∉ orthogonalLabels 3 3 := by
    rintro ⟨hx, -⟩
    rw [colLen_eq_succ (j := 0) (m := 2) (by decide) (by decide),
      colLen_eq_succ (j := 1) (m := 0) (by decide) (by decide)] at hx
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.mk_mul_mk_box h2]
    simp only [adjacent_row_two_iff]
    rw [finsum_mem_and_triple _ (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) fun ν => (mk (X ν) : GrothendieckRing C), if_pos h3,
      if_pos h21, if_pos h.2.1]
  · rw [h.mk_mul_mk_box h11]
    simp only [adjacent_col_two_iff]
    rw [finsum_mem_and_triple _ (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) fun ν => (mk (X ν) : GrothendieckRing C), if_pos h111,
      if_pos h21, if_pos h.2.1]
  · rw [h.mk_mul_mk_box h3]
    simp only [adjacent_row_three_iff]
    rw [finsum_mem_and_triple _ (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) fun ν => (mk (X ν) : GrothendieckRing C), if_neg h4,
      if_neg h31, if_pos h2]
    simp only [zero_add]
  · have key := h.mk_col_top_mul_mk_box_orthogonal (m := 2) (by omega)
    rwa [show (ofRowLens [2 + 1] (sortedGE_singleton _)).transpose =
        ofRowLens [1, 1, 1] (by decide) from YoungDiagram.ext (by decide),
      show (ofRowLens [2] (sortedGE_singleton _)).transpose = ofRowLens [1, 1] (by decide)
        from YoungDiagram.ext (by decide)] at key
  · rw [h.mk_mul_mk_box h21]
    have hset : {ν | ν ∈ orthogonalLabels 3 3 ∧ Adjacent (ofRowLens [2, 1] (by decide)) ν} =
        {ofRowLens [2] (by decide), ofRowLens [1, 1] (by decide)} := by
      ext ν
      simp only [Set.mem_ofPred_eq, adjacent_hook_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hν, rfl | rfl | rfl | rfl | rfl⟩
        · exact absurd hν h31
        · exact absurd hν h22
        · exact absurd hν h211
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨h11, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    rw [hset, finsum_mem_pair (ne_of_cells_ne (by decide))]

/-- The rule is truncated at the longest row also when one more diagram `L` is added to an
orthogonal label set with `2 ≤ N` and `1 ≤ M`, unless `L` is the row of `M + 1` boxes or the
diagram `[M, 1]`: the product of the class of the object of the row of `M` boxes with the class
of the one-box object is the class of the object of the row of `M - 1` boxes alone. -/
theorem IsBoxRuleLabelling.mk_row_top_mul_mk_box_insert_orthogonal {N M : ℕ} (hN : 2 ≤ N)
    (hM : 1 ≤ M) {L : YoungDiagram} (hL : L ≠ ofRowLens [M + 1] (sortedGE_singleton (M + 1)))
    (hL' : L ≠ ofRowLens [M, 1] (sortedGE_pair hM))
    (h : IsBoxRuleLabelling (insert L (orthogonalLabels N M)) X) :
    (mk (X (ofRowLens [M] (sortedGE_singleton M))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) = mk (X (ofRowLens [M - 1] (sortedGE_singleton (M - 1)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  show (mk (X (ofRowLens [m + 1] (sortedGE_singleton (m + 1)))) *
    mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [m] (sortedGE_singleton m)))
  have hmem : ∀ k : ℕ, k ≤ m + 1 →
      ofRowLens [k] (sortedGE_singleton k) ∈ orthogonalLabels N (m + 1) := by
    intro k hk
    have h0 : (ofRowLens [k] (sortedGE_singleton k)).colLen 0 ≤ 1 :=
      colLen_le_iff.mpr fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
    have h1 : (ofRowLens [k] (sortedGE_singleton k)).colLen 1 ≤ 1 :=
      colLen_le_iff.mpr fun hc => one_ne_zero (mem_ofRowLens_singleton.mp hc).1
    have h2 := rowLen_zero_ofRowLens_singleton k (sortedGE_singleton k)
    have h3 := rowLen_one_ofRowLens_singleton k (sortedGE_singleton k)
    refine ⟨?_, ?_⟩
    · omega
    · rw [h2, h3]
      omega
  rw [h.mk_mul_mk_box (Set.mem_insert_of_mem _ (hmem _ le_rfl))]
  have hset : {ν | ν ∈ insert L (orthogonalLabels N (m + 1)) ∧
      Adjacent (ofRowLens [m + 1] (sortedGE_singleton (m + 1))) ν} =
      {ofRowLens [m] (sortedGE_singleton m)} := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hadj := oneBox_hrow_succ_iff m ν
    rw [← ofRowLens_singleton (m + 1) (sortedGE_singleton (m + 1)),
      ← ofRowLens_singleton (m + 2) (sortedGE_singleton (m + 2)),
      ← ofRowLens_singleton m (sortedGE_singleton m)] at hadj
    constructor
    · rintro ⟨hν, hνadj⟩
      rcases hadj.mp hνadj with rfl | rfl | rfl
      · rcases hν with hν | hν
        · exact absurd hν.symm hL
        · have := hν.2
          rw [rowLen_zero_ofRowLens_singleton] at this
          omega
      · rcases hν with hν | hν
        · exact absurd hν.symm hL'
        · exact absurd hν (row_box_notMem_orthogonalLabels N (by omega))
      · rfl
    · rintro rfl
      exact ⟨Set.mem_insert_of_mem _ (hmem _ (by omega)), hadj.mpr (Or.inr (Or.inr rfl))⟩
  rw [hset, finsum_mem_singleton]

/-- In a category whose simple objects are labelled by the orthogonal label set for `N = 3`
and `3 ≤ M` together with the diagram `[M - 1, 2]`, the product of the class of the object of
`[M - 1, 2]` with the class of the one-box object is the class of the object of
`[M - 1, 1]`. -/
theorem IsBoxRuleLabelling.mk_row_sup_square_mul_mk_box {M : ℕ} (hM : 3 ≤ M)
    (h : IsBoxRuleLabelling (insert (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      ofRowLens [2, 2] (by decide)) (orthogonalLabels 3 M)) X) :
    (mk (X (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔ ofRowLens [2, 2] (by decide))) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [M - 1, 1] (sortedGE_pair (by omega)))) := by
  have hmem : ofRowLens [M - 1, 1] (sortedGE_pair (by omega)) ∈ orthogonalLabels 3 M := by
    have h0 : (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).colLen 0 ≤ 2 :=
      colLen_le_iff.mpr fun hc => by
        rw [mem_ofRowLens_pair] at hc
        omega
    have h1 : (ofRowLens [M - 1, 1] (sortedGE_pair (b := 1) (by omega))).colLen 1 ≤ 1 :=
      colLen_le_iff.mpr fun hc => by
        rw [mem_ofRowLens_pair] at hc
        omega
    refine ⟨by omega, ?_⟩
    rw [rowLen_zero_ofRowLens_pair, rowLen_one_ofRowLens_pair]
    omega
  rw [h.mk_mul_mk_box (Set.mem_insert _ _)]
  have hset : {ν | ν ∈ insert (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      ofRowLens [2, 2] (by decide)) (orthogonalLabels 3 M) ∧
      Adjacent (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        ofRowLens [2, 2] (by decide)) ν} =
      {ofRowLens [M - 1, 1] (sortedGE_pair (by omega))} := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hν, hadj⟩
      · exact absurd hadj (not_adjacent_self _)
      · exact (adjacent_row_sup_square_iff hM hν).mp hadj
    · rintro rfl
      exact ⟨Or.inr hmem, (adjacent_row_sup_square_iff hM hmem).mpr rfl⟩
  rw [hset, finsum_mem_singleton]

/-- In the same category the product of the class of the object of the row of `M` boxes with
the class of the one-box object is the class of the object of the row of `M - 1` boxes alone:
the diagram `[M, 1]` is not a label. -/
theorem IsBoxRuleLabelling.mk_row_top_mul_mk_box_insert_row_sup_square {M : ℕ} (hM : 1 ≤ M)
    (h : IsBoxRuleLabelling (insert (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      ofRowLens [2, 2] (by decide)) (orthogonalLabels 3 M)) X) :
    (mk (X (ofRowLens [M] (sortedGE_singleton M))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) = mk (X (ofRowLens [M - 1] (sortedGE_singleton (M - 1)))) := by
  have h11 : ((1, 1) : ℕ × ℕ) ∈
      ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔ ofRowLens [2, 2] (by decide) :=
    mem_sup.mpr (Or.inr (mem_ofRowLens_pair.mpr (Or.inr ⟨rfl, by norm_num⟩)))
  refine h.mk_row_top_mul_mk_box_insert_orthogonal (by norm_num) hM (fun hL => ?_) fun hL => ?_
  · rw [hL, mem_ofRowLens_singleton] at h11
    exact one_ne_zero h11.1
  · rw [hL, mem_ofRowLens_pair] at h11
    simp at h11

/-- In a category whose simple objects are labelled by the orthogonal label set for `4 ≤ N`
and `2 ≤ M` together with the diagram `[M, 1, …, 1]` with `N - 1` rows, the product of the
class of the object of this diagram with the class of the one-box object is the class of the
object of the diagram `[M - 1, 1, …, 1]` with `N - 1` rows. -/
theorem IsBoxRuleLabelling.mk_row_sup_col_mul_mk_box {N M : ℕ} (hN : 4 ≤ N) (hM : 2 ≤ M)
    (h : IsBoxRuleLabelling (insert (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose) (orthogonalLabels N M)) X) :
    (mk (X (ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose)) *
        mk (X (ofRowLens [1] (by decide))) : GrothendieckRing C) =
      mk (X (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose)) := by
  have hmem : ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose ∈ orthogonalLabels N M := by
    have h0 : (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).colLen 0 ≤ N - 1 :=
      colLen_le_iff.mpr fun hc => by
        rw [mem_row_sup_col] at hc
        simp only at hc
        omega
    have h1 : (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).colLen 1 ≤ 1 :=
      colLen_le_iff.mpr fun hc => by
        rw [mem_row_sup_col] at hc
        simp only at hc
        omega
    have h2 : (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).rowLen 0 ≤ M - 1 :=
      rowLen_le_iff.mpr fun hc => by
        rw [mem_row_sup_col] at hc
        simp only at hc
        omega
    have h3 : (ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose).rowLen 1 ≤ 1 :=
      rowLen_le_iff.mpr fun hc => by
        rw [mem_row_sup_col] at hc
        simp only at hc
        omega
    exact ⟨by omega, by omega⟩
  rw [h.mk_mul_mk_box (Set.mem_insert _ _)]
  have hset : {ν | ν ∈ insert (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose) (orthogonalLabels N M) ∧
      Adjacent (ofRowLens [M] (sortedGE_singleton M) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose) ν} =
      {ofRowLens [M - 1] (sortedGE_singleton (M - 1)) ⊔
        (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose} := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hν, hadj⟩
      · exact absurd hadj (not_adjacent_self _)
      · exact (adjacent_row_sup_col_iff hN hM hν).mp hadj
    · rintro rfl
      exact ⟨Or.inr hmem, (adjacent_row_sup_col_iff hN hM hmem).mpr rfl⟩
  rw [hset, finsum_mem_singleton]

/-- In the same category, and already for `1 ≤ M`, the product of the class of the object of
the row of `M` boxes with the class of the one-box object is the class of the object of the
row of `M - 1` boxes alone. -/
theorem IsBoxRuleLabelling.mk_row_top_mul_mk_box_insert_row_sup_col {N M : ℕ} (hN : 4 ≤ N)
    (hM : 1 ≤ M)
    (h : IsBoxRuleLabelling (insert (ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose) (orthogonalLabels N M)) X) :
    (mk (X (ofRowLens [M] (sortedGE_singleton M))) * mk (X (ofRowLens [1] (by decide))) :
        GrothendieckRing C) = mk (X (ofRowLens [M - 1] (sortedGE_singleton (M - 1)))) := by
  have h20 : ((2, 0) : ℕ × ℕ) ∈ ofRowLens [M] (sortedGE_singleton M) ⊔
      (ofRowLens [N - 1] (sortedGE_singleton (N - 1))).transpose :=
    mem_row_sup_col.mpr (Or.inr ⟨rfl, by simp only; omega⟩)
  refine h.mk_row_top_mul_mk_box_insert_orthogonal (by omega) hM (fun hL => ?_) fun hL => ?_
  · rw [hL, mem_ofRowLens_singleton] at h20
    simp at h20
  · rw [hL, mem_ofRowLens_pair] at h20
    simp at h20

end Grothendieck

/-! ### Multiplicities -/

section Multiplicity

open CategoryTheory MonoidalCategory Limits

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
  [Linear k C] [MonoidalCategory C] {S : Set YoungDiagram} {X : YoungDiagram → C}

open scoped Classical in
/-- The one-box rule as fusion multiplicities. In a linear category in which the labelled
objects have only scalar endomorphisms, the object `X ν` occurs in `X μ ⊗ X` exactly once if
`ν` arises from `μ` by adding or removing one box, and not at all otherwise: the space of
morphisms from `X ν` to `X μ ⊗ X` has dimension one or zero. -/
theorem IsBoxRuleLabelling.fusionCoeff_box (h : IsBoxRuleLabelling S X)
    (hend : ∀ μ ∈ S, Module.finrank k (X μ ⟶ X μ) = 1) {μ ν : YoungDiagram} (hμ : μ ∈ S)
    (hν : ν ∈ S) :
    TensorCat.fusionCoeff k (X μ) (X (ofRowLens [1] (by decide))) (X ν) =
      if Adjacent μ ν then 1 else 0 := by
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 μ hμ
  have hfin : Finite {ν // ν ∈ S ∧ Adjacent μ ν} :=
    ((finite_setOf_adjacent μ).subset fun ν hν => hν.2).to_subtype
  have := Fintype.ofFinite {ν // ν ∈ S ∧ Adjacent μ ν}
  have hs : ∀ j : {ν // ν ∈ S ∧ Adjacent μ ν}, Simple (X j) := fun j => h.2.2.2.1 j j.2.1
  have := h.2.2.2.1 ν hν
  unfold TensorCat.fusionCoeff
  rw [(Linear.homCongr k (Iso.refl (X ν)) e).finrank_eq,
    TensorCat.finrank_hom_biproduct_of_finrank_end (fun j : {ν // ν ∈ S ∧ Adjacent μ ν} => X j)
      (X ν) (hend ν hν)]
  split_ifs with hadj
  · rw [Finset.card_eq_one]
    refine ⟨⟨ν, hν, hadj⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i⟩
      exact Subtype.ext (h.eq_of_iso hν j.2.1 i).symm
    · rintro rfl
      exact ⟨Iso.refl _⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨i⟩
    exact hadj (h.eq_of_iso hν j.2.1 i ▸ j.2.2)

end Multiplicity

/-! ### The orthogonal label set alone labels no category -/

section ThreeThree

open CategoryTheory MonoidalCategory Limits TensorCat GrothendieckRing

universe w v u

/-- For `N = 3` and `M = 3` the orthogonal label set labels no multitensor category, and so no
fusion category: the relations of the one-box rule on its seven diagrams force the classes of
the row and of the column of three boxes to coincide in the Grothendieck ring, although these
two objects are simple and not isomorphic. -/
theorem not_isBoxRuleLabelling_orthogonalLabels_three_three (k : Type w) [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsMultitensor k C] (X : YoungDiagram → C) :
    ¬ IsBoxRuleLabelling (orthogonalLabels 3 3) X := by
  intro h
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  obtain ⟨r2, r11, r3, r111, r21⟩ := h.mk_mul_mk_box_orthogonalLabels_three_three
  have h2 : ofRowLens [2] (by decide) ∈ orthogonalLabels 3 3 :=
    (row_mem_orthogonalLabels_iff 3 3 0).mpr ⟨by omega, by omega⟩
  have h11 : ofRowLens [1, 1] (by decide) ∈ orthogonalLabels 3 3 := by
    show (ofRowLens [1, 1] _).colLen 0 + (ofRowLens [1, 1] _).colLen 1 ≤ 3 ∧
      (ofRowLens [1, 1] _).rowLen 0 + (ofRowLens [1, 1] _).rowLen 1 ≤ 3
    rw [colLen_eq_succ (j := 0) (m := 1) (by decide) (by decide),
      colLen_eq_zero (j := 1) (by decide),
      rowLen_eq_succ (i := 0) (m := 0) (by decide) (by decide),
      rowLen_eq_succ (i := 1) (m := 0) (by decide) (by decide)]
    exact ⟨by omega, by omega⟩
  have h3 : ofRowLens [3] (by decide) ∈ orthogonalLabels 3 3 :=
    (row_three_mem_orthogonalLabels_iff 3 3).mpr ⟨by omega, le_rfl⟩
  have h111 : ofRowLens [1, 1, 1] (by decide) ∈ orthogonalLabels 3 3 :=
    (col_three_mem_orthogonalLabels_iff 3 3).mpr ⟨le_rfl, by omega⟩
  have r1 := h.mk_box_mul_mk_box h2 h11
  have h0 : (mk (X ⊥) : GrothendieckRing C) = 1 := by
    obtain ⟨e⟩ := h.2.2.1
    rw [← mk_eq_of_iso e, mk_unit]
  have key := eq_of_boxRule_three_three _ _ _ _ _ _ (by rw [r1, h0]; abel)
    (by rw [r2]; abel) (by rw [r11]; abel) r3 r111 r21
  have := h.2.2.2.1 _ h3
  have := h.2.2.2.1 _ h111
  obtain ⟨e⟩ := (Sanity.multitensor_mk_eq_mk_iff_of_simple k _ _).mp key
  exact ne_of_cells_ne (by decide) (h.eq_of_iso h3 h111 e)

/-- The same for all `N` and `M` at least `3`: without the further diagram of the completed label
set, the orthogonal labels are those of no semisimple tensor category. -/
theorem not_exists_isBoxRuleLabelling_orthogonalLabels (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsTensor k C] [IsSemisimple C] {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ¬ ∃ X : YoungDiagram → C, IsBoxRuleLabelling (orthogonalLabels N M) X :=
  fun ⟨X, h⟩ => not_isBoxRuleLabelling_orthogonalLabels k hN hM X h

end ThreeThree

/-! ### Consequences for the tensor square of the one-box object -/

section Square

open CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {S : Set YoungDiagram} {X : YoungDiagram → C}

/-- If the row of two boxes is a label, the tensor square of the one-box object has at least
two simple summands and so is not simple. In particular the one-box object
is not invertible: a category whose simple objects are all invertible, such as the category of
vector spaces graded by a group, admits no labelling by such a label set. -/
theorem IsBoxRuleLabelling.not_simple_box_tensor_box (h : IsBoxRuleLabelling S X)
    (h2 : ofRowLens [2] (by decide) ∈ S) :
    ¬ Simple (X (ofRowLens [1] (by decide)) ⊗ X (ofRowLens [1] (by decide))) := by
  intro hsimple
  obtain ⟨hb, ⟨f⟩⟩ := h.2.2.2.2.2 _ h.2.1
  have hs : ∀ j : {ν // ν ∈ S ∧ Adjacent (ofRowLens [1] (by decide)) ν}, Simple (X j) :=
    fun j => h.2.2.2.1 j j.2.1
  obtain ⟨j, hj, -⟩ := Simple.exists_unique_of_iso_biproduct _ f
  have h1 := congrArg Subtype.val
    (hj ⟨⊥, h.1, (adjacent_box_iff _).mpr (Or.inl rfl)⟩)
  have h3 := congrArg Subtype.val
    (hj ⟨ofRowLens [2] (by decide), h2, (adjacent_box_iff _).mpr (Or.inr (Or.inl rfl))⟩)
  have hne : (⊥ : YoungDiagram) ≠ ofRowLens [2] (by decide) := ne_of_cells_ne (by decide)
  exact hne (h1.trans h3.symm)

/-- A family all of whose members are the unit object is no labelling, whatever the label
set. -/
theorem not_isBoxRuleLabelling_const_unit (S : Set YoungDiagram) :
    ¬ IsBoxRuleLabelling S fun _ => 𝟙_ C :=
  fun h => h.isEmpty_box_iso_unit.false (Iso.refl _)

/-- A category in which every simple object is isomorphic to the unit object, such as the
category of vector spaces, admits no labelling. -/
theorem not_isBoxRuleLabelling_of_forall_iso_unit
    (hall : ∀ Z : C, Simple Z → Nonempty (Z ≅ 𝟙_ C)) : ¬ IsBoxRuleLabelling S X := fun h =>
  (hall _ (h.2.2.2.1 _ h.2.1)).elim fun e => h.isEmpty_box_iso_unit.false e

end Square

/-! ### An example: two simple objects -/

section OrderTwo

open CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

open scoped Classical in
/-- The smallest example, the fusion rules of `SU(2)` at level one: let the unit object and
`g` be simple and not isomorphic, such that every simple object is isomorphic to one of the
two and `g ⊗ g ≅ 𝟙`. Then the unit object at the empty diagram and `g` at the one-box diagram
are a labelling by the symplectic label set with one row and one column: the box is removed
from the one-box diagram, and the row and the column of two boxes are not allowed. -/
theorem isBoxRuleLabelling_of_order_two {g : C} [Simple (𝟙_ C)] [Simple g]
    (hg : IsEmpty (g ≅ 𝟙_ C))
    (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ g))
    (hgg : Nonempty (g ⊗ g ≅ 𝟙_ C)) :
    IsBoxRuleLabelling (symplecticLabels 1 1) fun μ => if μ = ⊥ then 𝟙_ C else g := by
  obtain ⟨egg⟩ := hgg
  have hS : ∀ μ ∈ symplecticLabels 1 1, μ = ⊥ ∨ μ = ofRowLens [1] (by decide) :=
    fun μ hμ => eq_bot_or_eq_box_of_le_one hμ.1 hμ.2
  have hmem0 : (⊥ : YoungDiagram) ∈ symplecticLabels 1 1 := bot_mem_symplecticLabels 1 1
  have hmem1 : ofRowLens [1] (by decide) ∈ symplecticLabels 1 1 :=
    (box_mem_symplecticLabels_iff 1 1).mpr ⟨le_rfl, le_rfl⟩
  have hne : (ofRowLens [1] (by decide) : YoungDiagram) ≠ ⊥ := ne_of_cells_ne (by decide)
  refine ⟨hmem0, hmem1, ⟨eqToIso (if_pos rfl).symm⟩, fun μ hμ => ?_, fun Z hZ => ?_,
    fun μ hμ => ?_⟩
  · dsimp only
    split_ifs <;> infer_instance
  · rcases hall Z hZ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · refine ⟨⊥, ⟨hmem0, ⟨e ≪≫ eqToIso (if_pos rfl).symm⟩⟩, ?_⟩
      rintro ν ⟨hν, ⟨f⟩⟩
      rcases hS ν hν with rfl | rfl
      · rfl
      · exact (hg.false (eqToIso (if_neg hne).symm ≪≫ f.symm ≪≫ e)).elim
    · refine ⟨ofRowLens [1] (by decide), ⟨hmem1, ⟨e ≪≫ eqToIso (if_neg hne).symm⟩⟩, ?_⟩
      rintro ν ⟨hν, ⟨f⟩⟩
      rcases hS ν hν with rfl | rfl
      · exact (hg.false (e.symm ≪≫ f ≪≫ eqToIso (if_pos rfl))).elim
      · rfl
  · rcases hS μ hμ with rfl | rfl
    · exact exists_iso_biproduct_of_forall_eq _
        ⟨ofRowLens [1] (by decide), hmem1, (adjacent_bot_iff _).mpr rfl⟩
        (fun j => Subtype.ext ((adjacent_bot_iff _).mp j.2.2)) (if_neg hne)
        ((eqToIso (if_pos rfl) ⊗ᵢ eqToIso (if_neg hne)) ≪≫ λ_ g)
    · refine exists_iso_biproduct_of_forall_eq _
        ⟨⊥, hmem0, (adjacent_box_iff _).mpr (Or.inl rfl)⟩
        (fun j => Subtype.ext ?_) (if_pos rfl)
        ((eqToIso (if_neg hne) ⊗ᵢ eqToIso (if_neg hne)) ≪≫ egg)
      rcases hS _ j.2.1 with hj | hj
      · exact hj
      · exact absurd (hj ▸ j.2.2) (not_adjacent_self _)

/-- The category of vector spaces graded by the group of order two has a labelling by the
symplectic label set with one row and one column. -/
theorem exists_isBoxRuleLabelling_vecG (k : Type u) [Field k] :
    ∃ X : YoungDiagram →
        TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ),
      IsBoxRuleLabelling (symplecticLabels 1 1) X := by
  classical
  obtain ⟨g, h1, hg, hne, hall, hgg⟩ := TensorCat.VecG.exists_simple_tensor_self_iso_unit k
  exact ⟨_, isBoxRuleLabelling_of_order_two hne hall hgg⟩

/-- A non-example: the vector spaces graded by a group, with any associator, admit no
labelling by a set that contains the row of two boxes. Every simple
object is one-dimensional there, so the tensor square of a simple object is simple, while the
rule gives the tensor square of the one-box object at least two summands. -/
theorem not_isBoxRuleLabelling_vecG {k : Type u} [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {S : Set YoungDiagram}
    (X : YoungDiagram → TensorCat.VecG k ω) (h2 : ofRowLens [2] (by decide) ∈ S) :
    ¬ IsBoxRuleLabelling S X := by
  intro h
  have key : ∀ Y : TensorCat.VecG k ω, Simple Y → Simple (Y ⊗ Y) := by
    intro Y hY
    obtain ⟨i, hi⟩ := TensorCat.VecG.exists_iso_single_of_simple Y
    have e := (asIso (TensorCat.VecG.incl Y i)).symm
    obtain ⟨f⟩ := TensorCat.VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω)
      (Y.deg i) (Y.deg i)
    exact Simple.of_iso ((e ⊗ᵢ e) ≪≫ f)
  exact h.not_simple_box_tensor_box h2 (key _ (h.2.2.2.1 _ h.2.1))

end OrderTwo

/-! ### An example: the Ising fusion rules -/

section Ising

open CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The symplectic label set with one row and at most two columns consists of the empty
diagram, the one-box diagram and the row of two boxes. -/
theorem mem_symplecticLabels_one_two_iff (μ : YoungDiagram) :
    μ ∈ symplecticLabels 1 2 ↔
      μ = ⊥ ∨ μ = ofRowLens [1] (by decide) ∨ μ = ofRowLens [2] (by decide) :=
  colLen_le_one_and_rowLen_le_two_iff μ

/-- The Ising fusion rules are the one-box rule for the symplectic label set with one row and
at most two columns. Let the unit object, `δ` and `σ` be simple objects, with `δ` not
isomorphic to the unit object, such that every simple object is isomorphic to one of the
three, `δ ⊗ σ ≅ σ` and `σ ⊗ σ ≅ 𝟙 ⊕ δ`. Then every family that has the unit object at the
empty diagram, `σ` at the one-box diagram and `δ` at the row of two boxes is a labelling. -/
theorem isBoxRuleLabelling_ising_of_eq {δ σ : C} [Simple (𝟙_ C)] [Simple δ] [Simple σ]
    (hδ : IsEmpty (δ ≅ 𝟙_ C))
    (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ σ))
    (hδσ : Nonempty (δ ⊗ σ ≅ σ))
    (hσσ : ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt))
    {X : YoungDiagram → C} (hX0 : X ⊥ = 𝟙_ C) (hX1 : X (ofRowLens [1] (by decide)) = σ)
    (hX2 : X (ofRowLens [2] (by decide)) = δ) :
    IsBoxRuleLabelling (symplecticLabels 1 2) X :=
  ⟨bot_mem_symplecticLabels 1 2, (mem_symplecticLabels_one_two_iff _).mpr (Or.inr (Or.inl rfl)),
    ⟨eqToIso hX0.symm⟩,
    ising_rule ⟨fun e => hδ.false e.symm⟩ hall ⟨λ_ σ⟩ hδσ (Or.inl hσσ)
      mem_symplecticLabels_one_two_iff adjacent_bot_iff adjacent_box_iff adjacent_row_two_iff
      hX0 hX1 hX2⟩

/-- The clause on the unit object is not implied by the others. Under the Ising fusion rules,
a family with `δ` at the empty diagram, `σ` at the one-box diagram and the unit object at the
row of two boxes has simple members, meets every simple object exactly once and obeys the
one-box rule, since the unit object and `δ` enter the rules in the same way; it is not a
labelling, because the object of the empty diagram is not the unit object. -/
theorem not_isBoxRuleLabelling_ising_swap {δ σ : C} [Simple (𝟙_ C)] [Simple δ] [Simple σ]
    (hδ : IsEmpty (δ ≅ 𝟙_ C))
    (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ σ))
    (hδσ : Nonempty (δ ⊗ σ ≅ σ))
    (hσσ : ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt))
    {X : YoungDiagram → C} (hX0 : X ⊥ = δ) (hX1 : X (ofRowLens [1] (by decide)) = σ)
    (hX2 : X (ofRowLens [2] (by decide)) = 𝟙_ C) :
    ¬ IsBoxRuleLabelling (symplecticLabels 1 2) X ∧
      (∀ μ ∈ symplecticLabels 1 2, Simple (X μ)) ∧
      (∀ Z : C, Simple Z → ∃! μ, μ ∈ symplecticLabels 1 2 ∧ Nonempty (Z ≅ X μ)) ∧
      ∀ μ ∈ symplecticLabels 1 2,
        ∃ _ : HasBiproduct fun ν : {ν // ν ∈ symplecticLabels 1 2 ∧ Adjacent μ ν} => X ν,
          Nonempty (X μ ⊗ X (ofRowLens [1] (by decide)) ≅
            ⨁ fun ν : {ν // ν ∈ symplecticLabels 1 2 ∧ Adjacent μ ν} => X ν) :=
  ⟨fun h => h.2.2.1.elim fun e => hδ.false (eqToIso hX0.symm ≪≫ e.symm),
    ising_rule hδ
      (fun Y hY => (hall Y hY).elim (fun h => Or.inr (Or.inl h))
        fun h => h.elim Or.inl fun h => Or.inr (Or.inr h))
      hδσ ⟨λ_ σ⟩ (Or.inr hσσ) mem_symplecticLabels_one_two_iff adjacent_bot_iff
      adjacent_box_iff adjacent_row_two_iff hX0 hX1 hX2⟩

open scoped Classical in
/-- The Ising fusion rules are the one-box rule for the symplectic label set with one row and
at most two columns, with the unit object at the empty diagram, `σ` at the one-box diagram and
`δ` at the row of two boxes. -/
theorem isBoxRuleLabelling_ising {δ σ : C} [Simple (𝟙_ C)] [Simple δ] [Simple σ]
    (hδ : IsEmpty (δ ≅ 𝟙_ C))
    (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ σ))
    (hδσ : Nonempty (δ ⊗ σ ≅ σ))
    (hσσ : ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) :
    IsBoxRuleLabelling (symplecticLabels 1 2)
      fun μ => if μ = ⊥ then 𝟙_ C else if μ = ofRowLens [2] (by decide) then δ else σ :=
  isBoxRuleLabelling_ising_of_eq hδ hall hδσ hσσ (if_pos rfl)
    (by rw [if_neg (ne_of_cells_ne (by decide)), if_neg (ne_of_cells_ne (by decide))])
    (by rw [if_neg (ne_of_cells_ne (by decide)), if_pos rfl])

/-- A category with the Ising fusion rules has a labelling by the symplectic label set with
one row and at most two columns in which the unit object is the object of the empty
diagram. -/
theorem exists_isBoxRuleLabelling_of_isIsing (h : TensorCat.IsIsing C) :
    ∃ X : YoungDiagram → C, IsBoxRuleLabelling (symplecticLabels 1 2) X ∧ X ⊥ = 𝟙_ C := by
  classical
  obtain ⟨h1, δ, σ, hδ, hσ, hδ1, hall, -, hδσ, -, hσσ⟩ := h
  exact ⟨_, isBoxRuleLabelling_ising hδ1 hall hδσ hσσ, if_pos rfl⟩

/-- The Tambara–Yamagami category of the group of order two over the complex numbers, an
Ising category, has a labelling by the symplectic label set with one row and at most two
columns. -/
theorem exists_isBoxRuleLabelling_tambaraYamagami :
    ∃ (d : TambaraYamagami.Datum ℂ (Multiplicative (ZMod 2)))
      (X : YoungDiagram → (TambaraYamagami.TY d).1),
      IsBoxRuleLabelling (symplecticLabels 1 2) X := by
  obtain ⟨d, hd⟩ := TambaraYamagami.TY.exists_isIsing ℂ
  obtain ⟨X, hX, -⟩ := exists_isBoxRuleLabelling_of_isIsing hd
  exact ⟨d, X, hX⟩

end Ising

end TubaWenzl
