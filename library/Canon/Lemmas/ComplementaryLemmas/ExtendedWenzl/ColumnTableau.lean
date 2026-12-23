/-
Standard tableaux that begin with the columns of a rectangle.
-/
import Canon.Published.Young.AdmissibleTableau
import Canon.Skein.Hecke.RibbonCategory

/-!
# Tableaux that begin with full columns

Let `l` columns of height `N` be put before the Young diagram `μ`. A standard tableau of `μ` gives
one of the larger diagram: first the `l` new columns are filled from left to right, each from top to
bottom, and then the cells of `μ` in the order of the given tableau.

## Main definitions

* `ComplementaryLemmas.columnsFirst t`: the tableau that begins with the `l` columns and goes on as `t`.
* `ComplementaryLemmas.admissibleColumnsFirst hK t`: the same for admissible tableaux.
-/

namespace ComplementaryLemmas

open YoungDiagram Published.Young

variable {N l n : ℕ} {μ : YoungDiagram} {hμ : μ.colLen 0 ≤ N}

/-- A cell of the larger diagram lies in one of the new columns, or is a cell of `μ` moved to the
right. -/
theorem mem_attachColumns {c : ℕ × ℕ} : c ∈ (attachColumns N l μ hμ).cells ↔
    c.1 < N ∧ c.2 < l ∨ l ≤ c.2 ∧ (c.1, c.2 - l) ∈ μ.cells := by
  obtain ⟨i, j⟩ := c
  simp only [attachColumns, Finset.mem_union, Finset.mem_product, Finset.mem_range,
    Finset.mem_image, Prod.mk.injEq, Prod.exists]
  refine or_congr Iff.rfl ⟨?_, fun ⟨h, hm⟩ => ⟨i, j - l, hm, rfl, Nat.sub_add_cancel h⟩⟩
  rintro ⟨a, b, hm, rfl, rfl⟩
  exact ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩

/-- The larger diagram has `N * l` more cells. -/
theorem card_attachColumns : (attachColumns N l μ hμ).cells.card = μ.cells.card + N * l := by
  rw [attachColumns, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_image_of_injective, add_comm]
  · intro c d h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)
  · refine Finset.disjoint_left.2 fun c hc hd => ?_
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hd
    exact absurd (Finset.mem_range.1 (Finset.mem_product.1 hc).2) (by simp)

/-- The number that a cell gets when the new columns come first. -/
def columnNumber (t : StandardTableau μ.cells n) (c : (attachColumns N l μ hμ).cells) : ℕ :=
  if h : c.1.2 < l then c.1.2 * N + c.1.1 else
    t.1 ⟨(c.1.1, c.1.2 - l), ((mem_attachColumns.1 c.2).resolve_left fun h' => h h'.2).2⟩ + N * l

variable (t : StandardTableau μ.cells n) (c d : (attachColumns N l μ hμ).cells)

/-- A cell in the new columns has one of the first `N` rows. -/
theorem row_lt_of_lt {c : (attachColumns N l μ hμ).cells} (h : c.1.2 < l) : c.1.1 < N :=
  ((mem_attachColumns.1 c.2).resolve_right fun h' => absurd h (not_lt.2 h'.1)).1

/-- The cells of the new columns have the first numbers. -/
theorem columnNumber_lt_iff : columnNumber t c < N * l ↔ c.1.2 < l := by
  unfold columnNumber
  split_ifs with h
  · refine iff_of_true ?_ h
    calc _ < c.1.2 * N + N := by have := row_lt_of_lt h; omega
      _ = N * (c.1.2 + 1) := by ring
      _ ≤ N * l := Nat.mul_le_mul_left N h
  · exact iff_of_false (by omega) h

/-- The numbers are less than the number of cells. -/
theorem columnNumber_lt : columnNumber t c < n + N * l := by
  by_cases h : c.1.2 < l
  · exact ((columnNumber_lt_iff t c).2 h).trans_le (Nat.le_add_left _ _)
  · rw [columnNumber, dif_neg h]
    exact Nat.add_lt_add_right (Fin.is_lt _) _

/-- Different cells have different numbers. -/
theorem columnNumber_injective :
    Function.Injective (columnNumber (N := N) (l := l) (hμ := hμ) t) := by
  intro c d h
  have hl : c.1.2 < l ↔ d.1.2 < l := by
    rw [← columnNumber_lt_iff t c, ← columnNumber_lt_iff t d, h]
  unfold columnNumber at h
  by_cases hc : c.1.2 < l
  · have hd := hl.1 hc
    rw [dif_pos hc, dif_pos hd] at h
    have h1 := row_lt_of_lt hc
    have h2 := row_lt_of_lt hd
    have h3 : c.1.2 = d.1.2 := by
      have := congrArg (· / N) h
      simpa [Nat.add_div_of_dvd_right, Nat.mul_comm _ N, Nat.mul_add_div (by omega : 0 < N),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using this
    rw [h3] at h
    exact Subtype.ext (Prod.ext (by omega) h3)
  · have hd := fun h' => hc (hl.2 h')
    rw [dif_neg hc, dif_neg hd] at h
    have h1 := congrArg Subtype.val (t.1.injective (Fin.ext (Nat.add_right_cancel h)))
    have h2 := (Prod.mk.inj h1).2
    exact Subtype.ext (Prod.ext (Prod.mk.inj h1).1 (by omega))

/-- The numbers increase along each row. -/
theorem columnNumber_lt_of_row {c d : (attachColumns N l μ hμ).cells} (h1 : c.1.1 = d.1.1)
    (h2 : c.1.2 < d.1.2) : columnNumber t c < columnNumber t d := by
  by_cases hd : d.1.2 < l
  · have hc := h2.trans hd
    have h3 := row_lt_of_lt hc
    have h4 := Nat.mul_le_mul_right N h2
    rw [Nat.succ_mul] at h4
    rw [columnNumber, dif_pos hc, columnNumber, dif_pos hd]
    omega
  · by_cases hc : c.1.2 < l
    · exact ((columnNumber_lt_iff t c).2 hc).trans_le
        (not_lt.1 fun h => hd ((columnNumber_lt_iff t d).1 h))
    · rw [columnNumber, dif_neg hc, columnNumber, dif_neg hd]
      exact Nat.add_lt_add_right (t.2.1 _ _ h1 (Nat.sub_lt_sub_right (not_lt.1 hc) h2)) _

/-- The numbers increase down each column. -/
theorem columnNumber_lt_of_column {c d : (attachColumns N l μ hμ).cells} (h1 : c.1.2 = d.1.2)
    (h2 : c.1.1 < d.1.1) : columnNumber t c < columnNumber t d := by
  by_cases hd : d.1.2 < l
  · rw [columnNumber, dif_pos (h1 ▸ hd), columnNumber, dif_pos hd, h1]
    exact Nat.add_lt_add_left h2 _
  · rw [columnNumber, dif_neg (h1 ▸ hd), columnNumber, dif_neg hd]
    exact Nat.add_lt_add_right (t.2.2 _ _ (congrArg (· - l) h1) h2) _

/-- The standard tableau that first fills the `l` new columns, from left to right and each from top
to bottom, and then the cells of `μ` in the order of `t`. -/
noncomputable def columnsFirst :
    StandardTableau (attachColumns N l μ hμ).cells (n + N * l) :=
  ⟨Equiv.ofBijective (fun c => ⟨columnNumber t c, columnNumber_lt t c⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => columnNumber_injective t (congrArg Fin.val h), by
        rw [Fintype.card_fin, Fintype.card_coe, card_attachColumns, ← Fintype.card_coe,
          Fintype.card_congr t.1, Fintype.card_fin]⟩),
    fun _ _ => columnNumber_lt_of_row t, fun _ _ => columnNumber_lt_of_column t⟩

/-- The numbers of the cells. -/
theorem columnsFirst_apply : ((columnsFirst t).1 c : ℕ) = columnNumber t c := rfl

/-- A cell belongs to the first `j` cells of a tableau if its number is less than `j`. -/
theorem mem_truncatedShape {ν : YoungDiagram} {m : ℕ} {u : StandardTableau ν.cells m} {j : ℕ}
    {c : ℕ × ℕ} : c ∈ truncatedShape u j ↔ ∃ h : c ∈ ν.cells, (u.1 ⟨c, h⟩ : ℕ) < j := by
  rw [← YoungDiagram.mem_cells]
  simp [truncatedShape]

/-- If `t` is admissible, so is the tableau that begins with the new columns. -/
theorem isAdmissible_columnsFirst {K : ℕ} (hK : 1 ≤ K) (ht : IsAdmissible N (N + K) t) :
    IsAdmissible N (N + K) (columnsFirst (N := N) (l := l) (hμ := hμ) t) := by
  intro j hj
  set D := truncatedShape (columnsFirst (N := N) (l := l) (hμ := hμ) t) j with hD
  have hrow {i c : ℕ} (h : (i, c) ∈ μ.cells) : i < N :=
    ((mem_iff_lt_colLen.1 h).trans_le (μ.colLen_anti 0 c (Nat.zero_le c))).trans_le hμ
  refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · obtain ⟨h1, -⟩ := mem_truncatedShape.1 (mem_iff_lt_colLen.2 h)
    rcases mem_attachColumns.1 h1 with h2 | h2
    · exact h2.1.false
    · exact (hrow h2.2).false
  · set r := D.rowLen (N - 1) with hr
    obtain ⟨h1, h2⟩ := mem_truncatedShape.1 (mem_iff_lt_rowLen.2 (show r + K < D.rowLen 0 by omega))
    have hN : 0 < N := by
      rcases mem_attachColumns.1 h1 with h3 | h3
      exacts [h3.1, hrow h3.2]
    refine (show (N - 1, r) ∉ D from fun h' => (mem_iff_lt_rowLen.1 h').false)
      (mem_truncatedShape.2 ?_)
    rw [columnsFirst_apply, columnNumber] at h2
    by_cases hrl : r < l
    · have h3 : (N - 1, r) ∈ (attachColumns N l μ hμ).cells :=
        mem_attachColumns.2 (Or.inl ⟨by simp only; omega, hrl⟩)
      refine ⟨h3, ?_⟩
      rw [columnsFirst_apply, columnNumber, dif_pos hrl]
      have h4 : (r + 1) * N = r * N + N := Nat.succ_mul r N
      split_ifs at h2 with h5
      · have := Nat.mul_le_mul_right N (show r + 1 ≤ r + K by omega)
        simp only at h2 ⊢
        omega
      · have := Nat.mul_le_mul_right N (show r + 1 ≤ l from hrl)
        rw [Nat.mul_comm l N] at this
        simp only at h2 ⊢
        omega
    · have h5 : ¬r + K < l := by omega
      rw [dif_neg h5] at h2
      have h6 : (0, r + K - l) ∈ truncatedShape t (j - N * l) :=
        mem_truncatedShape.2 ⟨((mem_attachColumns.1 h1).resolve_left fun h' => h5 h'.2).2,
          Nat.lt_sub_of_add_lt h2⟩
      have h7 := mem_iff_lt_rowLen.1 h6
      have h8 := (ht (j - N * l) (by omega)).2
      obtain ⟨h9, h10⟩ := mem_truncatedShape.1 (mem_iff_lt_rowLen.2
        (show r - l < (truncatedShape t (j - N * l)).rowLen (N - 1) by omega))
      refine ⟨mem_attachColumns.2 (Or.inr ⟨not_lt.1 hrl, h9⟩), ?_⟩
      rw [columnsFirst_apply, columnNumber, dif_neg hrl]
      simp only at h10 ⊢
      omega

/-- The admissible standard tableau that first fills the `l` new columns and then goes on as `t`. -/
noncomputable def admissibleColumnsFirst {K : ℕ} (hK : 1 ≤ K)
    (t : AdmissibleTableau N (N + K) μ n) :
    AdmissibleTableau N (N + K) (attachColumns N l μ hμ) (n + N * l) :=
  ⟨columnsFirst t.1, isAdmissible_columnsFirst t.1 hK t.2⟩

/-- Different tableaux go on differently. -/
theorem admissibleColumnsFirst_injective {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (admissibleColumnsFirst (N := N) (l := l) (n := n) (hμ := hμ) hK) := by
  intro t u h
  refine Subtype.ext (Subtype.ext (Equiv.ext fun ⟨⟨i, j⟩, hc⟩ => Fin.ext ?_))
  have h1 : (i, j + l) ∈ (attachColumns N l μ hμ).cells :=
    mem_attachColumns.2 (Or.inr ⟨Nat.le_add_left _ _, by simpa using hc⟩)
  have h2 : columnNumber t.1 ⟨_, h1⟩ = columnNumber u.1 ⟨_, h1⟩ :=
    congrArg (fun v : AdmissibleTableau N (N + K) (attachColumns N l μ hμ) (n + N * l) =>
      (v.1.1 ⟨_, h1⟩ : ℕ)) h
  simpa [columnNumber] using h2

end ComplementaryLemmas
