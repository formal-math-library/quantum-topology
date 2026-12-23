/-
The braid word read off the designed grid.
-/
import Canon.Lemmas.Dowlin.DesignedGrid
import Canon.Lemmas.Grid.EventBraidWord
import Mathlib.Data.List.Sort

/-!
# The braid word of the designed grid

With the horizontal segments that run back turned around the back of a cylinder, the designed
grid reads a word `u`, then the word of the braid, then the inverse of `u`: the closing arcs come
down in a half twist on the left and go up in the opposite half twist on the right.

* `Grid.BraidGrid.braidLetters_diagram`: the crossings read off the designed grid.
* `Grid.BraidGrid.braidStrands_diagram`: it has the strands of the word.
-/

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The choice at the blocks in which every block shows its crossing. -/
abbrev crossings : Fin w.length → Bool := fun _ => false

/-- The row `x` is met by the vertical line just before the column `c` when the segments that
run back are turned around the back. -/
def Alive (c : Col w) (x : Row w) : Prop :=
  (colO w x < c ∧ c ≤ colX w (crossings w) x) ∨
    (colX w (crossings w) x < colO w x ∧ (colO w x < c ∨ c ≤ colX w (crossings w) x))

instance (c : Col w) : DecidablePred (Alive w c) := fun _ => by unfold Alive; infer_instance

/-- The key of a left end. -/
theorem colKey_left (k : Fin m) : colKey w (.left k) = toLex (0, k.val) := rfl

/-- The key of a right end. -/
theorem colKey_right (k : Fin m) : colKey w (.right k) = toLex (w.length + 1, m - 1 - k.val) := rfl

/-- The key of a step. -/
theorem colKey_step (t : Fin w.length) (k : Fin m) :
    colKey w (.step t k) = toLex (t.val + 1, k.val) := rfl

/-- The key of a column of a block. -/
theorem colKey_exit (t : Fin w.length) (e : Bool) :
    colKey w (.exit t e) = toLex (t.val + 1, m + if e then 1 else 0) := rfl

/-- The key of a closing arc. -/
theorem rowKey_top (k : Fin m) : rowKey w (.top k) = toLex (2 * m, m - 1 - k.val) := rfl

/-- The key of a strand row. -/
theorem rowKey_strand (k : Fin m) (t : Fin (w.length + 1)) :
    rowKey w (.strand k t) = toLex (2 * k.val, t.val) := rfl

/-- The key of a row of a block. -/
theorem rowKey_block (t : Fin w.length) (u : Bool) :
    rowKey w (.block t u) = toLex (2 * pos w t + 1, 2 * t.val + if u then 1 else 0) := rfl

/-- The order of the heights of two rows, written out. -/
theorem row_lt {a b a' b' : ℕ} {x y : Row w} (hx : rowKey w x = toLex (a, b))
    (hy : rowKey w y = toLex (a', b')) : x < y ↔ a < a' ∨ a = a' ∧ b < b' := by
  rw [row_lt_iff, hx, hy, Prod.Lex.toLex_lt_toLex]

/-- The column of the `O` of a strand row, by its key. -/
theorem colKey_colO_strand (k : Fin m) (t : Fin (w.length + 1)) :
    ∃ b, colKey w (colO w (.strand k t)) = toLex (t.val, b) ∧
      ((b < m ∧ b = k.val ∧
          (∀ t' : Fin w.length, t = t'.succ → k ≠ lo w t' ∧ k ≠ hi w t')) ∨
        ∃ t' : Fin w.length, t = t'.succ ∧
          ((k = lo w t' ∧ b = m + if sgn w t' then 0 else 1) ∨
            (k = hi w t' ∧ b = m + if sgn w t' then 1 else 0))) := by
  by_cases h : t = 0
  · subst h
    exact ⟨k.val, by simp [colO, colKey],
      Or.inl ⟨k.isLt, rfl, fun t' h => absurd h.symm (Fin.succ_ne_zero t')⟩⟩
  · obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.2 h
    simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ]
    by_cases h1 : k = lo w t'
    · refine ⟨_, ?_, Or.inr ⟨t', rfl, Or.inl ⟨h1, rfl⟩⟩⟩
      rw [if_pos h1]
      cases sgn w t' <;> simp [colKey]
    · by_cases h2 : k = hi w t'
      · refine ⟨_, ?_, Or.inr ⟨t', rfl, Or.inr ⟨h2, rfl⟩⟩⟩
        rw [if_neg h1, if_pos h2]
        cases sgn w t' <;> simp [colKey]
      · refine ⟨k.val, ?_, Or.inl ⟨k.isLt, rfl, fun t'' ht => ?_⟩⟩
        · simp [h1, h2, colKey]
        · rw [← Fin.succ_inj.1 ht]
          exact ⟨h1, h2⟩

/-- The column of the `X` of a strand row, by its key. -/
theorem colKey_colX_strand (k : Fin m) (t : Fin (w.length + 1)) :
    colKey w (colX w (crossings w) (.strand k t)) =
      toLex (t.val + 1,
        if t.val = w.length then m - 1 - k.val else k.val) := by
  by_cases h : t = Fin.last w.length
  · subst h
    simp [colX, colKey]
  · have : t.val ≠ w.length := fun e => h (Fin.ext e)
    simp [colX, colKey, h, this]

/-- A strand row is met before the columns after its `O` up to its `X`. -/
theorem alive_strand_iff (c : Col w) (k : Fin m) (t : Fin (w.length + 1)) :
    Alive w c (.strand k t) ↔
      colO w (.strand k t) < c ∧ c ≤ colX w (crossings w) (.strand k t) := by
  have h : colO w (.strand k t) < colX w (crossings w) (.strand k t) := by
    obtain ⟨b, hb, -⟩ := colKey_colO_strand w k t
    rw [col_lt_iff, hb, colKey_colX_strand, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by split_ifs <;> omega)
  exact ⟨fun H => H.elim id fun H => absurd H.1 h.not_gt, Or.inl⟩

/-- A row of a block is met between the step into it and its column of the block. -/
theorem alive_block_iff (c : Col w) (t : Fin w.length) (u : Bool) :
    Alive w c (.block t u) ↔
      colO w (.block t u) < c ∧ c ≤ colX w (crossings w) (.block t u) := by
  have h : colO w (.block t u) < colX w (crossings w) (.block t u) := by
    simp only [colO, colX, col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex]
    have := (side w t u).isLt
    exact Or.inr ⟨trivial, by omega⟩
  exact ⟨fun H => H.elim id fun H => absurd H.1 h.not_gt, Or.inl⟩

/-- A closing arc is met outside the two columns of its ends. -/
theorem alive_top_iff (c : Col w) (k : Fin m) :
    Alive w c (.top k) ↔ Col.right k < c ∨ c ≤ Col.left k := by
  have h : (Col.left k : Col w) < Col.right k := by
    simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex]
    omega
  simp only [Alive, colO, colX]
  exact ⟨fun H => H.elim (fun H => Or.inl H.1) fun H => H.2, fun H => Or.inr ⟨h, H⟩⟩

/-- Comparisons of two columns, written out. -/
theorem col_lt {a b a' b' : ℕ} {c d : Col w} (hc : colKey w c = toLex (a, b))
    (hd : colKey w d = toLex (a', b')) : c < d ↔ a < a' ∨ a = a' ∧ b < b' := by
  rw [col_lt_iff, hc, hd, Prod.Lex.toLex_lt_toLex]

/-- Comparisons of two columns, written out, equality allowed. -/
theorem col_le {a b a' b' : ℕ} {c d : Col w} (hc : colKey w c = toLex (a, b))
    (hd : colKey w d = toLex (a', b')) : c ≤ d ↔ a < a' ∨ a = a' ∧ b ≤ b' := by
  rw [← not_lt, col_lt w hd hc]
  omega

/-- The rows met before the left end of a closing arc. -/
theorem alive_left_iff (k : Fin m) (x : Row w) :
    Alive w (.left k) x ↔
      (∃ k', k ≤ k' ∧ x = .top k') ∨ ∃ k', k' < k ∧ x = .strand k' 0 := by
  rcases x with k' | ⟨k', t⟩ | ⟨t, u⟩
  · rw [alive_top_iff, col_lt w (colKey_right w k') (colKey_left w k),
      col_le w (colKey_left w k) (colKey_left w k')]
    simp only [Row.top.injEq, exists_eq_right', reduceCtorEq, and_false, exists_false, or_false,
      false_and, true_and, Fin.le_def]
    omega
  · obtain ⟨b, hb, hb'⟩ := colKey_colO_strand w k' t
    rw [alive_strand_iff, col_lt w hb (colKey_left w k),
      col_le w (colKey_left w k) (colKey_colX_strand w k' t)]
    simp only [reduceCtorEq, and_false, exists_false, false_or, Row.strand.injEq]
    constructor
    · rintro ⟨h | ⟨h, h'⟩, -⟩
      · omega
      · refine ⟨k', ?_, rfl, Fin.ext h⟩
        rcases hb' with ⟨-, hbk, -⟩ | ⟨t', rfl, -⟩
        · rw [Fin.lt_def]; omega
        · simp at h
    · rintro ⟨_, hk, rfl, rfl⟩
      rcases hb' with ⟨-, hbk, -⟩ | ⟨t', h, -⟩
      · refine ⟨Or.inr ⟨rfl, ?_⟩, Or.inl (by simp)⟩
        rw [Fin.lt_def] at hk; omega
      · exact absurd h.symm (Fin.succ_ne_zero t')
  · rw [alive_block_iff]
    simp only [colO, colX, col_lt w (colKey_step w t (side w t u)) (colKey_left w k), reduceCtorEq, and_false, exists_false, or_false,
      false_and, iff_false]
    omega

/-- The rows met before the right end of a closing arc. -/
theorem alive_right_iff (k : Fin m) (x : Row w) :
    Alive w (.right k) x ↔
      (∃ k', k < k' ∧ x = .top k') ∨ ∃ k', k' ≤ k ∧ x = .strand k' (Fin.last w.length) := by
  have hk := k.isLt
  rcases x with k' | ⟨k', t⟩ | ⟨t, u⟩
  · have hk' := k'.isLt
    rw [alive_top_iff, col_lt w (colKey_right w k') (colKey_right w k),
      col_le w (colKey_right w k) (colKey_left w k')]
    simp only [Row.top.injEq, exists_eq_right', reduceCtorEq, and_false, exists_false, or_false,
      false_and, true_and, Fin.lt_def]
    omega
  · have hk' := k'.isLt
    obtain ⟨b, hb, hb'⟩ := colKey_colO_strand w k' t
    rw [alive_strand_iff, col_lt w hb (colKey_right w k),
      col_le w (colKey_right w k) (colKey_colX_strand w k' t)]
    simp only [reduceCtorEq, and_false, exists_false, false_or, Row.strand.injEq]
    constructor
    · rintro ⟨-, h | ⟨h, h'⟩⟩
      · have := t.isLt
        omega
      · have ht : t.val = w.length := by omega
        refine ⟨k', ?_, rfl, Fin.ext ht⟩
        rw [if_pos ht] at h'
        rw [Fin.le_def]; omega
    · rintro ⟨_, h, rfl, rfl⟩
      rw [Fin.le_def] at h
      exact ⟨Or.inl (by simp), Or.inr ⟨by simp, by simp; omega⟩⟩
  · have ht := t.isLt
    rw [alive_block_iff]
    simp only [colO, colX, col_le w (colKey_right w k) (colKey_exit w t _),
      col_lt w (colKey_step w t _) (colKey_right w k), reduceCtorEq, and_false,
      exists_false, or_false, iff_false]
    omega

/-- At the step of a strand no row met there lies strictly between its two rows. -/
theorem not_alive_of_between_step (t : Fin w.length) (k : Fin m) (x : Row w)
    (hx : (rowX w (crossings w) (.step t k) < x ∧ x < rowO w (.step t k)) ∨
      (rowO w (.step t k) < x ∧ x < rowX w (crossings w) (.step t k))) :
    ¬ Alive w (.step t k) x := by
  intro hA
  have hX : rowKey w (rowX w (crossings w) (.step t k)) = toLex (2 * k.val, t.val) := rfl
  obtain ⟨a, b, hO, hab⟩ : ∃ a b, rowKey w (rowO w (.step t k)) = toLex (a, b) ∧
      ((k = lo w t ∧ a = 2 * k.val + 1 ∧ b = 2 * t.val) ∨
        (k = hi w t ∧ a + 1 = 2 * k.val ∧ b = 2 * t.val + 1) ∨
        (a = 2 * k.val ∧ b = t.val + 1)) := by
    by_cases h1 : k = lo w t
    · exact ⟨2 * pos w t + 1, 2 * t.val, by simp [rowO, rowKey, h1],
        Or.inl ⟨h1, by simp [h1, lo], rfl⟩⟩
    · by_cases h2 : k = hi w t
      · exact ⟨2 * pos w t + 1, 2 * t.val + 1, by simp [rowO, rowKey, h2, (lo_ne_hi w t).symm],
          Or.inr (Or.inl ⟨h2, by simp [h2, hi]; omega, rfl⟩)⟩
      · exact ⟨2 * k.val, t.val + 1, by simp [rowO, rowKey, h1, h2], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rcases x with k' | ⟨k', t'⟩ | ⟨t', u⟩
  · have hk := k.isLt
    have hk' := k'.isLt
    simp only [row_lt w hX (rowKey_top w k'), row_lt w hO
      (rowKey_top w k'), row_lt w (rowKey_top w k') hO,
      row_lt w (rowKey_top w k') hX] at hx
    rcases hab with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨ha, hb⟩ <;>
      (try simp only [lo, hi] at *) <;> omega
  · simp only [row_lt w hX (rowKey_strand w k' t'), row_lt w hO
      (rowKey_strand w k' t'), row_lt w (rowKey_strand w k' t') hO,
      row_lt w (rowKey_strand w k' t') hX] at hx
    obtain ⟨c, hc, hc'⟩ := colKey_colO_strand w k' t'
    rw [alive_strand_iff, col_lt w hc (colKey_step w t k),
      col_le w (colKey_step w t k) (colKey_colX_strand w k' t')] at hA
    have hc'' : c = k'.val ∨ m ≤ c := by
      rcases hc' with ⟨-, h, -⟩ | ⟨t'', -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact Or.inl h
      · exact Or.inr (h ▸ Nat.le_add_right _ _)
      · exact Or.inr (h ▸ Nat.le_add_right _ _)
    clear hc'
    have hk := k.isLt
    have ht := t.isLt
    rcases hab with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨ha, hb⟩ <;>
      (try simp only [lo, hi] at *) <;> split_ifs at hA <;> omega
  · simp only [row_lt w hX (rowKey_block w t' u), row_lt w hO
      (rowKey_block w t' u), row_lt w (rowKey_block w t' u) hO,
      row_lt w (rowKey_block w t' u) hX] at hx
    rw [alive_block_iff] at hA
    simp only [colO, colX, col_lt w (colKey_step w t' _) (colKey_step w t k),
      col_le w (colKey_step w t k) (colKey_exit w t' _)] at hA
    have hk := k.isLt
    rcases hab with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨ha, hb⟩ <;> cases u <;>
      simp only [lo, hi, side, pos, Bool.false_eq_true, if_true, if_false] at * <;> omega

/-- The rows met before the first column of a block. -/
theorem alive_exit_false_iff (t : Fin w.length) (x : Row w) :
    Alive w (.exit t false) x ↔ (∃ u, x = .block t u) ∨
      ∃ k, k ≠ lo w t ∧ k ≠ hi w t ∧ x = .strand k t.succ := by
  have ht := t.isLt
  rcases x with k | ⟨k, t'⟩ | ⟨t', u⟩
  · have hk := k.isLt
    rw [alive_top_iff, col_lt w (colKey_right w k) (colKey_exit w t false),
      col_le w (colKey_exit w t false) (colKey_left w k)]
    simp only [reduceCtorEq, exists_false, and_false, or_false, iff_false, Bool.false_eq_true,
      if_false]
    omega
  · have hk := k.isLt
    obtain ⟨b, hb, hb'⟩ := colKey_colO_strand w k t'
    rw [alive_strand_iff, col_lt w hb (colKey_exit w t false),
      col_le w (colKey_exit w t false) (colKey_colX_strand w k t')]
    simp only [reduceCtorEq, exists_false, false_or, Row.strand.injEq, Bool.false_eq_true,
      if_false]
    constructor
    · rintro ⟨h1, h2⟩
      have ht' : t' = t.succ := Fin.ext (by
        rw [Fin.val_succ]
        rcases h1 with h1 | ⟨h1, -⟩ <;> rcases h2 with h2 | ⟨h2, h3⟩
        · omega
        · by_cases hL : t'.val = w.length
          · rw [if_pos hL] at h3; omega
          · rw [if_neg hL] at h3; omega
        · omega
        · omega)
      subst ht'
      rcases hb' with ⟨-, -, hk'⟩ | ⟨t'', ht'', hk'⟩
      · exact ⟨k, (hk' t rfl).1, (hk' t rfl).2, rfl, rfl⟩
      · obtain rfl := Fin.succ_inj.1 ht''
        rcases h1 with h1 | ⟨-, h1⟩
        · simp only [Fin.val_succ] at h1; omega
        · rcases hk' with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rintro ⟨_, h1, h2, rfl, rfl⟩
      refine ⟨Or.inr ⟨by simp, ?_⟩, Or.inl (by simp)⟩
      rcases hb' with ⟨-, hbk, -⟩ | ⟨t'', ht'', hk'⟩
      · omega
      · obtain rfl := Fin.succ_inj.1 ht''
        rcases hk' with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h h1
        · exact absurd h h2
  · have hs := (side w t' u).isLt
    rw [alive_block_iff]
    simp only [colO, colX, col_lt w (colKey_step w t' _) (colKey_exit w t false),
      col_le w (colKey_exit w t false) (colKey_exit w t' _), reduceCtorEq, and_false,
      exists_false, or_false, Row.block.injEq, exists_and_left, exists_eq', and_true,
      Bool.false_eq_true, if_false, Fin.ext_iff]
    omega

/-- At the second column of a block no row met there lies strictly between its two rows. -/
theorem not_alive_of_between_exit (t : Fin w.length) (x : Row w)
    (hx : (rowX w (crossings w) (.exit t true) < x ∧ x < rowO w (.exit t true)) ∨
      (rowO w (.exit t true) < x ∧ x < rowX w (crossings w) (.exit t true))) :
    ¬ Alive w (.exit t true) x := by
  intro hA
  have hX : rowKey w (rowX w (crossings w) (.exit t true)) =
      toLex (2 * pos w t + 1, 2 * t.val + if sgn w t then 0 else 1) := by
    cases h : sgn w t <;> simp [rowX, rowKey, h]
  have hO : rowKey w (rowO w (.exit t true)) =
      toLex (2 * (pos w t + if sgn w t then 1 else 0), t.val + 1) := by
    cases h : sgn w t <;> simp [rowO, rowKey, h, side, lo, hi]
  have ht := t.isLt
  have hp := (hi w t).isLt
  rcases x with k | ⟨k, t'⟩ | ⟨t', u⟩
  · simp only [row_lt w hX (rowKey_top w k), row_lt w hO
      (rowKey_top w k), row_lt w (rowKey_top w k) hO,
      row_lt w (rowKey_top w k) hX] at hx
    simp only [hi] at hp
    split_ifs at hx <;> omega
  · simp only [row_lt w hX (rowKey_strand w k t'), row_lt w hO
      (rowKey_strand w k t'), row_lt w (rowKey_strand w k t') hO,
      row_lt w (rowKey_strand w k t') hX] at hx
    obtain ⟨b, hb, hb'⟩ := colKey_colO_strand w k t'
    rw [alive_strand_iff, col_lt w hb (colKey_exit w t true),
      col_le w (colKey_exit w t true) (colKey_colX_strand w k t')] at hA
    simp only [hi, if_true] at hp hA
    have hk := k.isLt
    obtain ⟨h1, h2⟩ := hA
    rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩ <;> split_ifs at * <;> omega
  · simp only [row_lt w hX (rowKey_block w t' u), row_lt w hO
      (rowKey_block w t' u), row_lt w (rowKey_block w t' u) hO,
      row_lt w (rowKey_block w t' u) hX] at hx
    rw [alive_block_iff] at hA
    have hs := (side w t' u).isLt
    simp only [colO, colX, col_lt w (colKey_step w t' _) (colKey_exit w t true),
      col_le w (colKey_exit w t true) (colKey_exit w t' _), if_true] at hA
    have htt : t' = t := Fin.ext (by omega)
    subst htt
    cases hb : sgn w t' <;> cases u <;> simp [hb] at hA hx

/-- The rows met before a column of the grid are the rows that are alive there. -/
theorem rowsBefore_colIdx (c : Col w) :
    (diagram w (crossings w)).rowsBefore (colIdx w c : Fin (size w)).val =
      (Finset.univ.filter (Alive w c)).map (rowIdx w).toEquiv.toEmbedding := by
  ext j
  obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
  have hO : (diagram w (crossings w)).O.symm (rowIdx w x) = colIdx w (colO w x) := by
    rw [Equiv.symm_apply_eq, diagram_O, rowO_colO]
  have hX : (diagram w (crossings w)).X.symm (rowIdx w x) = colIdx w (colX w (crossings w) x) := by
    rw [Equiv.symm_apply_eq, diagram_X, rowX_colX]
  simp only [Diagram.rowsBefore, Finset.mem_filter, Finset.mem_univ, true_and, hO, hX,
    Fin.val_fin_lt, Fin.val_fin_le, OrderIso.lt_iff_lt, OrderIso.le_iff_le, Finset.mem_map,
    Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by rwa [(rowIdx w).injective hxy] at hy⟩

/-- The rows met before a column that satisfy a condition, counted on the designed rows. -/
theorem card_rowsBefore (c : Col w) (p : Fin (size w) → Prop) [DecidablePred p] :
    (((diagram w (crossings w)).rowsBefore (colIdx w c : Fin (size w)).val).filter p).card =
      (Finset.univ.filter fun x => Alive w c x ∧ p (rowIdx w x)).card := by
  rw [rowsBefore_colIdx, Finset.filter_map, Finset.card_map, Finset.filter_filter]
  rfl

/-- The crossings made in a column between whose two rows no row met there lies. -/
theorem columnLetters_eq_nil (c : Col w)
    (h : ∀ x, (rowX w (crossings w) c < x ∧ x < rowO w c) ∨
      (rowO w c < x ∧ x < rowX w (crossings w) c) → ¬ Alive w c x) :
    (diagram w (crossings w)).columnLetters (colIdx w c) = [] := by
  have hb : (Finset.univ.filter fun x => Alive w c x ∧
        (rowX w (crossings w) c < x ∧ x < rowO w c)).card = 0 ∧
      (Finset.univ.filter fun x => Alive w c x ∧
        (rowO w c < x ∧ x < rowX w (crossings w) c)).card = 0 :=
    ⟨Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => h x (Or.inl hx.2) hx.1),
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx => h x (Or.inr hx.2) hx.1)⟩
  simp only [Diagram.columnLetters, diagram_O, diagram_X, OrderIso.lt_iff_lt, card_rowsBefore,
    hb.1, hb.2, List.range_zero, List.map_nil, ite_self]

/-- The step of a strand makes no crossing. -/
theorem columnLetters_step (t : Fin w.length) (k : Fin m) :
    (diagram w (crossings w)).columnLetters (colIdx w (.step t k)) = [] :=
  columnLetters_eq_nil w _ (not_alive_of_between_step w t k)

/-- The second column of a block makes no crossing. -/
theorem columnLetters_exit_true (t : Fin w.length) :
    (diagram w (crossings w)).columnLetters (colIdx w (.exit t true)) = [] :=
  columnLetters_eq_nil w _ (not_alive_of_between_exit w t)

/-- The rows of a given shape met before a column, counted by the positions. -/
theorem card_filter_eq_card_map {c : Col w} {p : Row w → Prop} [DecidablePred p]
    (f : Fin m → Row w) (hf : Function.Injective f) (S : Finset (Fin m))
    (h : ∀ x, Alive w c x ∧ p x ↔ ∃ k ∈ S, f k = x) :
    (Finset.univ.filter fun x => Alive w c x ∧ p x).card = S.card := by
  rw [← Finset.card_map ⟨f, hf⟩]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, h]

/-- The crossings at the left end of a closing arc: its strand comes down over those nested
inside it. -/
theorem columnLetters_left (k : Fin m) :
    (diagram w (crossings w)).columnLetters (colIdx w (.left k)) =
      (List.range (m - 1 - k.val)).map fun a => (m - 1 - 1 - a, true) := by
  have hk := k.isLt
  have hlt : ¬ rowX w (crossings w) (.left k) < rowO w (.left k) := by
    rw [rowX, rowO, row_lt w (rowKey_top w k) (rowKey_strand w k 0)]
    omega
  simp only [Diagram.columnLetters, diagram_O, diagram_X, OrderIso.lt_iff_lt, if_neg hlt]
  have h1 : (Finset.univ.filter fun x => Alive w (.left k) x ∧
      (rowO w (.left k) < x ∧ x < rowX w (crossings w) (.left k))).card = m - 1 - k.val := by
    rw [card_filter_eq_card_map w Row.top (fun a b => Row.top.inj) (Finset.Ioi k) fun x => ?_,
      Fin.card_Ioi]
    rw [alive_left_iff]
    simp only [rowX, rowO, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨k', hkk', rfl⟩ | ⟨k', hkk', rfl⟩, h1, h2⟩
      · rw [row_lt w (rowKey_top w k') (rowKey_top w k)] at h2
        exact ⟨k', by rw [Fin.lt_def]; omega, rfl⟩
      · rw [row_lt w (rowKey_strand w k 0) (rowKey_strand w k' 0)] at h1
        rw [Fin.lt_def] at hkk'
        omega
    · rintro ⟨k', hkk', rfl⟩
      have hk' := k'.isLt
      rw [Fin.lt_def] at hkk'
      rw [row_lt w (rowKey_strand w k 0) (rowKey_top w k'),
        row_lt w (rowKey_top w k') (rowKey_top w k)]
      exact ⟨Or.inl ⟨k', by rw [Fin.le_def]; omega, rfl⟩, by omega, by omega⟩
  have h2 : (Finset.univ.filter fun x => Alive w (.left k) x ∧
      x < rowX w (crossings w) (.left k)).card = m - 1 := by
    rw [card_filter_eq_card_map w (fun k' => if k' < k then Row.strand k' 0 else Row.top k')
      (fun a b hab => ?_) (Finset.univ.erase k) fun x => ?_]
    · simp
    · by_cases ha : a < k <;> by_cases hb : b < k <;> simp_all
    · rw [alive_left_iff]
      simp only [rowX, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨k', hkk', rfl⟩ | ⟨k', hkk', rfl⟩, h⟩
        · exact ⟨k', fun e => by subst e; exact lt_irrefl _ h, by simp [not_lt.2 hkk']⟩
        · exact ⟨k', hkk'.ne, by simp [hkk']⟩
      · rintro ⟨k', hne, rfl⟩
        have hk' := k'.isLt
        have hne' : k'.val ≠ k.val := fun e => hne (Fin.ext e)
        by_cases h : k' < k
        · rw [if_pos h, row_lt w (rowKey_strand w k' 0) (rowKey_top w k)]
          exact ⟨Or.inr ⟨k', h, rfl⟩, by omega⟩
        · rw [if_neg h, row_lt w (rowKey_top w k') (rowKey_top w k)]
          rw [not_lt] at h
          exact ⟨Or.inl ⟨k', h, rfl⟩, by rw [Fin.le_def] at h; omega⟩
  simp only [card_rowsBefore, OrderIso.lt_iff_lt, h1, h2]

/-- The crossings at the right end of a closing arc: its strand goes up over those nested
inside it. -/
theorem columnLetters_right (k : Fin m) :
    (diagram w (crossings w)).columnLetters (colIdx w (.right k)) =
      (List.range (m - 1 - k.val)).map fun a => (k.val + a, false) := by
  have hk := k.isLt
  have hlt : rowX w (crossings w) (.right k) < rowO w (.right k) := by
    rw [rowX, rowO, row_lt w (rowKey_strand w k _) (rowKey_top w k)]
    omega
  simp only [Diagram.columnLetters, diagram_O, diagram_X, OrderIso.lt_iff_lt, if_pos hlt]
  have h1 : (Finset.univ.filter fun x => Alive w (.right k) x ∧
      (rowX w (crossings w) (.right k) < x ∧ x < rowO w (.right k))).card = m - 1 - k.val := by
    rw [card_filter_eq_card_map w Row.top (fun a b => Row.top.inj) (Finset.Ioi k) fun x => ?_,
      Fin.card_Ioi]
    rw [alive_right_iff]
    simp only [rowX, rowO, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨k', hkk', rfl⟩ | ⟨k', hkk', rfl⟩, h1, h2⟩
      · exact ⟨k', hkk', rfl⟩
      · rw [row_lt w (rowKey_strand w k _) (rowKey_strand w k' _)] at h1
        rw [Fin.le_def] at hkk'
        omega
    · rintro ⟨k', hkk', rfl⟩
      have hk' := k'.isLt
      refine ⟨Or.inl ⟨k', hkk', rfl⟩, ?_⟩
      rw [Fin.lt_def] at hkk'
      rw [row_lt w (rowKey_strand w k _) (rowKey_top w k'),
        row_lt w (rowKey_top w k') (rowKey_top w k)]
      omega
  have h2 : (Finset.univ.filter fun x => Alive w (.right k) x ∧
      x < rowX w (crossings w) (.right k)).card = k.val := by
    rw [card_filter_eq_card_map w (fun k' => Row.strand k' (Fin.last _))
      (fun a b hab => (Row.strand.inj hab).1) (Finset.Iio k) fun x => ?_, Fin.card_Iio]
    rw [alive_right_iff]
    simp only [rowX, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨k', hkk', rfl⟩ | ⟨k', hkk', rfl⟩, h⟩
      · rw [row_lt w (rowKey_top w k') (rowKey_strand w k _)] at h
        omega
      · rw [row_lt w (rowKey_strand w k' _) (rowKey_strand w k _)] at h
        exact ⟨k', by rw [Fin.lt_def]; omega, rfl⟩
    · rintro ⟨k', hkk', rfl⟩
      refine ⟨Or.inr ⟨k', hkk'.le, rfl⟩, ?_⟩
      rw [Fin.lt_def] at hkk'
      rw [row_lt w (rowKey_strand w k' _) (rowKey_strand w k _)]
      omega
  simp only [card_rowsBefore, OrderIso.lt_iff_lt, h1, h2]

/-- The crossing at the first column of a block is that of its letter. -/
theorem columnLetters_exit_false (t : Fin w.length) :
    (diagram w (crossings w)).columnLetters (colIdx w (.exit t false)) = [(pos w t, sgn w t)] := by
  have hp := (hi w t).isLt
  simp only [hi] at hp
  have hbelow : ∀ u : Bool, (Finset.univ.filter fun x => Alive w (.exit t false) x ∧
      x < Row.block t u).card = pos w t + if u then 1 else 0 := by
    intro u
    rw [card_filter_eq_card_map w
      (fun k => if k = lo w t then Row.block t false else Row.strand k t.succ)
      (fun a b hab => ?_) (if u then Finset.Iic (lo w t) else Finset.Iio (lo w t)) fun x => ?_]
    · cases u <;> simp [lo]
    · by_cases ha : a = lo w t <;> by_cases hb : b = lo w t <;> simp_all
    · rw [alive_exit_false_iff]
      constructor
      · rintro ⟨⟨u', rfl⟩ | ⟨k, h1, h2, rfl⟩, h⟩
        · rw [row_lt w (rowKey_block w t u') (rowKey_block w t u)] at h
          cases u <;> cases u' <;> simp at h
          exact ⟨lo w t, by simp, by simp⟩
        · rw [row_lt w (rowKey_strand w k _) (rowKey_block w t u)] at h
          have h1' : k.val ≠ pos w t := fun e => h1 (Fin.ext e)
          refine ⟨k, ?_, if_neg h1⟩
          cases u <;>
            simp only [Bool.false_eq_true, if_false, if_true, Finset.mem_Iio, Finset.mem_Iic,
              Fin.lt_def, Fin.le_def, lo] <;> omega
      · rintro ⟨k, hk, rfl⟩
        by_cases h1 : k = lo w t
        · subst h1
          rw [if_pos rfl, row_lt w (rowKey_block w t false) (rowKey_block w t u)]
          cases u
          · simp at hk
          · exact ⟨Or.inl ⟨false, rfl⟩, by simp⟩
        · have h1' : k.val ≠ pos w t := fun e => h1 (Fin.ext e)
          have hk' : k.val < pos w t := by
            cases u <;>
              simp only [Bool.false_eq_true, if_false, if_true, Finset.mem_Iio, Finset.mem_Iic,
                Fin.lt_def, Fin.le_def, lo] at hk <;> omega
          refine ⟨Or.inr ⟨k, h1, fun e => ?_, if_neg h1⟩, ?_⟩
          · rw [e] at hk'
            simp [hi] at hk'
          · rw [if_neg h1, row_lt w (rowKey_strand w k _) (rowKey_block w t u)]
            omega
  simp only [Diagram.columnLetters, diagram_O, diagram_X, OrderIso.lt_iff_lt]
  cases hb : sgn w t
  · have hO : rowO w (.exit t false) = .strand (hi w t) t.succ := by simp [rowO, hb, side]
    have hX : rowX w (crossings w) (.exit t false) = .block t false := by simp [rowX, hb]
    rw [hO, hX]
    have hlt : Row.block t false < Row.strand (hi w t) t.succ := by
      rw [row_lt w (rowKey_block w t _) (rowKey_strand w _ _)]
      simp [hi]
      omega
    have hmid : (Finset.univ.filter fun x => Alive w (.exit t false) x ∧
        (Row.block t false < x ∧ x < Row.strand (hi w t) t.succ)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨.block t true, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [alive_exit_false_iff]
      constructor
      · rintro ⟨⟨u, rfl⟩ | ⟨k, h1, h2, rfl⟩, h3, h4⟩
        · rw [row_lt w (rowKey_block w t false) (rowKey_block w t u)] at h3
          cases u <;> simp at h3 ⊢
        · rw [row_lt w (rowKey_block w t false) (rowKey_strand w k _)] at h3
          rw [row_lt w (rowKey_strand w k _) (rowKey_strand w (hi w t) _)] at h4
          simp only [hi] at h4
          omega
      · rintro rfl
        rw [row_lt w (rowKey_block w t false) (rowKey_block w t true),
          row_lt w (rowKey_block w t true) (rowKey_strand w (hi w t) _)]
        refine ⟨Or.inl ⟨true, rfl⟩, by simp, ?_⟩
        simp [hi]
        omega
    rw [if_pos hlt]
    simp only [card_rowsBefore, OrderIso.lt_iff_lt, hmid]
    simp [hbelow]
  · have hO : rowO w (.exit t false) = .strand (lo w t) t.succ := by simp [rowO, hb, side]
    have hX : rowX w (crossings w) (.exit t false) = .block t true := by simp [rowX, hb]
    rw [hO, hX]
    have hlt : ¬ Row.block t true < Row.strand (lo w t) t.succ := by
      rw [row_lt w (rowKey_block w t _) (rowKey_strand w _ _)]
      simp [lo]
    have hmid : (Finset.univ.filter fun x => Alive w (.exit t false) x ∧
        (Row.strand (lo w t) t.succ < x ∧ x < Row.block t true)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨.block t false, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [alive_exit_false_iff]
      constructor
      · rintro ⟨⟨u, rfl⟩ | ⟨k, h1, h2, rfl⟩, h3, h4⟩
        · rw [row_lt w (rowKey_block w t u) (rowKey_block w t _)] at h4
          cases u <;> simp at h4 ⊢
        · have h1' : k.val ≠ pos w t := fun e => h1 (Fin.ext e)
          rw [row_lt w (rowKey_strand w (lo w t) _) (rowKey_strand w k _)] at h3
          rw [row_lt w (rowKey_strand w k _) (rowKey_block w t _)] at h4
          simp only [lo] at h3
          omega
      · rintro rfl
        rw [row_lt w (rowKey_strand w (lo w t) _) (rowKey_block w t false),
          row_lt w (rowKey_block w t false) (rowKey_block w t _)]
        exact ⟨Or.inl ⟨false, rfl⟩, by simp [lo], by simp⟩
    rw [if_neg hlt]
    simp only [card_rowsBefore, OrderIso.lt_iff_lt, hmid]
    simp [hbelow]

/-- The columns of the designed grid from left to right. -/
def colList : List (Col w) :=
  (List.finRange m).map Col.left ++
    ((List.finRange w.length).flatMap fun t =>
      (List.finRange m).map (Col.step t) ++ [Col.exit t false, Col.exit t true]) ++
    (List.finRange m).reverse.map Col.right

/-- The list of the columns is that of the numbered columns. -/
theorem map_colIdx_colList : (colList w).map (colIdx w) = List.finRange (size w) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (List.pairwise_lt_finRange _) fun a => ?_
  · rw [List.pairwise_map]
    simp only [OrderIso.lt_iff_lt, colList, List.pairwise_append, List.pairwise_flatMap,
      List.pairwise_map]
    refine ⟨⟨?_, ⟨fun t _ => ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact (List.pairwise_lt_finRange m).imp fun {k k'} h =>
        (col_lt w (colKey_left w k) (colKey_left w k')).2 (Or.inr ⟨rfl, h⟩)
    · exact (List.pairwise_lt_finRange m).imp fun {k k'} h =>
        (col_lt w (colKey_step w t k) (colKey_step w t k')).2 (Or.inr ⟨rfl, h⟩)
    · simp [col_lt w (colKey_exit w t false) (colKey_exit w t true)]
    · intro a ha b hb
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      obtain ⟨k, -, rfl⟩ := ha
      have := k.isLt
      rcases hb with rfl | rfl <;> rw [col_lt w (colKey_step w t k) (colKey_exit w t _)] <;>
        simp
    · refine (List.pairwise_lt_finRange w.length).imp fun {t t'} h a ha b hb => ?_
      rw [Fin.lt_def] at h
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨k, -, rfl⟩ | rfl | rfl <;> rcases hb with ⟨k', -, rfl⟩ | rfl | rfl <;>
        simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex] <;> omega
    · intro a ha b hb
      simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb
      obtain ⟨k, -, rfl⟩ := ha
      obtain ⟨t, -, ⟨k', -, rfl⟩ | rfl | rfl⟩ := hb <;>
        simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex] <;> omega
    · refine List.pairwise_reverse.2 ((List.pairwise_lt_finRange m).imp fun {k k'} h => ?_)
      rw [col_lt w (colKey_right w k') (colKey_right w k)]
      rw [Fin.lt_def] at h
      have := k'.isLt
      omega
    · intro a ha b hb
      simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_reverse] at ha hb
      obtain ⟨k', -, rfl⟩ := hb
      rcases ha with ⟨k, -, rfl⟩ | ⟨t, -, ⟨k, -, rfl⟩ | rfl | rfl⟩ <;>
        simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex] <;>
        omega
  · obtain ⟨c, rfl⟩ := (colIdx w).surjective a
    simp only [List.mem_finRange, iff_true, List.mem_map]
    refine ⟨c, ?_, rfl⟩
    rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k <;> simp [colList]
    exact ⟨t, by cases e <;> simp⟩

/-- The half twist made by the closing arcs on the left of the designed grid. -/
def twist (m : ℕ) : List (ℕ × Bool) :=
  (List.finRange m).flatMap fun k => (List.range (m - 1 - k.val)).map fun a => (m - 1 - 1 - a, true)

/-- The half twist made by the closing arcs on the right of the designed grid. -/
def untwist (m : ℕ) : List (ℕ × Bool) :=
  (List.finRange m).reverse.flatMap fun k => (List.range (m - 1 - k.val)).map fun a =>
    (k.val + a, false)

/-- **The crossings of the designed grid**: a half twist, the letters of the word, and the
opposite half twist. -/
theorem braidLetters_diagram :
    (diagram w (crossings w)).braidLetters =
      twist m ++ w.map (fun l => (l.1.val, l.2)) ++ untwist m := by
  have hw : (List.finRange w.length).flatMap (fun t => [(pos w t, sgn w t)]) =
      w.map fun l => (l.1.val, l.2) := by
    rw [← List.map_eq_flatMap]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [pos, sgn]
  rw [Diagram.braidLetters, ← map_colIdx_colList, List.flatMap_map, colList, List.flatMap_append,
    List.flatMap_append, List.flatMap_map, List.flatMap_map, List.flatMap_assoc, ← hw, twist,
    untwist]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · exact List.flatMap_congr fun k _ => columnLetters_left w k
  · refine List.flatMap_congr fun t _ => ?_
    simp [List.flatMap_append, List.flatMap_map, columnLetters_step, columnLetters_exit_false,
      columnLetters_exit_true]
  · exact List.flatMap_congr fun k _ => columnLetters_right w k

/-- The braid of the designed grid has as many strands as the word. -/
theorem braidStrands_diagram : (diagram w (crossings w)).braidStrands = m := by
  rw [Diagram.braidStrands]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : IsEmpty (Fin (size w)) := by
      rw [← not_nonempty_iff]
      rintro ⟨a⟩
      rcases (colIdx w).symm a with k | ⟨t, k⟩ | ⟨t, e⟩ | k
      · exact absurd k.isLt (by omega)
      · exact absurd k.isLt (by omega)
      · exact absurd (lo w t).isLt (by omega)
      · exact absurd k.isLt (by omega)
    rw [Finset.eq_empty_of_isEmpty ((diagram w (crossings w)).rowsBefore 0), Finset.card_empty, hm]
  · have h0 : (colIdx w (.left ⟨0, hm⟩)).val = 0 := by
      by_contra h
      have hpos : 0 < size w := by
        have := (colIdx w (.left (⟨0, hm⟩ : Fin m))).isLt
        omega
      have h' : colIdx w ((colIdx w).symm ⟨0, hpos⟩) < colIdx w (.left ⟨0, hm⟩) := by
        rw [OrderIso.apply_symm_apply, Fin.lt_def]
        exact Nat.pos_of_ne_zero h
      rw [OrderIso.lt_iff_lt, col_lt_iff, colKey_left,
        show colKey w ((colIdx w).symm ⟨0, hpos⟩) = toLex (ofLex (colKey w _)) from
          (toLex_ofLex _).symm, Prod.Lex.toLex_lt_toLex] at h'
      simp at h'
    rw [← h0, rowsBefore_colIdx, Finset.card_map]
    trans (Finset.univ.map ⟨Row.top (w := w), fun a b => Row.top.inj⟩).card
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rw [alive_left_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨k', -, rfl⟩ | ⟨k', hk', -⟩)
        · exact ⟨k', rfl⟩
        · exact absurd hk' (by simp [Fin.lt_def])
      · rintro ⟨k', rfl⟩
        exact Or.inl ⟨k', by simp [Fin.le_def], rfl⟩
    · simp

end BraidGrid

end Grid
