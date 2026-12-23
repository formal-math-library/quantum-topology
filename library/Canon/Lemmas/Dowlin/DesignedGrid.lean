/-
Grid diagrams of closed braids with a block of two rows and two columns at every crossing.
-/
import Canon.Grid.Diagram
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.DeriveFintype

/-!
# A grid diagram with a block at every letter of a braid word

For a word `w` on `m` strands we draw the closed braid from left to right.  The strand at the
position `k` before the letter `t` runs in the row `strand k t`; the closing arcs run back in the
rows `top k`, nested above all others.  At the letter `t` the two strands that cross first step
into the two adjacent rows `block t false` and `block t true`, lying between their positions, and
turn in the two adjacent columns `exit t false` and `exit t true`.  These two rows and two columns
are the block of the letter: its two `X`s are on a diagonal and the four other decorations of its
rows and columns are `O`s outside it.

* `Grid.BraidGrid.diagram w r`: the grid diagram in which the `X`s of the blocks `t` with
  `r t = true` are moved to the other diagonal; such a block shows the oriented smoothing, the
  others show the crossing of their letter.
* `Grid.BraidGrid.colW`, `colE`, `rowS`, `rowN`: the columns and rows of a block.
* `Grid.Diagram.SmoothingJoin`: the relation joining two columns of a diagram with blocks when
  their vertical segments follow one another in a smoothing of all the blocks.
-/

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The rows of the designed grid: the closing arcs, the strands between the letters and the two
rows of each block. -/
inductive Row
  /-- The closing arc of a position. -/
  | top (k : Fin m)
  /-- The strand at a position before a letter, or after the last one. -/
  | strand (k : Fin m) (t : Fin (w.length + 1))
  /-- A row of the block of a letter, the upper one for `true`. -/
  | block (t : Fin w.length) (up : Bool)
  deriving DecidableEq, Fintype

/-- The columns of the designed grid: the two ends of each closing arc, the steps of the strands
before each letter and the two columns of each block. -/
inductive Col
  /-- The left end of a closing arc. -/
  | left (k : Fin m)
  /-- The step of a strand at a letter. -/
  | step (t : Fin w.length) (k : Fin m)
  /-- A column of the block of a letter, the right one for `true`. -/
  | exit (t : Fin w.length) (right : Bool)
  /-- The right end of a closing arc. -/
  | right (k : Fin m)
  deriving DecidableEq, Fintype

/-- The position of the letter `t`, as a number. -/
def pos (t : Fin w.length) : ℕ := (w.get t).1.val

/-- The lower strand position at the letter `t`. -/
def lo (t : Fin w.length) : Fin m := ⟨pos w t, by have := (w.get t).1.isLt; unfold pos; omega⟩

/-- The upper strand position at the letter `t`. -/
def hi (t : Fin w.length) : Fin m :=
  ⟨pos w t + 1, by have := (w.get t).1.isLt; unfold pos; omega⟩

/-- The sign of the letter `t`. -/
def sgn (t : Fin w.length) : Bool := (w.get t).2

/-- The lower position at a letter is not the upper one. -/
theorem lo_ne_hi (t : Fin w.length) : lo w t ≠ hi w t :=
  fun h => absurd (congrArg Fin.val h) (by simp [lo, hi])

/-- The position at a letter on the upper side for `true`, on the lower side for `false`. -/
def side (t : Fin w.length) (up : Bool) : Fin m := if up then hi w t else lo w t

/-- The height of a row: the positions from the bottom, the rows of the blocks of the letters
between two positions, the closing arcs above everything, the top position innermost. -/
def rowKey : Row w → ℕ ×ₗ ℕ
  | .top k => toLex (2 * m, m - 1 - k.val)
  | .strand k t => toLex (2 * k.val, t.val)
  | .block t u => toLex (2 * pos w t + 1, 2 * t.val + if u then 1 else 0)

/-- The place of a column: the left ends, then the letters in order, then the right ends. -/
def colKey : Col w → ℕ ×ₗ ℕ
  | .left k => toLex (0, k.val)
  | .step t k => toLex (t.val + 1, k.val)
  | .exit t e => toLex (t.val + 1, m + if e then 1 else 0)
  | .right k => toLex (w.length + 1, m - 1 - k.val)

/-- Different rows have different heights. -/
theorem rowKey_injective : Function.Injective (rowKey w) := by
  intro x y h
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩ <;> rcases y with k' | ⟨k', t'⟩ | ⟨t', u'⟩ <;>
    simp only [rowKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  · obtain ⟨-, h⟩ := h
    exact congrArg _ (Fin.ext (by have := k.isLt; have := k'.isLt; omega))
  · have := k'.isLt; omega
  · have := (hi w t').isLt; simp only [hi] at this; omega
  · have := k.isLt; omega
  · rw [Fin.ext (show k.val = k'.val by omega), Fin.ext (show t.val = t'.val by omega)]
  · omega
  · have := (hi w t).isLt; simp only [hi] at this; omega
  · omega
  · obtain ⟨-, h⟩ := h
    rw [Fin.ext (show t.val = t'.val by split_ifs at h <;> omega)] at *
    cases u <;> cases u' <;> simp at h ⊢

/-- Different columns have different places. -/
theorem colKey_injective : Function.Injective (colKey w) := by
  intro x y h
  rcases x with k | ⟨t, k⟩ | ⟨t, e⟩ | k <;> rcases y with k' | ⟨t', k'⟩ | ⟨t', e'⟩ | k' <;>
    simp only [colKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h <;>
    obtain ⟨h1, h2⟩ := h
  · exact congrArg _ (Fin.ext h2)
  · omega
  · omega
  · omega
  · omega
  · rw [Fin.ext (show t.val = t'.val by omega), Fin.ext h2]
  · have := k.isLt; omega
  · have := t.isLt; omega
  · omega
  · have := k'.isLt; omega
  · rw [Fin.ext (show t.val = t'.val by omega)] at *
    cases e <;> cases e' <;> simp at h2 ⊢
  · have := t.isLt; omega
  · omega
  · have := t'.isLt; omega
  · have := t'.isLt; omega
  · exact congrArg _ (Fin.ext (by have := k.isLt; have := k'.isLt; omega))

/-- The rows are ordered by their heights. -/
instance : LinearOrder (Row w) := LinearOrder.lift' (rowKey w) (rowKey_injective w)

/-- The columns are ordered by their places. -/
instance : LinearOrder (Col w) := LinearOrder.lift' (colKey w) (colKey_injective w)

/-- The order of two rows is that of their heights. -/
theorem row_lt_iff {x y : Row w} : x < y ↔ rowKey w x < rowKey w y := Iff.rfl

/-- The order of two columns is that of their places. -/
theorem col_lt_iff {x y : Col w} : x < y ↔ colKey w x < colKey w y := Iff.rfl

/-- The grid number of the designed grid. -/
def size : ℕ := 2 * m + w.length * (m + 2)

/-- The number of rows is the grid number. -/
theorem card_row : Fintype.card (Row w) = size w := by
  have e : Row w ≃ Fin m ⊕ (Fin m × Fin (w.length + 1)) ⊕ (Fin w.length × Bool) :=
    { toFun := fun x => match x with
        | .top k => .inl k
        | .strand k t => .inr (.inl (k, t))
        | .block t u => .inr (.inr (t, u))
      invFun := fun x => match x with
        | .inl k => .top k
        | .inr (.inl (k, t)) => .strand k t
        | .inr (.inr (t, u)) => .block t u
      left_inv := by rintro (k | ⟨k, t⟩ | ⟨t, u⟩) <;> rfl
      right_inv := by rintro (k | ⟨k, t⟩ | ⟨t, u⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, size]
  ring

/-- The number of columns is the grid number. -/
theorem card_col : Fintype.card (Col w) = size w := by
  have e : Col w ≃ Fin m ⊕ (Fin w.length × Fin m) ⊕ (Fin w.length × Bool) ⊕ Fin m :=
    { toFun := fun x => match x with
        | .left k => .inl k
        | .step t k => .inr (.inl (t, k))
        | .exit t e => .inr (.inr (.inl (t, e)))
        | .right k => .inr (.inr (.inr k))
      invFun := fun x => match x with
        | .inl k => .left k
        | .inr (.inl (t, k)) => .step t k
        | .inr (.inr (.inl (t, e))) => .exit t e
        | .inr (.inr (.inr k)) => .right k
      left_inv := by rintro (k | ⟨t, k⟩ | ⟨t, e⟩ | k) <;> rfl
      right_inv := by rintro (k | ⟨t, k⟩ | ⟨t, e⟩ | k) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, size]
  ring

/-- The numbering of the rows from the bottom. -/
def rowIdx : Row w ≃o Fin (size w) := (Fintype.orderIsoFinOfCardEq _ (card_row w)).symm

/-- The numbering of the columns from the left. -/
def colIdx : Col w ≃o Fin (size w) := (Fintype.orderIsoFinOfCardEq _ (card_col w)).symm

/-- The row of the `O` of a column, where the strand of the vertical segment arrives. -/
def rowO : Col w → Row w
  | .left k => .strand k 0
  | .step t k =>
    if k = lo w t then .block t false else if k = hi w t then .block t true
      else .strand k t.succ
  | .exit t e => .strand (side w t (!(sgn w t ^^ e))) t.succ
  | .right k => .top k

/-- The column of the `O` of a row. -/
def colO : Row w → Col w
  | .top k => .right k
  | .strand k t =>
    if h : t = 0 then .left k
    else if k = lo w (t.pred h) then .exit (t.pred h) (!sgn w (t.pred h))
    else if k = hi w (t.pred h) then .exit (t.pred h) (sgn w (t.pred h))
    else .step (t.pred h) k
  | .block t u => .step t (side w t u)

/-- The row of the `X` of a column, the blocks with `r t = true` having exchanged their `X`s. -/
def rowX (r : Fin w.length → Bool) : Col w → Row w
  | .left k => .top k
  | .step t k => .strand k t.castSucc
  | .exit t e => .block t ((sgn w t ^^ r t) ^^ e)
  | .right k => .strand k (Fin.last w.length)

/-- The column of the `X` of a row. -/
def colX (r : Fin w.length → Bool) : Row w → Col w
  | .top k => .left k
  | .strand k t => if h : t = Fin.last w.length then .right k else .step (t.castPred h) k
  | .block t u => .exit t ((sgn w t ^^ r t) ^^ u)

/-- Every row has one `O`. -/
theorem colO_rowO (c : Col w) : colO w (rowO w c) = c := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · simp [rowO, colO]
  · simp only [rowO]
    by_cases h1 : k = lo w t
    · subst h1
      simp [colO, side]
    · by_cases h2 : k = hi w t
      · subst h2
        simp [colO, side, h1]
      · simp [h1, h2, colO]
  · simp only [rowO, colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ, side]
    have h := lo_ne_hi w t
    cases hb : sgn w t <;> cases e <;> simp [h.symm]
  · rfl

/-- Every column has one `O`. -/
theorem rowO_colO (x : Row w) : rowO w (colO w x) = x := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
  · rfl
  · by_cases h : t = 0
    · subst h
      simp [colO, rowO]
    · obtain ⟨t', rfl⟩ := Fin.exists_succ_eq.2 h
      simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ]
      by_cases h1 : k = lo w t'
      · subst h1
        cases hb : sgn w t' <;> simp [rowO, side, hb]
      · by_cases h2 : k = hi w t'
        · subst h2
          cases hb : sgn w t' <;> simp [rowO, side, hb, h1]
        · simp [h1, h2, rowO]
  · have h := lo_ne_hi w t
    cases u <;> simp [colO, rowO, side, h.symm]

/-- Every row has one `X`. -/
theorem colX_rowX (r : Fin w.length → Bool) (c : Col w) : colX w r (rowX w r c) = c := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · rfl
  · simp [rowX, colX, (Fin.castSucc_lt_last t).ne]
  · simp only [rowX, colX]
    cases sgn w t <;> cases r t <;> cases e <;> rfl
  · simp [rowX, colX]

/-- Every column has one `X`. -/
theorem rowX_colX (r : Fin w.length → Bool) (x : Row w) : rowX w r (colX w r x) = x := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
  · rfl
  · by_cases h : t = Fin.last w.length
    · subst h
      simp [colX, rowX]
    · simp [colX, rowX, h]
  · simp only [colX, rowX]
    cases sgn w t <;> cases r t <;> cases u <;> rfl

/-- No square carries both decorations. -/
theorem rowO_ne_rowX (r : Fin w.length → Bool) (c : Col w) : rowO w c ≠ rowX w r c := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · simp [rowO, rowX]
  · simp only [rowO, rowX]
    split_ifs <;> simp [Fin.ext_iff]
  · simp [rowO, rowX]
  · simp [rowO, rowX]

/-- The `O`s, as a permutation. -/
def permO : Equiv.Perm (Fin (size w)) :=
  ((colIdx w).symm.toEquiv.trans ⟨rowO w, colO w, colO_rowO w, rowO_colO w⟩).trans
    (rowIdx w).toEquiv

/-- The `X`s, as a permutation. -/
def permX (r : Fin w.length → Bool) : Equiv.Perm (Fin (size w)) :=
  ((colIdx w).symm.toEquiv.trans ⟨rowX w r, colX w r, colX_rowX w r, rowX_colX w r⟩).trans
    (rowIdx w).toEquiv

/-- The designed grid diagram, the blocks `t` with `r t = true` showing the oriented smoothing
and the others the crossing. -/
def diagram (r : Fin w.length → Bool) : Diagram (size w) where
  O := permO w
  X := permX w r
  O_ne_X i := by
    simp only [permO, permX, Equiv.trans_apply, Equiv.coe_fn_mk]
    exact fun h => rowO_ne_rowX w r _ ((rowIdx w).injective h)

/-- The row of the `O` of a numbered column. -/
theorem diagram_O (r : Fin w.length → Bool) (c : Col w) :
    (diagram w r).O (colIdx w c) = rowIdx w (rowO w c) := by
  simp [diagram, permO]

/-- The row of the `X` of a numbered column. -/
theorem diagram_X (r : Fin w.length → Bool) (c : Col w) :
    (diagram w r).X (colIdx w c) = rowIdx w (rowX w r c) := by
  simp [diagram, permX]

/-- The left column of the block of a letter. -/
def colW (t : Fin w.length) : Fin (size w) := colIdx w (.exit t false)

/-- The right column of the block of a letter. -/
def colE (t : Fin w.length) : Fin (size w) := colIdx w (.exit t true)

/-- The lower row of the block of a letter. -/
def rowS (t : Fin w.length) : Fin (size w) := rowIdx w (.block t false)

/-- The upper row of the block of a letter. -/
def rowN (t : Fin w.length) : Fin (size w) := rowIdx w (.block t true)

/-- Two numbers in one linear order with none in between are consecutive. -/
theorem val_succ_of_no_between {α : Type*} [LinearOrder α] {n : ℕ} (e : α ≃o Fin n) {x y : α}
    (hxy : x < y) (h : ∀ z, x < z → ¬ z < y) : (e y).val = (e x).val + 1 := by
  have h1 : (e x).val < (e y).val := e.lt_iff_lt.2 hxy
  by_contra hne
  have hlt : (e x).val + 1 < n := lt_of_le_of_lt h1 (e y).isLt
  refine h (e.symm ⟨(e x).val + 1, hlt⟩) (e.lt_iff_lt.1 ?_) (e.lt_iff_lt.1 ?_) <;>
    simp only [OrderIso.apply_symm_apply, Fin.lt_def] <;> omega

/-- The two columns of a block are neighbours. -/
theorem colE_val (t : Fin w.length) : (colE w t).val = (colW w t).val + 1 := by
  refine val_succ_of_no_between (colIdx w) ?_ fun z => ?_
  · rw [col_lt_iff, colKey, colKey, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp⟩
  · rcases z with k | ⟨t', k⟩ | ⟨t', e⟩ | k <;>
      simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex, Bool.false_eq_true, if_true,
        if_false] <;>
      omega

/-- The two rows of a block are neighbours. -/
theorem rowN_val (t : Fin w.length) : (rowN w t).val = (rowS w t).val + 1 := by
  refine val_succ_of_no_between (rowIdx w) ?_ fun z => ?_
  · rw [row_lt_iff, rowKey, rowKey, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp⟩
  · rcases z with k | ⟨k, t'⟩ | ⟨t', u⟩ <;>
      simp only [row_lt_iff, rowKey, Prod.Lex.toLex_lt_toLex, Bool.false_eq_true, if_true,
        if_false] <;>
      omega

end BraidGrid

namespace Diagram

variable {n : ℕ}

/-- For a diagram with blocks in the columns `W t` and `E t`, the relation between columns whose
vertical segments follow one another when every block is smoothed: outside the blocks the column
of an `O` is joined to the column of the `X` of its row; at a block the two segments coming in
are joined to the two going out crosswise for the oriented smoothing (`r t = true`), and to each
other for the other one. -/
inductive SmoothingJoin (G : Diagram n) {ι : Type*} (W E : ι → Fin n) (r : ι → Bool) :
    Fin n → Fin n → Prop
  /-- Segments following one another outside the blocks. -/
  | outside {a c : Fin n} (hc : ∀ t, c ≠ W t ∧ c ≠ E t) (h : G.O a = G.X c) :
      SmoothingJoin G W E r a c
  /-- The oriented smoothing, at the left column. -/
  | orientedW {t : ι} {a : Fin n} (hr : r t = true) (h : G.O a = G.X (E t)) :
      SmoothingJoin G W E r a (W t)
  /-- The oriented smoothing, at the right column. -/
  | orientedE {t : ι} {a : Fin n} (hr : r t = true) (h : G.O a = G.X (W t)) :
      SmoothingJoin G W E r a (E t)
  /-- The unoriented smoothing, at the two incoming segments. -/
  | incoming {t : ι} {a b : Fin n} (hr : r t = false) (ha : G.O a = G.X (W t))
      (hb : G.O b = G.X (E t)) : SmoothingJoin G W E r a b
  /-- The unoriented smoothing, at the two outgoing segments. -/
  | outgoing {t : ι} (hr : r t = false) : SmoothingJoin G W E r (W t) (E t)

end Diagram

end Grid
