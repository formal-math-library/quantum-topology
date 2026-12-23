/-
Lemmas only: the smoothings of the boxes of the designed grid as slots of the marks.
-/
import Canon.Lemmas.Dowlin.DesignedCrossingless

/-!
# The states of the designed grid with slots at the boxes

At a letter of the word the two columns of its block carry four marks, in the rows of the lower
strand leaving, of the two rows of the block and of the upper strand leaving, from the bottom.
A choice `b t` puts two consecutive of them in the left column: the lowest pair, the middle pair
or the highest pair, according as `sgn w t + b t` is `0`, `1` or `2`.  The middle pair is the
smoothing against the orientation.  All these states are crossingless.

## Main declarations

* `Grid.BraidGrid.slotColO`, `Grid.BraidGrid.slotColX`: the columns of the two marks of a row.
* `Grid.BraidGrid.slotDegree`, `Grid.BraidGrid.isCrossingless_slotDegree`.
-/

open Finset

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (b : Fin w.length → Bool)

/-- Whether the mark in the `k`-th row of a box, counted from the bottom, is in its right
column. -/
def slotRight (t : Fin w.length) (k : Fin 4) : Bool :=
  !(k.val == (sgn w t).toNat + (b t).toNat || k.val == (sgn w t).toNat + (b t).toNat + 1)

/-- The column of the `O` of a row in the state `b`. -/
def slotColO : Row w → Col w
  | .top k => .right k
  | .strand k t =>
    if h : t = 0 then .left k
    else if k = lo w (t.pred h) then .exit (t.pred h) (slotRight w b (t.pred h) 0)
    else if k = hi w (t.pred h) then .exit (t.pred h) (slotRight w b (t.pred h) 3)
    else .step (t.pred h) k
  | .block t u => .step t (side w t u)

/-- The column of the `X` of a row in the state `b`. -/
def slotColX : Row w → Col w
  | .block t u => .exit t (slotRight w b t (if u then 2 else 1))
  | x => colX w (crossings w) x

/-- The row of the `k`-th mark of a box, counted from the bottom. -/
def boxRow (t : Fin w.length) : Fin 4 → Row w
  | 0 => .strand (lo w t) t.succ
  | 1 => .block t false
  | 2 => .block t true
  | 3 => .strand (hi w t) t.succ

/-- The two marks of a row are in two columns. -/
theorem slotColO_ne_slotColX (x : Row w) : slotColO w b x ≠ slotColX w b x := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
  · simp [slotColO, slotColX, colX]
  · simp only [slotColO, slotColX, colX]
    split_ifs with h0 <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    intro h
    have h' := congrArg Fin.val (Col.step.inj h).1
    have : t.val ≠ 0 := fun e => h0 (Fin.ext e)
    simp [Fin.val_pred] at h'
    omega
  · simp [slotColO, slotColX]

/-- Outside the boxes the `O`s stay. -/
theorem slotColO_eq_iff {c : Col w} (hc : ∀ t e, c ≠ .exit t e) (x : Row w) :
    slotColO w b x = c ↔ x = rowO w c := by
  constructor
  · rintro rfl
    rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
    · rfl
    · have h : colO w (.strand k t) = slotColO w b (.strand k t) := by
        revert hc
        simp only [slotColO, colO]
        split_ifs <;> simp
      rw [← h, rowO_colO]
    · exact (rowO_colO w (.block t u)).symm
  · rintro rfl
    have h := colO_rowO w c
    rcases hx : rowO w c with k | ⟨k, t⟩ | ⟨t, u⟩ <;> rw [hx] at h
    · exact h
    · revert h
      simp only [slotColO, colO]
      split_ifs <;> intro h <;> first | exact h | exact absurd h.symm (hc _ _)
    · exact h

/-- Outside the boxes the `X`s stay. -/
theorem slotColX_eq_iff {c : Col w} (hc : ∀ t e, c ≠ .exit t e) (x : Row w) :
    slotColX w b x = c ↔ x = rowX w (crossings w) c := by
  constructor
  · rintro rfl
    rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
    · rfl
    · exact (rowX_colX w (crossings w) (.strand k t)).symm
    · exact absurd rfl (hc _ _)
  · rintro rfl
    have h := colX_rowX w (crossings w) c
    rcases hx : rowX w (crossings w) c with k | ⟨k, t⟩ | ⟨t, u⟩ <;> rw [hx] at h
    · exact h
    · exact h
    · exact absurd h.symm (hc _ _)

/-- The rows with a mark in a column of a box are rows of the box. -/
theorem eq_boxRow_of_slotColO {x : Row w} {t : Fin w.length} {e : Bool}
    (h : slotColO w b x = .exit t e) :
    (x = boxRow w t 0 ∧ slotRight w b t 0 = e) ∨ (x = boxRow w t 3 ∧ slotRight w b t 3 = e) := by
  rcases x with k | ⟨k, t'⟩ | ⟨t', u⟩
  · simp [slotColO] at h
  · revert h
    simp only [slotColO]
    split_ifs with h0 h1 h2
    · simp
    · intro h
      obtain ⟨rfl, rfl⟩ := Col.exit.inj h
      exact Or.inl ⟨by simp [boxRow, ← h1, Fin.succ_pred], rfl⟩
    · intro h
      obtain ⟨rfl, rfl⟩ := Col.exit.inj h
      exact Or.inr ⟨by simp [boxRow, ← h2, Fin.succ_pred], rfl⟩
    · simp
  · simp [slotColO] at h

/-- The rows with an `X` in a column of a box are rows of its block. -/
theorem eq_boxRow_of_slotColX {x : Row w} {t : Fin w.length} {e : Bool}
    (h : slotColX w b x = .exit t e) :
    (x = boxRow w t 1 ∧ slotRight w b t 1 = e) ∨ (x = boxRow w t 2 ∧ slotRight w b t 2 = e) := by
  rcases x with k | ⟨k, t'⟩ | ⟨t', u⟩
  · simp [slotColX, colX] at h
  · revert h
    simp only [slotColX, colX]
    split_ifs <;> simp
  · obtain ⟨rfl, rfl⟩ := Col.exit.inj h
    cases u
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The columns of the four marks of a box. -/
theorem slotCol_boxRow (t : Fin w.length) :
    slotColO w b (boxRow w t 0) = .exit t (slotRight w b t 0) ∧
      slotColX w b (boxRow w t 1) = .exit t (slotRight w b t 1) ∧
      slotColX w b (boxRow w t 2) = .exit t (slotRight w b t 2) ∧
      slotColO w b (boxRow w t 3) = .exit t (slotRight w b t 3) :=
  ⟨by simp [slotColO, boxRow], rfl, rfl, by simp [slotColO, boxRow, (lo_ne_hi w t).symm]⟩

/-- The number of marks in a cell in the state `b`. -/
def slotDegree (p : Fin (size w) × Fin (size w)) : ℕ :=
  (if slotColO w b ((rowIdx w).symm p.2) = (colIdx w).symm p.1 then 1 else 0) +
    if slotColX w b ((rowIdx w).symm p.2) = (colIdx w).symm p.1 then 1 else 0

/-- The number of marks in a cell, by its row and column. -/
theorem slotDegree_apply (c : Col w) (x : Row w) :
    slotDegree w b (colIdx w c, rowIdx w x) =
      (if slotColO w b x = c then 1 else 0) + if slotColX w b x = c then 1 else 0 := by
  simp [slotDegree]

/-- A mark at a column of a box is in one of its four rows. -/
theorem sum_slotColO_eq (t : Fin w.length) (e : Bool) :
    ∑ x, (if slotColO w b x = .exit t e then 1 else 0 : ℕ) =
        (if slotRight w b t 0 = e then 1 else 0) + (if slotRight w b t 3 = e then 1 else 0) ∧
      ∑ x, (if slotColX w b x = .exit t e then 1 else 0 : ℕ) =
        (if slotRight w b t 1 = e then 1 else 0) + (if slotRight w b t 2 = e then 1 else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := slotCol_boxRow w b t
  constructor
  · rw [Fintype.sum_eq_add (boxRow w t 0) (boxRow w t 3) (by simp [boxRow, lo_ne_hi])]
    · simp [h0, h3]
    · intro x hx
      refine if_neg fun h => ?_
      rcases eq_boxRow_of_slotColO w b h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hx.1 h, hx.2 h]
  · rw [Fintype.sum_eq_add (boxRow w t 1) (boxRow w t 2) (by simp [boxRow])]
    · simp [h1, h2]
    · intro x hx
      refine if_neg fun h => ?_
      rcases eq_boxRow_of_slotColX w b h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [hx.1 h, hx.2 h]

/-- Two of the four marks of a box are on each side. -/
theorem card_slotRight (t : Fin w.length) (e : Bool) :
    (if slotRight w b t 0 = e then 1 else 0) + (if slotRight w b t 3 = e then 1 else 0) +
      ((if slotRight w b t 1 = e then 1 else 0) + (if slotRight w b t 2 = e then 1 else 0)) =
        (2 : ℕ) := by
  unfold slotRight
  cases sgn w t <;> cases b t <;> cases e <;> rfl

/-- The keys of the rows of two marks of one column, the smaller first. -/
theorem rowKey_slot_span (c : Col w) {x y : Row w}
    (hx : slotColO w b x = c ∨ slotColX w b x = c) (hy : slotColO w b y = c ∨ slotColX w b y = c)
    (hxy : x < y) :
    ∃ p q p' q', rowKey w x = toLex (p, q) ∧ rowKey w y = toLex (p', q') ∧
      match c with
      | .left k => p = 2 * k.val ∧ q = 0 ∧ p' = 2 * m ∧ q' = m - 1 - k.val
      | .step t k =>
          (p = 2 * k.val ∧ q = t.val ∧
            ((k.val = pos w t ∧ p' = p + 1 ∧ q' = 2 * t.val) ∨ (p' = p ∧ q' = t.val + 1))) ∨
          (k.val = pos w t + 1 ∧ p = 2 * pos w t + 1 ∧ q = 2 * t.val + 1 ∧ p' = 2 * k.val ∧
            q' = t.val)
      | .exit t e => ∃ l h : Fin 4, l < h ∧ slotRight w b t l = e ∧ slotRight w b t h = e ∧
          rowKey w (boxRow w t l) = toLex (p, q) ∧ rowKey w (boxRow w t h) = toLex (p', q')
      | .right k => p = 2 * k.val ∧ q = w.length ∧ p' = 2 * m ∧ q' = m - 1 - k.val := by
  by_cases hc : ∀ t e, c ≠ .exit t e
  · rw [slotColO_eq_iff w b hc, slotColX_eq_iff w b hc] at hx hy
    rw [row_lt_iff] at hxy
    rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
    · have hk := k.isLt
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [rowO, rowX, rowKey, Prod.Lex.toLex_lt_toLex] at hxy ⊢ <;>
        first | omega | exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [rowO] at hx hy
      by_cases h1 : k = lo w t
      · rw [if_pos h1] at hx hy
        subst h1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp only [rowX, rowKey, lo, Prod.Lex.toLex_lt_toLex, Fin.val_castSucc,
            Bool.false_eq_true,
            if_false] at hxy <;>
          first
            | omega
            | exact ⟨_, _, _, _, rfl, rfl, Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
      · rw [if_neg h1] at hx hy
        by_cases h2 : k = hi w t
        · rw [if_pos h2] at hx hy
          subst h2
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp only [rowX, rowKey, hi, Prod.Lex.toLex_lt_toLex, Fin.val_castSucc, if_true]
              at hxy <;>
            first
              | omega
              | exact ⟨_, _, _, _, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        · rw [if_neg h2] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp only [rowX, rowKey, Prod.Lex.toLex_lt_toLex, Fin.val_castSucc, Fin.val_succ]
              at hxy ⊢ <;>
            first
              | omega
              | exact ⟨_, _, _, _, rfl, rfl, Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact absurd rfl (hc t e)
    · have hk := k.isLt
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [rowO, rowX, rowKey, Prod.Lex.toLex_lt_toLex, Fin.val_last] at hxy ⊢ <;>
        first | omega | exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · push Not at hc
    obtain ⟨t, e, rfl⟩ := hc
    have key : ∀ z, slotColO w b z = .exit t e ∨ slotColX w b z = .exit t e →
        ∃ k, z = boxRow w t k ∧ slotRight w b t k = e := by
      rintro z (h | h)
      · rcases eq_boxRow_of_slotColO w b h with h | h
        exacts [⟨0, h⟩, ⟨3, h⟩]
      · rcases eq_boxRow_of_slotColX w b h with h | h
        exacts [⟨1, h⟩, ⟨2, h⟩]
    obtain ⟨l, rfl, hl⟩ := key x hx
    obtain ⟨h, rfl, hh⟩ := key y hy
    have hmono : ∀ i j : Fin 4, j < i → boxRow w t j < boxRow w t i := by
      intro i j hij
      rw [row_lt_iff]
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | (simp [boxRow, rowKey, lo, hi, Prod.Lex.toLex_lt_toLex] <;> omega)
    have hlh : l < h := by
      rcases lt_trichotomy l h with h' | rfl | h'
      · exact h'
      · exact absurd hxy (lt_irrefl _)
      · exact absurd hxy (lt_asymm (hmono l h h'))
    obtain ⟨⟨p, q⟩, hp⟩ := toLex.surjective (rowKey w (boxRow w t l))
    obtain ⟨⟨p', q'⟩, hp'⟩ := toLex.surjective (rowKey w (boxRow w t h))
    exact ⟨p, q, p', q', hp.symm, hp'.symm, l, h, hlh, hl, hh, hp.symm, hp'.symm⟩

/-- The keys of the two columns joined by the horizontal segment of a row in the state `b`. -/
theorem colKey_slot_span (x : Row w) :
    ∃ p q p' q', colKey w (slotColO w b x) = toLex (p, q) ∧
      colKey w (slotColX w b x) = toLex (p', q') ∧
      match x with
      | .top k => p = w.length + 1 ∧ q = m - 1 - k.val ∧ p' = 0 ∧ q' = k.val
      | .strand k t => p = t.val ∧ (q = k.val ∨ m ≤ q) ∧ p' = t.val + 1 ∧
          (t.val = w.length ∧ q' = m - 1 - k.val ∨ t.val ≠ w.length ∧ q' = k.val)
      | .block t u => p = t.val + 1 ∧ q = pos w t + (if u then 1 else 0) ∧ p' = t.val + 1 ∧
          q' = m + if slotRight w b t (if u then 2 else 1) then 1 else 0 := by
  rcases x with k | ⟨k, t⟩ | ⟨t, u⟩
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨t.val, (ofLex (colKey w (slotColO w b (.strand k t)))).2, t.val + 1, _, ?_,
      colKey_colX_strand w k t, rfl, ?_, rfl, ?_⟩
    · simp only [slotColO]
      split_ifs with h0 <;> first | (subst h0; rfl) | skip
      all_goals
        have : t.val ≠ 0 := fun e => h0 (Fin.ext e)
        simp [colKey, Fin.val_pred]
        omega
    · simp only [slotColO]
      split_ifs <;> simp [colKey]
    · split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  · refine ⟨t.val + 1, pos w t + (if u then 1 else 0), t.val + 1, _, ?_, rfl, rfl, rfl, rfl, rfl⟩
    cases u <;> rfl

/-- The vertical segment of a column and the horizontal segment of a row do not cross in the
state `b`. -/
theorem not_between_slot (c : Col w) (x : Row w) {y z : Row w}
    (hy : slotColO w b y = c ∨ slotColX w b y = c) (hz : slotColO w b z = c ∨ slotColX w b z = c)
    (hyx : y < x) (hxz : x < z)
    (hc : (slotColO w b x < c ∧ c < slotColX w b x) ∨
      (slotColX w b x < c ∧ c < slotColO w b x)) : False := by
  obtain ⟨p, q, p', q', hY, hZ, hC⟩ := rowKey_slot_span w b c hy hz (hyx.trans hxz)
  obtain ⟨r, u, r', u', hO, hX, hR⟩ := colKey_slot_span w b x
  rw [col_lt_iff, col_lt_iff, col_lt_iff, col_lt_iff, hO, hX] at hc
  rw [row_lt_iff, hY] at hyx
  rw [row_lt_iff, hZ] at hxz
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · rcases x with j | ⟨j, s⟩ | ⟨s, v⟩ <;>
      simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hC hR <;>
      have := k.isLt <;> (try have := j.isLt) <;> (try have := (hi w s).isLt) <;>
      (try simp only [hi] at *) <;> (try cases v) <;>
      (try simp only [Bool.false_eq_true, if_false, if_true] at *) <;> omega
  · rcases x with j | ⟨j, s⟩ | ⟨s, v⟩ <;>
      simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hC hR <;>
      have := k.isLt <;> have := t.isLt <;> have := (hi w t).isLt <;> (try have := j.isLt) <;>
      (try have := (hi w s).isLt) <;>
      (try simp only [hi] at *) <;> (try cases v) <;>
      (try simp only [Bool.false_eq_true, if_false, if_true] at *) <;> omega
  · obtain ⟨l, h, hlh, hl, hh, hp, hp'⟩ := hC
    have := (hi w t).isLt
    have := t.isLt
    rcases x with j | ⟨j, s⟩ | ⟨s, v⟩
    · fin_cases l <;> fin_cases h <;> simp at hlh <;>
        simp [boxRow, rowKey, lo, hi] at hp hp' <;>
        simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hR <;>
        simp only [hi] at * <;> have := j.isLt <;> cases e <;>
        simp only [Bool.false_eq_true, if_false, if_true] at hc <;> omega
    · fin_cases l <;> fin_cases h <;> simp at hlh <;>
        simp [boxRow, rowKey, lo, hi] at hp hp' <;>
        simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hR <;>
        simp only [hi] at * <;> have := j.isLt <;> have := s.isLt <;> cases e <;>
        simp only [Bool.false_eq_true, if_false, if_true] at hc <;> omega
    · have := (hi w s).isLt
      rcases eq_or_ne s t with rfl | hst
      · fin_cases l <;> fin_cases h <;> simp at hlh <;>
          simp [boxRow, rowKey, lo, hi] at hp hp' <;>
          simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hR <;>
          simp only [hi] at * <;>
          cases hs : sgn w s <;> cases hb : b s <;> cases e <;> cases v <;>
          simp [slotRight, hs, hb] at hl hh hR <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hc hyx hxz hR <;> omega
      · have hst' : s.val ≠ t.val := fun e => hst (Fin.ext e)
        simp only [colKey, Prod.Lex.toLex_lt_toLex] at hc hR
        split_ifs at hc hR <;> omega
  · rcases x with j | ⟨j, s⟩ | ⟨s, v⟩ <;>
      simp only [colKey, rowKey, Prod.Lex.toLex_lt_toLex] at hc hyx hxz hC hR <;>
      have := k.isLt <;> (try have := j.isLt) <;> (try have := (hi w s).isLt) <;>
      (try have := s.isLt) <;> (try simp only [hi] at *) <;> (try cases v) <;>
      (try simp only [Bool.false_eq_true, if_false, if_true] at *) <;> omega

/-- **Every state of the boxes is crossingless.** -/
theorem isCrossingless_slotDegree : IsCrossingless (slotDegree w b) := by
  refine ⟨fun j => ?_, fun i => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (rowIdx w).surjective j
    rw [← (colIdx w).toEquiv.sum_comp]
    simp only [RelIso.coe_fn_toEquiv, slotDegree_apply, sum_add_distrib, sum_ite_eq, mem_univ,
      if_true]
  · obtain ⟨c, rfl⟩ := (colIdx w).surjective i
    rw [← (rowIdx w).toEquiv.sum_comp]
    simp only [RelIso.coe_fn_toEquiv, slotDegree_apply, sum_add_distrib]
    by_cases hc : ∀ t e, c ≠ .exit t e
    · simp [slotColO_eq_iff w b hc, slotColX_eq_iff w b hc]
    · push Not at hc
      obtain ⟨t, e, rfl⟩ := hc
      rw [(sum_slotColO_eq w b t e).1, (sum_slotColO_eq w b t e).2, card_slotRight]
  intro i i' c s j u ha hb hs hu hac hcb hsj hju
  obtain ⟨A, rfl⟩ := (colIdx w).surjective i
  obtain ⟨B, rfl⟩ := (colIdx w).surjective i'
  obtain ⟨C, rfl⟩ := (colIdx w).surjective c
  obtain ⟨X, rfl⟩ := (rowIdx w).surjective j
  obtain ⟨S, rfl⟩ := (rowIdx w).surjective s
  obtain ⟨U, rfl⟩ := (rowIdx w).surjective u
  rw [OrderIso.lt_iff_lt] at hac hcb hsj hju
  have mark : ∀ {c x}, 0 < slotDegree w b (colIdx w c, rowIdx w x) →
      slotColO w b x = c ∨ slotColX w b x = c := by
    intro c x h
    rw [slotDegree_apply] at h
    by_contra hno
    rw [not_or] at hno
    simp [hno.1, hno.2] at h
  refine not_between_slot w b C X (mark hs) (mark hu) hsj hju ?_
  rcases mark ha with rfl | rfl <;> rcases mark hb with rfl | rfl <;>
    first
      | exact absurd (hac.trans hcb) (lt_irrefl _)
      | exact Or.inl ⟨hac, hcb⟩
      | exact Or.inr ⟨hac, hcb⟩

end BraidGrid

end Grid
