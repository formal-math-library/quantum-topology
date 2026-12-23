/-
Lemmas only: the designed grid as a grid with boxes, weighted along the arcs.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSystem
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedSlots
import Canon.Lemmas.Dowlin.DesignedWeights
import Canon.Lemmas.Dowlin.DesignedCircles

/-!
# The boxes of the designed grid

Give the strand at every position and height of a braid word a scalar, unchanged by the letters
not touching the position, equal at the two ends of a position, and with sum zero at every
crossing.  The mark `O` of a row of the designed grid weighs the scalar `y` of the strand of the
row, the mark `X` weighs `y + T`.  At a letter the two columns of its block form a box; the four
marks are read from the lowest for a negative letter, from the second lowest for a positive one.

## Main declarations

* `Grid.BraidGrid.HeightRelations`, `Grid.BraidGrid.rowVar`, `Grid.BraidGrid.colVar`.
* `Grid.BraidGrid.designedBox`: the grid with boxes.
* `Grid.BraidGrid.potential_designedBox`: its potential vanishes.
-/

open Finset FarFloer.KhovanovRank

namespace Grid

namespace FourMarks

variable {n : ℕ} (M : FourMarks n)

/-- The next mark at a mark is the mark itself. -/
theorem next_row (k : Fin 4) : M.next (M.row k) = k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := M.offset_chain
  have hlt : M.offset k < n := by fin_cases k <;> simp <;> omega
  unfold next row nextAt
  rw [M.arcLength_shift hlt]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> split_ifs <;>
    first | rfl | omega

end FourMarks

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {R : Type*} [CommRing R]

/-- The relations between the scalars of the strands at the heights of the word. -/
structure HeightRelations (y : Fin m → ℕ → R) : Prop where
  /-- A position not touched by a letter keeps its scalar. -/
  stay : ∀ (t : Fin w.length) (k : Fin m), k ≠ lo w t → k ≠ hi w t →
    y k (t.val + 1) = y k t.val
  /-- The closing arcs. -/
  wrap : ∀ k, y k w.length = y k 0
  /-- The sum at a crossing. -/
  balance : ∀ t : Fin w.length, y (lo w t) t.val + y (hi w t) t.val + y (lo w t) (t.val + 1) +
    y (hi w t) (t.val + 1) = 0

variable (y : Fin m → ℕ → R) (T : R)

/-- The scalar of the strand of a row. -/
def rowVar : Row w → R
  | .top k => y k 0
  | .strand k t => y k t.val
  | .block t u => y (side w t u) t.val

/-- The scalar of the strand of a column. -/
def colVar (c : Col w) : R :=
  y (position w c) (height w c)

/-- The weight of the `k`-th mark of the box of a letter, from the bottom. -/
def boxVar (t : Fin w.length) : Fin 4 → R
  | 0 => rowVar w y (boxRow w t 0)
  | 1 => rowVar w y (boxRow w t 1) + T
  | 2 => rowVar w y (boxRow w t 2) + T
  | 3 => rowVar w y (boxRow w t 3)

/-- The mark of a box from which its marks are read. -/
def boxBase (t : Fin w.length) : Fin 4 :=
  if sgn w t then 1 else 0

/-- The rows of a box increase from the bottom. -/
theorem boxRow_lt (t : Fin w.length) {i j : Fin 4} (h : i < j) : boxRow w t i < boxRow w t j := by
  rw [row_lt_iff]
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd h (by decide)
      | (simp [boxRow, rowKey, lo, hi, Prod.Lex.toLex_lt_toLex] <;> omega)

/-- The four marks of the box of a letter. -/
def boxMarks (t : Fin w.length) : FourMarks (size w) where
  base := rowIdx w (boxRow w t (boxBase w t))
  offset k := arcLength (rowIdx w (boxRow w t (boxBase w t)))
    (rowIdx w (boxRow w t (k + boxBase w t)))
  offset_zero := by simp [arcLength]
  offset_strictMono := by
    have h01 := Fin.lt_def.1 <|
      (rowIdx w).lt_iff_lt.2 (boxRow_lt w t (show (0 : Fin 4) < 1 by decide))
    have h12 := Fin.lt_def.1 <|
      (rowIdx w).lt_iff_lt.2 (boxRow_lt w t (show (1 : Fin 4) < 2 by decide))
    have h23 := Fin.lt_def.1 <|
      (rowIdx w).lt_iff_lt.2 (boxRow_lt w t (show (2 : Fin 4) < 3 by decide))
    have h3 := (rowIdx w (boxRow w t 3)).isLt
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    cases hs : sgn w t <;> fin_cases k <;>
      simp [boxBase, hs] <;> unfold arcLength <;> simp only [Fin.le_def] <;>
      split_ifs <;> omega
  offset_lt := arcLength_lt _ _

/-- The row of a mark. -/
theorem row_boxMarks (t : Fin w.length) (k : Fin 4) :
    (boxMarks w t).row k = rowIdx w (boxRow w t (k + boxBase w t)) :=
  shift_arcLength _ _

/-- The weight of a cell of the designed grid with all crossings. -/
def crossingWeight (c : Col w) (x : Row w) : R :=
  if colO w x = c then rowVar w y x
  else if colX w (crossings w) x = c then rowVar w y x + T else 1

/-- The column after the left column of a box. -/
theorem finRotate_colW (t : Fin w.length) : finRotate (size w) (colW w t) = colE w t := by
  rw [← predCircle_colE w t, predCircle, Equiv.apply_symm_apply]

/-- **The designed grid as a grid with boxes.** -/
noncomputable def designedBox : BoxGrid (size w) R (Fin w.length) where
  mid := colE w
  mid_injective i j h := (Col.exit.inj ((colIdx w).injective h)).1
  mid_separated i j h := by
    rw [← finRotate_colW w j, EmbeddingLike.apply_eq_iff_eq, colE, colW] at h
    simpa using ((colIdx w).injective h)
  marks := boxMarks w
  wt t i := boxVar w y T t (i.castSucc + boxBase w t)
  deform := T
  cell c j := crossingWeight w y T ((colIdx w).symm c) ((rowIdx w).symm j)

variable {y} (hy : HeightRelations w y)

/-- The rows of the two marks of a column outside the boxes are on its strand. -/
theorem colVar_eq (hy : HeightRelations w y) {c : Col w} (hc : ∀ t e, c ≠ .exit t e) :
    rowVar w y (rowO w c) = colVar w y c ∧
      rowVar w y (rowX w (crossings w) c) = colVar w y c := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    simp only [rowO]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · exact hy.stay t k h1 h2
  · exact absurd rfl (hc t e)
  · exact ⟨(hy.wrap k).symm, by simp [rowVar, rowX, colVar, position, height]⟩

variable [CharP R 2]

include hy in
/-- The fourth mark of a box weighs the sum of the others. -/
theorem boxWeight_designedBox (t : Fin w.length) (k : Fin 4) :
    boxWeight ((designedBox w y T).wt t 0) ((designedBox w y T).wt t 1)
        ((designedBox w y T).wt t 2) k =
      boxVar w y T t (k + boxBase w t) := by
  have h := hy.balance t
  have h2 := CharTwo.two_eq_zero (R := R)
  cases hs : sgn w t <;> fin_cases k <;>
    simp [designedBox, boxWeight, boxBase, hs, boxVar, boxRow, rowVar, side] <;>
    first
      | linear_combination h + (T - y (hi w t) (t.val + 1)) * h2
      | linear_combination h + (T - y (lo w t) (t.val + 1)) * h2

include hy in
/-- **The change of the second symmetric function at a letter.**  The products of the pairs of
scalars of one height change by the scalar of the box and those of its two rows. -/
theorem boxScalar_designedBox (t : Fin w.length) :
    boxScalar ((designedBox w y T).wt t 0) ((designedBox w y T).wt t 1)
          ((designedBox w y T).wt t 2) T 0 + 1 +
        ∑ u : Bool, rowVar w y (.block t u) * (rowVar w y (.block t u) + T) =
      ∑ k, (y k (t.val + 1) * ∑ j ∈ Iio k, y j (t.val + 1) +
        y k t.val * ∑ j ∈ Iio k, y j t.val) := by
  have h := hy.balance t
  have h2 := CharTwo.two_eq_zero (R := R)
  obtain ⟨p, hp⟩ : ∃ p, p = lo w t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = hi w t := ⟨_, rfl⟩
  have hpq : p.val + 1 = q.val := by simp [hp, hq, lo, hi]
  have hne : p ≠ q := fun e => by simp [e] at hpq
  have hd : ∀ k, k ≠ p → k ≠ q → y k (t.val + 1) = y k t.val := fun k h₁ h₂ =>
    hy.stay t k (hp ▸ h₁) (hq ▸ h₂)
  have hsum : ∀ k, ∑ j ∈ Iio k, y j (t.val + 1) = ∑ j ∈ Iio k, y j t.val +
      ((if p < k then y p (t.val + 1) + y p t.val else 0) +
        if q < k then y q (t.val + 1) + y q t.val else 0) := by
    intro k
    have e : ∀ j, y j (t.val + 1) = y j t.val +
        ((if j = p then y p (t.val + 1) + y p t.val else 0) +
          if j = q then y q (t.val + 1) + y q t.val else 0) := by
      intro j
      rcases eq_or_ne j p with rfl | h₁
      · simp [hne]; linear_combination -(y j t.val) * h2
      rcases eq_or_ne j q with rfl | h₂
      · simp [h₁]; linear_combination -(y j t.val) * h2
      · simp [h₁, h₂, hd j h₁ h₂]
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp
  rw [Fintype.sum_eq_add p q hne fun k hk => by
    rw [hd k hk.1 hk.2, hsum k]
    have : (p < k ↔ q < k) := by
      have := Fin.val_ne_of_ne hk.2
      simp only [Fin.lt_def]
      omega
    simp only [this]
    split_ifs
    · subst hp hq
      linear_combination y k t.val * h + y k t.val * (∑ j ∈ Iio k, y j t.val) * h2
    · linear_combination y k t.val * (∑ j ∈ Iio k, y j t.val) * h2]
  have hIio : ∀ f : Fin m → R, ∑ j ∈ Iio q, f j = ∑ j ∈ Iio p, f j + f p := fun f => by
    rw [add_comm, show Iio q = insert p (Iio p) by
      ext j
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]
      omega, sum_insert (by simp)]
  rw [hIio, hIio, hsum p, if_neg (lt_irrefl p), if_neg (by rw [Fin.lt_def]; omega)]
  subst hp hq
  obtain ⟨a, ha⟩ : ∃ a, a = y (hi w t) (t.val + 1) := ⟨_, rfl⟩
  have h' : y (hi w t) (t.val + 1) =
      y (lo w t) t.val + y (hi w t) t.val + y (lo w t) (t.val + 1) :=
    (CharTwo.add_eq_zero.1 h).symm
  cases hs : sgn w t <;>
    simp [designedBox, boxScalar, boxBase, hs, boxVar, boxRow, rowVar, side, h'] <;>
    ring_nf <;> simp [numerals_eq_zero (R := R), show (5 : R) = 1 by linear_combination 2 * h2,
      show (6 : R) = 0 by linear_combination 3 * h2]

/-- The box of a mark replaces the column of the block. -/
def lumpCol : Col w → Col w
  | .exit t _ => .exit t true
  | c => c

include hy in
/-- The product of a row: its two marks. -/
theorem rowProduct_designedBox (x : Row w) :
    (designedBox w y T).rowProduct (rowIdx w x) = rowVar w y x * (rowVar w y x + T) := by
  classical
  set G := designedBox w y T
  have hw : ∀ c, ((G.line (0 : Fin w.length → R) (colIdx w c)).weight (rowIdx w x)) =
      if c = lumpCol w (colO w x) then rowVar w y x
      else if c = lumpCol w (colX w (crossings w) x) then rowVar w y x + T else 1 := by
    intro c
    by_cases hm : ∃ t, c = .exit t true
    · obtain ⟨t, rfl⟩ := hm
      rw [show colIdx w (.exit t true) = G.mid t from rfl, G.line_mid]
      simp only [BoxGrid.boxLine, FourMarks.transport]
      show (if (boxMarks w t).row _ = _ then _ else 1) = _
      by_cases hx : ∃ k, x = boxRow w t k
      · obtain ⟨k, rfl⟩ := hx
        rw [show G.marks t = boxMarks w t from rfl]
        have hk : rowIdx w (boxRow w t k) = (boxMarks w t).row (k - boxBase w t) := by
          rw [row_boxMarks, sub_add_cancel]
        rw [hk, FourMarks.next_row, if_pos rfl, boxWeight_designedBox w T hy, sub_add_cancel]
        cases hs : sgn w t <;> fin_cases k <;>
          simp [boxRow, boxVar, colO, colX, lumpCol, hs, (lo_ne_hi w t).symm,
            Fin.ext_iff]
      · rw [if_neg]
        · rw [if_neg, if_neg]
          · intro h
            rcases x with k | ⟨k, s⟩ | ⟨s, u⟩
            · simp [lumpCol, colX] at h
            · revert h
              simp only [colX]
              split_ifs <;> simp [lumpCol]
            · simp only [colX, lumpCol, Col.exit.injEq, and_true] at h
              subst h
              cases u
              · exact hx ⟨1, rfl⟩
              · exact hx ⟨2, rfl⟩
          · intro h
            rcases x with k | ⟨k, s⟩ | ⟨s, u⟩
            · simp [lumpCol, colO] at h
            · revert h
              simp only [colO]
              split_ifs with h0 h1 h2
              · simp [lumpCol]
              · intro h
                simp only [lumpCol, Col.exit.injEq, and_true] at h
                exact hx ⟨0, by simp [boxRow, h, ← h1]⟩
              · intro h
                simp only [lumpCol, Col.exit.injEq, and_true] at h
                exact hx ⟨3, by simp [boxRow, h, ← h2]⟩
              · simp [lumpCol]
            · simp [lumpCol, colO] at h
        · rw [row_boxMarks]
          exact fun h => hx ⟨_, ((rowIdx w).injective h).symm⟩
    · have hc : ∀ t, G.mid t ≠ colIdx w c := fun t h => hm ⟨t, ((colIdx w).injective h).symm⟩
      rw [G.line_of_ne _ hc]
      show G.plainWeight (colIdx w c) (rowIdx w x) = _
      by_cases hl : ∃ t, c = .exit t false
      · obtain ⟨t, rfl⟩ := hl
        rw [BoxGrid.plainWeight, if_pos ⟨t, (finRotate_colW w t).symm⟩, if_neg, if_neg]
        all_goals
          intro h
          rcases x with k | ⟨k, s⟩ | ⟨s, u⟩ <;> revert h <;> simp only [colO, colX]
        all_goals first
          | (split_ifs <;> simp [lumpCol])
          | simp [lumpCol]
      · have hne : ∀ t e, c ≠ .exit t e := fun t e h => by
          cases e
          exacts [hl ⟨t, h⟩, hm ⟨t, h⟩]
        have hlump : ∀ d, c = lumpCol w d ↔ d = c := fun d => by
          rcases d with k | ⟨s, k⟩ | ⟨s, e⟩ | k <;> simp only [lumpCol]
          iterate 2 exact eq_comm
          · exact ⟨fun h => absurd h (hne _ _), fun h => absurd h.symm (hne _ _)⟩
          · exact eq_comm
        rw [BoxGrid.plainWeight, if_neg]
        · simp [G, designedBox, crossingWeight, hlump]
        · rintro ⟨t, ht⟩
          refine hne t false ((colIdx w).injective ((finRotate (size w)).injective ?_))
          rw [← ht]
          exact (finRotate_colW w t).symm
  have hne : lumpCol w (colO w x) ≠ lumpCol w (colX w (crossings w) x) := by
    rcases x with k | ⟨k, s⟩ | ⟨s, u⟩
    · simp [lumpCol, colO, colX]
    · simp only [colO, colX]
      split_ifs with h0 <;> simp only [lumpCol, ne_eq, reduceCtorEq, not_false_eq_true]
      intro h
      have h' := congrArg Fin.val (Col.step.inj h).1
      have : s.val ≠ 0 := fun e => h0 (Fin.ext e)
      simp [Fin.val_pred] at h'
      omega
    · simp [lumpCol, colO, colX]
  rw [BoxGrid.rowProduct, ← (colIdx w).toEquiv.prod_comp]
  simp only [RelIso.coe_fn_toEquiv, hw]
  rw [Fintype.prod_eq_mul _ _ hne fun c hc => by rw [if_neg hc.1, if_neg hc.2], if_pos rfl,
    if_neg hne.symm, if_pos rfl]

include hy in
/-- **The potential of the designed grid vanishes.** -/
theorem potential_designedBox : (designedBox w y T).potential = 0 := by
  classical
  set G := designedBox w y T
  set P : Row w → R := fun x => rowVar w y x * (rowVar w y x + T)
  have hplain : ∀ c : Col w, (∀ t e, c ≠ .exit t e) →
      G.lineScalar (0 : Fin w.length → R) (colIdx w c) = P (rowX w (crossings w) c) := by
    intro c hc
    have hmid : ∀ t, G.mid t ≠ colIdx w c := fun t h => hc t true ((colIdx w).injective h).symm
    have hnext : ¬∃ t, G.mid t = finRotate (size w) (colIdx w c) := by
      rintro ⟨t, ht⟩
      refine hc t false ((colIdx w).injective ((finRotate (size w)).injective ?_))
      rw [← ht]
      exact (finRotate_colW w t).symm
    obtain ⟨hO, hX⟩ := colVar_eq w hy hc
    rw [BoxGrid.lineScalar, dif_neg fun ⟨t, ht⟩ => hmid t ht, ← (rowIdx w).toEquiv.prod_comp]
    simp only [RelIso.coe_fn_toEquiv, BoxGrid.plainWeight, if_neg hnext]
    have hne : rowO w c ≠ rowX w (crossings w) c := rowO_ne_rowX w _ c
    rw [Fintype.prod_eq_mul _ _ hne]
    · simp only [G, designedBox, OrderIso.symm_apply_apply, crossingWeight, colO_rowO, if_true,
        colX_rowX]
      rw [if_neg fun h => hne (by rw [← congrArg (rowO w) h, rowO_colO])]
      simp [P, hO, hX]
    · intro x hx
      simp only [G, designedBox, OrderIso.symm_apply_apply, crossingWeight]
      rw [if_neg fun h => hx.1 (by rw [← h, rowO_colO]),
        if_neg fun h => hx.2 (by rw [← h, rowX_colX])]
  have hbox : ∀ t, ∑ e : Bool, (G.lineScalar (0 : Fin w.length → R) (colIdx w (.exit t e)) +
        P (rowX w (crossings w) (.exit t e))) =
      ∑ k, (y k (t.val + 1) * ∑ j ∈ Iio k, y j (t.val + 1) +
        y k t.val * ∑ j ∈ Iio k, y j t.val) := by
    intro t
    rw [← boxScalar_designedBox w T hy t, Fintype.sum_bool, Fintype.sum_bool,
      show colIdx w (.exit t true) = G.mid t from rfl, G.lineScalar_mid,
      BoxGrid.lineScalar, dif_neg, prod_eq_one fun j _ => by
        rw [BoxGrid.plainWeight, if_pos ⟨t, (finRotate_colW w t).symm⟩]]
    · simp only [G, P, designedBox, rowX, crossings, Pi.zero_apply]
      cases sgn w t <;> simp <;> ring
    · rintro ⟨s, hs⟩
      simpa using (colIdx w).injective hs
  have hrow : ∑ j, G.rowProduct j = ∑ c, P (rowX w (crossings w) c) := by
    rw [← (rowIdx w).toEquiv.sum_comp]
    simp only [RelIso.coe_fn_toEquiv, G, rowProduct_designedBox w T hy]
    exact (Equiv.sum_comp ⟨rowX w (crossings w), colX w (crossings w), colX_rowX w _,
      rowX_colX w _⟩ P).symm
  rw [BoxGrid.potential, hrow, ← (colIdx w).toEquiv.sum_comp]
  simp only [RelIso.coe_fn_toEquiv]
  rw [← sum_add_distrib, ← Fintype.sum_of_injective
    (fun p : Fin w.length × Bool => Col.exit p.1 p.2) (fun a b h => Prod.ext_iff.2 (Col.exit.inj h))
    (fun p => G.lineScalar (0 : Fin w.length → R) (colIdx w (.exit p.1 p.2)) +
      P (rowX w (crossings w) (.exit p.1 p.2))) _ (fun c hc => by
      rw [hplain c fun t e h => hc ⟨(t, e), h.symm⟩, CharTwo.add_self_eq_zero]) fun p => rfl,
    Fintype.sum_prod_type]
  simp only [hbox]
  set Q : ℕ → R := fun t => ∑ k, y k t * ∑ j ∈ Iio k, y j t
  simp only [sum_add_distrib, sum_add_distrib]
  show ∑ t : Fin w.length, Q (t.val + 1) + ∑ t : Fin w.length, Q t.val = 0
  rw [Fin.sum_univ_eq_sum_range (fun t => Q (t + 1)), Fin.sum_univ_eq_sum_range Q]
  have h1 := sum_range_succ Q w.length
  have h2 := sum_range_succ' Q w.length
  have hQ : Q w.length = Q 0 := by simp [Q, hy.wrap]
  have h3 := CharTwo.two_eq_zero (R := R)
  linear_combination h1 - h2 + hQ + (∑ t ∈ range w.length, Q t) * h3

end BraidGrid

end Grid
