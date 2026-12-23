/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsProduct
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Segment
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnColours

/-!
# A level of coupons between two turned rows of triangles

The coefficient of a level of coupons between two turned rows is, on the colours of their
triangles, the product of the entries of the coupons if the rows agree away from the triangles of
the coupons and at the sides between them.

## Main definitions

* `FieldTheoryResults.CouponRows.turnedCell`, `FieldTheoryResults.CouponRows.gapSide`: a cell and a side between cells.
* `FieldTheoryResults.CouponRows.IsJoined`: rows that agree away from the coupons.

## Main results

* `FieldTheoryResults.CouponRows.isJoined_turnedColouring_iff`: agreement in cells.
* `FieldTheoryResults.CouponRows.levelKernel_eq_joined`: the coefficient of a level.
-/

open StateSum DefectTQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.CutBook (turnedColouring turnedGapColours shift_labels_succ)

universe u w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {J I₀ : Type*} {n : ℕ}

/-- The cell of the slot `l` in colours of the triangles of a turned row. -/
def turnedCell (σ : Index n → (Fin 3 → J) × I₀) (l : Fin n) : Cell J I₀ :=
  ⟨(σ (.inr (.inl (l.castSucc, true)))).1 0, (σ (.inr (.inl (l.castSucc, true)))).1 2,
    (σ (.inr (.inl (l.succ, false)))).1 0, (σ (.inr (.inl (l.succ, false)))).1 2,
    (σ (.inr (.inl (l.succ, false)))).1 1,
    ![(σ (.inr (.inl (l.castSucc, true)))).2, (σ (.inl (l, true))).2, (σ (.inl (l, false))).2,
      (σ (.inr (.inl (l.succ, false)))).2]⟩

/-- The side from the bottom to the top at the gap `g` in colours of a turned row. -/
def gapSide (σ : Index n → (Fin 3 → J) × I₀) (g : Fin (n + 1)) : J :=
  (σ (.inr (.inl (g, false)))).1 1

variable {M : ℕ} (size first : Fin M → ℕ) (hle : ∀ c, first c + size c ≤ n)

/-- **Two turned rows agree away from the coupons**: at the triangles outside their cells and at
the sides from the bottom to the top that are not inside one. -/
structure IsJoined (σ τ : Index n → (Fin 3 → J) × I₀) : Prop where
  /-- Outside the cells. -/
  away : ∀ y, (∀ c, number n y ∉ segmentTriangles n (first c) (size c)) → τ y = σ y
  /-- At the sides outside and between the cells. -/
  border : ∀ g : Fin (n + 1), (∀ c, ¬ (first c < g ∧ (g : ℕ) < first c + size c)) →
    gapSide τ g = gapSide σ g

/-- The cells of a coupon in colours of a turned row. -/
def couponCells (σ : Index n → (Fin 3 → J) × I₀) (c : Fin M) : List (Cell J I₀) :=
  List.ofFn fun j : Fin (size c) => turnedCell σ ⟨first c + j, by have := hle c; omega⟩

/-- The side at a gap of a turned row is that across it in the row. -/
theorem gapSide_turnedColouring (r : RimLabels J) (hl : Fin n → J × J) (x : RowLabels J I₀)
    (g : Fin (n + 1)) : gapSide (turnedColouring r hl x) g = (x.shift g).firstAcross :=
  rfl

/-- The cell of a slot in the colours of a turned row is the cell of the row. -/
theorem getElem?_indexCells_turned (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)
    (q : RowIndex J I₀ n) (l : Fin n) :
    (indexCells q).1[(l : ℕ)]? = some (turnedCell (turnedColouring r hl (q.labels x₀)) l) := by
  obtain ⟨e₁, e₂, -, -, e₃, -, e₄⟩ := shift_labels_succ r x₀ q l
  have e : (q.labels x₀).slot l = q.2.2 l := dif_pos l.isLt
  rw [indexCells_getElem x₀]
  simp [turnedCell, turnedColouring, turnedGapColours, rowColouring, e, e₁, e₂, e₃, e₄]

/-- The cells of a coupon in the colours of a turned row are consecutive cells of the row. -/
theorem couponCells_turnedColouring (r : RimLabels J) (hl : Fin n → J × J) (x₀ : RowSlot J I₀)
    (q : RowIndex J I₀ n) (c : Fin M) :
    couponCells size first hle (turnedColouring r hl (q.labels x₀)) c =
      ((indexCells q).1.drop (first c)).take (size c) := by
  refine List.ext_getElem? fun j => ?_
  rcases Nat.lt_or_ge j (size c) with h | h
  · rw [List.getElem?_take_of_lt h, List.getElem?_drop]
    simp only [couponCells, List.getElem?_ofFn, dif_pos h]
    exact (getElem?_indexCells_turned r hl x₀ q ⟨first c + j, by have := hle c; omega⟩).symm
  · rw [List.getElem?_eq_none (by simpa [couponCells] using h),
      List.getElem?_eq_none ((List.length_take_le _ _).trans h)]

/-- **Turned rows agree away from the coupons** exactly when their ends agree, with the sides after
the coupons and the cells of the other slots. -/
theorem isJoined_turnedColouring_iff (r : RimLabels J) (hl hl' : Fin n → J × J)
    (hhl : ∀ l : Fin n, (∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c)) → hl' l = hl l)
    (hsep : ∀ c c', ¬ (first c' < first c + size c ∧ first c + size c < first c' + size c'))
    (x₀ : RowSlot J I₀) (q q' : RowIndex J I₀ n) :
    IsJoined size first (turnedColouring r hl' (q'.labels x₀))
        (turnedColouring r hl (q.labels x₀)) ↔
      (q'.1.1 = q.1.1 ∧ q'.2.1 0 = q.2.1 0 ∧ q'.2.1 2 = q.2.1 2 ∧ q'.2.1 3 = q.2.1 3 ∧
          (indexCells q').2 = (indexCells q).2) ∧
        (∀ c, gapSide (turnedColouring r hl' (q'.labels x₀))
            ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩ =
          gapSide (turnedColouring r hl (q.labels x₀))
            ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩) ∧
        ∀ l : Fin n, (∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c)) →
          turnedCell (turnedColouring r hl' (q'.labels x₀)) l =
            turnedCell (turnedColouring r hl (q.labels x₀)) l := by
  rw [indexCells_snd x₀ q, indexCells_snd x₀ q']
  constructor
  · rintro ⟨away, border⟩
    have h₀ := away (.inr (.inl (0, false))) fun c => by
      simp [gap_mem_segmentTriangles, Fin.ext_iff]
    have hn := away (.inr (.inl (Fin.last n, true))) fun c h => by
      obtain ⟨k, -, e⟩ := gap_mem_segmentTriangles.1 h
      exact (Fin.castSucc_lt_last k).ne e.symm
    have hF := congrArg Prod.snd
      (away (.inr (.inr false)) fun c => corner_notMem_segmentTriangles)
    have hT := congrArg Prod.snd
      (away (.inr (.inr true)) fun c => corner_notMem_segmentTriangles)
    simp [turnedColouring, turnedGapColours, rowColouring, RowIndex.labels, RowLabels.shift,
      RowLabels.topAt, funext_iff, Fin.forall_fin_succ] at h₀ hn hF hT
    obtain ⟨⟨a₁, a₂⟩, a₃⟩ := h₀
    obtain ⟨⟨b₁, -, b₂⟩, b₃⟩ := hn
    refine ⟨⟨Prod.ext a₂.symm a₁.symm, a₃.symm, hF.symm, hT.symm,
      Prod.ext b₁.symm (Prod.ext b₂.symm b₃.symm)⟩,
      fun c => (border _ fun c' => hsep c c').symm, fun l hfree => ?_⟩
    have hl₁ := away (.inr (.inl (l.castSucc, true))) fun c h => by
      obtain ⟨m, hm, e⟩ := gap_mem_segmentTriangles.1 h
      simp [Fin.ext_iff] at e
      exact hfree c (by omega)
    have hl₂ := away (.inr (.inl (l.succ, false))) fun c h => by
      obtain ⟨m, hm, e⟩ := gap_mem_segmentTriangles.1 h
      simp [Fin.ext_iff] at e
      exact hfree c (by omega)
    have hs := fun b => away (.inl (l, b)) fun c h => hfree c (slot_mem_segmentTriangles.1 h)
    simp only [turnedCell, hl₁, hl₂, hs]
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hend, hcell⟩
    simp only [Prod.mk.injEq] at h₅
    obtain ⟨u, d, st⟩ := h₅
    have border : ∀ g : Fin (n + 1), (∀ c, ¬ (first c < g ∧ (g : ℕ) < first c + size c)) →
        gapSide (turnedColouring r hl (q.labels x₀)) g =
          gapSide (turnedColouring r hl' (q'.labels x₀)) g := by
      intro g hg
      rcases Fin.eq_zero_or_eq_succ g with rfl | ⟨l, rfl⟩
      · exact (congrArg Prod.snd h₁).symm
      by_cases hl₁ : ∃ c, first c ≤ l ∧ (l : ℕ) < first c + size c
      · obtain ⟨c, hc⟩ := hl₁
        have e : l.succ = ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩ :=
          Fin.ext (by have := hg c; simp at this ⊢; omega)
        rw [e]
        exact (hend c).symm
      · exact (congrArg Cell.side (hcell l (not_exists.1 hl₁))).symm
    refine ⟨fun y hy => ?_, border⟩
    rcases y with ⟨l, b⟩ | ⟨g, b⟩ | b
    · have hfree : ∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c) := fun c h =>
        hy c (slot_mem_segmentTriangles.2 h)
      have e := hcell l hfree
      have k₁ : ∀ x : RowLabels J I₀, (x.shift ((l : ℕ) + 1)).firstLow = (x.slot l).cut :=
        fun x => by rw [shift_succ_eq]
      simp [turnedCell, turnedColouring, turnedGapColours, rowColouring, RowLabels.topAt, k₁,
        funext_iff, Fin.forall_fin_succ] at e
      obtain ⟨e₁, e₂, e₃, e₄, -, -, e₅, e₆, -⟩ := e
      cases b <;> simp [turnedColouring, rowColouring, e₁, e₂, e₃, e₄, e₅, e₆, hhl l hfree]
    · cases b
      · rcases Fin.eq_zero_or_eq_succ g with rfl | ⟨l, rfl⟩
        · simp [turnedColouring, turnedGapColours, RowIndex.labels, RowLabels.shift,
            RowLabels.topAt, ← h₁, h₂]
        · have e := hcell l fun c h => hy c (gap_mem_segmentTriangles.2 ⟨l, h, rfl⟩)
          refine Prod.ext (funext fun m => ?_) (congrArg (fun z => z.state 3) e).symm
          fin_cases m
          exacts [(congrArg Cell.upRight e).symm, (congrArg Cell.side e).symm,
            (congrArg Cell.cut e).symm]
      · have hb : gapSide (turnedColouring r hl (q.labels x₀)) g =
            gapSide (turnedColouring r hl' (q'.labels x₀)) g := border g fun c h => hy c
          (gap_mem_segmentTriangles.2
            ⟨⟨g, by have := hle c; omega⟩, ⟨by simp; omega, h.2⟩, rfl⟩)
        rcases g.eq_castSucc_or_eq_last with ⟨l, rfl⟩ | rfl
        · have e := hcell l fun c h => hy c (gap_mem_segmentTriangles.2 ⟨l, h, rfl⟩)
          refine Prod.ext (funext fun m => ?_) (congrArg (fun z => z.state 0) e).symm
          fin_cases m
          exacts [(congrArg Cell.upLeft e).symm, hb, (congrArg Cell.downLeft e).symm]
        · refine Prod.ext (funext fun m => ?_) st.symm
          fin_cases m
          exacts [u.symm, hb, d.symm]
    · cases b
      · simp [turnedColouring, rowColouring, RowIndex.labels, ← h₁, h₃]
      · refine Prod.ext (funext fun m => ?_) h₄.symm
        fin_cases m
        exacts [rfl, u.symm, rfl]

section Segments

variable {G : Type w} {ι : Type} (segs : List (Fin M ⊕ (G × ι)))

/-- The first slot after a segment. -/
theorem segStart_succ (i : Fin segs.length) :
    segStart size segs (i + 1) =
      segStart size segs i + Sum.elim size (fun _ => 1) (segs.get i) := by
  rw [segStart, segStart, List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.get_eq_getElem]

/-- Later segments begin later. -/
theorem monotone_segStart : Monotone (segStart size segs) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases Nat.lt_or_ge i segs.length with h | h
  · exact Nat.le.intro (segStart_succ size segs ⟨i, h⟩).symm
  · simp [segStart, List.take_of_length_le h, List.take_of_length_le (h.trans i.le_succ)]

/-- Every slot of a level lies in a segment. -/
theorem exists_segStart_le_lt {l : ℕ} : ∀ {N : ℕ}, l < segStart size segs N →
    ∃ i < N, segStart size segs i ≤ l ∧ l < segStart size segs (i + 1)
  | 0, h => by simp [segStart] at h
  | N + 1, h => by
    rcases Nat.lt_or_ge l (segStart size segs N) with h' | h'
    · obtain ⟨i, hi, hi'⟩ := exists_segStart_le_lt h'
      exact ⟨i, hi.trans N.lt_succ_self, hi'⟩
    · exact ⟨N, N.lt_succ_self, h', h⟩

/-- A product over the coupons of a level is one over its segments. -/
theorem prod_segs_elim {R : Type*} [CommMonoid R] (f : Fin M → R)
    (hperm : (segs.filterMap Sum.getLeft?).Perm (List.finRange M)) :
    ∏ i : Fin segs.length, Sum.elim f (fun _ => 1) (segs.get i) = ∏ c, f c := by
  have h : ∀ l : List (Fin M ⊕ (G × ι)),
      ((l.filterMap Sum.getLeft?).map f).prod = (l.map (Sum.elim f fun _ => 1)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rcases a with c | x <;> simp [List.filterMap_cons, ih]
  rw [← List.prod_ofFn, ← List.prod_ofFn, List.ofFn_eq_map, List.ofFn_eq_map,
    ← (hperm.map f).prod_eq, h]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i _ _ => by simp)

end Segments

variable {k : Type u} [Field k] [DecidableEq J] {G : Type w} {ι : Type}
  (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)

open scoped Classical in
/-- **The coefficient of a level on the colours of the triangles.** -/
theorem levelKernel_eq_joined (inputs outputs : Fin M → List (G × ι))
    (hin : ∀ c, (inputs c).length = size c) (hout : ∀ c, (outputs c).length = size c)
    (segs : List (Fin M ⊕ (G × ι)))
    (hperm : (segs.filterMap Sum.getLeft?).Perm (List.finRange M))
    (hfirst : ∀ (i : Fin segs.length) c, segs.get i = .inl c → segStart size segs i = first c)
    (htot : segStart size segs segs.length = n) {a b : ℕ} (ha : a = n) (hb : b = n)
    (r : RimLabels J) (hl hl' : Fin n → J × J)
    (hhl : ∀ l : Fin n, (∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c)) → hl' l = hl l)
    (x₀ : RowSlot J I₀) (q : RowIndex J I₀ a) (q' : RowIndex J I₀ b) :
    levelKernel (segsKernel inputs outputs W segs) q q' =
      if IsJoined size first (turnedColouring r hl' (q'.labels x₀))
          (turnedColouring r hl (q.labels x₀)) then
        ∏ c, W c (gapSide (turnedColouring r hl (q.labels x₀))
            ⟨first c, Nat.lt_succ_of_le (le_of_add_le_left (hle c))⟩)
          (gapSide (turnedColouring r hl (q.labels x₀))
            ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩)
          (couponCells size first hle (turnedColouring r hl (q.labels x₀)) c)
          (couponCells size first hle (turnedColouring r hl' (q'.labels x₀)) c)
      else 0 := by
  subst a b
  rw [levelKernel_segsKernel_eq_prod size W inputs outputs hin hout segs htot.symm htot.symm]
  -- where the segments are
  have hmem : ∀ c, ∃ i : Fin segs.length, segs.get i = .inl c := fun c => by
    obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 (hperm.mem_iff.2 (List.mem_finRange c))
    obtain ⟨i, rfl⟩ := List.get_of_mem hs
    exact ⟨i, Sum.getLeft?_eq_some_iff.1 e⟩
  have hspan : ∀ c, ∃ i : Fin segs.length, segs.get i = .inl c ∧
      first c = segStart size segs i ∧ first c + size c = segStart size segs (i + 1) := fun c => by
    obtain ⟨i, hi⟩ := hmem c
    refine ⟨i, hi, (hfirst i c hi).symm, ?_⟩
    rw [segStart_succ, hi, hfirst i c hi, Sum.elim_inl]
  have hsep : ∀ c c', ¬ (first c' < first c + size c ∧ first c + size c < first c' + size c') := by
    rintro c c' ⟨h₁, h₂⟩
    obtain ⟨i, -, -, e⟩ := hspan c
    obtain ⟨j, -, e₁, e₂⟩ := hspan c'
    rw [e, e₁] at h₁
    rw [e, e₂] at h₂
    rcases le_or_gt ((i : ℕ) + 1) j with h | h
    · exact h₁.not_ge (monotone_segStart size segs h)
    · exact h₂.not_ge (monotone_segStart size segs (show (j : ℕ) + 1 ≤ i + 1 by omega))
  have hfree : ∀ i : Fin segs.length, ∀ x, segs.get i = .inr x →
      ∃ l : Fin n, (l : ℕ) = segStart size segs i ∧
        ∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c) := by
    intro i x hi
    have hs := segStart_succ size segs i
    rw [hi, Sum.elim_inr] at hs
    have := monotone_segStart size segs (show (i : ℕ) + 1 ≤ segs.length from i.isLt)
    refine ⟨⟨segStart size segs i, by omega⟩, rfl, fun c h => ?_⟩
    obtain ⟨j, hj, e₁, e₂⟩ := hspan c
    rw [e₂, e₁] at h
    dsimp only at h
    have hij : (i : ℕ) ≠ j := fun e => by
      rw [← Fin.ext e, hi] at hj
      exact Sum.inr_ne_inl hj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have := monotone_segStart size segs (show (i : ℕ) + 1 ≤ j from hlt)
      omega
    · exact h.2.not_ge (monotone_segStart size segs hlt)
  set σ := turnedColouring r hl' (q'.labels x₀)
  set τ := turnedColouring r hl (q.labels x₀)
  -- the factors
  let good : Fin segs.length → Prop := fun i =>
    (∀ c, segs.get i = .inl c → gapSide σ ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩ =
        gapSide τ ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩) ∧
      ∀ x, segs.get i = .inr x → ∀ l : Fin n, (l : ℕ) = segStart size segs i →
        turnedCell σ l = turnedCell τ l
  have hfactor : q'.1.1 = q.1.1 → ∀ i : Fin segs.length,
      segFactor size W q.1.1.2 (indexCells q).1 (indexCells q').1 (segStart size segs i)
        (segs.get i) =
      if good i then
        Sum.elim (fun c => W c
          (gapSide τ ⟨first c, Nat.lt_succ_of_le (le_of_add_le_left (hle c))⟩)
          (gapSide τ ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩)
          (couponCells size first hle τ c) (couponCells size first hle σ c))
          (fun _ => 1) (segs.get i)
      else 0 := by
    intro h₁ i
    obtain ⟨c, hi⟩ | ⟨x, hi⟩ : (∃ c, segs.get i = .inl c) ∨ ∃ x, segs.get i = .inr x := by
      cases segs.get i
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
    · simp only [hi]
      have hp := hle c
      have hgood : good i ↔ gapSide σ ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩ =
          gapSide τ ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩ := by
        simp only [good, hi]
        simp
      have eq₁ := endSide_take_indexCells x₀ q (first c) (by omega)
      have eq₂ := endSide_take_indexCells x₀ q (first c + size c) hp
      have eq₃ : endSide q.1.1.2 ((indexCells q').1.take (first c + size c)) = _ :=
        (congrArg (endSide · _) (congrArg Prod.snd h₁).symm).trans
          (endSide_take_indexCells x₀ q' (first c + size c) hp)
      simp only [segFactor, hfirst i c hi, eq₁, eq₂, eq₃, hgood, Sum.elim_inl, σ, τ,
        couponCells_turnedColouring, gapSide_turnedColouring]
    · simp only [hi]
      obtain ⟨l, hl₁, -⟩ := hfree i x hi
      have hgood : good i ↔ turnedCell σ l = turnedCell τ l := by
        simp only [good, hi]
        simp [← hl₁, Fin.val_inj]
      simp only [segFactor, ← hl₁, Sum.elim_inr, getElem?_indexCells_turned r hl x₀ q,
        getElem?_indexCells_turned r hl' x₀ q', Option.some.injEq, hgood, σ, τ]
      exact if_congr eq_comm rfl rfl
  have hiff := isJoined_turnedColouring_iff size first hle r hl hl' hhl hsep x₀ q q'
  by_cases hJ : IsJoined size first σ τ
  · obtain ⟨hout₀, hend, hcell⟩ := hiff.1 hJ
    rw [if_pos hout₀, if_pos hJ, Finset.prod_congr rfl fun i _ => (hfactor hout₀.1 i).trans
      (if_pos ⟨fun c _ => hend c, fun x hx l hl₁ => ?_⟩)]
    · exact prod_segs_elim segs _ hperm
    · obtain ⟨l', hl'₁, hl'₂⟩ := hfree i x hx
      exact hcell l (by rwa [Fin.ext (hl₁.trans hl'₁.symm)])
  rw [if_neg hJ]
  split_ifs with hout₀
  · obtain ⟨i, hi⟩ : ∃ i, ¬ good i := by
      by_contra hne
      push Not at hne
      refine hJ (hiff.2 ⟨hout₀, fun c => ?_, fun l hl₁ => ?_⟩)
      · obtain ⟨i, hi⟩ := hmem c
        exact (hne i).1 c hi
      · obtain ⟨i, hiN, hi₁, hi₂⟩ := exists_segStart_le_lt size segs
            (show (l : ℕ) < segStart size segs segs.length by rw [htot]; exact l.isLt)
        have hs := segStart_succ size segs ⟨i, hiN⟩
        dsimp only at hs
        rcases hi : segs.get ⟨i, hiN⟩ with c | x
        · refine absurd ?_ (hl₁ c)
          rw [hi, Sum.elim_inl] at hs
          have : segStart size segs i = first c := hfirst ⟨i, hiN⟩ c hi
          omega
        · rw [hi, Sum.elim_inr] at hs
          exact (hne ⟨i, hiN⟩).2 x hi l (by dsimp only; omega)
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hfactor hout₀.1 i).trans (if_neg hi))
  · rfl

end FieldTheoryResults.CouponRows

end
