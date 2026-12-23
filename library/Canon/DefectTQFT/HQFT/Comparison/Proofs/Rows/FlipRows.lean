/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageSlots

/-!
# Degrees that follow the flips of a book from those of a row

If degrees at the sides of all stages follow the flips and those of the first stage are the
degrees of a row, then so are those of the row before every letter, with the slits renamed by the
letters before it.  Read as colours of one degree each, they are a free colouring of every stage,
so the sides of the rim and the halves of the slits keep their degrees.  The slits of neighbouring
rows differ by the letter between them.

## Main definitions

* `FieldTheoryResults.BookStages.slotName`, `FieldTheoryResults.BookStages.rowDegree`: the rows before the letters.

## Main results

* `FieldTheoryResults.BookStages.degree_trans`: the degrees multiply at every stage.
* `FieldTheoryResults.BookStages.degree_bound`: those of the rim and of the slits at every stage.
* `FieldTheoryResults.BookStages.isEdgeDegree_rowDegree`: the degrees before a letter are those of a row.
* `FieldTheoryResults.BookStages.wordLetters_rowDegree`: the slits follow the letters.
-/

open Set Function
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rename)
open DefectTQFT.BookPage (corner corner_slot corner_gap corner_end IsEdgeDegree IsFlipDegree
  IsLetterDegree Rim rimOf rowOf blockOf)
open TetraSystem
open Braid.BraidGroup (adjSwap)

universe w'

noncomputable section

namespace FieldTheoryResults.BookStages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The slot of the first stage at a slot of the row before a letter. -/
def slotName (j : ℕ) : Fin n → Fin n :=
  ⇑(Braid.strandPerm ((bookWord w).take j))⁻¹

variable {G : Type w'} (δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G)

/-- The degrees of the row before a letter. -/
def rowDegree (j : ℕ) (y : Index n) (a b : Fin 3) : G :=
  δ (letterStart n j) (rowPlace w j y) a b

/-- The degrees of the six sides of a rim, in their order. -/
def rimDegree (R : Rim G) : Fin 6 → G :=
  ![R.wt, R.vw, R.bv, R.bg, R.gf, R.ft]

variable {w δ} [Group G]

/-- The height of a corner in a row. -/
def cornerHeight : Vertex n → ℕ
  | .bottom => 0
  | .leftEnd _ | .rightDown | .leftDown => 1
  | .rightEnd _ | .leftUp | .rightUp => 2
  | .top => 3

omit [Group G] in
/-- The corners of a triangle of the row go upwards. -/
theorem strictMono_cornerHeight (y : Index n) : StrictMono (cornerHeight ∘ corner y) := by
  rw [Fin.strictMono_iff_lt_succ]
  rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
  · intro m
    cases b <;> fin_cases m <;> simp [corner_slot, cornerHeight]
  · intro m
    cases b <;> fin_cases m <;>
      simp [corner_gap, cornerHeight, gapLeft, gapRight] <;> split_ifs <;> simp
  · intro m
    cases b <;> fin_cases m <;> simp [corner_end, cornerHeight]

omit [Group G] in
/-- A common side of two triangles of the row has its ends in one order. -/
theorem corner_side_eq {y y' : Index n} {m m' : Fin 3}
    (e : sidePair (rowTable n (number n y)) m = sidePair (rowTable n (number n y')) m') :
    corner y (m.succAbove 0) = corner y' (m'.succAbove 0) ∧
      corner y (m.succAbove 1) = corner y' (m'.succAbove 1) := by
  have h := fun (y : Index n) (m : Fin 3) => strictMono_cornerHeight y
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  rcases Sym2.eq_iff.1 e with h' | ⟨h₀, h₁⟩
  · exact h'
  · exfalso
    have h₂ := h y m
    have h₃ := h y' m'
    simp only [comp_apply] at h₂ h₃
    rw [show corner y (m.succAbove 0) = corner y' (m'.succAbove 1) from h₀,
      show corner y (m.succAbove 1) = corner y' (m'.succAbove 0) from h₁] at h₂
    omega

variable {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G} (hδ : IsFlipDegrees w δ T)
  (ht : ∀ i a b c, δ 0 i a c = δ 0 i a b * δ 0 i b c)

include hδ ht in
/-- **The degrees multiply at every stage.** -/
theorem degree_trans : ∀ {k : ℕ}, k ≤ (bookFlips w).length → ∀ i a b c,
    δ k i a c = δ k i a b * δ k i b c
  | 0, _, i, a, b, c => ht i a b c
  | k + 1, hk, i, a, b, c => by
    by_cases hi : ∃ s, (bookFlips w)[k].pair s = i
    · obtain ⟨s, rfl⟩ := hi
      have h := (hδ ⟨k, hk⟩).upper s
      simp only [h]
      exact (hδ ⟨k, hk⟩).trans _ _ _
    · rw [not_exists] at hi
      rw [(hδ ⟨k, hk⟩).keep i hi]
      exact degree_trans (Nat.le_of_succ_le hk) i a b c

omit [Group G] in
/-- The table of the first stage is that of the row. -/
theorem bookTable_number (y : Index n) :
    bookTable w 0 (number n y) = rowTable n (number n y) := by
  rw [bookTable, List.take_zero, after_nil]

variable {d : Fin n → G} (h₀ : IsEdgeDegree d id fun y => δ 0 (number n y))

variable (d) in
/-- The degrees on the binding, each side run backwards. -/
def boundDegree (R : Rim G) : Fin 6 ⊕ (Fin n × Bool) → G :=
  Sum.elim (fun p => (rimDegree R p)⁻¹) fun z => bif z.2 then (d z.1)⁻¹ else 1

variable (δ) in
/-- The degrees of a stage as colours, each side run backwards. -/
def sideDegrees (k : ℕ) (i : Fin (4 * (n + 1))) : (Fin 3 → G) × Unit :=
  (fun m => δ k i (m.succAbove 1) (m.succAbove 0), ())

include ht h₀ in
/-- The first stage has its degrees on the rim and on the slits. -/
theorem isBoundLabelled_sideDegrees_zero :
    IsBoundLabelled w (boundDegree d (rimOf fun y => δ 0 (number n y))) 0 (sideDegrees δ 0) := by
  have inv : ∀ i a b, δ 0 i b a = (δ 0 i a b)⁻¹ := fun i a b => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← ht]
    exact right_eq_mul.1 (ht i b b b)
  refine ⟨fun i m l e => ?_, fun i m l e => ?_⟩ <;> obtain ⟨y, rfl⟩ := (number n).surjective i <;>
    rw [bookTable_number] at e <;>
    change s(corner y (m.succAbove 0), corner y (m.succAbove 1)) = _ at e
  · simp only [sideDegrees, inv _ (m.succAbove 0)]
    rcases y with ⟨i, b⟩ | ⟨g, b⟩ | b
    · cases b <;> fin_cases m <;> fin_cases l <;>
        simp [corner_slot, Fin.succAbove, Model.rimPair, Model.rimEdges] at e
    · have hL : (gapLeft g = Vertex.leftUp ↔ g = 0) ∧ gapLeft g ≠ Vertex.top ∧
          gapLeft g ≠ Vertex.bottom ∧ gapLeft g ≠ Vertex.leftDown ∧
          gapLeft g ≠ Vertex.rightDown ∧ gapLeft g ≠ Vertex.rightUp := by
        simp only [gapLeft]
        split_ifs with h <;> simp [h]
      have hR : (gapRight g = Vertex.rightDown ↔ g = Fin.last n) ∧ gapRight g ≠ Vertex.top ∧
          gapRight g ≠ Vertex.bottom ∧ gapRight g ≠ Vertex.leftDown ∧
          gapRight g ≠ Vertex.leftUp ∧ gapRight g ≠ Vertex.rightUp := by
        simp only [gapRight]
        split_ifs with h <;> simp [h]
      cases b <;> fin_cases m <;> fin_cases l <;>
        simp [corner_gap, Fin.succAbove, Model.rimPair, Model.rimEdges, hL, hR] at e ⊢ <;>
        subst e <;> simp [boundDegree, rimDegree, rimOf]
    · cases b <;> fin_cases m <;> fin_cases l <;>
        simp [corner_end, Fin.succAbove, Model.rimPair, Model.rimEdges] at e ⊢ <;>
        simp [boundDegree, rimDegree, rimOf]
  · simp only [sideDegrees, inv _ (m.succAbove 0)]
    rcases y with ⟨j, b⟩ | ⟨g, b⟩ | b
    · have hl := h₀.lower j
      have hu := h₀.upper j
      cases b <;> fin_cases m <;> simp [corner_slot, Fin.succAbove] at e <;> subst e <;>
        simp only [id] at hu <;>
        simp [Fin.succAbove, boundDegree, Model.side, bookTable, after_nil, anticlockwise_rowTable,
          rowStage, row, Fin.exists_fin_succ, hl, hu]
    · exfalso
      cases b <;> fin_cases m <;> simp [corner_gap, Fin.succAbove] at e
      all_goals exact DefectTQFT.BookPage.gap_ne_slit g l (Sym2.eq_iff.2 e)
    · exfalso
      cases b <;> fin_cases m <;> simp [corner_end, Fin.succAbove] at e

include ht h₀ in
/-- The degrees of the first stage are a free colouring. -/
theorem sideDegrees_zero_mem :
    sideDegrees δ 0 ∈ freeColourings w δ (fun g => {g}) (fun _ _ _ => Finset.univ)
      (boundDegree d (rimOf fun y => δ 0 (number n y))) 0 := by
  refine mem_freeColourings.2 ⟨fun i => ⟨fun m => by simp [sideDegrees], Finset.mem_univ _⟩,
    fun i i' m m' e hne => ?_, isBoundLabelled_sideDegrees_zero ht h₀⟩
  obtain ⟨y, rfl⟩ := (number n).surjective i
  obtain ⟨y', rfl⟩ := (number n).surjective i'
  rw [bookTable_number, bookTable_number] at e
  obtain ⟨h, h'⟩ := corner_side_eq e
  refine h₀.congr y y' _ _ _ _ h' h fun j ej => hne j ?_
  rw [bookTable_number]
  exact Sym2.eq_swap.trans ej

include hδ ht h₀ in
/-- **The degrees of every stage are a free colouring.** -/
theorem sideDegrees_mem : ∀ {k : ℕ}, k ≤ (bookFlips w).length →
    sideDegrees δ k ∈ freeColourings w δ (fun g => {g}) (fun _ _ _ => Finset.univ)
      (boundDegree d (rimOf fun y => δ 0 (number n y))) k
  | 0, _ => sideDegrees_zero_mem ht h₀
  | k + 1, hk => by
    set q : Fin (bookFlips w).length := ⟨k, hk⟩
    set f := (bookFlips w)[q.val] with hf
    have hlow : ∀ b, (sideDegrees δ k (f.pair b)).1 =
        faceSides (fun a b => T q b a) (lowerFace f.order b) := fun b =>
      funext fun m => (hδ q).lower b _ _
    have h := update_mem_freeColourings hδ (k := q) (sideDegrees_mem (Nat.le_of_succ_le hk)) hlow
      (j := T q (max (f.order 0) (f.order 2)) (min (f.order 0) (f.order 2)))
      (Finset.mem_singleton_self _) (i := ()) (l := ()) (Finset.mem_univ _) (Finset.mem_univ _)
    have hp : ∀ b, sideDegrees δ (k + 1) (f.pair b) =
        (faceSides (f.newLabels (fun a b => T q b a)
          (T q (max (f.order 0) (f.order 2)) (min (f.order 0) (f.order 2))))
          (upperFace f.order b), ()) := fun b => Prod.ext (funext fun m => by
      have hlt := Fin.strictMono_succAbove (upperFace f.order b)
        (Fin.strictMono_succAbove m Fin.zero_lt_one)
      refine ((hδ q).upper b _ _).trans ?_
      simp only [faceSides, Flip.newLabels]
      split_ifs with hd
      · rcases Sym2.eq_iff.1 hd with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] at hlt ⊢
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      · rfl) rfl
    refine (congrArg (· ∈ _) ?_).mp h
    funext i
    by_cases ht' : f.pair true = i
    · subst ht'
      rw [update_self, hp]
    by_cases hf' : f.pair false = i
    · subst hf'
      rw [update_of_ne (Ne.symm ht'), update_self, hp]
    · rw [update_of_ne (Ne.symm ht'), update_of_ne (Ne.symm hf')]
      exact Prod.ext (funext fun m => congrFun₂ ((hδ q).keep i fun b => by
        cases b; exacts [hf', ht']).symm _ _) rfl

include hδ ht h₀ in
/-- **The rim and the halves of the slits keep their degrees at every stage.** -/
theorem degree_bound {k : ℕ} (hk : k ≤ (bookFlips w).length) (i : Fin (4 * (n + 1))) (m : Fin 3) :
    (∀ l, sidePair (bookTable w k i) m = s((Model.rimPair n l).1, (Model.rimPair n l).2) →
      δ k i (m.succAbove 1) (m.succAbove 0) =
        (rimDegree (rimOf fun y => δ 0 (number n y)) l)⁻¹) ∧
    ∀ l, sidePair (bookTable w k i) m = s(Vertex.leftEnd l, Vertex.rightEnd l) →
      δ k i (m.succAbove 1) (m.succAbove 0) =
        bif Model.side (fun i => anticlockwise (bookTable w k i)) i l then (d l)⁻¹ else 1 :=
  have h := (mem_freeColourings.1 (sideDegrees_mem hδ ht h₀ hk)).2.2
  ⟨fun l e => h.1 i m l e, fun l e => h.2 i m l e⟩

omit [Group G] in
/-- In the row before a letter the halves of a slit are those of the row. -/
theorem side_rowPlace {j : ℕ} (hj : j ≤ (bookWord w).length) (y : Index n) (l : Fin n) :
    Model.side (fun i => anticlockwise (bookTable w (letterStart n j) i)) (rowPlace w j y)
        (slotName w j l) = Model.side (rowStage n) (number n y) l := by
  rw [Model.side, Model.side, decide_eq_decide]
  refine exists_congr fun l' => ?_
  set π := Braid.strandPerm ((bookWord w).take j)
  rw [bookTable_rowPlace w hj, anticlockwise_renameTri, anticlockwise_rowTable,
    show Vertex.leftEnd (slotName w j l) = rename π⁻¹ (.leftEnd l) from rfl,
    show Vertex.rightEnd (slotName w j l) = rename π⁻¹ (.rightEnd l) from rfl]
  simp only [π, comp_apply, (Model.rename_injective _).eq_iff]

include hδ ht h₀ in
/-- **The degrees of the row before a letter on the rim and on the slits.** -/
theorem rowDegree_bound {j : ℕ} (hj : j ≤ (bookWord w).length) (y : Index n) (m : Fin 3) :
    (∀ l, sidePair (rowTable n (number n y)) m =
        s((Model.rimPair n l).1, (Model.rimPair n l).2) →
      rowDegree w δ j y (m.succAbove 1) (m.succAbove 0) =
        (rimDegree (rimOf fun y => δ 0 (number n y)) l)⁻¹) ∧
    ∀ l, sidePair (rowTable n (number n y)) m = s(Vertex.leftEnd l, Vertex.rightEnd l) →
      rowDegree w δ j y (m.succAbove 1) (m.succAbove 0) =
        bif Model.side (rowStage n) (number n y) l then (d (slotName w j l))⁻¹ else 1 := by
  have h := degree_bound hδ ht h₀ (letterStart_le hj) (rowPlace w j y) m
  refine ⟨fun l e => h.1 l ?_, fun l e => ?_⟩
  · rw [sidePair_rowPlace w hj, e, Sym2.map_mk, (rename_rimPair _ l).1, (rename_rimPair _ l).2]
  · rw [← side_rowPlace hj y l]
    exact h.2 _ (by rw [sidePair_rowPlace w hj, e, Sym2.map_mk]; rfl)

include hδ ht h₀ in
/-- A common side of two triangles of the row before a letter has one degree. -/
theorem rowDegree_side {j : ℕ} (hj : j ≤ (bookWord w).length) {y y' : Index n} {m m' : Fin 3}
    (e : sidePair (rowTable n (number n y)) m = sidePair (rowTable n (number n y')) m')
    (hne : ∀ l, sidePair (rowTable n (number n y)) m ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) :
    rowDegree w δ j y (m.succAbove 1) (m.succAbove 0) =
      rowDegree w δ j y' (m'.succAbove 1) (m'.succAbove 0) := by
  refine (mem_freeColourings.1 (sideDegrees_mem hδ ht h₀ (letterStart_le hj))).2.1 _ _ m m' ?_
    fun l el => hne (Braid.strandPerm ((bookWord w).take j) l) ?_
  · rw [sidePair_rowPlace w hj, sidePair_rowPlace w hj, e]
  · refine Sym2.map.injective
      (Model.rename_injective (Braid.strandPerm ((bookWord w).take j))⁻¹) ?_
    rw [← sidePair_rowPlace w hj, el, Sym2.map_mk]
    simp [rename]

include hδ ht h₀ in
/-- **The degrees before a letter are those of a row.** -/
theorem isEdgeDegree_rowDegree {j : ℕ} (hj : j ≤ (bookWord w).length) :
    IsEdgeDegree d (slotName w j) (rowDegree w δ j) := by
  have tr : ∀ y a b c, rowDegree w δ j y a c = rowDegree w δ j y a b * rowDegree w δ j y b c :=
    fun y => degree_trans hδ ht (letterStart_le hj) _
  have one : ∀ y a, rowDegree w δ j y a a = 1 := fun y a => right_eq_mul.1 (tr y a a a)
  have inv : ∀ y a b, rowDegree w δ j y b a = (rowDegree w δ j y a b)⁻¹ := fun y a b =>
    eq_inv_of_mul_eq_one_left (by rw [← tr, one])
  have pair : ∀ (a b : Fin 3), a < b → ∃ m : Fin 3, m.succAbove 0 = a ∧ m.succAbove 1 = b := by
    decide
  refine ⟨fun y => tr y 0 1 2, fun y y' a b a' b' ha hb hne => ?_, fun k => ?_, fun k => ?_⟩
  · have hh : ∀ {p q : Index n} {s t : Fin 3} {s' t' : Fin 3}, corner p s = corner q s' →
        corner p t = corner q t' → s < t → s' < t' := fun {p q s t s' t'} e₁ e₂ h => by
      have := strictMono_cornerHeight p h
      rw [comp_apply, comp_apply, e₁, e₂] at this
      exact (strictMono_cornerHeight q).lt_iff_lt.1 this
    have key : ∀ s t s' t', s < t → corner y s = corner y' s' → corner y t = corner y' t' →
        (∀ l, s(corner y s, corner y t) ≠ s(Vertex.leftEnd l, Vertex.rightEnd l)) →
        rowDegree w δ j y t s = rowDegree w δ j y' t' s' := fun s t s' t' h e₁ e₂ hn => by
      obtain ⟨m, rfl, rfl⟩ := pair s t h
      obtain ⟨m', rfl, rfl⟩ := pair s' t' (hh e₁ e₂ h)
      exact rowDegree_side hδ ht h₀ hj (congrArg₂ (fun u v => s(u, v)) e₁ e₂) hn
    rcases lt_trichotomy a b with h | h | h
    · rw [inv y b a, inv y' b' a', key a b a' b' h ha hb hne]
    · subst h
      obtain rfl : a' = b' := (strictMono_cornerHeight y').injective
        (congrArg cornerHeight (ha.symm.trans hb))
      rw [one, one]
    · exact key b a b' a' h hb ha fun l e => hne l (Sym2.eq_swap.trans e)
  · have h := (rowDegree_bound hδ ht h₀ hj (.inl (k, false)) 0).2 k (by
      show s(corner _ _, corner _ _) = _
      simp [corner_slot, Fin.succAbove])
    rw [inv _ 2 1]
    simpa [Fin.succAbove, Model.side, rowStage, row, Fin.exists_fin_succ] using h
  · have h := (rowDegree_bound hδ ht h₀ hj (.inl (k, true)) 2).2 k (by
      show s(corner _ _, corner _ _) = _
      simp [corner_slot, Fin.succAbove])
    rw [inv _ 1 0]
    exact inv_eq_iff_eq_inv.2 (by
      simpa [Fin.succAbove, Model.side, rowStage, row, Fin.exists_fin_succ] using h)

include hδ in
/-- **Before the first letter the degrees are those of the first stage.** -/
theorem rowDegree_zero : rowDegree w δ 0 = fun y => δ 0 (number n y) := by
  have := BookPage.walks_back (D := δ) (staticWalks n) 0 fun m f hm => by
    obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
    have hk : m < (bookFlips w).length := by
      rw [bookFlips, List.length_append]
      exact Nat.lt_add_right _ hm'
    refine ⟨T ⟨m, hk⟩, ?_⟩
    have := hδ ⟨m, hk⟩
    rw [show (bookFlips w)[(⟨m, hk⟩ : Fin _).val] = (staticFlips n)[m] from
      List.getElem_append_left hm'] at this
    rw [Nat.zero_add]
    exact this
  funext y a b
  rw [Nat.zero_add] at this
  exact congrFun (congrFun (congrFun this (rowPlace w 0 y)) a) b

/-! ### A letter -/

section Letter

variable {j : ℕ} (hj : j < (bookWord w).length)

/-- The degrees in the window of a letter after some of its flips. -/
def windowDegrees (m : Fin 10) (i : Fin 10) (a b : Fin 3) : G :=
  δ (letterStart n j + m)
    ((wordIndex ((bookWord w).take j)).symm (Stages.place (bookWord w)[j].1 i)) a b

include hδ in
/-- The flips of a letter in its window. -/
theorem isFlipDegree_windowDegrees (m : Fin 9) :
    IsFlipDegree ((windowFlips (bookWord w)[j].2)[m.val]'(by rw [length_windowFlips]; exact m.isLt))
      (windowDegrees (δ := δ) hj m.castSucc) (windowDegrees (δ := δ) hj m.succ)
      (T ⟨letterStart n j + m, Presentation.letterFlip_lt hj m⟩) := by
  have h := hδ ⟨letterStart n j + m, Presentation.letterFlip_lt hj m⟩
  simp only [getElem_bookFlips hj m.isLt, letterFlips, List.getElem_map] at h
  exact (h.comap (Equiv.injective _)).comap (Stages.place _).injective

omit [Group G] in
/-- After a letter its window is that of the next row in the new places. -/
theorem rowDegree_succ_window (i : Fin 10) :
    rowDegree w δ (j + 1) (windowIndex (bookWord w)[j].1 i) =
      windowDegrees (δ := δ) hj 9 (turnPlace (!(bookWord w)[j].2) i) := by
  funext a b
  rw [rowDegree, windowDegrees, rowPlace, Equiv.trans_apply, ← Stages.place_apply,
    List.take_succ_eq_append_getElem hj, wordIndex_append, wordIndex, wordIndex, one_mul,
    ← closeIndex_symm_place]
  rfl

include hδ hj in
/-- Outside its window a letter keeps the degrees. -/
theorem rowDegree_succ_of_notMem {y : Index n}
    (hy : ∀ i, windowIndex (bookWord w)[j].1 i ≠ y) :
    rowDegree w δ (j + 1) y = rowDegree w δ j y := by
  have hy' : ∀ i, Stages.place (bookWord w)[j].1 i ≠ number n y := fun i e =>
    hy i ((number n).injective e)
  have key : ∀ m (hm : m ≤ 9), δ (letterStart n j + m) (rowPlace w j y) = rowDegree w δ j y := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih (Nat.le_of_succ_le hm)]
      refine (hδ ⟨_, Presentation.letterFlip_lt hj ⟨m, hm⟩⟩).keep _ fun b e => ?_
      simp only [getElem_bookFlips hj hm, letterFlips, List.getElem_map, Flip.map, rowPlace,
        Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq] at e
      exact hy' _ e
  rw [← key 9 le_rfl]
  funext a b
  rw [rowDegree, rowPlace, Equiv.trans_apply, List.take_succ_eq_append_getElem hj,
    wordIndex_append, wordIndex, wordIndex, one_mul]
  show δ _ ((wordIndex _).symm ((closeIndex _).symm _)) a b = _
  rw [closeIndex_symm_of_notMem _ hy']
  rfl

omit [Group G] in
include hj in
/-- The names after a letter are those before it exchanged. -/
theorem slotName_succ : slotName w (j + 1) = slotName w j ∘ adjSwap n (bookWord w)[j].1 := by
  funext m
  simp only [slotName, Function.comp_apply, List.take_succ_eq_append_getElem hj,
    Braid.strandPerm_append, Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul, mul_inv_rev,
    Equiv.Perm.mul_apply]
  rw [adjSwap, Equiv.swap_inv]

include hδ ht h₀ hj in
/-- **Neighbouring rows differ by the crossing of the letter.** -/
theorem legs_rowDegree_succ :
    BookPage.legs (rowOf (slotName w (j + 1)) (rowDegree w δ (j + 1))).blocks =
      crossRow d (bookWord w)[j].1.val (!(bookWord w)[j].2)
        (BookPage.legs (rowOf (slotName w j) (rowDegree w δ j)).blocks) := by
  have e₀ := isEdgeDegree_rowDegree hδ ht h₀ hj.le
  have e₁ := isEdgeDegree_rowDegree hδ ht h₀ (Nat.succ_le_of_lt hj)
  cases hb : (bookWord w)[j].2 with
  | false =>
    have hl : IsLetterDegree (windowDegrees (δ := δ) hj)
        fun m => T ⟨letterStart n j + m, Presentation.letterFlip_lt hj m⟩ :=
      IsLetterDegree.of_flips fun m => by
        have h := isFlipDegree_windowDegrees hδ hj m
        simp only [hb, windowFlips, List.getElem_ofFn] at h
        exact h
    obtain ⟨-, hR⟩ := e₀.rowOf_cross _ (slotName_succ hj)
      (fun y hy => rowDegree_succ_of_notMem hδ hj hy) fun i p l hpl => by
        rw [rowDegree_succ_window hj, hb]
        refine (hl.windowDegree_last (e₀.isWindow _)
          (fun i p l hpl => e₀.windowIndex_eq _ i p l hpl) _ p l hpl).trans ?_
        rw [show turnPlace false (turnPlace (!false) i) = i from
          Equiv.apply_symm_apply (turnPlace false) i]
    rw [hR]
    exact BookPage.legs_crossBlocks _ _ _ _
  | true =>
    have hh : IsLetterDegree (fun m i => windowDegrees (δ := δ) hj m.rev (turnPlace false i))
        fun m => T ⟨letterStart n j + m.rev, Presentation.letterFlip_lt hj m.rev⟩ :=
      IsLetterDegree.of_flips fun m => by
        have h := isFlipDegree_windowDegrees hδ hj m.rev
        simp only [hb, windowFlips, List.getElem_ofFn, Fin.eta, Fin.rev_rev] at h
        rw [Fin.rev_castSucc, Fin.rev_succ]
        exact ((h.comap (turnPlace false).injective).of_back :)
    have hlab : slotName w j = slotName w (j + 1) ∘ adjSwap n (bookWord w)[j].1 := by
      rw [slotName_succ hj]
      funext m
      simp [adjSwap]
    obtain ⟨-, hR⟩ := e₁.rowOf_cross _ hlab
      (fun y hy => (rowDegree_succ_of_notMem hδ hj hy).symm) fun i p l hpl => by
        obtain ⟨i, rfl⟩ := (turnPlace false).surjective i
        refine hh.windowDegree_last (e₁.isWindow _) (fun i p l hpl => ?_) i p l hpl
        rw [← e₁.windowIndex_eq _ i p l hpl, rowDegree_succ_window hj, hb]
        rfl
    rw [hR]
    exact ((congrArg (crossRow d _ false) (BookPage.legs_crossBlocks _ _ _ _)).trans
      (BookPage.crossRow_crossRow_not d _ true _)).symm

end Letter

/-! ### The slits -/

variable {I : Type*} {deg : I → G} (σ : Fin n × Bool → I)
  (h₁ : ∀ c, deg (σ (c, false)) = 1) (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹)

include hδ ht h₀ in
/-- The slits of a row are those of the strands at its legs. -/
theorem rowSlots_rowDegree {j : ℕ} (hj : j ≤ (bookWord w).length) :
    rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ) =
      (BookPage.legs (rowOf (slotName w j) (rowDegree w δ j)).blocks).map (strandSlot σ) := by
  have tr := degree_trans hδ ht (letterStart_le hj)
  simp only [rowSlots, BookPage.legs, rowOf, List.map_ofFn]
  refine congrArg _ (funext fun l => Prod.ext ?_ rfl)
  show rowDegree w δ j (.inl (l, false)) 2 0 =
    (blockOf (slotName w j) (rowDegree w δ j) l).leg⁻¹
  rw [← (isEdgeDegree_rowDegree hδ ht h₀ hj).slot_leg l]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [rowDegree, rowDegree, ← tr]
  exact right_eq_mul.1 (tr _ 2 2 2)

include hδ ht h₀ h₁ h₂ in
/-- **The slits of a row are those after the letters before it.** -/
theorem wordLetters_rowDegree : ∀ {j : ℕ}, j ≤ (bookWord w).length →
    StateSum.wordLetters deg ((bookWord w).take j)
        (rowSlots (fun y => δ 0 (number n y)) (slitPair id σ)) =
      rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ)
  | 0, _ => by
    rw [rowDegree_zero hδ, show slotName w 0 = id by funext m; simp [slotName]]
    rfl
  | j + 1, hj => by
    rw [List.take_succ_eq_append_getElem hj, wordLetters_concat,
      wordLetters_rowDegree (Nat.le_of_succ_le hj), rowSlots_rowDegree hδ ht h₀ σ hj,
      rowSlots_rowDegree hδ ht h₀ σ (Nat.le_of_succ_le hj),
      legs_rowDegree_succ hδ ht h₀ (Nat.lt_of_succ_le hj), map_strandSlot_crossRow h₁ h₂,
      Bool.not_not]

end FieldTheoryResults.BookStages

end
