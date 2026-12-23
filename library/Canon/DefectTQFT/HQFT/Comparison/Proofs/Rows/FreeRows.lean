/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FlipRows
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.Rest
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.RowColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookLetterRow

/-!
# The flips of a book on the labels of rows

For degrees that follow the flips from those of a row, and labels of these degrees on the rim and
on the slits, the free colourings of the stage before a letter are the colours of the labels of
rows with the slits after the letters before it.  The flips of a letter carry the vectors of these
rows by the operator of the letter, and the flips of the whole book sum, after the excursions at
rest, to the runs of the letters.

## Main definitions

* `FieldTheoryResults.BookStages.freeRows`, `FieldTheoryResults.BookStages.letterSteps`: the colourings of the rows
  and the steps of a letter.

## Main results

* `FieldTheoryResults.BookStages.readLabels_freeRows`, `FieldTheoryResults.BookStages.rowColouring_mem_freeRows`:
  colourings are the colours of labels of rows.
* `FieldTheoryResults.BookStages.rowVector_letterSteps`: a letter on rows.
* `FieldTheoryResults.BookStages.sum_stepSum_bookFlips`: the flips of the book as runs of letters.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rename rimPair)
open DefectTQFT.BookPage (corner corner_slot corner_gap corner_end IsEdgeDegree rimOf)
open TetraSystem
open FieldTheoryResults.SurgeryHQFT (isRowLabels_iff rowColouring_rim rowColouring_slit
  rowColouring_sidesShared deg_rowColouring)

universe w' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.BookStages

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {G : Type w'}
  (δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G) {I I₀ : Type*} (col : G → Finset I)
  (st : I → I → I → Finset I₀) (lab : Fin 6 ⊕ (Fin n × Bool) → I)

/-- **The colourings of the row before a letter**: the free colourings of its stage in the places
of the row. -/
def freeRows (j : ℕ) : Finset (Index n → (Fin 3 → I) × I₀) :=
  (freeColourings w δ col st lab (letterStart n j)).map
    ((rowPlace w j).arrowCongr (Equiv.refl _)).symm.toEmbedding

variable {K : Type*} [Field K] (gp gn : TetWeights K I I₀) (dim : I → K)

/-- **The steps of the nine flips of a letter** between colourings of rows. -/
def letterSteps (j : ℕ) (σ σ' : Index n → (Fin 3 → I) × I₀) : K :=
  stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) (letterStart n j) 9
    (σ ∘ (rowPlace w j).symm) (σ' ∘ (rowPlace w (j + 1)).symm)

variable {w δ col st lab}

theorem mem_freeRows {j : ℕ} {τ : Index n → (Fin 3 → I) × I₀} :
    τ ∈ freeRows w δ col st lab j ↔
      τ ∘ (rowPlace w j).symm ∈ freeColourings w δ col st lab (letterStart n j) :=
  Finset.mem_map_equiv

/-- A sum along a letter over the colourings of the row after it. -/
theorem sum_letterSteps_smul {Q : Type*} [AddCommMonoid Q] [Module K Q] (j : ℕ)
    (σ : Index n → (Fin 3 → I) × I₀) (F : (Index n → (Fin 3 → I) × I₀) → Q) :
    ∑ τ ∈ freeRows w δ col st lab (j + 1), letterSteps w δ col st lab gp gn dim j σ τ • F τ =
      ∑ y ∈ freeColourings w δ col st lab (letterStart n j + 9),
        stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) (letterStart n j) 9
          (σ ∘ (rowPlace w j).symm) y • F (y ∘ rowPlace w (j + 1)) := by
  rw [freeRows, Finset.sum_map,
    show letterStart n (j + 1) = letterStart n j + 9 by simp only [letterStart]; omega]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (((rowPlace w (j + 1)).arrowCongr (Equiv.refl _)).symm y :
      Index n → (Fin 3 → I) × I₀) = y ∘ rowPlace w (j + 1) := by
    funext i
    simp [Equiv.arrowCongr]
  rw [Equiv.coe_toEmbedding, e]
  simp [letterSteps, comp_assoc]

section Rows

variable [Group G] [DecidableEq G] [Fintype I] {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G}
  (hδ : IsFlipDegrees w δ T) (ht : ∀ i a b c, δ 0 i a c = δ 0 i a b * δ 0 i b c) {d : Fin n → G}
  (h₀ : IsEdgeDegree d id fun y => δ 0 (number n y)) {deg : I → G}
  (hcol : ∀ g, col g = Finset.univ.filter fun i => deg i = g) {β : Fin 6 → I}
  (hβ : ∀ p, deg (β p) = (rimDegree (rimOf fun y => δ 0 (number n y)) p)⁻¹)
  {σ : Fin n × Bool → I} (h₁ : ∀ c, deg (σ (c, false)) = 1)
  (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹) {j : ℕ} (hj : j ≤ (bookWord w).length)

include hcol hj in
omit [Group G] in
/-- **Colourings of a row are the colours of labels of rows.** -/
theorem readLabels_freeRows {τ : Index n → (Fin 3 → I) × I₀}
    (hτ : τ ∈ freeRows w δ col st (Sum.elim β σ) j) :
    rowColouring (rowRim β) (slitPair (slotName w j) σ) (readLabels τ) = τ ∧
      IsRowLabels deg st (rowRim β) (rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ))
        (readLabels τ) := by
  obtain ⟨hs, hsh, hb⟩ := mem_freeColourings.1 (mem_freeRows.1 hτ)
  have hs' : ∀ y, (∀ m : Fin 3, deg ((τ y).1 m) =
      rowDegree w δ j y (m.succAbove 1) (m.succAbove 0)) ∧
      (τ y).2 ∈ st ((τ y).1 0) ((τ y).1 1) ((τ y).1 2) := fun y => by
    have := hs (rowPlace w j y)
    simp only [comp_apply, Equiv.symm_apply_apply, hcol, Finset.mem_filter, Finset.mem_univ,
      true_and] at this
    exact this
  have hsh' : SidesShared (fun y => rowTable n (number n y)) τ := by
    have := hsh.rename (Braid.strandPerm ((bookWord w).take j)) (rowPlace w j)
      (T' := fun y => rowTable n (number n y)) fun y => by
        rw [bookTable_rowPlace w hj]
        simp only [renameTri, ← comp_assoc, ← rename_mul, mul_inv_cancel, rename_one, id_comp]
    simpa [comp_assoc] using this
  have hrim : ∀ (y : Index n) (m : Fin 3) (l : Fin 6),
      sidePair (rowTable n (number n y)) m = s((rimPair n l).1, (rimPair n l).2) →
      (τ y).1 m = β l := fun y m l e => by
    have := hb.1 (rowPlace w j y) m l
      (by rw [sidePair_rowPlace w hj, e, Sym2.map_mk, (rename_rimPair _ l).1,
        (rename_rimPair _ l).2])
    simpa using this
  have hslit : ∀ (i : Fin n) (b : Bool),
      (τ (.inl (i, b))).1 (if b then 2 else 0) = σ (slotName w j i, b) := fun i b => by
    have := hb.2 (rowPlace w j (.inl (i, b))) (if b then 2 else 0) (slotName w j i)
      (by
        rw [sidePair_rowPlace w hj, show sidePair (rowTable n (number n (Sum.inl (i, b))))
          (if b then (2 : Fin 3) else 0) = s(Vertex.leftEnd i, Vertex.rightEnd i) by
            show s(corner _ _, corner _ _) = _
            cases b <;> simp [corner_slot, Fin.succAbove], Sym2.map_mk]
        rfl)
    rw [side_rowPlace hj] at this
    simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] at this
    rw [this]
    cases b <;> simp [Model.side, rowStage, row, Fin.exists_fin_succ]
  have hrc : rowColouring (rowRim β) (slitPair (slotName w j) σ) (readLabels τ) = τ := by
    refine rowColouring_readLabels hsh' ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      fun i => ⟨hslit i true, hslit i false⟩
    · exact hrim _ 0 0 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_gap, Fin.succAbove, rimPair, Model.rimEdges, gapLeft])
    · exact hrim _ 0 1 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
    · exact hrim _ 2 2 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
    · exact hrim _ 0 5 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
    · exact hrim _ 2 4 (by
        show s(corner _ _, corner _ _) = _
        simp [corner_end, Fin.succAbove, rimPair, Model.rimEdges])
  refine ⟨hrc, (isRowLabels_iff deg st _ _ _ _).2 ⟨fun y => by rw [hrc]; exact (hs' y).2,
    fun i => ?_, ?_⟩⟩
  · rw [show ((readLabels τ).slot i).cut = (τ (.inl (i, false))).1 1 by simp [readLabels]]
    exact (hs' _).1 1
  · have := congrFun (congrArg Prod.fst (congrFun hrc (.inr (.inl (Fin.last n, false))))) 2
    simp only [rowColouring, gapColours, Matrix.cons_val, cond_false, Fin.val_last] at this
    rw [this]
    exact hrim _ 2 3 (by
      show s(corner _ _, corner _ _) = _
      simp [corner_gap, Fin.succAbove, rimPair, Model.rimEdges, gapRight])

variable (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)

include hδ ht h₀ hcol hβ h₁ h₂ hdeg hj in
/-- **Colours of labels of rows are colourings of the row.** -/
theorem rowColouring_mem_freeRows {z : RowLabels I I₀}
    (hz : IsRowLabels deg st (rowRim β) (rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ))
      z) :
    rowColouring (rowRim β) (slitPair (slotName w j) σ) z ∈
      freeRows w δ col st (Sum.elim β σ) j := by
  set c := rowColouring (rowRim β) (slitPair (slotName w j) σ) z
  obtain ⟨hs, -, hd⟩ := (isRowLabels_iff deg st _ _ _ z).1 hz
  have hb := rowDegree_bound hδ ht h₀ hj
  have hslit : ∀ (i : Fin n) (b : Bool), sidePair (rowTable n (number n (Sum.inl (i, b))))
      (if b then (2 : Fin 3) else 0) = s(Vertex.leftEnd i, Vertex.rightEnd i) := fun i b => by
    show s(corner _ _, corner _ _) = _
    cases b <;> simp [corner_slot, Fin.succAbove]
  have hdg := deg_rowColouring hdeg (isEdgeDegree_rowDegree hδ ht h₀ hj)
    (fun y => degree_trans hδ ht (letterStart_le hj) _) β (slitPair (slotName w j) σ) z hz
    (fun y m p e => by rw [(hb y m).1 p e, hβ])
    (fun i => by
      have := (hb (.inl (i, true)) 2).2 i (hslit i true)
      simp [Model.side, rowStage, row, Fin.exists_fin_succ, Fin.succAbove] at this
      simp [slitPair, h₂, this])
    (fun i => by
      have := (hb (.inl (i, false)) 0).2 i (hslit i false)
      simp [Model.side, rowStage, row, Fin.exists_fin_succ, Fin.succAbove] at this
      simp [slitPair, h₁, this])
  set π := Braid.strandPerm ((bookWord w).take j)
  refine mem_freeRows.2
      (mem_freeColourings.2 ⟨fun i => ?_, ?_, fun i m l e => ?_, fun i m l e => ?_⟩)
  · obtain ⟨y, rfl⟩ := (rowPlace w j).surjective i
    simp only [comp_apply, Equiv.symm_apply_apply, hcol, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun m => hdg y m, hs y⟩
  · refine (rowColouring_sidesShared β _ z hd : SidesShared (fun y => rowTable n (number n y))
      c).rename π⁻¹ (rowPlace w j).symm (T' := bookTable w (letterStart n j)) fun i => ?_
    conv_lhs => rw [← (rowPlace w j).apply_symm_apply i]
    exact bookTable_rowPlace w hj _
  · obtain ⟨y, rfl⟩ := (rowPlace w j).surjective i
    rw [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    refine rowColouring_rim _ β z hd y m l (Sym2.map.injective (Model.rename_injective π⁻¹) ?_)
    rw [← sidePair_rowPlace w hj, e, Sym2.map_mk, (rename_rimPair _ l).1, (rename_rimPair _ l).2]
  · obtain ⟨y, rfl⟩ := (rowPlace w j).surjective i
    obtain ⟨l, rfl⟩ : ∃ l', slotName w j l' = l := ⟨π l, by simp [slotName, π]⟩
    rw [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, side_rowPlace hj]
    refine rowColouring_slit (slotName w j) σ _ z y m l
      (Sym2.map.injective (Model.rename_injective π⁻¹) ?_)
    rw [← sidePair_rowPlace w hj, e, Sym2.map_mk]
    rfl

end Rows

section Letters

variable [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G} (hδ : IsFlipDegrees w δ T)
  (ht : ∀ i a b c, δ 0 i a c = δ 0 i a b * δ 0 i b c) {d : Fin n → G}
  (h₀ : IsEdgeDegree d id fun y => δ 0 (number n y)) {deg : I → G}
  (hcol : ∀ g, col g = Finset.univ.filter fun i => deg i = g) {β : Fin 6 → I}
  {σ : Fin n × Bool → I} (h₁ : ∀ c, deg (σ (c, false)) = 1)
  (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹)
  {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {γ : Grading G C}
  {S S' : I → C} (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : Graded.IsLabelFamily k γ deg S)
  {N : G → ℕ} {R : ∀ g, Fin (N g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b)}
  (hst : IsStateBases S B B' tr st)
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {H : G → Prop} (hc : HQFTRows.CornerCompleteOn (tr := tr) S S' D B B' col H)
  (hH : ∀ q a b, H (T q a b))

include hδ ht h₀ hcol h₁ h₂ hst hzero hcyc hsep hc hH in
/-- **A letter on rows**: its steps are the operator of the letter on the vectors of the rows. -/
theorem rowVector_letterSteps {j : ℕ} (hj : j < (bookWord w).length)
    {x : Index n → (Fin 3 → I) × I₀} (hx : x ∈ freeRows w δ col st (Sum.elim β σ) j) :
    rowVector S S' D B B' hR hS.mem (rowRim β)
          (wordLetters deg ((bookWord w).take j)
            (rowSlots (fun y => δ 0 (number n y)) (slitPair id σ))) (readLabels x) ≫
        letterMap deg hR D hS.mem ((bookWord w)[j].1 : ℕ) (bookWord w)[j].2
            (wordLetters deg ((bookWord w).take j)
              (rowSlots (fun y => δ 0 (number n y)) (slitPair id σ))) _ ▷
          (S' (β 2) ⊗ S' (β 1)) =
      ∑ y ∈ freeRows w δ col st (Sum.elim β σ) (j + 1),
        letterSteps w δ col st (Sum.elim β σ) (categoryLabelModel tr S B B' hB).gp
            (categoryLabelModel tr S B B' hB).gn (fun i => tr (S i) (𝟙 (S i))) j x y •
          rowVector S S' D B B' hR hS.mem (rowRim β)
            (letterRow deg ((bookWord w)[j].1 : ℕ) (bookWord w)[j].2
              (wordLetters deg ((bookWord w).take j)
                (rowSlots (fun y => δ 0 (number n y)) (slitPair id σ)))) (readLabels y) := by
  obtain ⟨hrc, hlab⟩ := readLabels_freeRows hcol hj.le hx
  have hw := wordLetters_rowDegree hδ ht h₀ σ h₁ h₂ hj.le
  have hsucc : letterRow deg (bookWord w)[j].1.val (bookWord w)[j].2
      (rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ)) =
      rowSlots (rowDegree w δ (j + 1)) (slitPair (slotName w (j + 1)) σ) := by
    have := wordLetters_rowDegree hδ ht h₀ σ h₁ h₂ (Nat.succ_le_of_lt hj)
    rw [List.take_succ_eq_append_getElem hj, wordLetters_concat, hw] at this
    exact this
  rw [hw]
  have hs := fun τ (hτ : τ ∈ freeRows w δ col st (Sum.elim β σ) (j + 1)) =>
    readLabels_freeRows hcol (Nat.succ_le_of_lt hj) hτ
  rw [← hsucc] at hs
  set a := (bookWord w)[j].1
  set ts := rowSlots (rowDegree w δ j) (slitPair (slotName w j) σ) with hts'
  have hlen : ts.length = n := List.length_ofFn
  obtain ⟨t₁, t₂, rest, hts, e₁, e₂⟩ : ∃ t₁ t₂ rest, ts.drop a = t₁ :: t₂ :: rest ∧
      t₁.2 = slitPair (slotName w j) σ ⟨a, by omega⟩ ∧
      t₂.2 = slitPair (slotName w j) σ ⟨a + 1, by omega⟩ := by
    refine ⟨_, _, _, (List.drop_eq_getElem_cons (by omega)).trans
      (congrArg _ (List.drop_eq_getElem_cons (by omega))), ?_, ?_⟩ <;>
      simp [hts', rowSlots]
  have hfree := mem_freeRows.1 hx
  cases hb : (bookWord w)[j].2
  · rw [hb] at hs
    refine rowVector_letterMap_false D hS hR B B' st hst (rowRim β) _ _ _ _ x _ _ hcyc hsep
      (by omega) (by omega) hts hlen e₁ e₂ hlab hs rfl fun Y f F hF => ?_
    rw [sum_letterSteps_smul]
    refine HQFTRows.sum_letterSteps_false hδ col st (Sum.elim β σ) D hcyc hB hsep hc hH hzero hj
      hfree _ _ _ (Linear.rightComp k _ f) F hb (fun i => ?_) fun p _ => hF p
    conv_lhs => rw [← hrc]
    exact rowColouring_windowIndex_start _ _ _ _ _ _ i
  · rw [hb] at hs
    refine rowVector_letterMap_true D hS hR B B' st hst (rowRim β) _ _ _ _ x _ _ hcyc hsep
      (by omega) (by omega) hts hlen e₁ e₂ hlab hs rfl fun Y f F hF => ?_
    rw [sum_letterSteps_smul]
    refine HQFTRows.sum_letterSteps_true hδ col st (Sum.elim β σ) D hcyc hB hsep hc hH hzero hj
      hfree _ _ _ (Linear.rightComp k _ f) F hb (fun i => ?_) fun p _ => hF p
    conv_lhs => rw [← hrc]
    exact rowColouring_windowIndex_end _ _ _ _ _ _ i

end Letters

/-- **The flips of a book as runs of letters**, when the excursions at rest give back every
function. -/
theorem sum_stepSum_bookFlips [Group G] {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G}
    (hδ : IsFlipDegrees w δ T) (hdim : ∀ i, dim i ≠ 0)
    (hu : ∀ W ∈ staticWalks n, ∀ f ∈ W, ∀ a : Fin (bookFlips w).length,
      HQFTRows.IsUndoneAt f gp gn col st dim (T a))
    {x : Index n → (Fin 3 → I) × I₀} (hx : x ∈ freeRows w δ col st lab 0)
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) :
    ∑ y ∈ freeColourings w δ col st lab (bookFlips w).length,
        stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) 0 (bookFlips w).length
          (x ∘ (number n).symm) y * Φ y =
      ∑ τ ∈ freeRows w δ col st lab (bookWord w).length,
        stepSum (freeRows w δ col st lab) (letterSteps w δ col st lab gp gn dim) 0
          (bookWord w).length x τ * Φ (τ ∘ (rowPlace w (bookWord w).length).symm) := by
  classical
  set Bk := freeColourings w δ col st lab
  set step := freeStep w gp gn dim
  have hflips : (bookFlips w).length = (staticFlips n).length + 9 * (bookWord w).length :=
    (letterStart_length (w := w)).symm
  have hrest : Bk (staticFlips n).length = Bk 0 := by
    refine freeColourings_congr ?_ ?_
    · rw [bookTable, bookTable, List.take_zero, after_nil, bookFlips, List.take_left',
        (runs_staticFlips n).2]
      rfl
    · funext i a b
      obtain ⟨y, rfl⟩ := (number n).surjective i
      exact congrFun (congrFun (congrFun (rowDegree_zero hδ) y) a) b
  have e₀ : rowPlace w 0 = number n := by
    rw [rowPlace, List.take_zero]
    exact Equiv.ext fun _ => rfl
  have hx' : x ∘ (number n).symm ∈ Bk 0 := by
    rw [← hrest]
    have h := mem_freeRows.1 hx
    rwa [e₀, show letterStart n 0 = (staticFlips n).length by
      rw [letterStart, Nat.mul_zero, Nat.add_zero]] at h
  rw [hflips]
  have hsplit : ∀ y ∈ Bk ((staticFlips n).length + 9 * (bookWord w).length),
      stepSum Bk step 0 ((staticFlips n).length + 9 * (bookWord w).length) (x ∘ (number n).symm) y *
        Φ y = ∑ z ∈ Bk (staticFlips n).length,
          stepSum Bk step 0 (staticFlips n).length (x ∘ (number n).symm) z *
            (stepSum Bk step (staticFlips n).length (9 * (bookWord w).length) z y * Φ y) :=
    fun y hy => by
      rw [StateSum.stepSum_add Bk step 0 (staticFlips n).length _ (by simpa using hy),
        Finset.sum_mul, Nat.zero_add]
      exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [HQFTRows.sum_stepSum_staticFlips hδ gp gn col st dim lab hdim hu hx' fun z =>
    ∑ y ∈ Bk ((staticFlips n).length + 9 * (bookWord w).length),
      stepSum Bk step (staticFlips n).length (9 * (bookWord w).length) z y * Φ y]
  let ej : ℕ → (Index n → (Fin 3 → I) × I₀) ≃ (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :=
    fun j => (rowPlace w j).arrowCongr (Equiv.refl _)
  refine Eq.trans ?_ (Finset.sum_map _ (ej (bookWord w).length).symm.toEmbedding _).symm
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [StateSum.stepSum_mul Bk step (staticFlips n).length 9 _ hy]
  have ex : x ∘ (number n).symm = ej 0 x := funext fun i => by
    simp [ej, e₀, Equiv.arrowCongr]
  conv_lhs => rw [ex, ← (ej (bookWord w).length).apply_symm_apply y]
  have := StateSum.stepSum_map (fun j => Bk ((staticFlips n).length + 9 * j))
    (fun j => stepSum Bk step ((staticFlips n).length + 9 * j) 9) ej 0 (bookWord w).length x
    ((ej (bookWord w).length).symm y)
  rw [Nat.zero_add] at this
  rw [← this]
  refine congrArg₂ (· * ·) (StateSum.stepSum_congr _ _ (fun q _ _ => rfl)
    (fun q _ _ a b => rfl) _ _) ?_
  rw [Equiv.apply_symm_apply]
  exact congrArg Φ (funext fun i => by simp [ej, Equiv.arrowCongr])

end FieldTheoryResults.BookStages

end
