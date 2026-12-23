import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeTriples
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardPoints

/-!
# The rows of the member at one

The member of the exchange at `1` gives three rows, the middle one its handle over the second cut,
with the columns of the handle, the row over the upper strip of the last time and the row after it
cut in three, and the row before it cut at the first cut.  The row before the handle is in the
component of an idle row beside the first letter, and the factor beside the handle in that of an
idle square.

## Main definitions

* `CobordismGeneral.Exchange.standardRows`: the three rows of the member at `1`.
* `CobordismGeneral.Exchange.standardSplitAfter`, `standardSplitBefore`: their parts.

## Main results

* `CobordismGeneral.Exchange.standardSplitBefore_fst_idle`, `standardRows_snd_idle`
* `CobordismGeneral.Exchange.π₀_mk_highest_row`: the word of the highest row.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)

noncomputable section

namespace CobordismGeneral.Exchange

/-- From below to above in one letter. -/
theorem isAlternating_false_true : IsAlternating false true 1 := by simp [IsAlternating]

/-- From above to below in one letter. -/
theorem isAlternating_true_false : IsAlternating true false 1 := by simp [IsAlternating]

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  {hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0} {Z : Local.Diagram (j + 3)}
  {yv : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z}
  {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z))}
  (T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv))

variable (hZ) in
/-- The word system of word points of the exchange. -/
abbrev exchangeWords := T.wordSystem (isTripleSegal_diagramTriple hZ)

omit T in
/-- The objects at all vertices of the first direction. -/
theorem object_exchangeAbove_id (i : Fin 4) :
    (exchangeObjects hc B₀).object yv (exchangeAbove i) =
      ![exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false, exchangeMark hc B₀ yv true,
        exchangeMark hc B₀ yv false] i := by
  fin_cases i <;> rfl

omit T in
/-- The objects at the vertices of the cut before the handle. -/
theorem object_exchangeAbove_before (i : Fin 3) :
    (exchangeObjects hc B₀).object yv
        (exchangeAbove ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i : ℕ)) =
      ![exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false,
        exchangeMark hc B₀ yv false] i := by
  fin_cases i <;> rfl

variable (hB) in
/-- **The three rows of the member at `1`**, the middle one the handle over the second cut. -/
def standardRows :
    RawRows ((exchangeWords hZ T).pair (isAlternating_true_false.add isAlternating_false_true rfl)
      isAlternating_true_false (rfl : 2 + 1 = 3)) where
  member := Sheet.point yv (isPiece_member_whole hB (Or.inl rfl) (ε := 1) (hε := abs_one_le))
    PUnit.unit fun i ↦ by fin_cases i <;> rfl
  handle := Sheet.point yv (isPiece_member_middle_left hB abs_one_le).1
    PUnit.unit fun i ↦ by fin_cases i <;> rfl
  middle := by
    have h₀ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    have h₁ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).1
    refine (Sheet.faceAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans ?_
    refine Eq.trans ?_ (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).symm
    exact Sheet.point_congr yv _ _ _ _ (by ext i; fin_cases i <;> rfl) (by decide) rfl _
  regular i hi := by
    have h₀ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    set g := between i.castSucc i.succ (Fin.castSucc_le_succ i) with hg
    have h₁ := h₀.of_comp (𝟙 _) g (𝟙 _) (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _)
    have h₂ := h₁.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
      (Category.id_comp _) (Category.comp_id _)
    have h₃ := h₂.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (Category.id_comp _)
      (Category.id_comp _) rfl
    refine ⟨Sheet.point yv h₂ PUnit.unit fun i ↦ by fin_cases i <;> rfl, ?_⟩
    rw [Sheet.rowAt_point yv h₂ _ _ _ h₃, Sheet.faceAt_point yv h₀ _ _ _
      (h₁.of_comp (𝟙 _) (𝟙 _) (𝟙 _) (Category.id_comp _)
        ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)),
      Sheet.point_congr yv _ _ _ h₁ rfl (Category.comp_id _) rfl (fun i ↦ by fin_cases i <;> rfl)]
    refine π₀_mk_point_slide_full yv hB (Or.inl rfl) h₁ h₃
      (fun v hv ↦ absurd hv (by revert v; decide)) (Or.inl rfl) ?_ _
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inr (Or.inr (Or.inl (by rw [hg]; decide)))
    · obtain rfl := Finset.mem_singleton.1 hi
      exact Or.inr (Or.inl (by rw [hg]; decide))

variable (hc hB yv) in
/-- A letter of the highest row of the member at `1` is the letter from above to below. -/
abbrev IsLetterLeft (f : ⦋1⦌ ⟶ ⦋3⦌) : Prop :=
  ∀ (h : (memberSheet hc B₀ 1 abs_one_le).IsPiece f (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (hmk : ∀ i, _ = ![exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false] i),
      SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) = SSet.π₀.mk (letterLeft hB yv)

/-- The highest row of the member at `1` is the word of three letters. -/
theorem π₀_mk_highest_row (hT : HasExchangeLetters hB yv hZ T)
    (h₀₁ : IsLetterLeft hc hB yv (between (m := 3) 0 1))
    (h₂₃ : IsLetterLeft hc hB yv (between (m := 3) 2 3))
    (h₁ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (𝟙 ⦋3⦌)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :
    SSet.π₀.mk (Sheet.point yv h₁ PUnit.unit object_exchangeAbove_id) =
      SSet.π₀.mk (letterTriple hZ (exchangeWords hZ T) isAlternating_false_true
        isAlternating_true_false).triple.mark := by
  refine (letterTriple hZ (exchangeWords hZ T) isAlternating_false_true
    isAlternating_true_false).π₀_mk_eq_of_parts ?_ ?_ ?_
  · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    rw [Sheet.point_congr yv _ _ _ (h₁.of_comp (between (m := 3) 0 1) (𝟙 _) (𝟙 _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _))
      (by ext i; fin_cases i <;> rfl)
      rfl rfl
      (fun i ↦ by fin_cases i <;> rfl)]
    exact (h₀₁ _ _).trans (hT isAlternating_false_true isAlternating_true_false).2.symm
  · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    rw [Sheet.point_congr yv _ _ _ (isPiece_letterRight hB) (by ext i; fin_cases i <;> rfl)
      rfl rfl
      (fun i ↦ by fin_cases i <;> rfl)]
    exact (hT isAlternating_false_true isAlternating_true_false).1.symm
  · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_
    rw [Sheet.point_congr yv _ _ _ (h₁.of_comp (between (m := 3) 2 3) (𝟙 _) (𝟙 _)
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _))
      (by ext i; fin_cases i <;> rfl)
      rfl rfl
      (fun i ↦ by fin_cases i <;> rfl)]
    exact (h₂₃ _ _).trans (hT isAlternating_false_true isAlternating_true_false).2.symm

variable (hB) in
/-- **The parts of the member at `1` after its handle**, given that the outer letters of the last
row are the letter from above to below. -/
def standardSplitAfter (hT : HasExchangeLetters hB yv hZ T)
    (h₀₁ : IsLetterLeft hc hB yv (between (m := 3) 0 1))
    (h₂₃ : IsLetterLeft hc hB yv (between (m := 3) 2 3)) :
    SplitAfter (standardRows hB (hZ := hZ) T)
      (markTriple hZ (exchangeMark hc B₀ yv) true false true false).outerLeft 1
      (letterTriple hZ (exchangeWords hZ T) isAlternating_false_true
        isAlternating_true_false).triple where
  column v := Sheet.point yv (isPiece_member_column hB (Or.inl rfl)
      (v := (between (m := 3) 1 2).toOrderHom v) (by revert v; decide) (ε := 1) (hε := abs_one_le))
    PUnit.unit object_exchangeAbove_id
  image_column v := by
    have h₀ := isPiece_member_column (hc := hc) (j := j) hB (Or.inl rfl)
      (v := (between (m := 3) 1 2).toOrderHom v) (by revert v; decide) (ε := 1) (hε := abs_one_le)
    have h₁ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).1
    refine (Sheet.imageAt_point yv h₀ _ _ _ (h₀.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine Eq.trans ?_ (Sheet.faceAt_point yv h₁ _ _ _ (h₁.of_comp (𝟙 _) _ (𝟙 _)
      (Category.id_comp _) rfl (Category.id_comp _))).symm
    exact Sheet.point_congr yv _ _ _ _ (Category.comp_id _)
      (SimplexCategory.const_comp _ _ _).symm rfl _
  idle := Sheet.point yv (isPiece_member_middle_left hB abs_one_le).2
    PUnit.unit object_exchangeAbove_id
  columnAt_idle v := by
    have h₀ := isPiece_member_column (hc := hc) (j := j) hB (Or.inl rfl)
      (v := (between (m := 3) 1 2).toOrderHom v) (by revert v; decide) (ε := 1) (hε := abs_one_le)
    have h₁ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).2
    refine (Sheet.faceAt_point yv h₁ _ _ _ (h₁.of_comp (𝟙 _) _ (𝟙 _)
      (Category.id_comp _) rfl (Category.id_comp _))).trans ?_
    refine Eq.trans ?_ (Sheet.rowAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) (𝟙 _) _
      (Category.id_comp _) (Category.id_comp _) rfl)).symm
    exact Sheet.point_congr yv _ _ _ _ rfl (SimplexCategory.const_comp _ _ _)
      (Category.comp_id _).symm _
  image_idle := by
    have h₀ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).1
    have h₁ := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).2
    refine (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine Eq.trans ?_ (Sheet.rowAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) (𝟙 _) _
      (Category.id_comp _) (Category.id_comp _) rfl)).symm
    exact Sheet.point_congr yv _ _ _ _ (Category.comp_id _) rfl (Category.comp_id _).symm _
  π₀_idle := by
    have h := isPiece_member_column (hc := hc) (j := j) hB (Or.inl rfl)
      (v := 2) (Or.inr rfl) (ε := 1) (hε := abs_one_le)
    exact ⟨_, π₀_mk_idle_left yv hB abs_one_le _ _
      (h.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _) (Category.id_comp _) (Category.comp_id _))⟩
  after := Sheet.point yv (isPiece_member_after hB (Or.inl rfl) (ε := 1) (hε := abs_one_le))
    PUnit.unit object_exchangeAbove_id
  columnAt_after := by
    have h := isPiece_member_after (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    refine (Sheet.faceAt_point yv h _ _ _ (h.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans ?_
    exact Sheet.point_congr yv _ _ _ _ rfl (by decide) rfl _
  image_after := by
    have h₀ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    have h₁ := isPiece_member_after (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    refine (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine Eq.trans ?_ (Sheet.faceAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) _ (𝟙 _)
      (Category.id_comp _) rfl (Category.id_comp _))).symm
    exact Sheet.point_congr yv _ _ _ _ (by ext i; fin_cases i <;> rfl) (Category.comp_id _).symm
      rfl _
  π₀_after := by
    have h := isPiece_member_after (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    exact ⟨_, π₀_mk_eq_faceAt_of_const yv (h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _)
        (Category.id_comp _) (SimplexCategory.const_comp _ _ _) (Category.id_comp _))
      fun h' ↦ π₀_mk_point_slide_full yv hB (Or.inl rfl) h h'
        (fun v hv ↦ by
          rcases hv with e | e <;> rw [e]
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (by decide)⟩
          · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
        (Or.inr (Or.inl (by decide))) (Or.inl rfl) _⟩
  π₀_end := by
    have h := isPiece_member_after (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    have h₁ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (𝟙 ⦋3⦌)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _ (Category.id_comp _) (by decide)
        (Category.comp_id _)
    have h₂ := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _)
    refine π₀_mk_column_eq hZ _ 0 ?_
    refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (Sheet.faceAt_point yv h _ _ _ h₂)).trans
      ((Sheet.rowAt_point yv h₂ _ _ _ (h₂.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
        (Category.id_comp _) rfl)).trans
        (Sheet.point_congr yv _ _ _ h₁ rfl (by decide) (Category.comp_id _)
          object_exchangeAbove_id)))).trans ?_
    exact π₀_mk_highest_row T hT h₀₁ h₂₃ h₁

variable (hB) in
/-- **The row before the handle of the member at `1`**, cut at the first cut. -/
def standardSplitBefore {hT : HasExchangeLetters hB yv hZ T}
    {h₀₁ : IsLetterLeft hc hB yv (between (m := 3) 0 1)}
    {h₂₃ : IsLetterLeft hc hB yv (between (m := 3) 2 3)} :
    SplitBefore (standardSplitAfter hB T hT h₀₁ h₂₃)
      (markTriple hZ (exchangeMark hc B₀ yv) true false true false).outerRight
      ((exchangeWords hZ T).pair isAlternating_true_false (IsAlternating.zero false) rfl) where
  square := Sheet.point yv (isPiece_member_before_left hB abs_one_le) PUnit.unit
    object_exchangeAbove_before
  columnAt_square := by
    have h₀ := isPiece_member_before_left (hc := hc) (j := j) hB abs_one_le
    have h₁ := isPiece_member_column (hc := hc) (j := j) hB (Or.inl rfl)
      (v := (between (m := 3) 1 2).toOrderHom 0) (by decide) (ε := 1) (hε := abs_one_le)
    refine (Sheet.faceAt_point yv h₀ _ _ _ (h₀.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans ?_
    refine Eq.trans ?_ (Sheet.imageAt_point yv h₁ _ _ _ (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).symm
    exact Sheet.point_congr yv _ _ _ _ (Category.comp_id _).symm (by decide) rfl _
  image_square := by
    have h₀ := isPiece_member_before_left (hc := hc) (j := j) hB abs_one_le
    have h₁ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
    refine (Sheet.imageAt_point yv h₀ _ _ _ (h₀.of_comp _ (𝟙 _) (𝟙 _) rfl
      (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine Eq.trans ?_ (Sheet.faceAt_point yv h₁ _ _ _ (h₁.of_comp (𝟙 _) _ (𝟙 _)
      (Category.id_comp _) rfl (Category.id_comp _))).symm
    exact Sheet.point_congr yv _ _ _ _ (by ext i; fin_cases i <;> rfl) (Category.comp_id _).symm
      rfl _
  π₀_start := by
    have h := isPiece_member_before_left (hc := hc) (j := j) hB abs_one_le
    have h₁ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (SimplexCategory.δ (2 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) _ (Category.id_comp _) (by decide)
        (Category.comp_id _)
    have h₂ := h.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _)
    refine π₀_mk_column_eq hZ _ 0 ?_
    refine (congrArg SSet.π₀.mk ((congrArg (rowAt _) (Sheet.faceAt_point yv h _ _ _ h₂)).trans
      ((Sheet.rowAt_point yv h₂ _ _ _ (h₂.of_comp (𝟙 _) (𝟙 _) _ (Category.id_comp _)
        (Category.id_comp _) rfl)).trans
        (Sheet.point_congr yv _ _ _ h₁ rfl (by decide) (Category.comp_id _)
          object_exchangeAbove_before)))).trans ?_
    refine ((exchangeWords hZ T).pair isAlternating_true_false (IsAlternating.zero false)
      rfl).π₀_mk_eq_of_parts ?_ ?_
    · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
        (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
        (fun i ↦ by fin_cases i <;> rfl))).trans ?_
      refine Eq.trans ?_ (hT isAlternating_false_true isAlternating_true_false).2.symm
      exact π₀_mk_start_left yv hB abs_one_le
        (fun i ↦ by fin_cases i; exacts [Or.inl rfl, Or.inr ⟨rfl, rfl⟩])
        (fun i ↦ by fin_cases i; exacts [Or.inl rfl, Or.inr (Or.inl rfl)])
        _ (isPiece_letterLeft hB) _ _
    · refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
        (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
        (fun i ↦ by fin_cases i <;> rfl))).trans ?_
      have h₃ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
          (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
        h₁.of_comp (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 _) (𝟙 _) (by decide)
          (Category.id_comp _) (Category.id_comp _)
      have h₄ := h₃.of_comp (ChainShape.Hom.index
        (degenerateShape (exchangeMark hc B₀ yv false))) (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
        (Category.id_comp _)
      refine (π₀_mk_start_left yv hB abs_one_le
        (fun i ↦ by fin_cases i; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl rfl])
        (fun i ↦ by fin_cases i; exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)])
        _ h₄ _ (fun i ↦ by fin_cases i <;> rfl)).trans ?_
      refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₃ _ (fun i ↦ by fin_cases i; rfl)
        (degenerateShape (exchangeMark hc B₀ yv false)) h₄ _).symm).trans ?_
      exact π₀_mk_degenerate_eq_empty hZ T false _

/-- **The row before the handle beside the first letter is idle.** -/
theorem standardSplitBefore_fst_idle {hT : HasExchangeLetters hB yv hZ T}
    {h₀₁ : IsLetterLeft hc hB yv (between (m := 3) 0 1)}
    {h₂₃ : IsLetterLeft hc hB yv (between (m := 3) 2 3)} :
    ∃ a₀, SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        (pairShape (isTripleSegal_diagramTriple hZ) (exchangeMark hc B₀ yv true)
          (exchangeMark hc B₀ yv false) (exchangeMark hc B₀ yv false)).fstMap)
        (standardSplitBefore hB T (hT := hT) (h₀₁ := h₀₁) (h₂₃ := h₂₃)).square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀) := by
  have h := isPiece_member_before_left (hc := hc) (j := j) hB abs_one_le
  have h₁ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (between (m := 3) 0 1) (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    h.of_comp (between (m := 2) 0 1) (𝟙 _) _ (by decide) (Category.id_comp _)
      (Category.comp_id _)
  have hv := h₁.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide) (Category.id_comp _)
  have h₂ := h.of_comp (ChainShape.Hom.index (pairShape (isTripleSegal_diagramTriple hZ)
    (exchangeMark hc B₀ yv true) (exchangeMark hc B₀ yv false)
    (exchangeMark hc B₀ yv false)).fstMap) (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
    (Category.id_comp _)
  refine ⟨_, (congrArg SSet.π₀.mk ((congrArg (rowAt _) (Sheet.imageAt_point yv h _ _ _ h₂
    (fun i ↦ by fin_cases i <;> rfl))).trans ((Sheet.rowAt_point yv h₂ _ _ _ (h₂.of_comp (𝟙 _)
      (𝟙 _) _ (Category.id_comp _) (Category.id_comp _) rfl)).trans (Sheet.point_congr yv _ _ _ h₁
        (by ext i; fin_cases i <;> rfl) rfl (Category.comp_id _)
        (fun i ↦ by fin_cases i <;> rfl))))).trans
    (π₀_mk_eq_faceAt_of_const yv hv fun h' ↦ π₀_mk_point_slide_full yv hB (Or.inl rfl) h₁ h'
      (fun v hv ↦ ?_) (Or.inr (Or.inr ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩)) (Or.inl rfl) _)⟩
  rcases hv with e | e <;> rw [e]
  · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩
  · exact absurd e (by revert v; decide)

/-- **The factor beside the handle is idle.** -/
theorem standardRows_snd_idle :
    ∃ o, SSet.π₀.mk (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        (pairShape (isTripleSegal_diagramTriple hZ) (exchangeMark hc B₀ yv true)
          (exchangeMark hc B₀ yv true) (exchangeMark hc B₀ yv false)).sndMap)
        (standardRows hB (hZ := hZ) T).handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o) := by
  have h := (isPiece_member_middle_left (hc := hc) (j := j) hB abs_one_le).1
  have h₁ : (memberSheet hc B₀ 1 abs_one_le).IsPiece (between (m := 3) 2 3) (between (m := 3) 1 2)
      (𝟙 ⦋1⦌) :=
    h.of_comp (between (m := 2) 1 2) (𝟙 _) _ (by decide) (Category.id_comp _)
      (Category.comp_id _)
  have h₂ := h₁.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id _)
  have h₃ := h₂.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (Category.id_comp _)
    (Category.id_comp _) rfl
  refine ⟨Sheet.point yv h₂ PUnit.unit fun i ↦ by fin_cases i <;> rfl, ?_⟩
  rw [Sheet.rowAt_point yv h₂ _ _ _ h₃]
  refine ((congrArg SSet.π₀.mk ((Sheet.imageAt_point yv h _ _ _ (h.of_comp _ (𝟙 _) (𝟙 _) rfl
    (Category.id_comp _) (Category.id_comp _)) (fun i ↦ by fin_cases i <;> rfl)).trans
      (Sheet.point_congr yv _ _ _ h₁ (by ext i; fin_cases i <;> rfl) rfl rfl
        (fun i ↦ by fin_cases i <;> rfl))))).trans ?_
  exact π₀_mk_point_slide_full yv hB (Or.inl rfl) h₁ h₃
    (fun v hv ↦ by
      rcases hv with e | e <;> rw [e]
      · exact absurd e (by revert v; decide)
      · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))) _

end CobordismGeneral.Exchange
