import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeEnds
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.Letters
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.StandardRows
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.StandardRowsPrimed

/-!
# The ends of the members of the exchange among the words, in a host

The parts of the members over the highest row, and of the member at `-1` over the lowest, are in the
components of the words of the letters of the exchange. So both members are split at the triple of
these letters, and their rows before the handles start at a letter beside an empty word. This is
shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge

open CobordismLow CobordismGeneral.Generation

open CobordismLow.DimensionTwo.DualPart

open CobordismGeneral.Values (lastThree)

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)} [IsLevelPoint B₀]
  {hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0} {Z : Local.Diagram (j + 3)}
  {yv : (criticalSub (n := j + 2) (c + 2)).toDiagram ⟶ Z}

/-- The first letter of the highest row at `1` is the letter from above to below. -/
theorem isLetterLeft_first : IsLetterLeft hc hB yv (between (m := 3) 0 1) := fun h hmk ↦
  π₀_mk_point_lowerLetter hB yv (Or.inr rfl) h (isPiece_letterLeft hB) hmk _

/-- The last letter of the highest row at `1` is the letter from above to below. -/
theorem isLetterLeft_last : IsLetterLeft hc hB yv (between (m := 3) 2 3) := fun h hmk ↦ by
  have h' : (memberSheet hc B₀ (-1) abs_neg_one_le).IsPiece (between (m := 3) 2 3)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
    (isPiece_member_after hB (Or.inr rfl)).of_comp (between (m := 3) 2 3)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.comp_id _)
      (by decide) (Category.comp_id _)
  exact (π₀_mk_point_upperRow hB yv (fun _ ↦ rfl) h' h hmk).symm.trans
    (π₀_mk_point_upperLetter hB yv h' (isPiece_letterLeft hB) hmk _)

variable {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z))}
  {T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv)}
  (hT : HasExchangeLetters hB yv hZ T)

include hT

/-- **The member at `-1` ends at the three letters.** -/
theorem π₀_mk_primedEnd
    (h : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit (object_triple yv (fun _ ↦ rfl))) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (letterTriple hZ (exchangeWords hZ T)
        isAlternating_false_true isAlternating_true_false).triple.mark) := by
  have h₁ := h.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
    (Category.id_comp _) rfl
  refine π₀_mk_column_eq hZ _ 0 ?_
  refine (congrArg SSet.π₀.mk (Sheet.rowAt_point yv h _ _ _ h₁)).trans ?_
  refine (letterTriple hZ (exchangeWords hZ T) isAlternating_false_true
    isAlternating_true_false).π₀_mk_eq_of_parts ?_ ?_ ?_
  · have h₂ := h₁.of_comp (between (m := 3) 0 1) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      (Category.comp_id _) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    refine ((congrArg SSet.π₀.mk ((Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl)).trans
        (Sheet.point_congr yv _ _ _ h₂ (by ext i; fin_cases i <;> rfl) rfl (Category.comp_id _)
          (fun i ↦ by fin_cases i <;> rfl)))).trans ?_)
    refine (π₀_mk_point_upperRow hB yv (fun _ ↦ rfl) h₂ ?_ _).trans
      ((isLetterLeft_first _ _).trans (hT isAlternating_false_true isAlternating_true_false).2.symm)
    exact (isPiece_member_after hB (Or.inl rfl)).of_comp (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.comp_id _)
      (by decide) (Category.comp_id _)
  · have h₂ := h₁.of_comp (between (m := 3) 1 2) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      (Category.comp_id _) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    refine ((congrArg SSet.π₀.mk ((Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl)).trans
        (Sheet.point_congr yv _ _ _ h₂ (by ext i; fin_cases i <;> rfl) rfl (Category.comp_id _)
          (fun i ↦ by fin_cases i <;> rfl)))).trans ?_)
    exact (π₀_mk_point_upperRow hB yv (fun _ ↦ rfl) h₂ (isPiece_letterRight hB) _).trans
      (hT isAlternating_false_true isAlternating_true_false).1.symm
  · have h₂ := h₁.of_comp (between (m := 3) 2 3) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      (Category.comp_id _) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    refine ((congrArg SSet.π₀.mk ((Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl)).trans
        (Sheet.point_congr yv _ _ _ h₂ (by ext i; fin_cases i <;> rfl) rfl (Category.comp_id _)
          (fun i ↦ by fin_cases i <;> rfl)))).trans ?_)
    exact (π₀_mk_point_upperLetter hB yv h₂ (isPiece_letterLeft hB) _ _).trans
      (hT isAlternating_false_true isAlternating_true_false).2.symm

/-- **The row before the handle of the member at `-1` starts at an empty word and a letter.** -/
theorem π₀_mk_primedStart
    (h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (1 : Fin 4))
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋1⦌)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit (object_primedBefore yv (fun _ ↦ rfl))) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ((exchangeWords hZ T).pair
        (IsAlternating.zero true) isAlternating_true_false rfl).pair.mark) := by
  have h₁ := h.of_comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Category.id_comp _)
    (Category.id_comp _) rfl
  refine π₀_mk_column_eq hZ _ 0 ?_
  refine (congrArg SSet.π₀.mk (Sheet.rowAt_point yv h _ _ _ h₁)).trans ?_
  refine ((exchangeWords hZ T).pair (IsAlternating.zero true) isAlternating_true_false
    rfl).π₀_mk_eq_of_parts ?_ ?_
  · have h₂ := h₁.of_comp (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (𝟙 _)
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 by decide)
      (Category.id_comp _) (show _ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    have h₃ := h₂.of_comp (ChainShape.Hom.index
      (degenerateShape (exchangeMark hc B₀ yv true))) (𝟙 _) (𝟙 _) rfl (Category.id_comp _)
      (Category.id_comp _)
    refine ((congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl))).trans ?_)
    refine (π₀_mk_start_right yv hB abs_neg_one_le
      (fun i ↦ by fin_cases i; exacts [Or.inl rfl, Or.inr ⟨rfl, rfl⟩])
      (fun i ↦ by fin_cases i; exacts [Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)])
      _ h₃ _ (fun i ↦ by fin_cases i <;> rfl)).trans ?_
    refine (congrArg SSet.π₀.mk (Sheet.imageAt_point yv h₂ _ (fun i ↦ by fin_cases i; rfl)
      (degenerateShape (exchangeMark hc B₀ yv true)) h₃ _).symm).trans ?_
    exact π₀_mk_degenerate_eq_empty hZ T true _
  · have h₂ := h₁.of_comp (between (m := 2) 1 2) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
      (show _ = between (m := 3) 2 3 by decide) (Category.id_comp _)
      (show _ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
    refine ((congrArg SSet.π₀.mk ((Sheet.imageAt_point yv h₁ _ _ _
      (h₁.of_comp _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _))
      (fun i ↦ by fin_cases i <;> rfl)).trans
        (Sheet.point_congr yv _ _ _ h₂ (by ext i; fin_cases i <;> rfl) rfl (Category.comp_id _)
          (fun i ↦ by fin_cases i <;> rfl)))).trans ?_)
    exact (π₀_mk_point_upperLetter hB yv h₂ (isPiece_letterLeft hB) _ _).trans
      (hT isAlternating_false_true isAlternating_true_false).2.symm

end CobordismProgram.Host

end
