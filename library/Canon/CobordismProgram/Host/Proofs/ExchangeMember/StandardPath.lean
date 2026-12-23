import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardPath
import Canon.CobordismProgram.Host.Proofs.Instances.ExchangeEnds

/-!
# The path between the two members of the exchange, in a host

The path of the parameter joins the wholes of the rows of the two members and their last columns in
three parts, the second over the last column of the first. This is shown here in the classes of a
host, for models level in the last coordinate.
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
  {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj (lastThree j ⋙ Z))}
  {T : WordPoints (diagramTriple (lastThree j ⋙ Z)) (exchangeMark hc B₀ yv)}
  (hT : HasExchangeLetters hB yv hZ T)

include hT

/-- **The path between the two members**: edges between their wholes and between their last
columns in three parts, the second over the last column of the first. -/
theorem exists_edges_standard :
    ∃ (Γ : SSet.Edge (standardRows hB (hZ := hZ) T).whole
        (primedRows hB yv (isTripleSegal_diagramTriple hZ) (o := exchangeMark hc B₀ yv)
          (fun _ ↦ rfl)
          ((exchangeWords hZ T).pair isAlternating_true_false
            (isAlternating_false_true.add isAlternating_true_false rfl) (rfl : 1 + 2 = 3))).whole)
      (Γ₃ : SSet.Edge
        (columnAt 1 (standardSplitAfter hB T hT isLetterLeft_first
          isLetterLeft_last).after)
        (columnAt 1 (Sheet.point yv (isPiece_primedAfter hB) PUnit.unit
          (object_triple yv (o := exchangeMark hc B₀ yv) fun _ ↦ rfl)))),
      imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        ((markTriple hZ (exchangeMark hc B₀ yv) true false true false).outerLeft ≫
          (markPair hZ (exchangeMark hc B₀ yv) true true false).compMap)) Γ₃.edge =
        columnAt 1 Γ.edge := by
  have w₀ := isPiece_member_whole (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
  have w := w₀.of_comp (𝟙 _) (between (m := 3) 0 3) (𝟙 _) (Category.id_comp _) (Category.comp_id _)
    (Category.id_comp _)
  have w' := (isPiece_primedWhole (hc := hc) (j := j) hB).of_comp (𝟙 _) (between (m := 3) 0 3)
    (𝟙 _) (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)
  have v₀ := isPiece_member_after (hc := hc) (j := j) hB (Or.inl rfl) (ε := 1) (hε := abs_one_le)
  have v := v₀.of_comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide) (Category.id_comp _)
  have v' := (isPiece_primedAfter (hc := hc) (j := j) hB).of_comp (𝟙 _)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (Category.id_comp _)
    (show _ = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 by decide) (Category.id_comp _)
  obtain ⟨Γ, Γ₃, hΓ⟩ := exists_edges_wholes yv hB
    (mk := ![exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false])
    (fun i ↦ by fin_cases i <;> rfl) (mk₃ := ![exchangeMark hc B₀ yv true,
      exchangeMark hc B₀ yv false, exchangeMark hc B₀ yv true, exchangeMark hc B₀ yv false])
    object_exchangeAbove_id ((markTriple hZ (exchangeMark hc B₀ yv) true false true false).outerLeft
      ≫ (markPair hZ (exchangeMark hc B₀ yv) true true false).compMap)
    (by ext i; fin_cases i <;> rfl) w w' v v'
  refine exists_edges_of_column _ Γ₃ Γ hΓ ?_ ?_ ?_ ?_
  · exact ((Sheet.faceAt_point yv v₀ _ _ _ (v₀.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans
        (Sheet.point_congr yv _ _ _ v rfl (by decide) rfl object_exchangeAbove_id)).symm
  · exact ((Sheet.faceAt_point yv (isPiece_primedAfter hB) _ _ _ ((isPiece_primedAfter hB).of_comp
      (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl (Category.id_comp _))).trans
        (Sheet.point_congr yv _ _ _ v' rfl (by decide) rfl object_exchangeAbove_id)).symm
  · exact ((Sheet.faceAt_point yv w₀ _ _ _ (w₀.of_comp (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl
      (Category.id_comp _))).trans (Sheet.point_congr yv _ _ _ w rfl (Category.comp_id _) rfl
        (fun i ↦ by fin_cases i <;> rfl))).symm
  · exact ((Sheet.faceAt_point yv (isPiece_primedWhole hB) _ _ _ ((isPiece_primedWhole hB).of_comp
      (𝟙 _) _ (𝟙 _) (Category.id_comp _) rfl (Category.id_comp _))).trans
        (Sheet.point_congr yv _ _ _ w' rfl (Category.comp_id _) rfl
          (fun i ↦ by fin_cases i <;> rfl))).symm

end CobordismProgram.Host
