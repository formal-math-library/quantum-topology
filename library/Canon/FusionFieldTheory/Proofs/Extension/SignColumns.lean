/-
The squares of a sign with the column at the cut on both sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeSquares

/-!
# The column at the cut of the squares of a sign

The squares of a sign can be chosen so that the left one ends in the image of the column at the
cut in which the right one begins, and the right one in the image of the given column at the end.

## Main results

* `FusionFieldTheory.Extension.exists_signSquares_column`: **squares meeting in one column**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌}
  {v : Fin 2 → Fin 2 → ℝ} {hv : LinearIndependent ℝ v} {j : Fin 2}
  {cL cM : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}

/-- A face of a square cut in two is the fold of a square with the same image and columns. -/
private theorem squareImage_eq_fold {K : ((pinned (labelCells Z 1) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {K' : ((pinned (labelCells Z 2) _⦋1⦌) _⦋1⦌) _⦋0⦌} (δ : ⦋1⦌ ⟶ ⦋2⦌)
    {A : ((labelCells Z 1 _⦋2⦌) _⦋1⦌) _⦋0⦌} {B : ((labelCells Z 2 _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hK : imageAt (pinnedι _) K = A) (hK' : imageAt (pinnedι _) K' = B)
    (hAB : faceAt δ A = imageAt (cellsMap 1 ((Functor.curry.obj Z).map gammaFold)) B)
    (hcol : ∀ i, columnAt (δ.toOrderHom i) K = labelImage gammaFold (columnAt i K')) :
    squareImage δ K = labelImage gammaFold K' :=
  pinned_grid_ext ((faceAt_imageAt _ _ K).symm.trans (((congrArg (faceAt _) hK).trans hAB).trans
    ((congrArg (imageAt _) hK').symm.trans (imageAt_labelImage _ K').symm)))
    fun i => (columnAt_faceAt _ i K).trans ((hcol i).trans (columnAt_imageAt _ i K').symm)

/-- **The squares of a sign meeting in one column**: the square left of the cut ends in the image
of the column at the cut, the square right of it in that of the column at the end. -/
theorem exists_signSquares_column (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j) (hmark : columnMark cM = columnMark cL)
    (hR : imageAt (pinnedι _) cR = rightValue y hv j)
    {T : levelPoint (pinned (labelCells Z 3)) 1}
    (hT : imageAt (pinnedι _) T = saddleValue y (strandMember hv j (atStart 0) leftLines leftLines
      (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (turnedLabels j)))
    (hT₀ : columnAt 0 T = sideRow j cL) (hT₁ : columnAt 1 T = sideRow j cM)
    (hidle : SSet.π₀.mk T = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) (sideRow j cL))) :
    ∃ S : SignSquares y hv j cL cR, columnAt 1 S.left = labelImage (leftPair j) S.middle ∧
      columnAt 1 S.right = labelImage (rightInto j) cR := by
  obtain ⟨KL, hKL, hKLv⟩ := exists_leftBox hL hM
  obtain ⟨KR, hKR, hKRv⟩ := exists_rightBox hL hM hR
  obtain ⟨K, hK, hKv⟩ := exists_totalBox hL hM hR
  obtain ⟨eL, eR, eI⟩ := pair_comp_gammaFold j
  have hfL : squareImage (SimplexCategory.δ (2 : Fin 3)) K = labelImage gammaFold KL := by
    refine squareImage_eq_fold _ hK hKL ((faceAt_saddleValue y _ _).trans
      (Eq.trans ?_ (imageAt_saddleValue y _ _).symm)) fun i => ?_
    · exact congrArg (saddleValue y) ((map_first_totalMember_leftSquare
        (SimplexCategory.δ (2 : Fin 3)) (by decide) fun _ ↦ rfl).trans
        (map_label_leftSquare gammaFold (gammaFold_leftLabels j) (h' := Or.inl fun _ ↦ rfl)).symm)
    · refine (hKv _).trans (Eq.trans ?_ (congrArg (labelImage gammaFold) (hKLv i)).symm)
      fin_cases i
      exacts [(labelImage_labelImage eL cL).symm, (labelImage_labelImage eL cM).symm]
  have hfR : squareImage (SimplexCategory.δ (0 : Fin 3)) K = labelImage gammaFold KR := by
    refine squareImage_eq_fold _ hK hKR ((faceAt_saddleValue y _ _).trans
      (Eq.trans ?_ (imageAt_saddleValue y _ _).symm)) fun i => ?_
    · exact congrArg (saddleValue y) ((map_first_totalMember_rightSquare
        (SimplexCategory.δ (0 : Fin 3)) (by decide) fun _ ↦ rfl).trans
        (map_label_rightSquare gammaFold (gammaFold_rightLabels j)).symm)
    · refine (hKv _).trans (Eq.trans ?_ (congrArg (labelImage gammaFold) (hKRv i)).symm)
      fin_cases i
      exacts [(labelImage_labelImage eR cM).symm,
        ((labelImage_labelImage eI cR).trans (labelImage_id cR)).symm]
  have hside : sideRow j KL = labelImage (leftPair j) T := by
    refine pinned_point_ext ?_ fun i => ?_
    · refine (rowAt_imageAt _ _ KL).symm.trans (((congrArg (rowAt _) hKL).trans
        (rowAt_saddleValue y _ _)).trans (Eq.trans ?_ ((imageAt_labelImage _ T).trans
          ((congrArg (imageAt _) hT).trans (imageAt_saddleValue y _ _))).symm))
      exact congrArg (saddleValue y) ((map_second_leftSquare rfl (leftLabels_min j)).trans
        (map_label_strandMember _ fun _ ↦ rfl).symm)
    · refine (columnAt_rowAt _ i KL).trans ((congrArg (rowAt _) (hKLv i)).trans
        (Eq.trans ?_ (columnAt_imageAt _ i T).symm))
      fin_cases i
      exacts [(rowAt_imageAt _ _ cL).trans (congrArg (labelImage (leftPair j)) hT₀).symm,
        (rowAt_imageAt _ _ cM).trans (congrArg (labelImage (leftPair j)) hT₁).symm]
  refine ⟨⟨KL, KR, K, cM, hM, hmark, hKRv 0, hKL, hKR, hK, hfL, hfR, hKv 0, hKv 2,
    fun i => ?_, (congrArg columnMark (hKRv 0)).trans ((columnMark_imageAt _ cM).trans
      (congrArg _ hmark)), (congrArg columnMark (hKRv 1)).trans (columnMark_imageAt _ cR),
    labelImage (leftPair j) (sideRow j cL), ?_⟩, hKLv 1, hKRv 1⟩
  · refine (congrArg columnMark (hKLv i)).trans ?_
    fin_cases i
    exacts [columnMark_imageAt _ cL, (columnMark_imageAt _ cM).trans (congrArg _ hmark)]
  · rw [hside]
    exact (π₀_mk_app_eq (((pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map (leftPair j)))).app
      (op ⦋1⦌)).app (op ⦋0⦌)) hidle).trans (congrArg SSet.π₀.mk (faceAt_imageAt _ _ _).symm)

end FusionFieldTheory.Extension
