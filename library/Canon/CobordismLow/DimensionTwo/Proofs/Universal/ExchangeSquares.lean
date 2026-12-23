import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeColumns

/-!
# The pinned squares of the saddle passing a cusp

For a sign, the pins of the three columns give pins of the squares on the two sides of the cut and
of the whole member.  The whole member is folded from the two squares, and the square left of the
cut is idle on the side of the sign.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.leftLabels`, `rightLabels`: the labels of the sheets.
* `CobordismLow.DimensionTwo.DualPart.SignSquares`: the three squares of a sign.

## Main results

* `CobordismLow.DimensionTwo.DualPart.nonempty_signSquares`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

/-- The labels of the sheets left of the cut, in the turned order. -/
abbrev leftLabels (j : Fin 2) : Fin 3 → Option (Fin 2) :=
  fun i ↦ labelFun (leftPair j) (turnBand j i)

/-- The labels of the sheets right of the cut, in the turned order. -/
abbrev rightLabels (j : Fin 2) : Fin 3 → Option (Fin 2) :=
  fun i ↦ labelFun (rightPair j) (turnBand j i)

/-- The labels far to the left come from those left of the cut. -/
theorem leftLabels_min_turnBand : ∀ j i,
    (some i).bind (labelFun (leftPair j)) = leftLabels j (min (turnBand j i) 1) := by decide

/-- At the cut the two sheets of the saddle have one label. -/
theorem leftLabels_min : ∀ j i,
    (turnedLabels j i).bind (labelFun (leftPair j)) = leftLabels j (min i 1) := by decide

/-- At the cut the two sheets of the fold have one label. -/
theorem rightLabels_max : ∀ j i,
    (turnedLabels j i).bind (labelFun (rightPair j)) = rightLabels j (max i 1) := by decide

/-- Far to the right the remaining sheet keeps its label. -/
theorem rightLabels_two : ∀ j,
    (allSheets 1).bind (labelFun (rightInto j)) = rightLabels j 2 := by decide

/-- All the labels fold to one. -/
theorem foldThree_labels : ∀ i, allSheets i = (some i).bind (labelFun foldThree) := by decide

/-- All the labels of the sheets at the cut fold to one. -/
theorem foldThree_turnedLabels : ∀ j i,
    allSheets i = (turnedLabels j i).bind (labelFun foldThree) := by decide

/-- The two labels left of the cut fold to one. -/
theorem gammaFold_leftLabels : ∀ j i,
    allSheets i = (leftLabels j i).bind (labelFun gammaFold) := by decide

/-- The two labels right of the cut fold to one. -/
theorem gammaFold_rightLabels : ∀ j i,
    allSheets i = (rightLabels j i).bind (labelFun gammaFold) := by decide

/-- The maps of labels folded. -/
theorem pair_comp_gammaFold (j : Fin 2) : leftPair j ≫ gammaFold = foldThree ∧
    rightPair j ≫ gammaFold = foldThree ∧ rightInto j ≫ gammaFold = 𝟙 oneLabel := by
  fin_cases j <;> exact ⟨SegalGamma.hom_ext (by decide +revert),
    SegalGamma.hom_ext (by decide +revert), SegalGamma.hom_ext (by decide +revert)⟩

variable {Z : Local.Diagram 2} (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌)
  {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2)

/-- The value at the square left of the cut. -/
abbrev leftBoxValue : ((labelCells Z 2 _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id (leftLabels j)
    (Or.inl fun _ ↦ rfl))

/-- The value at the square right of the cut. -/
abbrev rightBoxValue : ((labelCells Z 2 _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id
    (rightLabels j))

/-- The value at the whole member, for a sign. -/
abbrev totalValue : ((labelCells Z 1 _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (totalMember hv (sideSign 0 j) (abs_sideSign_le j) (OrderHom.id : Fin 3 →o Fin 3)
    (fun x _ _ ↦ sideSign_eq j x) OrderHom.id allSheets)

/-- The pinned squares of a sign over given columns at the two ends. -/
structure SignSquares (cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌) where
  /-- The square left of the cut. -/
  left : ((pinned (labelCells Z 2) _⦋1⦌) _⦋1⦌) _⦋0⦌
  /-- The square right of the cut. -/
  right : ((pinned (labelCells Z 2) _⦋1⦌) _⦋1⦌) _⦋0⦌
  /-- The whole member. -/
  total : ((pinned (labelCells Z 1) _⦋2⦌) _⦋1⦌) _⦋0⦌
  /-- The column at the cut. -/
  middle : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌
  middle_eq : imageAt (pinnedι _) middle = middleValue y hv j
  mark_middle : columnMark middle = columnMark cL
  column_right_first : columnAt 0 right = labelImage (rightPair j) middle
  left_eq : imageAt (pinnedι _) left = leftBoxValue y hv j
  right_eq : imageAt (pinnedι _) right = rightBoxValue y hv j
  total_eq : imageAt (pinnedι _) total = totalValue y hv j
  face_left : squareImage (SimplexCategory.δ (2 : Fin 3)) total = labelImage gammaFold left
  face_right : squareImage (SimplexCategory.δ (0 : Fin 3)) total = labelImage gammaFold right
  column_first : columnAt 0 total = labelImage foldThree cL
  column_last : columnAt 2 total = cR
  mark_left : ∀ i, columnMark (columnAt i left) =
    HigherCat.Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (leftPair j))) (columnMark cL)
  mark_right_first : columnMark (columnAt 0 right) =
    HigherCat.Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (rightPair j))) (columnMark cL)
  mark_right_last : columnMark (columnAt 1 right) =
    HigherCat.Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map (rightInto j))) (columnMark cR)
  idle : ∃ x, SSet.π₀.mk (sideRow j left) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)

variable {y hv j} {cL cM : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
  {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}

/-- The images of the three columns. -/
theorem imageAt_labelImage_columns {m : ℕ} [NeZero m] (φ : @Quiver.Hom SegalGamma _ (3 : ℕ) m)
    {f g : Fin 3 → Option (Fin m)} (hf : ∀ i, f i = (some i).bind (labelFun φ))
    (hg : ∀ i, g i = (turnedLabels j i).bind (labelFun φ))
    (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j) :
    imageAt (pinnedι _) (labelImage φ cL) = saddleValue y (leftMember hv (sideSign 0 j)
        (abs_sideSign_le j) (atStart 0) OrderHom.id f) ∧
      imageAt (pinnedι _) (labelImage φ cM) =
        saddleValue y (middleMember hv j (atStart 0) OrderHom.id g) :=
  ⟨(imageAt_labelImage φ cL).trans ((congrArg (imageAt _) hL).trans
    ((imageAt_saddleValue y _ φ).trans (congrArg (saddleValue y) (map_label_leftMember φ hf)))),
  (imageAt_labelImage φ cM).trans ((congrArg (imageAt _) hM).trans
    ((imageAt_saddleValue y _ φ).trans (congrArg (saddleValue y) (map_label_middleMember φ hg))))⟩

/-- The square left of the cut over given columns. -/
theorem exists_leftBox (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j) :
    ∃ k, imageAt (pinnedι _) k = leftBoxValue y hv j ∧
      ∀ i, columnAt i k =
        (![labelImage (leftPair j) cL, labelImage (leftPair j) cM] : Fin 2 → _) i := by
  obtain ⟨h₀, h₁⟩ := imageAt_labelImage_columns (leftPair j) (fun _ ↦ rfl) (fun _ ↦ rfl) hL hM
  refine exists_pinned_grid _ _ fun i => ?_
  refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
  fin_cases i
  · refine h₀.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_leftSquare_zero rfl (leftLabels_min_turnBand j)
  · refine h₁.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_leftSquare_one rfl (leftLabels_min j)

/-- The square right of the cut over given columns. -/
theorem exists_rightBox (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j)
    (hR : imageAt (pinnedι _) cR = rightValue y hv j) :
    ∃ k, imageAt (pinnedι _) k = rightBoxValue y hv j ∧
      ∀ i, columnAt i k =
        (![labelImage (rightPair j) cM, labelImage (rightInto j) cR] : Fin 2 → _) i := by
  have h₀ := (imageAt_labelImage_columns (rightPair j) (fun _ ↦ rfl) (fun _ ↦ rfl) hL hM).2
  have h₁ : imageAt (pinnedι _) (labelImage (rightInto j) cR) = saddleValue y (rightMember hv
      (sideSign 0 j) (abs_sideSign_le j) (atStart 0) OrderHom.id
      fun i ↦ (allSheets i).bind (labelFun (rightInto j))) :=
    (imageAt_labelImage _ cR).trans ((congrArg (imageAt _) hR).trans
      ((imageAt_saddleValue y _ _).trans (congrArg (saddleValue y)
        (map_label_rightMember _ fun _ ↦ rfl))))
  refine exists_pinned_grid _ _ fun i => ?_
  refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
  fin_cases i
  · refine h₀.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_rightSquare_zero rfl (rightLabels_max j)
  · refine h₁.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_rightSquare_one rfl (rightLabels_two j)

/-- The whole member over given columns. -/
theorem exists_totalBox (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j)
    (hR : imageAt (pinnedι _) cR = rightValue y hv j) :
    ∃ k, imageAt (pinnedι _) k = totalValue y hv j ∧
      ∀ i, columnAt i k =
        (![labelImage foldThree cL, labelImage foldThree cM, cR] : Fin 3 → _) i := by
  obtain ⟨h₀, h₁⟩ := imageAt_labelImage_columns foldThree foldThree_labels
    (foldThree_turnedLabels j) hL hM
  refine exists_pinned_grid _ _ fun i => ?_
  refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)).symm
  fin_cases i
  · refine h₀.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_totalMember_left rfl fun _ ↦ rfl
  · refine h₁.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_totalMember_middle rfl fun _ ↦ rfl
  · refine hR.trans (congrArg (saddleValue y) (Eq.symm ?_))
    exact map_first_totalMember_right rfl fun _ ↦ rfl

/-- **The squares of a sign.** -/
theorem nonempty_signSquares
    (hL : imageAt (pinnedι _) cL = leftValue y hv j)
    (hM : imageAt (pinnedι _) cM = middleValue y hv j) (hmark : columnMark cM = columnMark cL)
    (hR : imageAt (pinnedι _) cR = rightValue y hv j)
    {T : levelPoint (pinned (labelCells Z 3)) 1}
    (hT : imageAt (pinnedι _) T = saddleValue y (strandMember hv j (atStart 0) leftLines leftLines
      (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (turnedLabels j)))
    (hT₀ : columnAt 0 T = sideRow j cL) (hT₁ : columnAt 1 T = sideRow j cM)
    (hidle : SSet.π₀.mk T = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) (sideRow j cL))) :
    Nonempty (SignSquares y hv j cL cR) := by
  obtain ⟨KL, hKL, hKLv⟩ := exists_leftBox hL hM
  obtain ⟨KR, hKR, hKRv⟩ := exists_rightBox hL hM hR
  obtain ⟨K, hK, hKv⟩ := exists_totalBox hL hM hR
  obtain ⟨eL, eR, eI⟩ := pair_comp_gammaFold j
  have hfaceL : squareImage (SimplexCategory.δ (2 : Fin 3)) K = labelImage gammaFold KL := by
    refine pinned_grid_ext ?_ fun i => (columnAt_faceAt _ i K).trans ?_
    · refine (faceAt_imageAt _ _ K).symm.trans (((congrArg (faceAt _) hK).trans
        (faceAt_saddleValue y _ _)).trans (Eq.trans ?_ ((imageAt_labelImage _ KL).trans
          ((congrArg (imageAt _) hKL).trans (imageAt_saddleValue y _ _))).symm))
      refine congrArg (saddleValue y) (Eq.trans ?_
        (map_label_leftSquare gammaFold (gammaFold_leftLabels j) (h' := Or.inl fun _ ↦ rfl)).symm)
      exact map_first_totalMember_leftSquare (SimplexCategory.δ (2 : Fin 3)) (by decide)
        fun _ ↦ rfl
    · refine (hKv _).trans (Eq.trans ?_ (columnAt_imageAt _ i KL).symm)
      refine Eq.trans ?_ (congrArg (labelImage gammaFold) (hKLv i)).symm
      fin_cases i
      exacts [(labelImage_labelImage eL cL).symm, (labelImage_labelImage eL cM).symm]
  have hfaceR : squareImage (SimplexCategory.δ (0 : Fin 3)) K = labelImage gammaFold KR := by
    refine pinned_grid_ext ?_ fun i => (columnAt_faceAt _ i K).trans ?_
    · refine (faceAt_imageAt _ _ K).symm.trans (((congrArg (faceAt _) hK).trans
        (faceAt_saddleValue y _ _)).trans (Eq.trans ?_ ((imageAt_labelImage _ KR).trans
          ((congrArg (imageAt _) hKR).trans (imageAt_saddleValue y _ _))).symm))
      refine congrArg (saddleValue y) (Eq.trans ?_
        (map_label_rightSquare gammaFold (gammaFold_rightLabels j)).symm)
      exact map_first_totalMember_rightSquare (SimplexCategory.δ (0 : Fin 3)) (by decide)
        fun _ ↦ rfl
    · refine (hKv _).trans (Eq.trans ?_ (columnAt_imageAt _ i KR).symm)
      refine Eq.trans ?_ (congrArg (labelImage gammaFold) (hKRv i)).symm
      fin_cases i
      exacts [(labelImage_labelImage eR cM).symm,
        ((labelImage_labelImage eI cR).trans (labelImage_id cR)).symm]
  have hside : sideRow j KL = labelImage (leftPair j) T := by
    refine pinned_point_ext ?_ fun i => ?_
    · refine (rowAt_imageAt _ _ KL).symm.trans (((congrArg (rowAt _) hKL).trans
        (rowAt_saddleValue y _ _)).trans (Eq.trans ?_ ((imageAt_labelImage _ T).trans
          ((congrArg (imageAt _) hT).trans (imageAt_saddleValue y _ _))).symm))
      refine congrArg (saddleValue y) (Eq.trans ?_
        (map_label_strandMember _ fun _ ↦ rfl).symm)
      exact map_second_leftSquare rfl (leftLabels_min j)
    · refine (columnAt_rowAt _ i KL).trans ((congrArg (rowAt _) (hKLv i)).trans ?_)
      refine Eq.trans ?_ (columnAt_imageAt _ i T).symm
      fin_cases i
      exacts [(rowAt_imageAt _ _ cL).trans (congrArg (labelImage (leftPair j)) hT₀).symm,
        (rowAt_imageAt _ _ cM).trans (congrArg (labelImage (leftPair j)) hT₁).symm]
  refine ⟨⟨KL, KR, K, cM, hM, hmark, hKRv 0, hKL, hKR, hK, hfaceL, hfaceR, hKv 0, hKv 2,
    fun i => ?_, ?_, ?_,
    labelImage (leftPair j) (sideRow j cL), ?_⟩⟩
  · refine (congrArg columnMark (hKLv i)).trans ?_
    fin_cases i
    exacts [columnMark_imageAt _ cL, (columnMark_imageAt _ cM).trans (congrArg _ hmark)]
  · exact (congrArg columnMark (hKRv 0)).trans ((columnMark_imageAt _ cM).trans (congrArg _ hmark))
  · exact (congrArg columnMark (hKRv 1)).trans (columnMark_imageAt _ cR)
  · rw [hside]
    exact (π₀_mk_app_eq (((pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map (leftPair j)))).app
      (op ⦋1⦌)).app (op ⦋0⦌)) hidle).trans (congrArg SSet.π₀.mk (faceAt_imageAt _ _ _).symm)

end CobordismLow.DimensionTwo.DualPart
