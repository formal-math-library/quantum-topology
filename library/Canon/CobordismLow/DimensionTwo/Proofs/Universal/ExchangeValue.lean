import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeData

/-!
# The value of the saddle passing a cusp

A map out of the bordisms of minima and saddles gives the data of an exchange: three objects with
an elbow on each pair of neighbours, and saddles on the two pairs which become equal on the three
objects, bent by the elbow of the other pair, up to isomorphisms at the two ends.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.saddleMember`, `elbowMember`: the saddle and the fold alone.
* `CobordismLow.DimensionTwo.DualPart.SaddleExchange`: the data of an exchange in the values.
* `CobordismLow.DimensionTwo.DualPart.nonempty_saddleExchange`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The saddle alone left of the cut, for a sign, in the square over the two levels. -/
def saddleMember {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id ![none, some 0, some 0]
    (Or.inl fun _ ↦ rfl)

/-- The fold alone right of the cut, for a sign, in the square over the two levels. -/
def elbowMember {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2) :
    (Generation.saddleSub.toDiagram.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌ :=
  rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id ![some 0, some 0, none]

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {v : Fin 2 → Fin 2 → ℝ}
  (hv : LinearIndependent ℝ v)

/-- The data of an exchange in the values of a map out of the saddles: squares over the saddles of
the two signs with rows at the two pairs, idle on the sides of the signs, which become equal bent
by the elbows of the other pairs. -/
structure SaddleExchange where
  /-- The first object. -/
  {x₀ : LabelBicat hZ oneLabel}
  /-- The second object. -/
  {x₁ : LabelBicat hZ oneLabel}
  /-- The third object. -/
  {x₂ : LabelBicat hZ oneLabel}
  /-- The first pair. -/
  {P : LabelBicat hZ oneLabel}
  /-- The second pair. -/
  {Q : LabelBicat hZ oneLabel}
  /-- All three. -/
  {T : LabelBicat hZ oneLabel}
  /-- The unit. -/
  {e : LabelBicat hZ oneLabel}
  /-- The common end. -/
  {o : LabelBicat hZ oneLabel}
  /-- The objects, elbows and strands. -/
  data : ExchangeData x₀ x₁ x₂ P Q T e o
  isInvertible_firstStrand : IsInvertible data.firstStrand
  /-- The unit has no label. -/
  unit_eq : e = (labelMap hZ unitLabel).obj o
  /-- Tensoring the common end with the unit changes nothing. -/
  endIso : TensorObj.tensorAt data.endUnit data.endUnit (𝟭 (o ⟶ o))
    ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _
  /-- The column at the cut over the first pair. -/
  leftPins : ((pinned (labelCells Z 2) _⦋0⦌) _⦋1⦌) _⦋0⦌
  mark_leftPins : columnMark leftPins = data.left.pair.mark
  leftPins_eq : imageAt (pinnedι _) leftPins =
    saddleValue y (middleMember hv 0 (atStart 0) OrderHom.id ![some 0, some 1, none])
  start_leftElbow : columnAt 0 data.leftElbow.edge =
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (labelImage gammaFold leftPins)
  leftElbow_image : HigherCat.Bridge.mapPoint (pinnedι _) data.leftElbow.edge =
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (saddleValue y (elbowMember hv 0))
  /-- The column at the cut over the second pair. -/
  rightPins : ((pinned (labelCells Z 2) _⦋0⦌) _⦋1⦌) _⦋0⦌
  mark_rightPins : columnMark rightPins = data.right.pair.mark
  rightPins_eq : imageAt (pinnedι _) rightPins =
    saddleValue y (middleMember hv 1 (atStart 0) OrderHom.id ![some 1, some 0, none])
  start_rightElbow : columnAt 0 data.rightElbow.edge =
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (labelImage gammaFold rightPins)
  rightElbow_image : HigherCat.Bridge.mapPoint (pinnedι _) data.rightElbow.edge =
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (saddleValue y (elbowMember hv 1))
  /-- The square of the saddle at sign one. -/
  counitSquare : ((pinned (labelCells Z 1) _⦋1⦌) _⦋1⦌) _⦋0⦌
  /-- Its source. -/
  counitSource : Q ⟶ Q
  /-- Its target. -/
  counitTarget : Q ⟶ Q
  edgeSource_counitSquare : edgeSource _ counitSquare = counitSource.edge
  edgeTarget_counitSquare : edgeTarget _ counitSquare = counitTarget.edge
  idle_counitTarget : Nonempty (counitTarget ≅ 𝟙 Q)
  counitSquare_eq : SSet.π₀.mk (imageAt (pinnedι _) counitSquare) =
    SSet.π₀.mk (saddleValue y (saddleMember hv 0))
  /-- The square of the saddle at sign minus one. -/
  unitSquare : ((pinned (labelCells Z 1) _⦋1⦌) _⦋1⦌) _⦋0⦌
  /-- Its source. -/
  unitSource : P ⟶ P
  /-- Its target. -/
  unitTarget : P ⟶ P
  edgeSource_unitSquare : edgeSource _ unitSquare = unitSource.edge
  edgeTarget_unitSquare : edgeTarget _ unitSquare = unitTarget.edge
  idle_unitSource : Nonempty (unitSource ≅ 𝟙 P)
  unitSquare_eq : SSet.π₀.mk (imageAt (pinnedι _) unitSquare) =
    SSet.π₀.mk (saddleValue y (saddleMember hv 1))
  /-- The sources bent are isomorphic. -/
  sourceIso : data.bendLeftPair.obj unitSource ≅ data.bendRightPair.obj counitSource
  /-- The targets bent are isomorphic. -/
  targetIso : data.bendLeftPair.obj unitTarget ≅ data.bendRightPair.obj counitTarget
  map_eq : data.bendLeftPair.map
      (HoPoint.edgeHom (p := unitSource.point) (q := unitTarget.point) unitSquare
        edgeSource_unitSquare edgeTarget_unitSquare) =
    sourceIso.hom ≫ data.bendRightPair.map
      (HoPoint.edgeHom (p := counitSource.point) (q := counitTarget.point) counitSquare
        edgeSource_counitSquare edgeTarget_counitSquare) ≫ targetIso.inv

/-- The lines of the two ends of the whole member. -/
abbrev endLines : Fin 2 →o Fin 3 := (SimplexCategory.δ (1 : Fin 3)).toOrderHom

/-- No line of an end is the cut. -/
theorem endLines_ne : ∀ i, endLines i ≠ 1 := by decide

/-- The outer square of a sign is the whole member at the two ends. -/
theorem imageAt_outer {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} (S : SignSquares y hv j cL cR) :
    imageAt (pinnedι _) (squareImage (SimplexCategory.δ (1 : Fin 3)) S.total) =
      saddleValue y (totalMember hv (sideSign 0 j) (abs_sideSign_le j) endLines
        (fun _ i h ↦ absurd h (endLines_ne i)) OrderHom.id allSheets) :=
  (faceAt_imageAt _ _ S.total).symm.trans ((congrArg (faceAt _) S.total_eq).trans
    ((faceAt_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_first_totalMember _ fun _ ↦ rfl))))

variable {hZ y hv}

/-- The end columns of the second sign carried along the sign give outer squares in one
component. -/
theorem π₀_mk_outer_eq (γL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋1⦌)
    (γR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋1⦌)
    (hL : imageAt (pinnedι _) γL = saddleValue y (leftMember hv edgeSign abs_edgeSign_le
      (atStart 1) OrderHom.id some))
    (hR : imageAt (pinnedι _) γR = saddleValue y (rightMember hv edgeSign abs_edgeSign_le
      (atStart 1) OrderHom.id allSheets))
    {cL₀ cL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR₀ cR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL₀ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 1 γL = cL₀)
    (hL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 0 γL = cL₁)
    (hR₀ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 1 γR = cR₀)
    (hR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 0 γR = cR₁)
    (S₀ : SignSquares y hv 0 cL₀ cR₀) (S₁ : SignSquares y hv 1 cL₁ cR₁) :
    SSet.π₀.mk (squareImage (SimplexCategory.δ (1 : Fin 3)) S₀.total) =
      SSet.π₀.mk (squareImage (SimplexCategory.δ (1 : Fin 3)) S₁.total) := by
  let P : ((labelCells Z 1 _⦋1⦌) _⦋1⦌) _⦋1⦌ := saddleValue y (totalMember hv edgeSign
    abs_edgeSign_le endLines (fun _ i h ↦ absurd h (endLines_ne i)) OrderHom.id allSheets)
  let g : Fin 2 → ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋1⦌ := ![labelImage foldThree γL, γR]
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_columns (Y := labelCells Z 1) (a := op ⦋1⦌) (b := op ⦋1⦌)
    P g fun i => by
    refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
    fin_cases i
    · refine ((imageAt_labelImage _ γL).trans ((congrArg (imageAt _) hL).trans
        ((imageAt_saddleValue y _ _).trans (congrArg (saddleValue y)
          (map_label_leftMember foldThree foldThree_labels))))).trans
        (congrArg (saddleValue y) (Eq.symm ?_))
      exact map_first_totalMember_left rfl fun _ ↦ rfl
    · refine hR.trans (congrArg (saddleValue y) (Eq.symm ?_))
      exact map_first_totalMember_right rfl fun _ ↦ rfl
  refine SSet.π₀.sound (SSet.Edge.mk Γ ?_ ?_)
  · refine pinned_grid_ext ?_ fun i => ?_
    · refine (SSet.δ_naturality_apply _ 1 Γ).trans ((congrArg _ hΓ).trans
        (Eq.trans ?_ (imageAt_outer y hv S₀).symm))
      exact (map_saddleValue y _ _).trans (congrArg (saddleValue y)
        (map_simplex_totalMember _ fun x ↦ edgeSign_map 1 x))
    · refine (SSet.δ_naturality_apply _ 1 Γ).trans ((congrArg _ (hΓv i)).trans
        (Eq.trans ?_ (columnAt_faceAt (SimplexCategory.δ (1 : Fin 3)) i S₀.total).symm))
      fin_cases i
      · exact (SSet.δ_naturality_apply _ 1 γL).symm.trans
          ((congrArg (labelImage foldThree) hL₀).trans S₀.column_first.symm)
      · exact hR₀.trans S₀.column_last.symm
  · refine pinned_grid_ext ?_ fun i => ?_
    · refine (SSet.δ_naturality_apply _ 0 Γ).trans ((congrArg _ hΓ).trans
        (Eq.trans ?_ (imageAt_outer y hv S₁).symm))
      exact (map_saddleValue y _ _).trans (congrArg (saddleValue y)
        (map_simplex_totalMember _ fun x ↦ edgeSign_map 0 x))
    · refine (SSet.δ_naturality_apply _ 0 Γ).trans ((congrArg _ (hΓv i)).trans
        (Eq.trans ?_ (columnAt_faceAt (SimplexCategory.δ (1 : Fin 3)) i S₁.total).symm))
      fin_cases i
      · exact (SSet.δ_naturality_apply _ 0 γL).symm.trans
          ((congrArg (labelImage foldThree) hL₁).trans S₁.column_first.symm)
      · exact hR₁.trans S₁.column_last.symm

/-- The pins of the fold: the column at the cut over its pair of sheets. -/
theorem SignSquares.fold_pins {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌} (S : SignSquares y hv j cL cR)
    (φ : twoLabel ⟶ oneLabel) (g : threeLabel ⟶ twoLabel) (hg : g ≫ gammaFold = rightPair j ≫ φ)
    {M : LabelBicat hZ threeLabel} (hM : columnMark cL = M.mark) {f : Fin 3 → Option (Fin 2)}
    (hf : ∀ i, f i = (turnedLabels j i).bind (labelFun g)) {f' : Fin 3 → Option (Fin 1)}
    (hf' : ∀ i, f' i = (rightLabels j i).bind (labelFun φ)) :
    columnMark (labelImage g S.middle) = ((labelMap hZ g).obj M).mark ∧
      imageAt (pinnedι _) (labelImage g S.middle) =
        saddleValue y (middleMember hv j (atStart 0) OrderHom.id f) ∧
      columnAt 0 (labelImage φ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) S.right)) =
        rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (labelImage gammaFold (labelImage g S.middle)) ∧
      imageAt (pinnedι _) (labelImage φ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) S.right)) =
        rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (saddleValue y
          (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f')) := by
  refine ⟨(columnMark_imageAt _ _).trans ((congrArg _ (S.mark_middle.trans hM)).trans
    (mark_labelMap_obj g M).symm), ?_, ?_, ?_⟩
  · exact (imageAt_labelImage _ _).trans ((congrArg (imageAt _) S.middle_eq).trans
      ((imageAt_saddleValue y _ g).trans (congrArg (saddleValue y)
        (map_label_middleMember g hf))))
  · refine (columnAt_imageAt _ _ _).trans ((congrArg (labelImage φ)
      ((columnAt_rowAt _ _ S.right).trans (congrArg (rowAt _) S.column_right_first))).trans ?_)
    refine (rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _) ?_)
    exact (labelImage_labelImage rfl S.middle).trans (labelImage_labelImage hg S.middle).symm
  · exact S.imageAt_row_right φ hf'

variable (hZ y hv)

/-- The squares of the two signs over columns whose outer squares lie in one component. -/
theorem exists_signSquares (hF : Canon.IsInjectivelyFibrant Z) :
    ∃ (M : LabelBicat hZ threeLabel) (cL₀ cL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (cR₀ cR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌)
      (S₀ : SignSquares y hv 0 cL₀ cR₀) (S₁ : SignSquares y hv 1 cL₁ cR₁),
      columnMark cL₀ = M.mark ∧ columnMark cL₁ = M.mark ∧
      columnMark cR₀ = ((labelMap hZ lastLabel).obj M).mark ∧
      columnMark cR₁ = ((labelMap hZ lastLabel).obj M).mark ∧
      SSet.π₀.mk (squareImage (SimplexCategory.δ (1 : Fin 3)) S₀.total) =
        SSet.π₀.mk (squareImage (SimplexCategory.δ (1 : Fin 3)) S₁.total) := by
  obtain ⟨cL₀, hL₀⟩ := exists_leftColumn hZ y hv 0 hF
  obtain ⟨cM₀, hM₀, hmark₀, T₀, hT₀, hT₀', hT₀'', hidle₀⟩ := exists_middleColumn hZ y hv 0 hF hL₀
  obtain ⟨cR₀, hR₀, hmR⟩ := exists_rightColumn hZ y hv hF hM₀
  have hpL : ((labelCells Z 3 _⦋0⦌) _⦋1⦌).δ 1 (saddleValue y (leftMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id some)) = imageAt (pinnedι _) cL₀ :=
    Eq.trans ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_leftMember _ (fun x ↦ edgeSign_map 1 x) fun _ ↦ rfl))) hL₀.symm
  obtain ⟨γL, hγL, hγL₁, -, hmarksL⟩ :=
    exists_path_lift (isSegalSpace_cells_row hZ (3 : ℕ)) 1 _ cL₀ hpL
  have hpR : ((labelCells Z 1 _⦋0⦌) _⦋1⦌).δ 1 (saddleValue y (rightMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id allSheets)) = imageAt (pinnedι _) cR₀ :=
    Eq.trans ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_rightMember _ (fun x ↦ edgeSign_map 1 x) fun _ ↦ rfl))) hR₀.symm
  obtain ⟨γR, hγR, hγR₁, -, hmarksR⟩ :=
    exists_path_lift (isSegalSpace_cells_row hZ (1 : ℕ)) 1 _ cR₀ hpR
  have hL₁ : imageAt (pinnedι _) (((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 0 γL) =
      leftValue y hv 1 :=
    (SSet.δ_naturality_apply _ 0 γL).trans ((congrArg _ hγL).trans ((map_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_simplex_leftMember _ (fun x ↦ edgeSign_map 0 x) fun _ ↦ rfl))))
  have hR₁ : imageAt (pinnedι _) (((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 0 γR) =
      rightValue y hv 1 :=
    (SSet.δ_naturality_apply _ 0 γR).trans ((congrArg _ hγR).trans ((map_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_simplex_rightMember _ (fun x ↦ edgeSign_map 0 x)
        fun _ ↦ rfl))))
  obtain ⟨cM₁, hM₁, hmark₁, T₁, hT₁, hT₁', hT₁'', hidle₁⟩ := exists_middleColumn hZ y hv 1 hF hL₁
  obtain ⟨S₀⟩ := nonempty_signSquares hL₀ hM₀ hmark₀ hR₀ hT₀ hT₀' hT₀'' hidle₀
  obtain ⟨S₁⟩ := nonempty_signSquares hL₁ hM₁ hmark₁ hR₁ hT₁ hT₁' hT₁'' hidle₁
  have hmR' : columnMark cR₀ = HigherCat.Bridge.mapPoint
      (cellsMap 1 ((Functor.curry.obj Z).map lastLabel)) (columnMark cL₀) :=
    hmR.trans (congrArg _ hmark₀)
  exact ⟨⟨columnMark cL₀⟩, _, _, _, _, S₀, S₁, rfl, hmarksL 0, hmR', (hmarksR 0).trans hmR',
    π₀_mk_outer_eq γL γR hγL hγR hγL₁ rfl hγR₁ rfl S₀ S₁⟩

/-- **Exchange.** A map out of the saddles has the data of an exchange. -/
theorem nonempty_saddleExchange (hF : Canon.IsInjectivelyFibrant Z) :
    Nonempty (SaddleExchange hZ y hv) := by
  obtain ⟨M, cL₀, cL₁, cR₀, cR₁, S₀, S₁, hM₀, hM₁, hR₀, hR₁, hS⟩ :=
    exists_signSquares hZ y hv hF
  obtain ⟨p, eC, f, f', hs, ht, l, l', hl, hl', i, j, heC, hf', hpe, e⟩ :=
    S₀.exists_bendRight M hM₀ hR₀
  obtain ⟨q, eA, g, g', hs', ht', m, m', hm, hm', i', j', heA, hg, hqe, e'⟩ :=
    S₁.exists_bendLeft M hM₁ hR₁
  obtain ⟨s, t, hst⟩ := exists_map_eq_of_π₀_eq heC hS.symm i j e i' j' e'
  obtain ⟨hPm, hPi, hPs, hPe⟩ := S₀.fold_pins fstLabel headPair
    (SegalGamma.hom_ext (by decide +revert)) hM₀ (f := ![some 0, some 1, none]) (by decide)
    (f' := ![some 0, some 0, none]) (by decide)
  obtain ⟨hQm, hQi, hQs, hQe⟩ := S₁.fold_pins sndLabel lastPair
    (SegalGamma.hom_ext (by decide +revert)) hM₁ (f := ![some 1, some 0, none]) (by decide)
    (f' := ![some 0, some 0, none]) (by decide)
  exact ⟨{
    data := exchangeData p q eA eC heC
    isInvertible_firstStrand := heA
    unit_eq := rfl
    endIso := TensorObj.unitRightIso (unitLast _) (unitLast _) rfl rfl rfl rfl
      (labelMap_obj_comp hZ rfl _).symm
    leftPins := labelImage headPair S₀.middle
    mark_leftPins := hPm
    leftPins_eq := hPi
    start_leftElbow := (congrArg (columnAt 0) hpe).trans hPs
    leftElbow_image := (congrArg (HigherCat.Bridge.mapPoint (pinnedι _)) hpe).trans hPe
    rightPins := labelImage lastPair S₁.middle
    mark_rightPins := hQm
    rightPins_eq := hQi
    start_rightElbow := (congrArg (columnAt 0) hqe).trans hQs
    rightElbow_image := (congrArg (HigherCat.Bridge.mapPoint (pinnedι _)) hqe).trans hQe
    counitSquare := labelImage sndLabel S₀.left
    counitSource := f
    counitTarget := f'
    edgeSource_counitSquare := hs
    edgeTarget_counitSquare := ht
    idle_counitTarget := hf'
    counitSquare_eq := congrArg SSet.π₀.mk (S₀.imageAt_left sndLabel (by decide))
    unitSquare := labelImage fstLabel S₁.left
    unitSource := g
    unitTarget := g'
    edgeSource_unitSquare := hs'
    edgeTarget_unitSquare := ht'
    idle_unitSource := hg
    unitSquare_eq := congrArg SSet.π₀.mk (S₁.imageAt_left fstLabel (by decide))
    sourceIso := s
    targetIso := t
    map_eq := hst }⟩

end CobordismLow.DimensionTwo.DualPart
