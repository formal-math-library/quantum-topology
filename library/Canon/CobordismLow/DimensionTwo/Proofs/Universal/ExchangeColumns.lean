import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeSimplices
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# The pinned columns of the saddle passing a cusp

A map out of the bordisms of minima and saddles has values at the columns and squares of the
saddle passing a cusp.  The columns have pins: at the cut those carried from the left along the
strands on the side of the sign, so that the side left of the cut is idle, and on the right those
carried from the cut along the last strand.

## Main definitions

* `CobordismLow.DimensionTwo.DualPart.saddleValue`, `labelImage`: values and images.
* `CobordismLow.DimensionTwo.DualPart.leftPair`, `rightPair`, `rightInto`: the maps of labels.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_leftColumn`, `exists_middleColumn`,
  `exists_rightColumn`: the columns.
* `CobordismLow.DimensionTwo.DualPart.π₀_mk_rowAt_eq_of_degenerate`,
  `exists_π₀_mk_sheet`, `exists_π₀_mk_rightSquare`, `exists_π₀_mk_strand`: the idle values.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Sites.Exchange
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The value of a map out of the saddles at a labelled bordism. -/
abbrev saddleValue (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {m a b n : ℕ}
    (z : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌) :
    ((labelCells Z m _⦋a⦌) _⦋b⦌) _⦋n⦌ :=
  (Generation.vertexApp y (Local.Index.mk m (cellIndex a b))).app (op ⦋n⦌) z

/-- The image of pinned cells under a map of labels. -/
abbrev labelImage {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m') {a b n : ℕ}
    (c : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    ((pinned (labelCells Z m') _⦋a⦌) _⦋b⦌) _⦋n⦌ :=
  imageAt (pinnedMap (cellsMap 1 ((Functor.curry.obj Z).map φ))) c

/-- The labels left of the cut: the further sheet and the two of the saddle, for each sign. -/
abbrev leftPair : Fin 2 → (threeLabel ⟶ twoLabel) := ![foldLast, foldHead]

/-- The labels right of the cut: the two sheets of the fold and the further one, for each sign. -/
abbrev rightPair : Fin 2 → (threeLabel ⟶ twoLabel) := ![foldHead, foldLast]

/-- The labels far to the right: the place of the remaining sheet, for each sign. -/
abbrev rightInto : Fin 2 → (oneLabel ⟶ twoLabel) := ![inrLabel, inlLabel]

/-- Three sheets in the turned order, each with its own label. -/
abbrev turnedLabels (j : Fin 2) : Fin 3 → Option (Fin 3) := fun i ↦ some (turnBand j i)

/-- Only the last sheet, with one label. -/
abbrev lastSheet : Fin 3 → Option (Fin 1) := ![none, none, some 0]

/-- All sheets with one label. -/
abbrev allSheets : Fin 3 → Option (Fin 1) := fun _ ↦ some 0

/-- The lines up to the cut. -/
abbrev leftLines : Fin 2 →o Fin 3 := (Fin.castSuccOrderEmb : Fin 2 ↪o Fin 3).toOrderHom

/-- The lines from the cut on. -/
abbrev rightLines : Fin 2 →o Fin 3 := (Fin.succOrderEmb 2).toOrderHom

/-- The lines up to the cut are at most the cut. -/
theorem leftLines_le : ∀ i, leftLines i ≤ 1 := by decide

/-- The lines from the cut on are at least the cut. -/
theorem le_rightLines : ∀ i, 1 ≤ rightLines i := by decide

/-- The one line of a column lies on both sides. -/
theorem const_le {c : Fin 3} (hc : c ≤ 1) {n : ℕ} :
    ∀ i : Fin n, (OrderHom.const _ c : Fin n →o Fin 3) i ≤ 1 ∧
      (OrderHom.const _ c : Fin n →o Fin 3) i ≤ 1 :=
  fun _ ↦ ⟨hc, hc⟩

/-- The one line of a column from the cut on. -/
theorem le_const {c : Fin 3} (hc : 1 ≤ c) {n : ℕ} :
    ∀ i : Fin n, 1 ≤ (OrderHom.const _ c : Fin n →o Fin 3) i ∧
      1 ≤ (OrderHom.const _ c : Fin n →o Fin 3) i :=
  fun _ ↦ ⟨hc, hc⟩

section Natural

variable (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {m a b n : ℕ}
  (z : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌)

/-- Values commute with maps of labels. -/
theorem imageAt_saddleValue {m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m') :
    imageAt (cellsMap 1 ((Functor.curry.obj Z).map φ)) (saddleValue y z) =
      saddleValue y ((Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex a b))).app
        (op ⦋n⦌) z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Generation.vertexApp_naturality y
    (labelIndex φ (cellIndex a b))) (op ⦋n⦌)) z).symm

/-- Values commute with operators of the first direction. -/
theorem faceAt_saddleValue {a' : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) :
    faceAt α (saddleValue y z) = saddleValue y
      ((Generation.saddleSub.toDiagram.map (firstIndex m α b)).app (op ⦋n⦌) z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Generation.vertexApp_naturality y
    (firstIndex m α b)) (op ⦋n⦌)) z).symm

/-- Values commute with operators of the second direction. -/
theorem rowAt_saddleValue {b' : ℕ} (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    rowAt β (saddleValue y z) = saddleValue y
      ((Generation.saddleSub.toDiagram.map (secondIndex m a β)).app (op ⦋n⦌) z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Generation.vertexApp_naturality y
    (secondIndex m a β)) (op ⦋n⦌)) z).symm

/-- Values commute with maps of simplices of parameters. -/
theorem map_saddleValue {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    ((labelCells Z m _⦋a⦌) _⦋b⦌).map θ.op (saddleValue y z) =
      saddleValue y ((Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex a b))).map
        θ.op z) :=
  (ConcreteCategory.congr_hom
    ((Generation.vertexApp y (Local.Index.mk m (cellIndex a b))).naturality θ.op) z).symm

end Natural

section Images

variable {m m' m'' : ℕ} {a b n : ℕ}

/-- Forgetting pins commutes with maps of labels. -/
theorem imageAt_labelImage (φ : @Quiver.Hom SegalGamma _ m m')
    (c : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    imageAt (pinnedι _) (labelImage φ c) =
      imageAt (cellsMap 1 ((Functor.curry.obj Z).map φ)) (imageAt (pinnedι _) c) :=
  congrArg (fun t => ((t.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋n⦌) c)
    (pinnedMap_comp_pinnedι (cellsMap 1 ((Functor.curry.obj Z).map φ)))

/-- Images under maps of labels compose. -/
theorem labelImage_labelImage {φ : @Quiver.Hom SegalGamma _ m m'}
    {ψ : @Quiver.Hom SegalGamma _ m' m''} {χ : @Quiver.Hom SegalGamma _ m m''} (e : φ ≫ ψ = χ)
    (c : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    labelImage ψ (labelImage φ c) = labelImage χ c :=
  (congrArg (fun t => ((t.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋n⦌) c)
    (pinnedMap_cellsMap_comp (C := Functor.curry.obj Z) e)).symm

/-- The identity of labels keeps pinned cells. -/
theorem labelImage_id (c : ((pinned (labelCells Z m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    labelImage (@CategoryStruct.id SegalGamma _ m) c = c := by
  exact congrArg (fun t => ((t.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋n⦌) c)
    ((congrArg (fun t => pinnedMap (cellsMap 1 t))
      ((Functor.curry.obj Z).map_id (m : SegalGamma))).trans (pinnedMap_id (labelCells Z m)))

end Images

section Degenerate

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a : ℕ}

/-- The rows of a square in the component of a degenerate one lie in one component. -/
theorem π₀_mk_rowAt_eq_of_degenerate {k : ((Y _⦋a⦌) _⦋1⦌) _⦋0⦌} {u : ((Y _⦋a⦌) _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk k = SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u)) (i : Fin 2) :
    SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) k) = SSet.π₀.mk u := by
  refine (π₀_mk_app_eq ((Y _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) h).trans
    (congrArg SSet.π₀.mk ?_)
  refine (congrArg (fun t => t.app (op ⦋0⦌) u) ((Y _⦋a⦌).map_comp
    (SimplexCategory.σ (0 : Fin 1)).op (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).symm.trans ?_
  rw [← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id]
  rfl

end Degenerate

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (y : (mapSpace Generation.saddleSub.toDiagram Z) _⦋0⦌) {v : Fin 2 → Fin 2 → ℝ}
  (hv : LinearIndependent ℝ v) (j : Fin 2)

/-- The value at the sheets far to the left, for a sign. -/
abbrev leftValue : ((labelCells Z 3 _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (leftMember hv (sideSign 0 j) (abs_sideSign_le j) (atStart 0) OrderHom.id some)

/-- The value at the sheets at the cut, for a sign. -/
abbrev middleValue : ((labelCells Z 3 _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (middleMember hv j (atStart 0) OrderHom.id (turnedLabels j))

/-- The value at the sheet far to the right, for a sign. -/
abbrev rightValue : ((labelCells Z 1 _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  saddleValue y (rightMember hv (sideSign 0 j) (abs_sideSign_le j) (atStart 0) OrderHom.id
    allSheets)

/-- The value at the strands over one line up to the cut. -/
abbrev strandValue (c : Fin 3) (hc : c ≤ 1) : ((labelCells Z 3 _⦋0⦌) _⦋0⦌) _⦋0⦌ :=
  saddleValue y (strandMember hv j (atStart 0) (OrderHom.const _ c) (OrderHom.const _ c)
    (const_le hc) (turnedLabels j))

/-- The row of a column on the side of a sign. -/
abbrev sideRow {W : SimplicialObject (SimplicialObject SSet.{0})} {a n : ℕ}
    (c : ((W _⦋a⦌) _⦋1⦌) _⦋n⦌) : ((W _⦋a⦌) _⦋0⦌) _⦋n⦌ :=
  rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel j)) c

/-- The side of the column far to the left is the end of the strands. -/
theorem sideCheck_leftValue : sideRow j (leftValue y hv j) = strandValue y hv j 0 (by decide) :=
  (rowAt_saddleValue y _ _).trans (congrArg (saddleValue y)
    (map_second_leftMember rfl rfl fun i ↦ congrArg some (turnBand_turnBand j i)))

/-- The side of the column at the cut is the end of the strands. -/
theorem sideCheck_middleValue : sideRow j (middleValue y hv j) = strandValue y hv j 1 le_rfl :=
  (rowAt_saddleValue y _ _).trans (congrArg (saddleValue y)
    (map_second_middleMember rfl rfl fun _ ↦ rfl))

/-- The moving strands from those left of the cut to those far to the left. -/
abbrev movingStrands : ((labelCells Z 3 _⦋1⦌) _⦋0⦌) _⦋1⦌ :=
  saddleValue y (strandMember hv j progress leftLines (OrderHom.const _ 0)
    (fun i ↦ ⟨leftLines_le i, Fin.zero_le _⟩) (turnedLabels j))

/-- The strands from the cut to the left. -/
abbrev strandPath : ((labelCells Z 3 _⦋0⦌) _⦋0⦌) _⦋1⦌ :=
  saddleValue y (strandMember hv j progress (OrderHom.const _ 1) (OrderHom.const _ 0)
    (fun _ ↦ ⟨le_rfl, Fin.zero_le _⟩) (turnedLabels j))

/-- The ends of the moving strands: those at the far left standing still and those from the cut. -/
theorem columnAt_movingStrands :
    columnAt 0 (movingStrands y hv j) =
        ((labelCells Z 3 _⦋0⦌) _⦋0⦌).map (SimplexCategory.σ (0 : Fin 1)).op
          (strandValue y hv j 0 (Fin.zero_le _)) ∧
      columnAt 1 (movingStrands y hv j) = strandPath y hv j := by
  constructor
  · refine (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).trans ?_
    refine (congrArg (saddleValue y) ?_).trans
      (map_saddleValue y _ (SimplexCategory.σ (0 : Fin 1))).symm
    refine Eq.trans ?_ (map_simplex_strandMember_still (n := 0) (n' := 1) (a := 0)
      (SimplexCategory.σ (0 : Fin 1))).symm
    refine map_first_strandMember _ (fun _ ↦ ?_) (Or.inr fun _ ↦ ?_)
    · exact ⟨rfl, rfl⟩
    · rfl
  · exact (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))).trans
      (congrArg (saddleValue y) (map_first_strandMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)))

/-- Strands left of the cut whose pins are carried along a lift of the moving strands are idle. -/
theorem π₀_mk_strands_eq_σ {L x : levelPoint (pinned (labelCells Z 3)) 0}
    (γ' : ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (hγ' : imageAt (pinnedι _) γ' = strandPath y hv j)
    (h₀ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ 0 γ' = L)
    {T : levelPoint (pinned (labelCells Z 3)) 1}
    (hT : imageAt (pinnedι _) T = saddleValue y (strandMember hv j (atStart 0) leftLines leftLines
      (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (turnedLabels j)))
    (hT₀ : columnAt 0 T = L) (hT₁ : columnAt 1 T = x)
    (h₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ 1 γ' = x) :
    SSet.π₀.mk T = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) L) := by
  have hend : ((labelCells Z 3 _⦋0⦌) _⦋0⦌).δ 0 (strandPath y hv j) =
      strandValue y hv j 0 (Fin.zero_le _) :=
    (map_saddleValue y _ _).trans (congrArg (saddleValue y) (map_simplex_strandMember 0 rfl))
  have hL : imageAt (pinnedι _) L = strandValue y hv j 0 (Fin.zero_le _) :=
    h₀ ▸ (SSet.δ_naturality_apply _ 0 γ').trans ((congrArg _ hγ').trans hend)
  let L₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌) _⦋1⦌ :=
    ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).map (SimplexCategory.σ (0 : Fin 1)).op L
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_columns (Y := labelCells Z 3) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (movingStrands y hv j) ![L₁, γ'] fun i => by
    fin_cases i
    · exact (ConcreteCategory.congr_hom
        ((((pinnedι _).app (op ⦋0⦌)).app (op ⦋0⦌)).naturality
          (SimplexCategory.σ (0 : Fin 1)).op) L).trans
        ((congrArg (((labelCells Z 3 _⦋0⦌) _⦋0⦌).map (SimplexCategory.σ (0 : Fin 1)).op) hL).trans
          (columnAt_movingStrands y hv j).1.symm)
    · exact hγ'.trans (columnAt_movingStrands y hv j).2.symm
  have hδ : ∀ (k : Fin 2) (i : Fin 2), columnAt i
      (((pinned (labelCells Z 3) _⦋1⦌) _⦋0⦌).δ k Γ) =
        ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ k ((![L₁, γ'] : Fin 2 → _) i) :=
    fun k i => (SSet.δ_naturality_apply _ k Γ).trans
      (congrArg (((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ k) (hΓv i))
  have hδι : ∀ k : Fin 2, imageAt (pinnedι _) (((pinned (labelCells Z 3) _⦋1⦌) _⦋0⦌).δ k Γ) =
      ((labelCells Z 3 _⦋1⦌) _⦋0⦌).δ k (movingStrands y hv j) :=
    fun k => (SSet.δ_naturality_apply _ k Γ).trans (congrArg _ hΓ)
  refine SSet.π₀.sound (SSet.Edge.mk Γ ?_ ?_)
  · refine pinned_point_ext ((hδι 1).trans (Eq.trans ?_ hT.symm)) fun i => (hδ 1 i).trans ?_
    · refine (map_saddleValue y _ _).trans (congrArg (saddleValue y) ?_)
      exact map_simplex_strandMember (l₂ := leftLines) 1 rfl
    · fin_cases i
      · exact (SSet.δ_comp_σ_succ_apply (0 : Fin 1) L).trans hT₀.symm
      · exact h₁.trans hT₁.symm
  · refine pinned_point_ext ((hδι 0).trans ?_) fun i => (hδ 0 i).trans ?_
    · refine Eq.trans ?_ (faceAt_imageAt (pinnedι _) (SimplexCategory.σ (0 : Fin 1)) L)
      refine Eq.trans ?_ (congrArg (faceAt (SimplexCategory.σ (0 : Fin 1))) hL).symm
      refine Eq.trans ?_ (faceAt_saddleValue y _ _).symm
      refine (map_saddleValue y _ _).trans (congrArg (saddleValue y) ?_)
      refine Eq.trans (map_simplex_strandMember (l₂ := OrderHom.const _ 0)
        (hl₂ := const_le (Fin.zero_le _)) 0 rfl) (Eq.symm ?_)
      exact map_first_strandMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)
    · refine Eq.trans ?_ ((columnAt_faceAt (SimplexCategory.σ (0 : Fin 1)) i L).trans
        (columnAt_self _ L)).symm
      fin_cases i
      · exact SSet.δ_comp_σ_self_apply (0 : Fin 1) L
      · exact h₀

section Columns

variable (hF : Canon.IsInjectivelyFibrant Z)
include hF hZ

/-- A column has pins over given pins of one of its ends. -/
theorem exists_column {m : ℕ} (i : Fin 2) (w : ((labelCells Z m _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (x : levelPoint (pinned (labelCells Z m)) 0)
    (hx : imageAt (pinnedι _) x = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) w) :
    ∃ c, imageAt (pinnedι _) c = w ∧ rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) c = x :=
  exists_pinned_column _ (rlp_map_column (m := m) hF hZ _
    (Function.injective_of_subsingleton (α := Fin 1) _)) w x hx

/-- **The column far to the left.** -/
theorem exists_leftColumn : ∃ c, imageAt (pinnedι _) c = leftValue y hv j := by
  obtain ⟨x, hx⟩ := exists_pinned_vertex (isSegalSpace_cells_row hZ (3 : ℕ))
    (isSegalSpace_cells_column hZ (3 : ℕ)) (sideRow j (leftValue y hv j))
  obtain ⟨c, hc, -⟩ := exists_column hZ hF (sideLevel j) _ x hx
  exact ⟨c, hc⟩

/-- **The column at the cut.** Its pins are carried from the left along the strands, so the
strands on the side of the sign, pinned by the two columns, are idle. -/
theorem exists_middleColumn {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : imageAt (pinnedι _) cL = leftValue y hv j) :
    ∃ cM, imageAt (pinnedι _) cM = middleValue y hv j ∧ columnMark cM = columnMark cL ∧
      ∃ T : levelPoint (pinned (labelCells Z 3)) 1,
        imageAt (pinnedι _) T = saddleValue y (strandMember hv j (atStart 0) leftLines leftLines
          (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (turnedLabels j)) ∧
        columnAt 0 T = sideRow j cL ∧ columnAt 1 T = sideRow j cM ∧
        SSet.π₀.mk T = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) (sideRow j cL)) := by
  let hrows := isSegalSpace_cells_row hZ (3 : ℕ)
  let hcols := isSegalSpace_cells_column hZ (3 : ℕ)
  let L : levelPoint (pinned (labelCells Z 3)) 0 := sideRow j cL
  have hL' : imageAt (pinnedι _) L = strandValue y hv j 0 (by decide) :=
    (rowAt_imageAt _ _ _).symm.trans ((congrArg (sideRow j) hL).trans (sideCheck_leftValue y hv j))
  -- the strands from the cut to the left
  let γ : ((labelCells Z 3 _⦋0⦌) _⦋0⦌) _⦋1⦌ := saddleValue y (strandMember hv j progress
    (OrderHom.const _ 1) (OrderHom.const _ 0) (fun _ ↦ ⟨le_rfl, Fin.zero_le _⟩) (turnedLabels j))
  have hγ₀ : ((labelCells Z 3 _⦋0⦌) _⦋0⦌).δ 0 γ = strandValue y hv j 0 (by decide) :=
    (map_saddleValue y _ _).trans (congrArg (saddleValue y) (map_simplex_strandMember 0 rfl))
  have hγ₁ : ((labelCells Z 3 _⦋0⦌) _⦋0⦌).δ 1 γ = strandValue y hv j 1 le_rfl :=
    (map_saddleValue y _ _).trans (congrArg (saddleValue y) (map_simplex_strandMember 1 rfl))
  obtain ⟨γ', hγ', hγ'₀, hmark, hmarks⟩ := exists_path_lift hrows 0 γ L (hγ₀.trans hL'.symm)
  let xM := ((pinned (labelCells Z 3) _⦋0⦌) _⦋0⦌).δ 1 γ'
  have hxM : imageAt (pinnedι _) xM = strandValue y hv j 1 le_rfl :=
    (SSet.δ_naturality_apply _ 1 γ').trans ((congrArg _ hγ').trans hγ₁)
  obtain ⟨cM, hM, hMx⟩ := exists_column hZ hF (sideLevel j) (middleValue y hv j) xM
    (hxM.trans (sideCheck_middleValue y hv j).symm)
  refine ⟨cM, hM, ?_, ?_⟩
  · exact (columnMark_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel j)) cM).symm.trans
      ((congrArg columnMark hMx).trans ((hmarks 1).trans (columnMark_rowAt _ cL)))
  obtain ⟨T, hT, hTv⟩ := exists_pinned_point (Y := labelCells Z 3)
    (saddleValue y (strandMember hv j (atStart 0) leftLines leftLines
      (fun i ↦ ⟨leftLines_le i, leftLines_le i⟩) (turnedLabels j))) ![L, xM] fun i => by
    refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
    fin_cases i
    · exact hL'.trans (congrArg (saddleValue y)
        (map_first_strandMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)).symm)
    · exact hxM.trans (congrArg (saddleValue y)
        (map_first_strandMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)).symm)
  exact ⟨T, hT, hTv 0, (hTv 1).trans hMx.symm,
    π₀_mk_strands_eq_σ y hv j γ' hγ' hγ'₀ hT (hTv 0) (hTv 1) rfl⟩

/-- **The column far to the right.** Its pins are carried from the cut along the last strand. -/
theorem exists_rightColumn {cM : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hM : imageAt (pinnedι _) cM = middleValue y hv 0) :
    ∃ cR, imageAt (pinnedι _) cR = rightValue y hv 0 ∧
      columnMark cR = HigherCat.Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map lastLabel))
        (columnMark cM) := by
  let hrows := isSegalSpace_cells_row hZ (1 : ℕ)
  let x₁ : levelPoint (pinned (labelCells Z 1)) 0 := labelImage lastLabel (sideRow 0 cM)
  -- the square right of the cut with the last sheet alone
  let S : ((labelCells Z 1 _⦋1⦌) _⦋1⦌) _⦋0⦌ := saddleValue y (rightSquare hv 0 (atStart 0)
    rightLines le_rightLines OrderHom.id lastSheet)
  let last : Fin 2 → ((labelCells Z 1 _⦋0⦌) _⦋0⦌) _⦋0⦌ := fun i ↦ saddleValue y
    (lastMember hv 0 (atStart 0) (OrderHom.const _ (rightLines i)) (OrderHom.const _ (rightLines i))
      (le_const (le_rightLines i)) lastSheet ⟨rfl, rfl⟩)
  have hS : ∀ i, last i = sideRow 0 (columnAt i S) := fun i => by
    refine Eq.trans ?_ (columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel 0)) i S)
    refine Eq.trans ?_ (congrArg (columnAt i) ((rowAt_saddleValue y _ _).trans
      (congrArg (saddleValue y) (map_second_rightSquare (h := ⟨rfl, rfl⟩) rfl)))).symm
    exact (congrArg (saddleValue y) (map_first_lastMember _ (fun _ ↦ ⟨rfl, rfl⟩)
      (Or.inl rfl)).symm).trans (faceAt_saddleValue y _ _).symm
  have hx₁ : imageAt (pinnedι _) x₁ = last 0 := by
    refine (imageAt_labelImage _ _).trans ?_
    refine (congrArg (imageAt _) ((rowAt_imageAt _ _ _).symm.trans
      (congrArg (sideRow 0) hM))).trans ((rowAt_imageAt _ _ _).symm.trans ?_)
    refine Eq.trans (congrArg (sideRow 0) ?_) (hS 0).symm
    exact ((imageAt_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_label_middleMember (f' := lastSheet) _ (by decide)))).trans
        ((congrArg (saddleValue y) (map_first_rightSquare_zero rfl (by decide)).symm).trans
          (faceAt_saddleValue y _ _).symm)
  have hend : ∀ i : Fin 2, ((labelCells Z 1 _⦋0⦌) _⦋0⦌).δ i (saddleValue y
      (lastMember hv 0 progress (OrderHom.const _ 2) (OrderHom.const _ 1)
        (fun _ ↦ ⟨Fin.le_last _, le_rfl⟩) lastSheet ⟨rfl, rfl⟩)) = last i := fun i =>
    (map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_lastMember i (by fin_cases i <;> rfl)))
  obtain ⟨γ', hγ', -, -, hmarks⟩ := exists_path_lift hrows 0 _ x₁ ((hend 0).trans hx₁.symm)
  have hR : imageAt (pinnedι _) (((pinned (labelCells Z 1) _⦋0⦌) _⦋0⦌).δ 1 γ') =
      sideRow 0 (rightValue y hv 0) := by
    refine (SSet.δ_naturality_apply _ 1 γ').trans (((congrArg _ hγ').trans (hend 1)).trans
      ((hS 1).trans (congrArg (sideRow 0) ?_)))
    exact (faceAt_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_first_rightSquare_one rfl rfl))
  obtain ⟨cR, hcR, hside⟩ := exists_column hZ hF (sideLevel 0) _ _ hR
  refine ⟨cR, hcR, ?_⟩
  exact (columnMark_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (sideLevel 0)) cR).symm.trans
    ((congrArg columnMark hside).trans ((hmarks 1).trans ((columnMark_imageAt _ _).trans
      (congrArg _ (columnMark_rowAt _ cM)))))

end Columns

section Idle

variable {m : ℕ} [NeZero m] {f : Fin 3 → Option (Fin m)}

/-- Without the saddle the square left of the cut is idle. -/
theorem exists_π₀_mk_sheet (hf : f 1 = none) : ∃ u,
    SSet.π₀.mk (saddleValue y (leftSquare hv j (atStart 0) leftLines leftLines_le OrderHom.id f
      (Or.inl fun _ ↦ rfl))) = SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  refine ⟨saddleValue y (leftSquare hv j (atEnd 0) leftLines leftLines_le (OrderHom.const _ 0) f
    (Or.inr hf)), SSet.π₀.sound (SSet.Edge.mk (saddleValue y (leftSquare hv j progress leftLines
      leftLines_le OrderHom.id f (Or.inr hf))) ?_ ?_)⟩
  · exact (map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_leftSquare _ fun x ↦ progress_map 1 x))
  · exact ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_leftSquare (h' := Or.inr hf) _ fun x ↦ progress_map 0 x))).trans
      ((congrArg (saddleValue y) (map_second_leftSquare_end (h := hf) _).symm).trans
        (rowAt_saddleValue y _ _).symm)

/-- The square right of the cut is idle. -/
theorem exists_π₀_mk_rightSquare : ∃ u,
    SSet.π₀.mk (saddleValue y (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id
      f)) = SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  refine ⟨saddleValue y (rightSquare hv j (atEnd 0) rightLines le_rightLines (OrderHom.const _ 0)
    f), SSet.π₀.sound (SSet.Edge.mk (saddleValue y (rightSquare hv j progress rightLines le_rightLines
      OrderHom.id f)) ?_ ?_)⟩
  · exact (map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_rightSquare _ fun x ↦ progress_map 1 x))
  · exact ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_rightSquare _ fun x ↦ progress_map 0 x))).trans
      ((congrArg (saddleValue y) (map_second_rightSquare_end _).symm).trans
        (rowAt_saddleValue y _ _).symm)

/-- The last sheet right of the cut is a degenerate strand. -/
theorem exists_π₀_mk_strand (hf : f 0 = none ∧ f 1 = none) (i : Fin 2) : ∃ x,
    SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (saddleValue y (rightSquare hv j
      (atStart 0) rightLines le_rightLines OrderHom.id f))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  obtain ⟨u, hu⟩ := exists_π₀_mk_rightSquare y hv j (f := f)
  refine ⟨saddleValue y (lastMember hv j (atStart 0) (OrderHom.const _ 1) (OrderHom.const _ 1)
    (le_const le_rfl) f hf), ((π₀_mk_rowAt_eq_of_degenerate hu i).trans
      (π₀_mk_rowAt_eq_of_degenerate hu (sideLevel j)).symm).trans ?_⟩
  refine (congrArg SSet.π₀.mk ((rowAt_saddleValue y _ _).trans (congrArg (saddleValue y)
    (map_second_rightSquare (h := hf) rfl)))).trans ?_
  refine SSet.π₀.sound (SSet.Edge.mk (saddleValue y (lastMember hv j progress rightLines (OrderHom.const _ 1)
    (fun q ↦ ⟨le_rightLines q, le_rfl⟩) f hf)) ?_ ?_)
  · exact (map_saddleValue y _ _).trans (congrArg (saddleValue y) (map_simplex_lastMember 1 rfl))
  · exact ((map_saddleValue y _ _).trans (congrArg (saddleValue y)
      (map_simplex_lastMember (l₂ := OrderHom.const _ 1) (hl₂ := le_const le_rfl) 0 rfl))).trans
          ((congrArg (saddleValue y)
        (map_first_lastMember _ (fun _ ↦ ⟨rfl, rfl⟩) (Or.inl rfl)).symm).trans
        (faceAt_saddleValue y _ _).symm)

end Idle

end CobordismLow.DimensionTwo.DualPart
