/-
The saddles of the two signs have two different arrows across them together.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleReadings
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SidesExchange
import Canon.FusionFieldTheory.Proofs.Extension.SaddleRelation
import Canon.FusionFieldTheory.Proofs.Extension.SignPaths
import Canon.FusionFieldTheory.Proofs.Extension.SignValuePath

/-!
# The saddle step

A saddle passing a cusp gives for either sign a square of pairs, the saddle in its first
component, beside an elbow. Their outer squares are the ends of a path of pinned oriented squares
along the sign, so the values on their rows agree along it. So, when closing by either elbow keeps
two different arrows, two different arrows pass across pinned squares over the two saddles
together.

## Main definitions

* `FusionFieldTheory.Extension.ClosesFirst`, `ClosesSecond`: closing by the elbows of the signs.

## Main results

* `FusionFieldTheory.Extension.exists_outerPins`: **the path of outer squares as members.**
* `FusionFieldTheory.Extension.haveSameTwoCells_saddles`: **the saddle step.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Sites.Exchange
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)

/-- **The path of outer squares as members**: over paths of the end columns along the sign the
outer squares of the two signs are the ends of a path of pinned oriented squares. -/
theorem exists_outerPins {cL₀ cL₁ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR₀ cR₁ : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (γL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋1⦌)
    (γR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋1⦌)
    (hL : imageAt (pinnedι _) γL = saddleValue (saddleReading G) (leftMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id some))
    (hR : imageAt (pinnedι _) γR = saddleValue (saddleReading G) (rightMember hv edgeSign
      abs_edgeSign_le (atStart 1) OrderHom.id allSheets))
    (hγ : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 1 γL = cL₀ ∧
      ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌).δ 0 γL = cL₁ ∧
      ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 1 γR = cR₀ ∧
      ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌).δ 0 γR = cR₁)
    (S₀ : SignSquares (saddleReading G) hv 0 cL₀ cR₀)
    (S₁ : SignSquares (saddleReading G) hv 1 cL₁ cR₁)
    {zT₀ zT₁ : ((orientedMembers h 1).Pins 2 1) _⦋0⦌}
    (hT₀ : IsSaddlePins h S₀.total (totalMember hv (sideSign 0 0) (abs_sideSign_le 0)
      (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq 0 x) OrderHom.id allSheets) zT₀)
    (hT₁ : IsSaddlePins h S₁.total (totalMember hv (sideSign 0 1) (abs_sideSign_le 1)
      (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq 1 x) OrderHom.id allSheets) zT₁) :
    ∃ z : ((orientedMembers h 1).Pins 1 1) _⦋1⦌,
      ((orientedMembers h 1).Pins 1 1).δ 1 z = ((orientedMembers h 1).pinMap
        (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT₀ ∧
      ((orientedMembers h 1).Pins 1 1).δ 0 z = ((orientedMembers h 1).pinMap
        (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT₁ := by
  let y := saddleReading G
  obtain ⟨hL₀, hL₁, hR₀, hR₁⟩ := hγ
  let g : Fin 2 → ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋1⦌ := ![labelImage foldThree γL, γR]
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_columns (Y := labelCells Z 1) (a := op ⦋1⦌) (b := op ⦋1⦌)
    (saddleValue y (totalMember hv edgeSign abs_edgeSign_le endLines
      (fun _ i h ↦ absurd h (endLines_ne i)) OrderHom.id allSheets)) g fun i => by
    refine Eq.trans ?_ (faceAt_saddleValue y _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).symm
    fin_cases i
    · refine ((imageAt_labelImage _ γL).trans ((congrArg (imageAt _) hL).trans
        ((imageAt_saddleValue y _ _).trans (congrArg (saddleValue y)
          (map_label_leftMember foldThree foldThree_labels))))).trans
        (congrArg (saddleValue y) (Eq.symm ?_))
      exact map_first_totalMember_left rfl fun _ ↦ rfl
    · refine hR.trans (congrArg (saddleValue y) (Eq.symm ?_))
      exact map_first_totalMember_right rfl fun _ ↦ rfl
  obtain ⟨z, hz⟩ := exists_isSaddlePins h hΓ
  refine ⟨z, ?_, ?_⟩
  · refine (orientedMembers h 1).pins_ext ((SSet.δ_naturality_apply _ 1 z).trans ?_)
      ((SSet.δ_naturality_apply _ 1 z).trans ?_)
    · refine (congrArg _ hz.1).trans (Eq.trans (pinned_grid_ext ?_ fun i => ?_)
        (hT₀.face (SimplexCategory.δ (1 : Fin 3))).1.symm)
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
    · refine (congrArg _ hz.2).trans (Eq.trans ((SSet.δ_naturality_apply _ 1 _).symm.trans
        (congrArg _ ?_)) (hT₀.face (SimplexCategory.δ (1 : Fin 3))).2.symm)
      exact (map_simplex_totalMember (s' := sideSign 0 0) (hs' := abs_sideSign_le 0)
          (hl' := fun _ i h ↦ absurd h (endLines_ne i)) _ fun x ↦ edgeSign_map 1 x).trans
        (map_first_totalMember (l₂ := endLines) (SimplexCategory.δ (1 : Fin 3)) fun _ ↦ rfl).symm
  · refine (orientedMembers h 1).pins_ext ((SSet.δ_naturality_apply _ 0 z).trans ?_)
      ((SSet.δ_naturality_apply _ 0 z).trans ?_)
    · refine (congrArg _ hz.1).trans (Eq.trans (pinned_grid_ext ?_ fun i => ?_)
        (hT₁.face (SimplexCategory.δ (1 : Fin 3))).1.symm)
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
    · refine (congrArg _ hz.2).trans (Eq.trans ((SSet.δ_naturality_apply _ 0 _).symm.trans
        (congrArg _ ?_)) (hT₁.face (SimplexCategory.δ (1 : Fin 3))).2.symm)
      exact (map_simplex_totalMember (s' := sideSign 0 1) (hs' := abs_sideSign_le 1)
          (hl' := fun _ i h ↦ absurd h (endLines_ne i)) _ fun x ↦ edgeSign_map 0 x).trans
        (map_first_totalMember (l₂ := endLines) (SimplexCategory.δ (1 : Fin 3)) fun _ ↦ rfl).symm

variable {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u₂ : levelPoint (pinned (labelCells Z 2)) 0}
  (hW₂ : IsStrictBoundary φ W 2 h₂) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {ι : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : ι ≫ s = 𝟙 _) (ht : ι ≫ t = 𝟙 _) {e : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e)

/-- **Closing by the elbow of sign one** keeps two different arrows. -/
def ClosesFirst : Prop :=
  ∀ (M : LabelBicat hZ threeLabel) {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (S : SignSquares (saddleReading G) hv 0 cL cR)
    (_ : columnAt 1 S.left = labelImage (leftPair 0) S.middle ∧
      columnAt 1 S.right = labelImage (rightInto 0) cR)
    (_ : (labelMap hZ unitLabel).obj ((labelMap hZ lastLabel).obj M) = e)
    (_ : columnMark cL = M.mark)
    (_ : columnMark cR = ((labelMap hZ lastLabel).obj M).mark)
    {z : ((orientedMembers h 2).Pins 1 1) _⦋0⦌}
    (_ : IsSaddlePins h (labelImage TensorObj.swapLabel S.left) (leftSquare hv 0 (atStart 0)
      leftLines leftLines_le OrderHom.id
      (fun i ↦ (leftLabels 0 i).bind (labelFun TensorObj.swapLabel)) (Or.inl fun _ ↦ rfl)) z)
    {zT : ((orientedMembers h 1).Pins 2 1) _⦋0⦌}
    (_ : IsSaddlePins h S.total (totalMember hv (sideSign 0 0) (abs_sideSign_le 0)
      (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq 0 x) OrderHom.id allSheets) zT)
    {θ θ' : (outerRightTensor M).swap.pair ⟶ (outerRightTensor M).swap.pair}
    (pr : (orientedMembers h 2).PairReading hW₂ hu₂ hF ue (outerRightTensor M).swap z θ θ')
    (_ : edgeSource _ (labelImage TensorObj.swapLabel S.left) = θ.edge)
    {k : (outerLeftTensor M).pair ⟶ (unitFirst ((labelMap hZ lastLabel).obj M)).pair}
    (_ : edgeSource _ S.right = k.edge) {fo₀ fo : e ⟶ (labelMap hZ lastLabel).obj M}
    (τ : fo₀ ≅ fo) (Vg : (labelHom hZ gammaFold ue.fold_eq
        (outerRightTensor M).swap.fold_eq).obj pr.Q ≫
      (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst _).fold_eq).obj k ⟶ fo₀),
    IsRowValue W (labelPin gammaFold u₂) (((orientedMembers h 1).squareRow 0 ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) (((orientedMembers h 1).pinMap
        (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) Vg →
    ∀ Y Y', HasTwoCells hA hs ht
        (bendValue ue (outerRightTensor M).swap _ _ (elbowValue ue _ _ pr.P' (Iso.refl _)
          ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) (pr.elbow τ Vg))
          (θ := (labelHom hZ fstLabel (outerRightTensor M).swap.fst_eq
            (outerRightTensor M).swap.fst_eq).obj θ) Y)
        (bendValue ue (outerRightTensor M).swap _ _ (elbowValue ue _ _ pr.P' (Iso.refl _)
          ((TensorObj.pairIso (outerLeftTensor M) (unitFirst _)).app k) (pr.elbow τ Vg)) Y') ↔
      HasTwoCells hA hs ht Y Y'

/-- **Closing by the elbow of sign minus one** keeps two different arrows. -/
def ClosesSecond : Prop :=
  ∀ (M : LabelBicat hZ threeLabel) {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (S : SignSquares (saddleReading G) hv 1 cL cR)
    (_ : columnAt 1 S.left = labelImage (leftPair 1) S.middle ∧
      columnAt 1 S.right = labelImage (rightInto 1) cR)
    (_ : (labelMap hZ unitLabel).obj ((labelMap hZ lastLabel).obj M) = e)
    (_ : columnMark cL = M.mark)
    (_ : columnMark cR = ((labelMap hZ lastLabel).obj M).mark)
    {z : ((orientedMembers h 2).Pins 1 1) _⦋0⦌}
    (_ : IsSaddlePins h S.left (leftSquare hv 1 (atStart 0) leftLines leftLines_le OrderHom.id
      (leftLabels 1) (Or.inl fun _ ↦ rfl)) z)
    {zT : ((orientedMembers h 1).Pins 2 1) _⦋0⦌}
    (_ : IsSaddlePins h S.total (totalMember hv (sideSign 0 1) (abs_sideSign_le 1)
      (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq 1 x) OrderHom.id allSheets) zT)
    {θ θ' : (outerLeftTensor M).pair ⟶ (outerLeftTensor M).pair}
    (pr : (orientedMembers h 2).PairReading hW₂ hu₂ hF ue (outerLeftTensor M) z θ θ')
    (_ : edgeSource _ S.left = θ.edge)
    {k : (outerRightTensor M).pair ⟶ (unitLast ((labelMap hZ lastLabel).obj M)).pair}
    (_ : edgeSource _ S.right = k.edge) {fo₀ fo : e ⟶ (labelMap hZ lastLabel).obj M}
    (τ : fo₀ ≅ fo) (Vg : (labelHom hZ gammaFold ue.fold_eq
        (outerLeftTensor M).fold_eq).obj pr.Q ≫
      (labelHom hZ gammaFold (outerRightTensor M).fold_eq (unitLast _).fold_eq).obj k ⟶ fo₀),
    IsRowValue W (labelPin gammaFold u₂) (((orientedMembers h 1).squareRow 0 ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) (((orientedMembers h 1).pinMap
        (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) Vg →
    ∀ Y Y', HasTwoCells hA hs ht
        (bendValue ue (outerLeftTensor M) _ _ (elbowValue ue _ _ pr.P' (Iso.refl _)
          ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app k) (pr.elbow τ Vg))
          (θ := (labelHom hZ fstLabel (outerLeftTensor M).fst_eq
            (outerLeftTensor M).fst_eq).obj θ) Y)
        (bendValue ue (outerLeftTensor M) _ _ (elbowValue ue _ _ pr.P' (Iso.refl _)
          ((TensorObj.pairIso (outerRightTensor M) (unitLast _)).app k) (pr.elbow τ Vg)) Y') ↔
      HasTwoCells hA hs ht Y Y'

/-- Two different arrows across a pinned square of the oriented members for equal heads. -/
private theorem hasSquareTwoCells_congr {u u' : levelPoint (pinned (diagramCells Z)) 0}
    (e₀ : u = u') (hW : IsStrictBoundary φ W 1 h₁) (hu : imageAt (pinnedι _) u = headValue h₁ 0)
    (hu' : imageAt (pinnedι _) u' = headValue h₁ 0)
    (c : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht c e ↔
      (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu' hF hs ht c e := by
  subst e₀
  rfl

set_option maxHeartbeats 1600000 in
/-- **The saddle step.** When closing by either elbow keeps two different arrows, two different
arrows pass across pinned squares over the saddles of the two signs together. -/
theorem haveSameTwoCells_saddles (hW₁ : IsStrictBoundary φ W 1 h₁)
    {u : levelPoint (pinned (diagramCells Z)) 0} (hu : imageAt (pinnedι _) u = headValue h₁ 0)
    (hfst : labelPin fstLabel u₂ = u) (hsnd : labelPin sndLabel u₂ = u)
    (hfold : labelPin gammaFold u₂ = u) (hue₂ : markOf (pinnedMark _) u₂ = ue.pair.mark)
    (hue : markOf (pinnedMark _) u = e.mark) {p : levelPoint (labelCells Z 0) 0}
    (hp : HigherCat.Bridge.mapPoint (HigherCat.Bridge.cellsMap 1 ((Functor.curry.obj Z).map
      (SegalGamma.unitHom (1 : ℕ)))) p = e.mark)
    (hfirst : ClosesFirst (hA := hA) h hv hW₂ hu₂ hF hs ht ue)
    (hsecond : ClosesSecond (hA := hA) h hv hW₂ hu₂ hF hs ht ue) :
    HaveSameTwoCells (hA := hA) h hW₁ hu hF hs ht
      ((saddleOriented.app _).app (op ⦋0⦌) (saddleMember hv 0))
      ((saddleOriented.app _).app (op ⦋0⦌) (saddleMember hv 1)) e := by
  subst hfold
  obtain ⟨M, γL, γR, cL₀, cL₁, cR₀, cR₁, S₀, S₁, hc₀, hc₁, hγ, ⟨hγL, hγR⟩, -, hM₀, hM₁, hR₀,
      hR₁, hM⟩ :=
    exists_signSquares_paths hZ (saddleReading G) hv hF p
  have hzero : (labelMap hZ unitLabel).obj ((labelMap hZ lastLabel).obj M) = e := by
    refine (labelMap_obj_comp hZ (h := gammaToZero 3 ≫ SegalGamma.unitHom (1 : ℕ))
      (SegalGamma.hom_ext (by decide +revert)) M).symm.trans (congrArg MarkedBicat.mk ?_)
    exact (congrArg (fun t ↦ HigherCat.Bridge.mapPoint (HigherCat.Bridge.cellsMap 1 t) M.mark)
      ((Functor.curry.obj Z).map_comp _ _)).trans ((congrArg _ hM).trans hp)
  obtain ⟨hl₀, hr₀, hr₀'⟩ := S₀.columnMark_sides M hM₀ hR₀
  obtain ⟨hl₁, hr₁, hr₁'⟩ := S₁.columnMark_sides M hM₁ hR₁
  obtain ⟨ho₀, ho₀'⟩ := S₀.columnMark_long M hM₀ hR₀
  obtain ⟨ho₁, ho₁'⟩ := S₁.columnMark_long M hM₁ hR₁
  have hsw : ∀ i, columnMark (columnAt i (labelImage TensorObj.swapLabel S₀.left)) =
      (outerRightTensor M).swap.pair.mark := fun i ↦
    (congrArg columnMark (columnAt_imageAt _ i S₀.left)).trans ((columnMark_imageAt _ _).trans
      ((congrArg _ (hl₀ i)).trans (mark_labelMap_obj _ _).symm))
  let θ : Fin 2 → ((outerRightTensor M).swap.pair ⟶ (outerRightTensor M).swap.pair) := fun j ↦
    rowArr (C := Functor.curry.obj Z) (labelImage TensorObj.swapLabel S₀.left) j (hsw 0) (hsw 1)
  let k : Fin 2 → ((outerLeftTensor M).pair ⟶ (unitFirst ((labelMap hZ lastLabel).obj M)).pair) :=
    fun j ↦ rowArr (C := Functor.curry.obj Z) S₀.right j hr₀ hr₀'
  let l : Fin 2 → ((labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M) := fun j ↦
    rowArr (C := Functor.curry.obj Z) (squareImage (SimplexCategory.δ (1 : Fin 3)) S₀.total) j
      ho₀ ho₀'
  let χ : Fin 2 → ((outerLeftTensor M).pair ⟶ (outerLeftTensor M).pair) := fun j ↦
    rowArr (C := Functor.curry.obj Z) S₁.left j (hl₁ 0) (hl₁ 1)
  let n : Fin 2 → ((outerRightTensor M).pair ⟶ (unitLast ((labelMap hZ lastLabel).obj M)).pair) :=
    fun j ↦ rowArr (C := Functor.curry.obj Z) S₁.right j hr₁ hr₁'
  let m : Fin 2 → ((labelMap hZ foldThree).obj M ⟶ (labelMap hZ lastLabel).obj M) := fun j ↦
    rowArr (C := Functor.curry.obj Z) (squareImage (SimplexCategory.δ (1 : Fin 3)) S₁.total) j
      ho₁ ho₁'
  obtain ⟨z₀, zT₀, d₀, hz₀, hT₀, hface₀, hd₀⟩ := exists_signPins h S₀ TensorObj.swapLabel
    (SegalGamma.hom_ext (by decide +revert)) (fun _ ↦ rfl) (by decide)
  obtain ⟨z₁, zT₁, d₁, hz₁', hT₁, hface₁, hd₁⟩ := exists_signPins h S₁ (𝟙 twoLabel)
    (Category.id_comp _) (f := leftLabels 1) (fun _ ↦ (bind_labelFun_id _).symm)
    (gammaFold_leftLabels 1)
  have hz₁ : IsSaddlePins h S₁.left (leftSquare hv 1 (atStart 0) leftLines leftLines_le
      OrderHom.id (leftLabels 1) (Or.inl fun _ ↦ rfl)) z₁ :=
    ⟨hz₁'.1.trans (labelImage_id S₁.left), hz₁'.2⟩
  have hL₀ : squareImage (SimplexCategory.δ (2 : Fin 3)) S₀.total =
      labelImage gammaFold (labelImage TensorObj.swapLabel S₀.left) :=
    S₀.face_left.trans (labelImage_labelImage (SegalGamma.hom_ext (by decide +revert))
      S₀.left).symm
  obtain ⟨⟨hf₀, hg₀⟩, hf₀', hg₀'⟩ := edgeOf_row_of_faces hL₀ S₀.face_right
    (outerRightTensor M).swap.fold_eq (outerRightTensor M).swap.fold_eq
    (outerLeftTensor M).fold_eq (unitFirst ((labelMap hZ lastLabel).obj M)).fold_eq
    (θ := θ 0) (θ' := θ 1) (k := k 0) (k' := k 1) rfl rfl rfl rfl
  obtain ⟨⟨hχ₀, hn₀⟩, hχ₀', hn₀'⟩ := edgeOf_row_of_faces S₁.face_left S₁.face_right
    (outerLeftTensor M).fold_eq (outerLeftTensor M).fold_eq
    (outerRightTensor M).fold_eq (unitLast ((labelMap hZ lastLabel).obj M)).fold_eq
    (θ := χ 0) (θ' := χ 1) (k := n 0) (k' := n 1) rfl rfl rfl rfl
  obtain ⟨⟨-, -, hl₀₀⟩, -, -, hl₀₁⟩ := edgeOf_of_rows S₀.total
  obtain ⟨⟨-, -, hm₀₀⟩, -, -, hm₀₁⟩ := edgeOf_of_rows S₁.total
  have hu₀ : imageAt (pinnedι _) (labelPin fstLabel u₂) = headValue h₁ 0 := hfst ▸ hu
  have hu₀' : imageAt (pinnedι _) (labelPin sndLabel u₂) = headValue h₁ 0 := hsnd ▸ hu
  obtain ⟨pr⟩ := nonempty_pairReading_first hW₂ hu₂ hF hW₁ hu₀' ue hue₂ S₀ hz₀
    (θ := θ 0) (θ' := θ 1) rfl rfl
  obtain ⟨pr'⟩ := nonempty_pairReading_second hW₂ hu₂ hF ue hue₂ S₁ hz₁
    (θ := χ 0) (θ' := χ 1) rfl rfl
  obtain ⟨f₀, f, U₀, U₀', τ, Vg, A', hVg, hU₀, hU₀', hω₀, hτ, hA₀, hV, hV'⟩ :=
    pr.exists_signValues (orientedLabelMap gammaFold h) hW₁ hu hue zT₀ hface₀ hT₀.1
      S₀.face_right d₀ hd₀ (v := outerLeftTensor M)
      (w' := unitFirst ((labelMap hZ lastLabel).obj M)) (k := k 0) (k' := k 1) (l := l 0)
      (l' := l 1) rfl rfl hf₀ hg₀ hl₀₀ hf₀' hg₀' hl₀₁
  obtain ⟨g₀, g, U₁, U₁', τ', Vg', B', hVg₁, hU₁, hU₁', hω₁, hτ', hB, hW, hW'⟩ :=
    pr'.exists_signValues (orientedLabelMap gammaFold h) hW₁ hu hue zT₁ hface₁ hT₁.1
      S₁.face_right d₁ hd₁ (v := outerRightTensor M)
      (w' := unitLast ((labelMap hZ lastLabel).obj M)) (k := n 0) (k' := n 1) (l := m 0)
      (l' := m 1) rfl rfl hχ₀ hn₀ hm₀₀ hχ₀' hn₀' hm₀₁
  obtain ⟨zΓ, hΓ₀, hΓ₁⟩ := exists_outerPins h hv γL γR hγL hγR hγ S₀ S₁ hT₀ hT₁
  obtain ⟨wa, wb, a, b, hab, ha, hb⟩ := (orientedMembers h 1).exists_pathValues hW₁ hu zΓ hΓ₀ hΓ₁
    (hT₀.face (SimplexCategory.δ (1 : Fin 3))).1 (hT₁.face (SimplexCategory.δ (1 : Fin 3))).1
    (l := l 0) (l' := l 1) (m := m 0) (m' := m 1) rfl rfl rfl rfl hU₀ hU₀' hU₁ hU₁' hω₀ hω₁ hτ hτ'
  obtain ⟨e₀, he₀⟩ := pr.idle
  obtain ⟨e₁, he₁⟩ := pr'.idle
  obtain ⟨s₀, hs₀⟩ := exists_π₀_mk_leftSquare_label (hv := hv) (j := 0)
    (f := fun i ↦ (leftLabels 0 i).bind (labelFun TensorObj.swapLabel)) (g := sndLabel) (by decide)
  obtain ⟨s₁, hs₁⟩ := exists_π₀_mk_leftSquare_label (hv := hv) (j := 1) (f := leftLabels 1)
    (g := sndLabel) (by decide)
  have hθ : ∀ j : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
      ((pullback.fst _ _ : (orientedMembers h 2).Pins 1 1 ⟶ _).app (op ⦋0⦌) z₀) = (θ j).edge :=
    fun j ↦ congrArg (rowAt _) hz₀.1
  have hχ : ∀ j : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
      ((pullback.fst _ _ : (orientedMembers h 2).Pins 1 1 ⟶ _).app (op ⦋0⦌) z₁) = (χ j).edge :=
    fun j ↦ congrArg (rowAt _) hz₁.1
  have key := hasTwoCells_saddles_iff hs ht ue S₀ S₁ pr.P' (Iso.refl _) (θ := θ 0) (θ' := θ 1)
    (k := k 0) (k' := k 1) (l := l 0) (l' := l 1) rfl rfl rfl rfl rfl rfl hf₀ hg₀ hl₀₀ hf₀' hg₀'
    hl₀₁ (pr.ω.inv ▷ θ 0 ≫ pr.lower ≫ pr.η.hom ≫ pr.ν.hom) (pr.upper ≫ pr.ν.hom)
    ((RowMembers.LabelMap.sndValue_square (hθ 0) (hθ 1) hW₁ pr.isRowValue_lower
      pr.isRowValue_upper pr.isTransport_first pr.isTransport_last (orientedLabelMap sndLabel h)
      hu₀' pr.ν s₀ ((congrArg SSet.π₀.mk (congrArg _ hz₀.2)).trans hs₀)).trans
      (congrArg (fun x ↦ _ ◁ (labelHom hZ sndLabel (outerRightTensor M).swap.snd_eq
        (outerRightTensor M).swap.snd_eq).map x ≫ _)
        (HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
          ((congrArg HoArrow.ofEdge hz₀.1).trans (HoPoint.arrow_edgeHom _ _ _).symm)))))
    e₀ he₀ (pr.elbow τ Vg) A' hA₀ hV hV' wa wb pr'.P' (Iso.refl _) (χ := χ 0) (χ' := χ 1)
    (n := n 0) (n' := n 1) (m := m 0) (m' := m 1) rfl rfl rfl rfl rfl rfl hχ₀ hn₀ hm₀₀ hχ₀' hn₀'
    hm₀₁ (pr'.ω.inv ▷ χ 0 ≫ pr'.lower ≫ pr'.η.hom ≫ pr'.ν.hom) (pr'.upper ≫ pr'.ν.hom)
    ((RowMembers.LabelMap.sndValue_square (hχ 0) (hχ 1) hW₁ pr'.isRowValue_lower
      pr'.isRowValue_upper pr'.isTransport_first pr'.isTransport_last (orientedLabelMap sndLabel h)
      hu₀' pr'.ν s₁ ((congrArg SSet.π₀.mk (congrArg _ hz₁.2)).trans hs₁)).trans
      (congrArg (fun x ↦ _ ◁ (labelHom hZ sndLabel (outerLeftTensor M).snd_eq
        (outerLeftTensor M).snd_eq).map x ≫ _)
        (HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
          ((congrArg HoArrow.ofEdge hz₁.1).trans (HoPoint.arrow_edgeHom _ _ _).symm)))))
    e₁ he₁ (pr'.elbow τ' Vg') B' hB hW hW' a b hab ha hb
    (hfirst M S₀ hc₀ hzero hM₀ hR₀ hz₀ hT₀ pr rfl rfl τ Vg hVg)
    (hsecond M S₁ hc₁ hzero hM₁ hR₁ hz₁ hT₁ pr' rfl rfl τ' Vg' hVg₁)
  refine ⟨((orientedLabelMap fstLabel h).pins 1 1).app (op ⦋0⦌) z₀,
    ((orientedLabelMap fstLabel h).pins 1 1).app (op ⦋0⦌) z₁, ?_, ?_, ?_⟩
  · refine congrArg SSet.π₀.mk ((hz₀.label fstLabel).2.trans (congrArg _ ?_))
    exact map_label_leftSquare fstLabel (by decide) (h' := Or.inl fun _ ↦ rfl)
  · refine congrArg SSet.π₀.mk ((hz₁.label fstLabel).2.trans (congrArg _ ?_))
    exact map_label_leftSquare fstLabel (by decide) (h' := Or.inl fun _ ↦ rfl)
  · have p₀ := RowMembers.LabelMap.hasSquareTwoCells_iff_fstValue (hA := hA) (hθ 0) (hθ 1) hW₁
      pr.isRowValue_lower pr.isRowValue_upper pr.isTransport_first pr.isTransport_last hs ht
      (orientedLabelMap fstLabel h) hu₀ pr.ν
    have p₁ := RowMembers.LabelMap.hasSquareTwoCells_iff_fstValue (hA := hA) (hχ 0) (hχ 1) hW₁
      pr'.isRowValue_lower pr'.isRowValue_upper pr'.isTransport_first pr'.isTransport_last hs ht
      (orientedLabelMap fstLabel h) hu₀ pr'.ν
    rw [← hasSquareTwoCells_congr h hF hs ht hfst hW₁ hu₀ hu,
      ← hasSquareTwoCells_congr h hF hs ht hfst hW₁ hu₀ hu, p₀, p₁]
    convert key using 5
    · exact HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
        ((congrArg HoArrow.ofEdge hz₀.1).trans (HoPoint.arrow_edgeHom _ _ _).symm))
    · exact HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
        ((congrArg HoArrow.ofEdge hz₁.1).trans (HoPoint.arrow_edgeHom _ _ _).symm))

end FusionFieldTheory.Extension
