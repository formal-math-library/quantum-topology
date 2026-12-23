/-
Closing by the elbows of the two signs of a saddle keeps two different arrows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignEnds
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignSaddles
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignStrands
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationUnit
import Canon.FusionFieldTheory.Proofs.Extension.SaddleClosing
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ZigzagReading

/-!
# The closings of the saddle step

The rows at the first side of the squares of a sign are a boundary over three objects at the cut
and a strand beside an elbow after it.  Their curves are the image of the column at the cut, a
line and the fold alone of an exchange, so closing by the elbow keeps two different arrows.

## Main results

* `FusionFieldTheory.Extension.closesSecond`: **closing by the elbow of sign minus one.**
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat.Bridge
open HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Sites.Exchange
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.CircleValue (headRestrict tailRestrict pointFrom headCell)
open FusionFieldTheory.UnderUnits (unitTensor)
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)

/-- The cut of a row of pins at an end where its column is an image. -/
theorem cutsAt_curve_column {m : ℕ} [NeZero m] (g : @Quiver.Hom SegalGamma _ (3 : ℕ) m)
    {K : ((pinned (labelCells Z m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 1 1))) _⦋0⦌}
    {z : ((orientedMembers h m).Pins 1 1) _⦋0⦌} (hz : IsSaddlePins h K x z)
    {c : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {y : (saddleSub.toDiagram.obj (Local.Index.mk 3 (cellIndex 0 1))) _⦋0⦌}
    {z₃ : ((orientedMembers h 3).Pins 0 1) _⦋0⦌} (hz₃ : IsSaddlePins h c y z₃) (k : Fin 2)
    (hK : columnAt k K = labelImage g c)
    (hx : (saddleSub.toDiagram.map (firstIndex m (const ⦋0⦌ ⦋1⦌ k) 1)).app (op ⦋0⦌) x =
      (saddleSub.toDiagram.map (labelIndex g (cellIndex 0 1))).app (op ⦋0⦌) y) :
    cutsAt (const ⦋0⦌ ⦋1⦌ k) (((orientedMembers h m).squareRow 0 ≫
        (orientedMembers h m).curve 1).app (op ⦋0⦌) z) =
      labelCut g (((orientedMembers h 3).curve 0).app (op ⦋0⦌)
        (((orientedMembers h 3).pinMap (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) z₃)) := by
  let D := orientedMembers h m
  let D₃ := orientedMembers h 3
  have e : (D.pinMap (const ⦋0⦌ ⦋1⦌ k) (𝟙 ⦋1⦌)).app (op ⦋0⦌) z =
      ((orientedLabelMap g h).pins 0 1).app (op ⦋0⦌) z₃ :=
    IsSaddlePins.unique ⟨(hz.face _).1.trans hK, (hz.face _).2⟩ (hz₃.label g) hx
  refine (D.curve_pinMap _ _).symm.trans (Eq.trans (congrArg ((D.curve 0).app (op ⦋0⦌)) ?_)
    ((orientedLabelMap g h).curve_pins_app _))
  refine (app_comp_eq (?_ : D.squareRow 0 ≫ D.pinMap (const ⦋0⦌ ⦋1⦌ k) (𝟙 ⦋0⦌) =
    D.pinMap (const ⦋0⦌ ⦋1⦌ k) (𝟙 ⦋1⦌) ≫ D.pinMap (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ 0)) z).trans
      ((congrArg _ e).trans
        (app_comp_eq ((orientedLabelMap g h).pins_pinMap (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ 0)) z₃).symm)
  rw [RowMembers.pinMap_comp, RowMembers.pinMap_comp]
  simp

/-- An end of the row at the first side is the image of that of the column there. -/
theorem levelMap_edgeSource_column {r m : ℕ} (g : @Quiver.Hom SegalGamma _ r m)
    {K : ((pinned (labelCells Z m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {c : ((pinned (labelCells Z r) _⦋0⦌) _⦋1⦌) _⦋0⦌} (k : Fin 2)
    (hK : columnAt k K = labelImage g c) {E : levelPoint (pinned (labelCells Z m)) 1}
    (hE : edgeSource _ K = E) :
    levelMap (const ⦋0⦌ ⦋1⦌ k) E = labelPin g (rowAt (const ⦋0⦌ ⦋1⦌ 0) c) :=
  hE ▸ ((columnAt_rowAt (const ⦋0⦌ ⦋1⦌ 0) k K).trans
    ((congrArg (rowAt _) hK).trans (rowAt_imageAt _ _ c)))

/-- Pins of the fold of a square right of a cut are pins of the part of the whole member. -/
theorem labelCut_curve_fold {j : Fin 2} {K : ((pinned (labelCells Z 2) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {T : ((pinned (labelCells Z 1) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hface : squareImage (SimplexCategory.δ (0 : Fin 3)) T = labelImage gammaFold K)
    {f : Fin 3 → Option (Fin 2)} (hf : ∀ i, allSheets i = (f i).bind (labelFun gammaFold))
    {z : ((orientedMembers h 2).Pins 1 1) _⦋0⦌}
    (hz : IsSaddlePins h K (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f) z)
    {zT : ((orientedMembers h 1).Pins 2 1) _⦋0⦌}
    (hT : IsSaddlePins h T (totalMember hv (sideSign 0 j) (abs_sideSign_le j)
      (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq j x) OrderHom.id allSheets) zT) :
    labelCut gammaFold (((orientedMembers h 2).squareRow 0 ≫
        (orientedMembers h 2).curve 1).app (op ⦋0⦌) z) =
      ((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌)
        (((orientedMembers h 1).pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌)
          zT) := by
  have hm : (saddleSub.toDiagram.map (firstIndex 1 (SimplexCategory.δ (0 : Fin 3)) 1)).app
      (op ⦋0⦌) (totalMember hv (sideSign 0 j) (abs_sideSign_le j)
        (OrderHom.id : Fin 3 →o Fin 3) (fun x _ _ ↦ sideSign_eq j x) OrderHom.id allSheets) =
      rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id allSheets :=
    map_first_totalMember_rightSquare (SimplexCategory.δ (0 : Fin 3)) (by decide) fun _ ↦ rfl
  have hm' : (saddleSub.toDiagram.map (labelIndex gammaFold (cellIndex 1 1))).app (op ⦋0⦌)
      (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f) =
      rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id allSheets :=
    map_label_rightSquare gammaFold hf
  have e : ((orientedLabelMap gammaFold h).pins 1 1).app (op ⦋0⦌) z =
      ((orientedMembers h 1).pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT :=
    IsSaddlePins.unique (k := squareImage (SimplexCategory.δ (0 : Fin 3)) T)
      ⟨(hz.label gammaFold).1.trans hface.symm, (hz.label gammaFold).2⟩
      (hT.face (SimplexCategory.δ (0 : Fin 3))) (hm'.trans hm.symm)
  let D := orientedMembers h 2
  let D₁ := orientedMembers h 1
  have e' : ((orientedLabelMap gammaFold h).pins 1 0).app (op ⦋0⦌)
      ((D.squareRow 0).app (op ⦋0⦌) z) = (D₁.squareRow 0).app (op ⦋0⦌)
        ((D₁.pinMap (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT) :=
    (app_comp_eq ((orientedLabelMap gammaFold h).pins_pinMap (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 0)) z).trans
      (congrArg _ e)
  exact ((orientedLabelMap gammaFold h).curve_pins_app ((D.squareRow 0).app (op ⦋0⦌) z)).symm.trans
    (congrArg ((D₁.curve 1).app (op ⦋0⦌)) e')

variable (hF : Canon.IsInjectivelyFibrant Z)
  (z₀ : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ Z)
  {W : joinIndex ⋙ fieldBord (frameType 1 1) ⟶ onLevels shiftLevels ⋙ Z}
  (hh : W ≫ headRestrict Z = pointFrom _ ≫ z₀)
  (ht : W ≫ tailRestrict Z = Functor.whiskerRight joinRight (fieldBord (frameType 1 1)) ≫ φ)
  {U : ∀ m : SegalGamma, LabelBicat hZ m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hZ g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells Z m)) 0}
  (hu : ∀ m : ℕ, imageAt (pinnedι _) (u m) = headValue
    (z₀.app (Local.Index.mk m (DualPart.cellIndex 0 0)) ≫ Z.map (headCell m 0 0)) 0)
  (hue : ∀ m : ℕ, markOf (pinnedMark _) (u m) = (U m).mark)
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {ι : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : ι ≫ s = 𝟙 _) (hi : ι ≫ t = 𝟙 _)

include hh ht hu hue in
/-- Pins over a member at one cut of three labels give a boundary from the unit. -/
private theorem exists_middleBoundary {M : LabelBicat hZ threeLabel}
    {k : levelPoint (pinned (labelCells Z 3)) 0}
    {x : (saddleSub.toDiagram.obj (Local.Index.mk 3 (DualPart.cellIndex 0 0))) _⦋0⦌}
    {z : ((orientedMembers h 3).Pins 0 0) _⦋0⦌} (hz : IsSaddlePins h k x z)
    (hka : markOf (pinnedMark _) k = M.mark) :
    ∃ F₃ : U threeLabel ⟶ M, IsBoundary W (u 3) (((orientedMembers h 3).curve 0).app (op ⦋0⦌) z) k
      F₃.edge :=
  exists_isBoundary (a := M) (isStrictBoundary_of_eq φ W z₀ hh ht 3) (hu 3) (hue 3) hz.imageAt_eq
    hka

include hh ht hue huN in
set_option maxHeartbeats 2000000 in
/-- **Closing by the elbow of sign minus one keeps two different arrows.** -/
theorem closesSecond :
    ClosesSecond (hA := hA) h hv (isStrictBoundary_of_eq φ W z₀ hh ht 2) (hu 2) hF hs hi
      (unitTensor hU) := by
  intro M cL cR S ⟨hcl, hcr⟩ hzero hL hR z hz zT hT θ θ' pr hθ k hk fo₀ fo τ Vg hVg Y Y'
  let o := (labelMap hZ lastLabel).obj M
  let zt : TripleObj hZ ((labelMap hZ headLabel).obj M) ((labelMap hZ midLabel).obj M) o :=
    ⟨M, rfl, rfl, rfl⟩
  let wy := imageTensor M lastPair (g₀ := midLabel) (g₁ := lastLabel) (h := lastTwoLabel)
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert))
  let l := imageTensor M headPair (g₀ := headLabel) (g₁ := midLabel) (h := firstTwoLabel)
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert))
  have hb : TripleObj.Bracketing zt l (outerLeftTensor M) wy (outerRightTensor M) :=
    ⟨rfl, rfl, rfl, rfl⟩
  let eu : TensorObj hZ o (U oneLabel) o :=
    ⟨(unitLast o).pair, (unitLast o).fst_eq, (unitLast o).snd_eq.trans hzero, (unitLast o).fold_eq⟩
  let uz : TensorObj hZ (U oneLabel) o o :=
    ⟨(unitFirst o).pair, (unitFirst o).fst_eq.trans hzero, (unitFirst o).snd_eq,
      (unitFirst o).fold_eq⟩
  have h₀ : (labelMap hZ (gammaToZero 1)).obj o = U noLabel := by
    refine Eq.trans ?_ ((congrArg (labelMap hZ (gammaToZero 1)).obj hzero).trans (hU _))
    exact labelMap_obj_comp hZ (SegalGamma.hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _) o
  -- the column at the cut
  obtain ⟨z₃, hz₃⟩ := exists_isSaddlePins h S.middle_eq
  have hz₃' := hz₃.row (const ⦋0⦌ ⦋1⦌ 0)
  let x₃ := rowAt (const ⦋0⦌ ⦋1⦌ 0) S.middle
  let κ₃ := ((orientedMembers h 3).curve 0).app (op ⦋0⦌)
    (((orientedMembers h 3).pinMap (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) z₃)
  have hx : imageAt (pinnedι _) x₃ = (curveCells φ 3 0 0).app (op ⦋0⦌) κ₃ := hz₃'.imageAt_eq
  have hxa : markOf (pinnedMark _) x₃ = M.mark :=
    (columnMark_rowAt _ S.middle).trans (S.mark_middle.trans hL)
  obtain ⟨F₃, hF₃⟩ := exists_middleBoundary h z₀ hh ht hu hue (M := M) hz₃' hxa
  -- the row left of the cut
  have hQ : IsBoundary W (u 2) (labelCut foldHead κ₃) (labelPin foldHead x₃) pr.Q.edge := by
    have h₁ := pr.isRowValue_lower.isBoundary.2
    rw [cutsAt_curve_column h foldHead hz hz₃ 1 hcl] at h₁
    · rwa [show endOf θ.edge = labelPin foldHead x₃ from
        (congrArg (levelMap · θ.edge) (by decide)).trans
          (levelMap_edgeSource_column foldHead 1 hcl hθ)] at h₁
    · refine (map_first_leftSquare_one rfl fun i ↦ leftLabels_min 1 i).trans ?_
      exact (map_label_middleMember foldHead fun _ ↦ rfl).symm
  -- the row right of the cut
  obtain ⟨z', hz'⟩ := exists_isSaddlePins h S.right_eq
  have hz'' := hz'.row (const ⦋0⦌ ⦋1⦌ 0)
  let κ := ((orientedMembers h 2).squareRow 0 ≫ (orientedMembers h 2).curve 1).app (op ⦋0⦌) z'
  have hκ : κ = (rowCurves 2 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
      ((saddleSub.toDiagram.map (secondIndex 2 1 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)
        (rightSquare hv 1 (atStart 0) rightLines le_rightLines OrderHom.id (rightLabels 1)))) :=
    congrArg ((rowCurves 2 1).app (op ⦋0⦌)) hz''.2
  have hn : mapPoint (pinnedι _) k.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ :=
    hk ▸ hz''.imageAt_eq
  have hcut : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ = labelCut foldLast κ₃ := by
    refine cutsAt_curve_column h foldLast hz' hz₃ 0 S.column_right_first ?_
    exact (map_first_rightSquare_zero rfl fun i ↦ rightLabels_max 1 i).trans
      (map_label_middleMember foldLast fun _ ↦ rfl).symm
  have hstart : startOf k.edge = labelPin foldLast x₃ :=
    (congrArg (levelMap · k.edge) (by decide)).trans
      (levelMap_edgeSource_column foldLast 0 S.column_right_first hk)
  have hκs : labelCut sndLabel κ = (rowCurves 1 1).app (op ⦋0⦌)
      ((saddleOriented.app _).app (op ⦋0⦌) (CobordismLow.Slices.elbowRow hv 1 0)) :=
    (congrArg (labelCut sndLabel) hκ).trans (labelCut_sndLabel_signRow hv 1 0 (by decide))
  have hκp : labelCut lastPair κ₃ = (rowCurves 2 0).app (op ⦋0⦌)
      ((saddleOriented.app _).app (op ⦋0⦌) (CobordismLow.Slices.elbowEnds hv 1 0
        fun b ↦ (turnedLabels 1 b).bind (labelFun lastPair))) :=
    (congrArg (labelCut lastPair) (congrArg ((rowCurves 3 0).app (op ⦋0⦌)) hz₃'.2)).trans
      (labelCut_lastPair_signColumn hv 1 0 fun _ ↦ rfl)
  have hg : (fun b ↦ (turnedLabels 1 b).bind (labelFun lastPair)) = ![some 0, some 1, none] ∨
      (fun b ↦ (turnedLabels 1 b).bind (labelFun lastPair)) = ![some 1, some 0, none] := by
    decide
  have hev := isEvaluation_elbowRow h hv 1 0 hF (eu := eu) (or' := outerRightTensor M) hg hb.right
    hn hstart hx hxa hκs hκp
  have := isEquivalence_bendBefore_unit_end hev (show (labelMap hZ
      (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ oneLabel)).obj wy.pair = U oneLabel by
    refine Eq.trans ?_ ((congrArg (labelMap hZ (SegalGamma.unitHom (1 : ℕ))).obj h₀).trans (hU _))
    exact ((labelMap_obj_comp hZ (g := lastPair) rfl M).symm.trans
      (labelMap_obj_comp hZ (g := lastLabel ≫ gammaToZero 1)
        (SegalGamma.hom_ext (by decide +revert)) M)).trans
      (congrArg _ (labelMap_obj_comp hZ rfl M))) uz
  have hfst : labelCut fstLabel κ =
      strandCurve hv 1 0 fun i ↦ (rightLabels 1 i).bind (labelFun fstLabel) :=
    (congrArg (labelCut fstLabel) hκ).trans (labelCut_rowCurves_secondRow fstLabel 0
      (rightSquare hv 1 (atStart 0) rightLines le_rightLines OrderHom.id (rightLabels 1))
      (x' := rightSquare hv 1 (atStart 0) rightLines le_rightLines OrderHom.id
        fun i ↦ (rightLabels 1 i).bind (labelFun fstLabel))
      (map_label_rightSquare fstLabel fun _ ↦ rfl) rfl)
  have hstr : mapPoint (pinnedι _) ((TensorObj.pairFun (outerRightTensor M) eu).obj k).1.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) (labelCut fstLabel κ) :=
    (congrArg (mapPoint _) (edge_labelHom hZ fstLabel _ _ k)).trans
      (imageAt_labelPin_eq fstLabel hn)
  let Φ := labelHom hZ gammaFold (unitTensor hU).fold_eq (outerLeftTensor M).fold_eq
  have hA : pr.elbow τ Vg = (Φ.mapIso (pr.η ≪≫ pr.ν).symm).hom ▷ _ ≫ Vg ≫ τ.hom := by
    simp [RowMembers.PairReading.elbow, Φ]
  rw [hA]
  refine hasTwoCells_bendValue_signElbow_iff hs hi hb (isStrictBoundary_of_eq φ W z₀ hh ht 2)
    (hu 2) (hue 2) ((huN foldHead)) (huN foldLast) hF₃ hQ (pr.η ≪≫ pr.ν).symm eu hn hcut hstart
    (Vg := Vg) ?_ τ ?_ ?_ ?_ uz ?_ (UnderUnits.unitBaseIso hU) ?_ hev
    ((TensorObj.pairIso (outerRightTensor M) (unitLast o)).app k) Y Y'
  · exact (labelCut_curve_fold h hv S.face_right (gammaFold_rightLabels 1) hz' hT).symm ▸ hVg
  · intro f hf
    refine nonempty_iso_id_of_noLabel_boundary hU huN (gammaToZero 1) (SegalGamma.unitHom (1 : ℕ))
      ?_ ?_ (huN sndLabel ▸ hf)
    · rw [hκ]
      exact labelCut_signEnd hv 1 0 (gammaToZero 1 ≫ SegalGamma.unitHom (1 : ℕ))
        (f := rightLabels 1) (by decide)
    · have he : endOf k.edge = labelPin (rightInto 1) (rowAt (const ⦋0⦌ ⦋1⦌ 0) cR) :=
        (congrArg (levelMap · k.edge) (by decide)).trans
          (levelMap_edgeSource_column (rightInto 1) 1 hcr hk)
      rw [he, labelPin_labelPin (g := rightInto 1) (g' := sndLabel) (h := unitLabel)
          (SegalGamma.hom_ext (by decide +revert)),
        labelPin_labelPin (g := unitLabel) (g' := gammaToZero 1 ≫ SegalGamma.unitHom (1 : ℕ))
          (h := unitLabel) (SegalGamma.hom_ext (by decide +revert))]
  · intro f f' V hV
    rw [hfst, huN] at hV
    exact isIso_strandValue hv 1 0 (by decide) (hstr.trans (congrArg _ hfst))
      (isStrictBoundary_of_eq φ W z₀ hh ht 1) (hu 1) (hue 1) hV
  · intro fy fz q f₁ B hB ν εc hεc i₀
    exact exists_exactPairing_elbowRow hv 1 0 hF z₀ hh ht hU hu hue huN hg hb.right hn hstart hx
      hxa hF₃ hκs hκp q hB ν εc hεc i₀
  · exact (TensorObj.unitLeftIso (o := U noLabel) (unitTensor hU) uz (hU _) rfl (hU _) h₀
      (hU _)).app _
  · exact isInvertible_strandRow hv 1 0 (by decide) (hstr.trans (congrArg _ hfst))

end FusionFieldTheory.Extension
