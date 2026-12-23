/-
Closing by the elbow of sign one of a saddle keeps two different arrows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignEnds
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignSaddles
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignStrands
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationUnit
import Canon.FusionFieldTheory.Proofs.Extension.SaddleClosing
import Canon.FusionFieldTheory.Proofs.Extension.SignBracketing
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ZigzagReading

/-!
# The closing at sign one

At sign one the elbow pairs the first two of three objects and the strand is the last one.  Read
with the components of the pairs exchanged, the rows at the first side are again a boundary over
three objects, backwards, and a strand beside an elbow, so closing by the elbow keeps two
different arrows.

## Main results

* `FusionFieldTheory.Extension.closesFirst`: **closing by the elbow of sign one.**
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
open FusionFieldTheory.CircleValue (cellMap headRestrict tailRestrict pointFrom headCell)
open FusionFieldTheory.UnderUnits (unitTensor)
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Curves

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2)

/-- The curve at the first side of the column at the cut of a sign. -/
abbrev cutCurve (g : Fin 3 → Option (Fin 3)) :
    ((fieldBord (frameType 1 1)).obj (lineIndex 3 ⦋0⦌)) _⦋0⦌ :=
  (rowCurves 3 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
    ((saddleSub.toDiagram.map (secondIndex 3 0 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)
      (middleMember hv j (atStart 0) OrderHom.id g)))

/-- A cut of the curve at the first side of a member with a column which is an image. -/
theorem cutsAt_rowCurves_column {m : ℕ} (g : @Quiver.Hom SegalGamma _ (3 : ℕ) m) (k : Fin 2)
    {x : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 1 1))) _⦋0⦌}
    {y : (saddleSub.toDiagram.obj (Local.Index.mk 3 (cellIndex 0 1))) _⦋0⦌}
    (hx : (saddleSub.toDiagram.map (firstIndex m (const ⦋0⦌ ⦋1⦌ k) 1)).app (op ⦋0⦌) x =
      (saddleSub.toDiagram.map (labelIndex g (cellIndex 0 1))).app (op ⦋0⦌) y) :
    cutsAt (const ⦋0⦌ ⦋1⦌ k) ((rowCurves m 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex m 1 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) x))) =
      labelCut g ((rowCurves 3 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex 3 0 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) y))) := by
  refine Eq.trans ?_ (labelCut_rowCurves_secondRow g 0 y rfl rfl).symm
  have hmap : cellMap m (const ⦋0⦌ ⦋1⦌ k) (𝟙 ⦋0⦌) = firstIndex m (const ⦋0⦌ ⦋1⦌ k) 0 :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q <;> rfl))
  let z := (saddleSub.toDiagram.map (secondIndex m 1 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) x
  have h := app_comp_eq (rowCurves_map m (const ⦋0⦌ ⦋1⦌ k))
    ((saddleOriented.app _).app (op ⦋0⦌) z)
  rw [hmap] at h
  have h' := app_comp_eq (saddleOriented.naturality (firstIndex m (const ⦋0⦌ ⦋1⦌ k) 0)) z
  refine h.symm.trans (congrArg ((rowCurves m 0).app (op ⦋0⦌)) (h'.symm.trans
    (congrArg ((saddleOriented.app _).app (op ⦋0⦌)) ?_)))
  refine (app_comp_eq ((saddleSub.toDiagram.map_comp _ _).symm.trans ((congrArg
    saddleSub.toDiagram.map ?_).trans (saddleSub.toDiagram.map_comp
      (firstIndex m (const ⦋0⦌ ⦋1⦌ k) 1) (secondIndex m 0 (const ⦋0⦌ ⦋1⦌ 0))))) x).trans
        (congrArg ((saddleSub.toDiagram.map (secondIndex m 0 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)) hx)
  exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q <;> rfl))

/-- The labels right of the cut at sign one, exchanged. -/
abbrev firstRight : Fin 3 → Option (Fin 2) :=
  fun b ↦ (rightLabels 0 b).bind (labelFun TensorObj.swapLabel)

/-- The labels at the cut at sign one, read backwards. -/
abbrev firstCut : Fin 3 → Option (Fin 3) :=
  fun b ↦ (turnedLabels 0 b).bind (labelFun reverseLabels)

/-- **The curves at sign one**: the cuts of the rows beside the column at the cut and the
components of the row right of it. -/
theorem curves_first :
    cutsAt (const ⦋0⦌ ⦋1⦌ 0) (strandCurve hv 0 0 firstRight) =
        labelCut foldLast (cutCurve hv 0 firstCut) ∧
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) ((rowCurves 2 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
          ((saddleSub.toDiagram.map (secondIndex 2 1 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)
            (leftSquare hv 0 (atStart 0) leftLines leftLines_le OrderHom.id
              (fun b ↦ (leftLabels 0 b).bind (labelFun TensorObj.swapLabel))
              (Or.inl fun _ ↦ rfl))))) = labelCut foldHead (cutCurve hv 0 firstCut) ∧
      labelCut sndLabel (strandCurve hv 0 0 firstRight) = (rowCurves 1 1).app (op ⦋0⦌)
        ((saddleOriented.app _).app (op ⦋0⦌) (CobordismLow.Slices.elbowRow hv 0 0)) ∧
      labelCut lastPair (cutCurve hv 0 firstCut) = (rowCurves 2 0).app (op ⦋0⦌)
        ((saddleOriented.app _).app (op ⦋0⦌) (CobordismLow.Slices.elbowEnds hv 0 0
          fun b ↦ (firstCut b).bind (labelFun lastPair))) ∧
      labelCut fstLabel (strandCurve hv 0 0 firstRight) =
        strandCurve hv 0 0 (fun b ↦ (firstRight b).bind (labelFun fstLabel)) ∧
      labelCut gammaFold (strandCurve hv 0 0 firstRight) = strandCurve hv 0 0 allSheets := by
  refine ⟨cutsAt_rowCurves_column foldLast 0 ?_, cutsAt_rowCurves_column foldHead 1 ?_,
    labelCut_sndLabel_signRow hv 0 0 (by decide), labelCut_lastPair_signColumn hv 0 0 fun _ ↦ rfl,
    labelCut_rowCurves_secondRow fstLabel 0 _ (map_label_rightSquare fstLabel fun _ ↦ rfl) rfl,
    labelCut_rowCurves_secondRow gammaFold 0 _ (map_label_rightSquare gammaFold (by decide)) rfl⟩
  · exact (map_first_rightSquare_zero rfl (f' := fun b ↦ firstRight (max b 1)) fun _ ↦ rfl).trans
      (map_label_middleMember foldLast (by decide)).symm
  · exact (map_first_leftSquare_one rfl (f' := fun b ↦
        (leftLabels 0 (min b 1)).bind (labelFun TensorObj.swapLabel)) fun _ ↦ rfl).trans
      (map_label_middleMember foldHead (by decide)).symm

end Curves

/-- A value at an equal row. -/
private theorem isRowValue_row {F : Local.Diagram 1} {M : Local.Diagram 2}
    {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
    {u : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {Fa : e ⟶ a} {R R' : a ⟶ b} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb} (h : IsRowValue W u κ V)
    (e' : R' = R) : IsRowValue W u κ (Bicategory.whiskerLeft Fa (eqToHom e') ≫ V) := by
  subst e'
  rwa [eqToHom_refl, Bicategory.whiskerLeft_id, Category.id_comp]

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z}
  {φ : forgetLast ⋙ fieldBord (frameType 1 1) ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)

/-- The curve of the first row of pins is the curve of the row of their member. -/
theorem curve_firstRow {m : ℕ} {K : ((pinned (labelCells Z m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {x x' : (saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 1 1))) _⦋0⦌}
    {z : ((orientedMembers h m).Pins 1 1) _⦋0⦌} (hz : IsSaddlePins h K x z) (hx : x = x') :
    ((orientedMembers h m).squareRow 0 ≫ (orientedMembers h m).curve 1).app (op ⦋0⦌) z =
      (rowCurves m 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex m 1 (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) x')) :=
  hx ▸ congrArg ((rowCurves m 1).app (op ⦋0⦌)) (hz.row (const ⦋0⦌ ⦋1⦌ 0)).2

/-- An end of an image of the first row is an image of the first row of the column there. -/
theorem levelMap_edgeSource_label {m m' n : ℕ} {g : @Quiver.Hom SegalGamma _ n m}
    {ψ : @Quiver.Hom SegalGamma _ m m'} {χ : @Quiver.Hom SegalGamma _ n m'} (e : g ≫ ψ = χ)
    {K : ((pinned (labelCells Z m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {c : ((pinned (labelCells Z n) _⦋0⦌) _⦋1⦌) _⦋0⦌} {k : Fin 2}
    (hK : columnAt k K = labelImage g c) :
    levelMap (const ⦋0⦌ ⦋1⦌ k) (labelPin ψ (rowAt (const ⦋0⦌ ⦋1⦌ 0) K)) =
      labelPin χ (rowAt (const ⦋0⦌ ⦋1⦌ 0) c) :=
  (levelMap_mapPoint (labelSpace ψ) _ _).trans ((congrArg (labelPin ψ)
    ((columnAt_rowAt (const ⦋0⦌ ⦋1⦌ 0) k K).trans ((congrArg (rowAt _) hK).trans
      (rowAt_imageAt _ _ c)))).trans (labelPin_labelPin e _))

include h in
/-- An image of the first row of the square right of the cut lies over the value of its curve. -/
theorem imageAt_signRow {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (S : SignSquares (saddleReading G) hv j cL cR) {m : ℕ} [NeZero m]
    (g : @Quiver.Hom SegalGamma _ (2 : ℕ) m) {f : Fin 3 → Option (Fin m)}
    (hf : ∀ b, f b = (rightLabels j b).bind (labelFun g)) :
    mapPoint (pinnedι _) (labelPin g (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.right)) =
      (curveCells φ m 1 0).app (op ⦋0⦌) (strandCurve hv j 0 f) := by
  refine Eq.trans ?_ (saddleValue_eq_curveCells h _)
  refine Eq.trans ?_ (rowAt_saddleValue (saddleReading G)
    (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f) (const ⦋0⦌ ⦋1⦌ 0))
  refine (congrArg (imageAt (pinnedι _)) (rowAt_imageAt _ _ S.right).symm).trans
    ((rowAt_imageAt _ _ (labelImage g S.right)).symm.trans (congrArg (rowAt _) ?_))
  exact (imageAt_labelImage g S.right).trans ((congrArg (imageAt _) S.right_eq).trans
    ((imageAt_saddleValue _ _ g).trans (congrArg (saddleValue _) (map_label_rightSquare g hf))))

include h in
/-- An image of the first row of the column at the cut lies over the value of its curve. -/
theorem imageAt_signColumn {j : Fin 2} {cL : ((pinned (labelCells Z 3) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    {cR : ((pinned (labelCells Z 1) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (S : SignSquares (saddleReading G) hv j cL cR) (g : threeLabel ⟶ threeLabel) :
    imageAt (pinnedι _) (labelPin g (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.middle)) =
      (curveCells φ 3 0 0).app (op ⦋0⦌)
        (cutCurve hv j fun b ↦ (turnedLabels j b).bind (labelFun g)) := by
  refine Eq.trans ?_ (saddleValue_eq_curveCells h _)
  refine Eq.trans ?_ (rowAt_saddleValue (saddleReading G) (middleMember hv j (atStart 0)
    OrderHom.id fun b ↦ (turnedLabels j b).bind (labelFun g)) (const ⦋0⦌ ⦋1⦌ 0))
  refine (congrArg (imageAt (pinnedι _)) (rowAt_imageAt _ _ S.middle).symm).trans
    ((rowAt_imageAt _ _ (labelImage g S.middle)).symm.trans (congrArg (rowAt _) ?_))
  exact (imageAt_labelImage g S.middle).trans ((congrArg (imageAt _) S.middle_eq).trans
    ((imageAt_saddleValue _ _ g).trans
      (congrArg (saddleValue _) (map_label_middleMember g fun _ ↦ rfl))))

/-- The value of an elbow read at an equal row is the value. -/
private theorem elbowValue_moved {e P z T o : LabelBicat hZ oneLabel} {ue : TensorObj hZ e e e}
    {wP : TensorObj hZ P z T} {R g g' : T ⟶ o} {F : ue.pair ⟶ wP.pair} {FQ : e ⟶ T}
    {f f' : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj F ⟶ FQ} (hf : f = f') (p : R ≅ g)
    (e' : g' = g) {G G' : e ⟶ o} (V : FQ ≫ g ⟶ G) (t : G ⟶ G') :
    elbowValue ue wP R F (Iso.refl _) (p ≪≫ eqToIso e'.symm)
        (Bicategory.whiskerRight f g' ≫ (Bicategory.whiskerLeft FQ (eqToHom e') ≫ V) ≫ t) =
      elbowValue ue wP R F (Iso.refl _) p (Bicategory.whiskerRight f' g ≫ V ≫ t) := by
  subst e' hf
  simp [elbowValue]

/-- Closings by equal values keep the same pairs. -/
private theorem bendValue_iff_congr {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hA : IsSymmetricMonoidalComplete AR} {ι : Functor.curry.obj Z ⟶ AR}
    {s t : AR ⟶ Functor.curry.obj Z} {hs : ι ≫ s = 𝟙 _} {hi : ι ≫ t = 𝟙 _}
    {e P z T o : LabelBicat hZ oneLabel} {ue : TensorObj hZ e e e} {wP : TensorObj hZ P z T}
    {R : T ⟶ o} {fP : e ⟶ P} {fz : e ⟶ z} {fo : e ⟶ o}
    {α α' : (sideBend ue wP R fz).obj fP ⟶ fo} (hα : α = α') {θ : P ⟶ P}
    {Y Y' : fP ≫ θ ⟶ fP} {Q : Prop}
    (key : HasTwoCells hA hs hi (bendValue ue wP R fP α Y) (bendValue ue wP R fP α Y') ↔ Q) :
    HasTwoCells hA hs hi (bendValue ue wP R fP α' Y) (bendValue ue wP R fP α' Y') ↔ Q :=
  hα ▸ key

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

include hh ht hue huN in
set_option maxHeartbeats 1000000 in
/-- **Closing by the elbow of sign one keeps two different arrows.** -/
theorem closesFirst :
    ClosesFirst (hA := hA) h hv (isStrictBoundary_of_eq φ W z₀ hh ht 2) (hu 2) hF hs hi
      (unitTensor hU) := by
  intro M cL cR S hc hzero hL hR z hz zT hT θ θ' pr hθ k hk fo₀ fo τ Vg hVg Y Y'
  let o := (labelMap hZ lastLabel).obj M
  let eu : TensorObj hZ o (U oneLabel) o :=
    ⟨(unitFirst o).swap.pair, (unitFirst o).swap.fst_eq, (unitFirst o).swap.snd_eq.trans hzero,
      (unitFirst o).swap.fold_eq⟩
  let c := (labelMap hZ headLabel).obj M
  have hc₀ : (labelMap hZ (gammaToZero 1)).obj c = U noLabel :=
    (labelMap_obj_comp hZ rfl M).symm.trans
      (obj_zeroImage hU hzero _ (headLabel ≫ gammaToZero 1) (𝟙 noLabel) (Category.comp_id _))
  let uz : TensorObj hZ (U oneLabel) c c :=
    ⟨(unitFirst c).pair, (unitFirst c).fst_eq.trans ((labelMap_obj_comp hZ rfl M).symm.trans
      (obj_zeroImage hU hzero _ (headLabel ≫ gammaToZero 1) (SegalGamma.unitHom (1 : ℕ))
        (SegalGamma.hom_ext (by decide +revert)))), (unitFirst c).snd_eq, (unitFirst c).fold_eq⟩
  let n : (outerLeftTensor M).swap.pair ⟶ eu.pair :=
    (labelHom hZ TensorObj.swapLabel rfl rfl).obj k
  obtain ⟨hcut, hcutL, hκs, hκp, hfst, hfold₀⟩ := curves_first hv
  let κ := strandCurve hv 0 0 firstRight
  let x₃ := labelPin reverseLabels (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.middle)
  have hne : n.edge = labelPin TensorObj.swapLabel (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.right) :=
    (edge_labelHom hZ TensorObj.swapLabel _ _ k).trans
      (congrArg (labelPin TensorObj.swapLabel) hk.symm)
  have hn : mapPoint (pinnedι _) n.edge = (curveCells φ 2 1 0).app (op ⦋0⦌) κ :=
    hne ▸ imageAt_signRow h hv S TensorObj.swapLabel fun _ ↦ rfl
  have hxa : markOf (pinnedMark _) x₃ = (reverseTriple M).triple.mark :=
    markOf_labelPin reverseLabels rfl
      ((columnMark_rowAt _ S.middle).trans (S.mark_middle.trans hL))
  have hx := imageAt_signColumn h hv S reverseLabels
  have hstart : startOf n.edge = labelPin foldLast x₃ := by
    rw [hne, show startOf (labelPin TensorObj.swapLabel (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.right)) =
      labelPin (rightPair 0 ≫ TensorObj.swapLabel) (rowAt (const ⦋0⦌ ⦋1⦌ 0) S.middle) from
        (congrArg (levelMap · _) (by decide)).trans
          (levelMap_edgeSource_label rfl S.column_right_first), labelPin_labelPin]
    exact SegalGamma.hom_ext (by decide +revert)
  obtain ⟨F₃, hF₃⟩ := exists_isBoundary (a := (reverseTriple M).triple)
    (isStrictBoundary_of_eq φ W z₀ hh ht 3) (hu 3) (hue 3) hx hxa
  have hQ : IsBoundary W (u 2) (labelCut foldHead (cutCurve hv 0 firstCut))
      (labelPin foldHead x₃) pr.Q.edge := by
    have h₁ := pr.isRowValue_lower.isBoundary.2
    rw [curve_firstRow h hz rfl, hcutL, show endOf θ.edge = labelPin foldHead x₃ from
      (congrArg (levelMap · θ.edge) (by decide)).trans ((congrArg (levelMap _)
        (hθ.symm.trans (rowAt_imageAt _ _ S.left))).trans
          ((levelMap_edgeSource_label (χ := reverseLabels ≫ foldHead)
            (SegalGamma.hom_ext (by decide +revert)) hc.1).trans
            (labelPin_labelPin rfl _).symm))] at h₁
    exact h₁
  have hg : (fun b ↦ (firstCut b).bind (labelFun lastPair)) = ![some 0, some 1, none] ∨
      (fun b ↦ (firstCut b).bind (labelFun lastPair)) = ![some 1, some 0, none] := by
    decide
  have hb := bracketing_reverseTriple M
  have hev := isEvaluation_elbowRow h hv 0 0 hF (eu := eu) (or' := (outerLeftTensor M).swap) hg
    hb.right hn hstart hx hxa hκs hκp
  have := isEquivalence_bendBefore_unit_end hev ((labelMap_obj_comp hZ rfl M).symm.trans
    (obj_zeroImage hU hzero _ (foldThree ≫ gammaToZero 1) (SegalGamma.unitHom (1 : ℕ))
      (SegalGamma.hom_ext (by decide +revert)))) uz
  have hstr : mapPoint (pinnedι _)
      ((TensorObj.pairFun (outerLeftTensor M).swap eu).obj n).1.edge =
        (curveCells φ 1 1 0).app (op ⦋0⦌) (labelCut fstLabel κ) :=
    (congrArg (mapPoint _) (edge_labelHom hZ fstLabel _ _ n)).trans
      (imageAt_labelPin_eq fstLabel hn)
  have hfold : (labelHom hZ gammaFold (outerLeftTensor M).swap.fold_eq eu.fold_eq).obj n =
      (labelHom hZ gammaFold (outerLeftTensor M).fold_eq (unitFirst o).fold_eq).obj k :=
    MarkedArr.ext' ((edge_labelHom hZ gammaFold _ _ n).trans
      ((congrArg (labelPin gammaFold) (edge_labelHom hZ TensorObj.swapLabel _ _ k)).trans
        ((labelPin_labelPin (SegalGamma.hom_ext (by decide +revert)) k.edge).trans
          (edge_labelHom hZ gammaFold _ _ k).symm)))
  have hVn : IsRowValue W (labelPin gammaFold (u 2)) (labelCut gammaFold κ)
      (Bicategory.whiskerLeft _ (eqToHom hfold) ≫ Vg) := by
    have e := curve_firstRow h (hT.face (SimplexCategory.δ (0 : Fin 3)))
      (x' := rightSquare hv 0 (atStart 0) rightLines le_rightLines OrderHom.id allSheets)
      (map_first_totalMember_rightSquare (SimplexCategory.δ (0 : Fin 3)) (by decide) fun _ ↦ rfl)
    rw [hfold₀]
    rw [e] at hVg
    exact isRowValue_row hVg hfold
  have key := hasTwoCells_bendValue_signElbow_iff (hA := hA) hs hi hb
    (isStrictBoundary_of_eq φ W z₀ hh ht 2) (hu 2) (hue 2) (huN foldHead) (huN foldLast) hF₃ hQ
    (pr.η ≪≫ pr.ν).symm eu hn hcut hstart hVn τ ?_ ?_ ?_ uz ?_ (UnderUnits.unitBaseIso hU) ?_ hev
    ((TensorObj.pairIso (outerLeftTensor M) (unitFirst o)).app k ≪≫ eqToIso hfold.symm) Y Y'
  · refine bendValue_iff_congr (elbowValue_moved ?_ _ hfold Vg τ.hom) key
    simp [Functor.mapIso]
  · intro f hf
    refine nonempty_iso_id_of_noLabel_boundary hU huN (gammaToZero 1) (SegalGamma.unitHom (1 : ℕ))
      (labelCut_signEnd hv 0 0 _ (by decide)) ?_ (huN sndLabel ▸ hf)
    rw [show endOf n.edge = labelPin (rightInto 0 ≫ TensorObj.swapLabel)
        (rowAt (const ⦋0⦌ ⦋1⦌ 0) cR) from (congrArg endOf hne).trans
      ((congrArg (levelMap · _) (by decide)).trans (levelMap_edgeSource_label rfl hc.2)),
      labelPin_labelPin rfl, labelPin_labelPin rfl, labelPin_labelPin rfl]
    refine congrArg (fun g ↦ labelPin g (rowAt (const ⦋0⦌ ⦋1⦌ 0) cR)) ?_
    exact SegalGamma.hom_ext (by decide +revert)
  · intro f f' V hV
    exact isIso_strandValue hv 0 0 (by decide) (hfst ▸ hstr)
      (isStrictBoundary_of_eq φ W z₀ hh ht 1) (hu 1) (hue 1) (hfst ▸ huN fstLabel ▸ hV)
  · intro fy fz q f₁ B hB ν εc hεc i₀
    exact exists_exactPairing_elbowRow hv 0 0 hF z₀ hh ht hU hu hue huN hg hb.right hn hstart hx
      hxa hF₃ hκs hκp q hB ν εc hεc i₀
  · exact (TensorObj.unitLeftIso (o := U noLabel) (unitTensor hU) uz (hU _) rfl (hU _) hc₀
      (hU _)).app _
  · exact isInvertible_strandRow hv 0 0 (by decide) (hfst ▸ hstr)

end FusionFieldTheory.Extension
