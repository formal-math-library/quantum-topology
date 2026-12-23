/-
The selected point at a part with the clauses of the separable target.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.SelectedFamily
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.MiddleData
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.ReadingPairs
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularSelectedCap
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularSelectedCircle
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedArcSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedCore
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedHuniq
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedInputs
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLower
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedStep
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedTurn
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget

/-!
# The selected point

At a part of the target with duals whose object carries the regular boundary, the family of lifts
over that boundary selects a cap for a plane theory of a theory of curves: the loop of one turn
at the selected cap bounds, and at every oriented theory over the curves the sides at squares
selected with it are adjoint. So the object has a fixed point of the rotations.

## Main results

* `FusionFieldTheory.exists_selectedPoint`: **the selected cap and its properties.**
* `FusionFieldTheory.hasRotationFixedPoint_of_part`: **the fixed point at a part.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint markOf levelMap pinnedMark endOf startOf)
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeCap planeCapBoundary planeVertex edgeRows edgeColumns
  isSymmetricMonoidalComplete_edge_model)
open FusionFieldTheory.Extension (targetMap modelMap levelInclusion orientedSlice upperEdge
  lowerEdge boundarySlices minimumConfiguration startOf_upperEdge)
open FusionFieldTheory.Dualizable (labelReading TCReading)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section

/-- The map of models reads the unit as the unit at the image of the empty label. -/
theorem targetMap_modelMap_unitLabel {A' C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hA' : IsSymmetricMonoidalComplete A'} {hC' : IsSymmetricMonoidalComplete C'}
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
    {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model A'))} (F : C' ⟶ A')
    (pp : ((C'.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    (targetMap hM hN (modelMap F) oneLabel).obj ((targetMap hC' hM (Extension.toModel C')
        oneLabel).obj (Codiagonal.unitLabel pp hC' oneLabel)) =
      (labelMap hN (SegalGamma.unitHom oneLabel)).obj ((targetMap hA' hN (Extension.toModel A')
        noLabel).obj
        ((targetMap hC' hA' F noLabel).obj (Codiagonal.unitLabel pp hC' noLabel))) := by
  rw [Extension.targetMap_modelMap_obj, Extension.labelMap_obj_targetMap,
    Extension.labelMap_obj_targetMap]
  exact congrArg _ (congrArg _ (Codiagonal.labelMap_unitPoint pp hC' _).symm)

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A)
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) (hD : HasDuals (D ⋙ truncation 2 1))
  (hD₃ : IsSymmetricMonoidalComplete D) {Fc : Set (Dualizable.EdgeClasses A)}
  (hFc : Fc ⊆ Dualizable.separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
    ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (hreg : regularFields ≫ g = forgetColour ≫ strictHom u)
  {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {x₀ : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0}
  (hel : HasAdjointElbows (Local.isSymmetricMonoidalComplete_curry_model hC) x₀)
  (hx₀ : SSet.π₀.mk ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj ⟨x₀⟩).mark =
    SSet.π₀.mk ((toModelReading hN (labelReading P hA₂)).pt (VecG.finTensorCat k ω)).mark)

set_option maxHeartbeats 800000 in
-- The clauses of the family, of the selection and of the sides are long types.
set_option backward.isDefEq.respectTransparency false in
include hA hF harr hC hD hu hg hcut hreg hel hx₀ hD₃ hFc hι in
/-- **The selected point.** Over the selected boundary of the regular lift, a cap of a plane
theory bounds the loop of one turn, and at every oriented theory over the same curves the sides at
squares selected with it are adjoint. -/
theorem exists_selectedPoint
    (pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {a' : LabelBicat hC oneLabel} (fl : Codiagonal.unitLabel pp hC oneLabel ⟶ a')
    {il : (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
        (Codiagonal.unitLabel pp hC oneLabel) ⟶
      (labelReading P hA₂).pt (FinTensorCat.vect k)}
    {jl : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
      (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj a'}
    (hil : IsInvertible il) (hjl : IsInvertible jl)
    (hπ₀ : SSet.π₀.mk (Codiagonal.rowObject (D ⋙ truncation 2 1) oneLabel a'.mark) =
      SSet.π₀.mk ((coherentNat.evalAt
      (CobordismLow.objectIndex 1) (CobordismGeneral.Assembly.framesPoint 1)).app (op ⦋0⦌)
        (CircleValue.rowsTheory u)))
    (hfl : Nonempty ((targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map fl ≅
      il ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ jl))
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
        (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {c : FinBimodCat k (FinTensorCat.vect k) E}
    (adj₀ : (toModelReading hN (labelReading P hA₂)).one c ⊣
      (toModelReading hN (labelReading P hA₂)).one T.evaluation)
    (i₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
    (i₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b)
        ((toModelReading hN (labelReading P hA₂)).pt E))
    (j₀ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (i₀.hom ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ i₁.inv) :
    ∃ (y : (mapSpace (Local.part Local.pairCorner).toDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌)
      (k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (_ : imageAt (pinnedι (diagramCells (model (D ⋙ truncation 2 1)))) k₀ = cornerBox y)
      (hyg : (cornerBoundaryMap (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) y =
        (mapSpace.precomp (planeCapBoundary planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          (mapSpace.ofHom g))
      (t : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)) (_ : planeRegular.ι ≫ t = g)
      (hc : (cornerBoundaryMap (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
            (mapSpace.ofHom t)) =
        (mapSpace.precomp (planeCapBoundary planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          (mapSpace.ofHom g))
      (ht : (restrictFields (D ⋙ truncation 2 1)).app (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj (D ⋙ truncation 2 1))).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (forgetColourTheory (D ⋙ truncation 2 1)).app (op ⦋0⦌) u),
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model (D ⋙ truncation 2 1))) _ hc) =
          SSet.π₀.mk (strictVertex (cornerBoundaryMap (model (D ⋙ truncation 2 1))) y hyg) ∧
        (letI := fieldsFibreModObj (D ⋙ truncation 2 1) u
         IsNullTurn (orbitAt planeRotations
           (strictVertex (restrictFields (D ⋙ truncation 2 1)) _ ht) ≫
          discFibreEvaluation (D ⋙ truncation 2 1) u)) ∧
        ∀ (W : (coherentNat (fieldBord (structureClassType 2 (Extension.Signs 2)))
            (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌),
          (mapSpace.precomp levelInclusion (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
            (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
              (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
                ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
          (mapSpace.precomp orientedEmpty.ι (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
              ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
            (mapSpace.precomp (toPoint orientedEmpty.toDiagram)
              (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom π) →
          ∀ k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌,
            imageAt (pinnedι _) k' =
              cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
            (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
                (op ⦋0⦌) k' =
              (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
                (op ⦋0⦌) k₀ →
            HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
              HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ →
            ∀ hend : endOf (upperEdge (boundarySlices W)) =
              startOf (lowerEdge (boundarySlices W)),
            Nonempty (Bicategory.Adjunction (valueArr
              (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
              (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃))
              (lowerEdge (boundarySlices W)) rfl rfl)
            (valueArr
              (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
              (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃))
              (upperEdge (boundarySlices W))
              (startOf_upperEdge (boundarySlices W)) hend)) := by
  obtain ⟨⟨pr⟩, -⟩ := nonempty_productPairs_toModelReading P hA₂ hN
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let o₀ : LabelBicat hA₂ noLabel := (targetMap hC hA₂
    (Functor.whiskerRight ι (truncation 2 1)) noLabel).obj
      (Codiagonal.unitLabel pp hC noLabel)
  let o : LabelBicat hN noLabel := (targetMap hA₂ hN (Extension.toModel _) noLabel).obj o₀
  have ho : SSet.π₀.mk ((labelMap hN (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)).mark :=
    (congrArg (fun x => SSet.π₀.mk x.mark) (Extension.labelMap_obj_targetMap (hC := hA₂)
      (hC' := hN) (Extension.toModel _) (SegalGamma.unitHom oneLabel) o₀)).trans
      (Bridge.π₀_mk_app_eq (((Bridge.cellsMap 1 ((Extension.toModel (A ⋙ truncation 2 1)).app
        oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌)) (Dualizable.π₀_unit_eq_pt_vect hA₂ P o₀))
  obtain ⟨xR, eR, ux, zu, tR, wm, wt, wt', zt, hu', ht', hv, hue, hzu, hxR, hl, hleq, hr, hreq,
      κR, hκR, uR, huR, vR, hvR, hju, hjv, hbend, βR, εR, hev, hzig, hwit⟩ :=
    Boundary.exists_regularSelectedCap T hA₂ pr o ho
      (fun _ _ => exists_toModelReading_one_iso _
        (Dualizable.exists_labelReading_one_iso P hA₂))
      (isSeparable_finTensorCat_vecG (ω := ω)) adj₀ hC hD hel
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) hx₀
  subst hleq hreq
  obtain ⟨adjR⟩ :=
    TCReading.nonempty_adjunction_conj (toModelReading hN (labelReading P hA₂)) eR adj₀
  have hFabs : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1)))
      oneLabel).obj ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
        (Extension.toModel (D ⋙ truncation 2 1)) oneLabel).obj
          (Codiagonal.unitLabel pp hC oneLabel)) =
      xR (FinTensorCat.vect k) := by
    exact (targetMap_modelMap_unitLabel (Functor.whiskerRight ι (truncation 2 1)) pp).trans hv
  obtain ⟨adjb⟩ := hbend
  obtain ⟨ju, hju⟩ := hju
  obtain ⟨jv, hjv⟩ := hjv
  obtain ⟨adj', iR, u₁, u₂, hu₁, hu₂, hsel⟩ :=
    Boundary.exists_regularSelectedCircle.{0, 0, 0, 0}
      ((toModelReading hN (labelReading P hA₂)).conj eR) T
      hu' ht' _ _ κR adjR (eqToIso huR) (eqToIso hvR) ju hju jv hjv βR εR hzig hwit
  let KR := (βR ≫ κR.hom.app (vR, uR)) ▷
    ((toModelReading hN (labelReading P hA₂)).conj eR).one T.evaluation ≫ εR
  obtain ⟨x, ee, gg, W, HW, hh, htl, φS, WS, HS, s₀, fp, ⟨hx, hxX⟩,
      ⟨he', hg', hH0, hH1, hHh, hgs⟩, ⟨hφS, hWSb, hHS0, hHS1, hHSh, hHSt, -⟩, hsx, hfe,
      -, -, hDp, hloops⟩ :=
    CircleValue.exists_selectedFamily hu hC hD pp fl hπ₀
  obtain ⟨φ₀, K₁, K₂, ζ, dd, Φ, γ, Gm, H, ⟨hK10, -, hK12, -, hK22⟩, ⟨hφ₀, hWh, hWt, hq⟩, hΦ, hΦp,
      hd, hQ, hpath, hH, hG₀, hG₁, hG₂,
      hGt, hHv, q₀, hq₀, hdv, hQv⟩ :=
    CircleValue.exists_arcMemberAt hu hC _ hH0 hH1 hHh hφS hHS0 hHS1 hHSh s₀
  obtain ⟨e₀, e₁, j₁, j₂, hx', hhalves⟩ :=
    exists_arcSquares hC (Functor.whiskerRight ι (truncation 2 1)) (labelReading P hA₂) hcut
      planeVertex hD hL hLp ha h₁ h₂ pp hxX hsx he' hgs hK10
      hK12 hK22 hφ₀ hWh hWt hq hΦ hΦp hd hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv hil hjl hfl ux
      hu' ht' hv hue hzu hxR huR hvR hev adjb βR εR hzig hFabs
  have hM₁ := isSymmetricMonoidalComplete_modelPower circle hC
  have hMA₁ :=
    isSymmetricMonoidalComplete_modelPower circle (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌)
  obtain ⟨Fa, hFa, hFab, hq₀h, hq₀m, hcls⟩ :=
    CircleValue.exists_arcRowValue CircleValue.collapse ζ (a := a)
    hC hq hWh hWt hφ₀ ha hΦ hΦp hd hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv
  let R := (toModelReading hN (labelReading P hA₂)).conj eR
  have hlm : ∀ i : Fin 2, markOf (pinnedMark _) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)) = a.mark := fun i =>
    (congrArg (markOf _) ((Bridge.IsPinned.levelMap_levelMap (by fin_cases i <;> decide) L).trans
      (hLp i))).trans ((markOf_pinPoint _).trans ha.symm)
  let lL : a ⟶ a :=
    ⟨edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2,
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hlm 0),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hlm 1)⟩
  let Sel : (G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂)) → Prop := fun A₀ =>
    ∃ (j j' : c ⟶ c) (σ : j ⟶ u₁ ≫ u₂) (adjc : R.one c ⊣ R.one T.evaluation)
      (f₀ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)),
      Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ IsSplitMono σ ∧
      (∀ g, σ ≫ A₀ g = σ) ∧
      adjc.unit ≫ KR = 𝟙 _ ∧
      adjc.unit ≫ R.two j ▷ R.one T.evaluation ≫ adj'.counit =
        (R.unit (FinTensorCat.vect k)).inv ≫ R.two f₀ ≫ (R.unit (FinTensorCat.vect k)).hom ∧
      Module.finrank k ((show FGModuleCat.{0} k from
        f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0 ∧
      ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (FinTensorCat.vect k)) ⟶ R.one c ≫ R.one T.evaluation),
        (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) →
        (∀ f : FinBimodCat.regular (FinTensorCat.vect k) ⟶
            FinBimodCat.regular (FinTensorCat.vect k),
          η ≫ R.two l ▷ R.one T.evaluation ≫ adj'.counit =
              (R.unit (FinTensorCat.vect k)).inv ≫ R.two f ≫ (R.unit (FinTensorCat.vect k)).hom →
            Module.finrank k ((show FGModuleCat.{0} k from
              f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
        (∀ f : FinBimodCat.regular (FinTensorCat.vect k) ⟶
            FinBimodCat.regular (FinTensorCat.vect k),
          η ≫ KR =
              (R.unit (FinTensorCat.vect k)).inv ≫ R.two f ≫ (R.unit (FinTensorCat.vect k)).hom →
            Module.finrank k ((show FGModuleCat.{0} k from
              f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
        (∀ g, ∃ τ : l ⟶ u₁ ≫ u₂, τ ≠ 0 ∧ τ ≫ A₀ g = τ) → Nonempty (l ≅ j)
  obtain ⟨D₀, D₁, hD₀, hD₁, hg₁⟩ := hDp
  obtain ⟨r, ⟨hrb, hr, hrmul, -⟩, hsep⟩ :=
    exists_middleLoops hC (Functor.whiskerRight ι (truncation 2 1)) hF harr (labelReading P hA₂) T
      hD pp hxX _ s₀ hsx he' hgs hH0 hH1 hh htl hfe hD₀ hD₁ hg₁ (fun ρ _ hρ => hloops ρ hρ)
      hil hjl hfl ux hu' ht' hv hue hzu hxR huR hvR ju hju jv hjv hev adjb βR εR
      hzig hFabs CobordismLow.Slices.capColour rfl
  rw [← hκR] at hx' hhalves
  have h := exists_selectedLoops (hM := hM₁) (hMA := hMA₁) hF harr hC hcut planeVertex pp hφS hWSb
    hL hLp h₁ h₂ (lL := lL) rfl hq₀h hq₀m (R := R) e₀ e₁ j₁ j₂ adj' Sel r
    (fun {hMS} adjF => (exists_selectionCore P hFc hι hD₃ hC (hM := hM₁) (hMA := hMA₁) planeVertex
          hh htl hHS0 hHS1 hHSh hHSt s₀ eR e₀ e₁ j₁ j₂ adj' iR hu₁ hu₂ hhalves r
          ⟨hrb, hr, hrmul⟩ hsep Sel fun {B₂} _ {p} Tt {d d' t} iw iw' h1 h2 h3 φ ψ h4 h5 h6 => by
            obtain ⟨A', hA', j, j', σ, adjc, f₀, hsA⟩ := hsel Tt iw iw' h1 h2 h3 φ ψ h4 h5 h6
            refine ⟨A', hA', j, j', σ, adjc, f₀, ?_⟩
            exact hsA) adjF)
  obtain ⟨W₁, -, hW₁h, hW₁t, adjF, A₀, v, hadjF, hA₀, hval, hiff, -⟩ := h
  obtain ⟨jσ, jσ', σ, adjc, f₀, hj₁, hj₂, hσ, hσs, hfix, hone, hf₀, hne, huniqj⟩ := hA₀
  have hKR : IsIso (adjc.unit ≫ KR) := by rw [hone]; exact IsIso.id _
  obtain ⟨y, k₀, wk, adjU, hy, hk₀, hyg, t, htg, hc, ht, hcap, hnull⟩ :=
    exists_selectedTurn P hA₂ hF harr hC hD hu hg hcut hreg planeVertex ω T hL hLp ha h₁ h₂
      adj₀ i₀ i₁ j₀ e₀ e₁ j₁ j₂ _ adjc Φ hΦ hΦp hx'
  have hfm : ∀ i : Fin 2, markOf (pinnedMark _) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))) = a.mark := fun i =>
    (congrArg (markOf _) (levelMap_const_levelMap_σ _ i)).trans ((markOf_pinPoint _).trans ha.symm)
  let fa : a ⟶ a :=
    ⟨levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hfm 0),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hfm 1)⟩
  have hY : R.two (u₁ ≫ u₂) ▷ R.one T.evaluation ≫ adj'.counit = KR := by
    exact Boundary.whiskerRight_halves_comp_counit R T adj' hu₁ hu₂
  have hR : ∀ {C' E' : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C' E'} (x y : M ⟶ N),
      Extension.HasTwoCells (Local.isSymmetricMonoidalComplete_curry_model
          (isSymmetricMonoidalComplete_fixLast hA ⦋1⦌))
        (Extension.modelHom_comp_eq_id (identityArrow_arrowSource A))
        (Extension.modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two x) (R.two y) ↔
          Nontrivial (x ⟶ y) := fun x y =>
    (Extension.hasTwoCells_conj_two_iff _ _ _ eR x y).trans
      (Extension.hasTwoCells_modelReading_two_iff P hA x y)
  suffices hsides : _ from ⟨y, k₀, hk₀.1, hyg, t, htg, hc, ht, hcap, hnull, hsides⟩
  intro W hWl hWe k' hk' hcol harr' hend
  refine Extension.nonempty_adjunction_sides_of_selectedLoops P hD₃ hD hFc hι (hM := hM₁)
    (hMA := hMA₁) hu (W₀ := W₁) hW₁h hW₁t hk₀.2.1 ?hsel hWl hWe 
      (fun a b c => (Extension.homMk_eq_of_selectedLoops P hD₃ (hC := hC) hD hFc hι T hR hu hcut hL
        hLp ha h₁ h₂
      (lL := lL) rfl e₀ e₁ j₁ j₂ hY hone hwit A₀ σ
      hf₀ hne huniqj hW₁h hW₁t hadjF hval hiff hk₀.2.1 hk₀.2.2.1 hk₀.2.2.2.2.1 hk₀.2.2.2.2.2
      ?hsel hφ₀ hWh hWt hq hΦ hΦp hq₀h hFa hFab hcls hx' hWl hWe a b c).2)
      hk' hcol harr' hend
  case hsel =>
    intro γ v₁ e hv hve
    obtain ⟨Q, hQi, hQr⟩ := hval γ hv hve
    obtain ⟨hf, hg', hfx, htwo⟩ := Extension.exists_selection_of_turn P hD₃ hFc hι
        hR e₀ e₁ j₁ j₂
        hk₀.2.2.2.2.2 hadjF σ (hfix γ) hf₀ hne h₁ h₂ (f := fa) (g := lL) rfl rfl wk hk₀.2.2.1
        hk₀.2.2.2.2.1 (v := v γ) (hiff γ) hQi
    exact ⟨_, _, _, hf, hg', hfx, Q, _, hQr, htwo⟩


end

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]

set_option backward.isDefEq.respectTransparency false in
/-- **The fixed point at a part.** An object of a part with duals which carries the regular
boundary and whose elbows are adjoint has a fixed point of the rotations. -/
theorem hasRotationFixedPoint_of_part (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (hA : IsSymmetricMonoidalComplete A)
    (P : TCPresentation k A) (ω : groupCohomology.mulCocycles₃ G kˣ)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    {F₀ : Set (Dualizable.EdgeClasses A)} (hF₀ : F₀ ⊆ Dualizable.separableEdges P)
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        Dualizable.HasEdgesIn F₀ m K z)
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
      SSet.π₀.mk (P.obj (VecG.finTensorCat k ω)))
    (hreg₀ : ∀ (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
        (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj
          (op Codiagonal.pointIndex)) _⦋0⦌),
        ∃ (f : Codiagonal.unitLabel p hC oneLabel ⟶
            ⟨mapPoint (Dualizable.truncationCells (D.obj (1 : ℕ))).hom
              (Dualizable.objMark (D.obj (1 : ℕ)) d)⟩)
          (i : (Extension.targetMap hC hA₂ (Functor.whiskerRight ι
              (truncation 2 1)) oneLabel).obj
            (Codiagonal.unitLabel p hC oneLabel) ⟶
              (labelReading P hA₂).pt (FinTensorCat.vect k))
          (j : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
            (Extension.targetMap hC hA₂ (Functor.whiskerRight ι
              (truncation 2 1)) oneLabel).obj
              ⟨mapPoint (Dualizable.truncationCells (D.obj (1 : ℕ))).hom
                (Dualizable.objMark (D.obj (1 : ℕ)) d)⟩),
          IsInvertible i ∧ IsInvertible j ∧ Nonempty ((Extension.targetMap hC hA₂
              (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map f ≅
            i ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    (helb : ∀ {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0},
        SSet.π₀.mk x = SSet.π₀.mk (mapPoint (SeparablePart.toModelCells D)
          (Dualizable.objMark (D.obj (1 : ℕ)) d)) →
          CobordismLow.Slices.HasAdjointElbows
            (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) x) :
    HasRotationFixedPoint A (P.obj (VecG.finTensorCat k ω)) := by
  refine hasRotationFixedPoint_of_selectedPoints hA P ι (fun m K => (hι m K).1) hD hd d hdx
    fun u p hp hu => ?_
  have hCd : HasDuals (D ⋙ truncation 2 1) :=
    CobordismGeneral.Slices.hasDuals_truncation one_le_two hd
  have hA₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA
  have hN := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hA₂
  have hF : ∀ n K, IsComponentInclusion
      (((Functor.whiskerRight ι (truncation 2 1)).app n).app K) :=
    fun n K => (hι _ _).1
  have : TensorCat.IsSemisimple (VecG.finTensorCat k ω).carrier :=
    (VecG.isFusion (k := k) (ω := ω)).toIsMultifusion.toIsSemisimple
  have : TensorCat.IsSemisimple (VecG.finTensorCat k ω).mop.carrier :=
    (VecG.finTensorCat k ω).isSemisimple_mop
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (VecG.finTensorCat k ω)
    (VecG.finTensorCat k ω).mop
  obtain ⟨g, π, L, a, b, f₁, f₂, e₀, e₁, c, hπu, hgπ, hcut, hreg, hL, hLp, ha, h₁, h₂, -,
      ⟨adj₀⟩, ⟨j₀⟩, -⟩ :=
    exists_selectedInputs P hA hA₂ hN ι hC hCd helb T hdx hp hu planeVertex
  let pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj
      (op Codiagonal.pointIndex)) _⦋0⦌ :=
    ((((D ⋙ truncation 2 1).map (HigherCat.gammaToZero 1)).app
      (op Codiagonal.pointIndex))).app (op ⦋0⦌)
      (((D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj Codiagonal.pointIndex)).op).app
        (op ⦋0⦌) d)
  obtain ⟨fl, il, jl, hil, hjl, ⟨efl⟩⟩ := hreg₀ hA₂ pp
  obtain ⟨y, k₀, hk, hyg, t, htg, hc, ht, hcap, hnull, hside⟩ :=
    exists_selectedPoint hA P hA₂ hC hCd hD hF₀ hι hF harr hπu hgπ hcut hreg ω T
      (helb rfl) (π₀_mk_modelMap_objMark ι hdx rfl) pp fl hil hjl (π₀_mk_rowObject_objMark hu)
      ⟨efl⟩
      hL hLp ha h₁ h₂ adj₀ e₀ e₁ j₀
  exact ⟨g, π, y, k₀, t, _, hc, hyg, ht, ⟨hπu, hcut, hgπ, htg⟩, hcap, hnull, hk,
    hside⟩

end FusionFieldTheory
