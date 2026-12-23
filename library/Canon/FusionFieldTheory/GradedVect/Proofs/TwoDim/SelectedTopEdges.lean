/-
The short edges of the top of the boundary of the cap of a theory of curves.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CapLabel
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.FusionFieldTheory.Proofs.Caps.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Caps.CirclePaths
import Canon.FusionFieldTheory.Proofs.Components.StrictHom

/-!
# The short edges of the top of the boundary of the cap

When a theory of bordisms without critical points restricts on products with the interval to a
theory of curves without colours, the sides of the boundary of the cap are the circle of that
theory in one colour, and the right short edge of its top is the upper elbow. In the model of the
truncation of a presented target the upper elbow is then, up to a path, the evaluation of the
tensor category at the point.

## Main results

* `FusionFieldTheory.TwoDim.π₀_mk_edgeOf_planeCapBoundary_right`: **the right short edge.**
* `FusionFieldTheory.TwoDim.π₀_mk_upperCell`: the upper elbow at a tensor category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
  TensorCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono model cornerSides_le)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFrameType colouredFields
  recolour curveMap circleSides plainCircle upperCell)
open CobordismGeneral.Values (planeCapBoundary forgetPlane)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- Products of coloured curves with the interval, labels zero and then forgotten, are the
products. -/
theorem curveMap_forgetPlane : curveMap ≫ forgetPlane = RotationSphere.regularFields :=
  (cancel_mono (CobordismLow.Slices.regularSub (fieldStructure (frameType 2 2))).ι).1 rfl

/-- Forgetting the colours ignores recolourings. -/
theorem recolour_forgetColour (y : Directions) :
    Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Directions y)) ≫
      RotationSphere.forgetColour = RotationSphere.forgetColour :=
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {g : (CobordismLow.Slices.regularSub (fieldStructure (frameType 2 2))).toDiagram ⟶ model C}
  {v : forgetLast ⋙ CobordismLow.Opens.fieldBord (frameType 1 1) ⟶ model C}
  (hg : RotationSphere.regularFields ≫ g = RotationSphere.forgetColour ≫ v)
  (s : directionSimplices _⦋0⦌) (y : Directions)

include hg in
/-- On the sides the boundary of the cap is the circle of one colour. -/
theorem π₀_mk_planeCapBoundary_sides :
    SSet.π₀.mk ((mapSpace.precomp (Local.Sub.homOfLE (part_mono cornerSides_le)) (model C)).app
        (op ⦋0⦌) ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
          (mapSpace.ofHom g))) =
      SSet.π₀.mk (plainCircle (RotationSphere.forgetColour ≫ v) y) := by
  have h := (CobordismLow.Slices.isHomotopic_precomp_circleSides s (model C)).π₀_mk_eq
    (mapSpace.ofHom (forgetPlane ≫ g))
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [mapSpace.precomp_ofHom, planeCapBoundary, Category.assoc]
  · rw [plainCircle, mapSpace.precomp_ofHom, Category.assoc, reassoc_of% curveMap_forgetPlane, hg,
      reassoc_of% recolour_forgetColour]

/-- Values at faces of maps in one component are in one component. -/
theorem π₀_mk_cellValue_eq {Z : Local.Diagram 2} {S : LowerSet (Local.Face 1 Local.pairIndex)}
    {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    {h : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))
      (pairFace α β) ∈ S}
    {t t' : (mapSpace (part S).toDiagram Z) _⦋0⦌} (e : SSet.π₀.mk t = SSet.π₀.mk t') :
    SSet.π₀.mk (cellValue t α β h) = SSet.π₀.mk (cellValue t' α β h) := by
  have e' := congrArg (SSet.mapπ₀ (facePath Z α β h)) e
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, facePath_app, facePath_app] at e'

include hg in
/-- **The right short edge is the upper elbow.** -/
theorem π₀_mk_edgeOf_planeCapBoundary_right :
    SSet.π₀.mk (edgeOf (diagramCells (model C)) (boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))) 1 2) =
      SSet.π₀.mk (upperCell (RotationSphere.forgetColour ≫ v) (ContinuousMap.const ℝ y)) := by
  rw [← CobordismLow.Slices.cellValue_circleSides_right]
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (π₀_mk_cellValue_eq (π₀_mk_planeCapBoundary_sides hg s y))
  exact ((map_fst_cellValue _ _
      (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
        (Or.inr (Or.inl (by decide))))).trans ((cellValue_congr _
      (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) rfl
      (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
        (Or.inr (Or.inl (by decide))))).trans rfl))

/-- The values of a theory of lists at two points in one direction are in one component. -/
theorem π₀_mk_familyValue_singlePoint {Z : Local.Diagram 2}
    (z : forgetLast ⋙ DimensionOne.Lists.listsDiagram ⟶ Z) (b : Bool)
    (a a' : DimensionOne.Lists.Name) :
    SSet.π₀.mk (familyValue z (DimensionOne.Lists.singlePoint b a)) =
      SSet.π₀.mk (familyValue z (DimensionOne.Lists.singlePoint b a')) := by
  rw [← (DimensionOne.Lists.singleStrand_faces b a a).1,
    ← (DimensionOne.Lists.singleStrand_faces b a' a').1]
  exact π₀_mk_familyValue_of_hom z ((DimensionOne.Lists.pullFunctor _ _).map
    (DimensionOne.Lists.renameStrand b a a a' a'))

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- **The upper elbow at a tensor category.** When a theory of curves in the model of the
truncation to two directions has at the point the object of a tensor category `B`, its upper
elbow in one colour is in the component of the edge of the evaluation of `B`. -/
theorem π₀_mk_upperCell (hA : IsSymmetricMonoidalComplete A)
    {B E : FinTensorCat.{0, 0, 1} k} [IsSemisimple B.carrier] [IsSemisimple B.mop.carrier]
    (T : FinTensorCat.Product B B.mop E) {Y : Type} [TopologicalSpace Y]
    (w : forgetLast ⋙ CobordismLow.Opens.fieldBord (colouredFrameType Y) ⟶
      model (A ⋙ NUpleSimplicialSpace.truncation 2 1)) (y : Y)
    (hw : SSet.π₀.mk (CobordismLow.Slices.curveCell w (((CobordismLow.Slices.plainColour y).app
        _).app (op ⦋0⦌) DimensionOne.openPoint)) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (Dualizable.objMark (A.obj (1 : ℕ)) (P.obj B)))) :
    SSet.π₀.mk (upperCell w (ContinuousMap.const ℝ y)) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1))
          (Dualizable.oneArr P T.evaluation).edge)) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA))
  obtain ⟨z, H, h₀, h₁⟩ := CobordismLow.Slices.exists_plainTheory hF w y
  refine Eq.trans ?_ (π₀_mk_familyValue_capFamily P hA T z
    CobordismLow.Slices.sideName_true_ne_false ?_)
  · refine (congrArg SSet.π₀.mk (CobordismLow.Slices.δ_one_curvePath_plain h₀
      CobordismLow.Slices.openArrowVertex).symm).trans ?_
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (CobordismLow.Slices.δ_zero_curvePath_plain h₁
      CobordismLow.Slices.toListBord_openArrowVertex))
    exact SSet.π₀.sound (SSet.Edge.mk _ rfl rfl)
  · refine (π₀_mk_familyValue_singlePoint z _ _ DimensionOne.Lists.posName).trans
      (Eq.trans ?_ hw)
    refine Eq.trans (Eq.symm ?_) (congrArg SSet.π₀.mk
      ((CobordismLow.Slices.δ_one_curvePath h₀ DimensionOne.openPoint).trans
        (CobordismLow.Slices.curveCell_comp _ w _)))
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (CobordismLow.Slices.δ_zero_curvePath_plain h₁
      DimensionOne.toListBord_openPoint))
    exact SSet.π₀.sound (SSet.Edge.mk _ rfl rfl)

end FusionFieldTheory.TwoDim
