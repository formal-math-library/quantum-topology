/-
The middle of a cut circle as the fold of two points over two labels.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleClasses

/-!
# The middle of a cut circle

The source of the upper half of a cut circle is two points, told apart by their sides of the
axis. Read over two labels it folds to the middle corner of the circle, and its first point is
in the component of the point with the standard frame.

## Main results

* `FusionFieldTheory.CircleValue.exists_middlePoints`: **the two points of the middle.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionOne (Index endArrow foldTwo pointArrow openBord openPoint toListBord
  toListBord_openPoint isWeakEquivalence_toListBord_app)
open CobordismLow.DimensionOne.Lists (singlePoint posName familyVertex listsDiagram
  map_familyVertex)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (forgetColour)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {Y : Type} [TopologicalSpace Y]

/-- Renamed points are in one component of the lists. -/
theorem π₀_mk_familyVertex_singlePoint (b : Bool) (a a' : DimensionOne.Lists.Name) :
    SSet.π₀.mk (familyVertex (singlePoint b a)) = SSet.π₀.mk (familyVertex (singlePoint b a')) := by
  rw [← (DimensionOne.Lists.singleStrand_faces b a a).1,
    ← (DimensionOne.Lists.singleStrand_faces b a' a').1]
  let e : (listsDiagram.obj (Index.mk 1 0)) _⦋1⦌ := ComposableArrows.mk₁
    ((DimensionOne.Lists.pullFunctor some (DimensionOne.Lists.faceLevels 0 1)).map
      (DimensionOne.Lists.renameStrand b a a a' a'))
  exact SSet.π₀.sound (SSet.Edge.mk e (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))

/-- The first end of the upper elbow, as an open curve, is in the component of the point. -/
theorem π₀_mk_openEnds_first :
    SSet.π₀.mk ((openBord.map (pointArrow 0)).app (op ⦋0⦌)
        (((forgetOpen ℝ).app _).app (op ⦋0⦌) openEndsVertex)) =
      SSet.π₀.mk openPoint := by
  have hc : (toListBord.app _).app (op ⦋0⦌) (((forgetOpen ℝ).app _).app (op ⦋0⦌) openEndsVertex) =
      familyVertex (DimensionOne.Lists.capPoints
        (sideName_injective.ne (by decide : true ≠ false))) :=
    toListBord_forgetOpen openEndsVertex fun φ hφ s ↦
      crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s
  refine ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_toListBord_app _)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, toListBord_openPoint]
  refine Eq.trans (congrArg SSet.π₀.mk ?_)
    (π₀_mk_familyVertex_singlePoint true (sideName true) posName)
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toListBord.naturality (pointArrow 0)) (op ⦋0⦌)) _).trans ?_
  refine (congrArg ((listsDiagram.map _).app (op ⦋0⦌)) hc).trans ?_
  exact (map_familyVertex (pointArrow 0) _).trans
    (congrArg familyVertex DimensionOne.Lists.capPoints_first)

/-- **The two points of the middle.** Some curve over two labels folds to the middle corner of a
cut circle, has its first point in the component of the framed point, and has as its second point
a curve whose list is one downward point. -/
theorem exists_middlePoints (g : C(UnitCircle, Y)) {σ : (curves.obj (Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ) :
    ∃ q : (curves.obj (Index.mk 2 0)) _⦋0⦌,
      (curves.map foldTwo).app (op ⦋0⦌) q = (curves.map (corner 1)).app (op ⦋0⦌) σ ∧
        SSet.π₀.mk ((curves.map (pointArrow 0)).app (op ⦋0⦌) q) = SSet.π₀.mk (framesPoint 1) ∧
        ∃ (n : DimensionOne.Lists.Name) (d : (openBord.obj (Index.mk 1 0)) _⦋0⦌),
          (openCurves.app _).app (op ⦋0⦌) d = (curves.map (pointArrow 1)).app (op ⦋0⦌) q ∧
            (toListBord.app _).app (op ⦋0⦌) d = familyVertex (singlePoint false n) := by
  let c := ((forgetOpen ℝ).app _).app (op ⦋0⦌) openEndsVertex
  have hnat : ∀ {d d' : Index} (u : d ⟶ d') (x : (openBord.obj d) _⦋0⦌),
      (curves.map u).app (op ⦋0⦌) ((openCurves.app d).app (op ⦋0⦌) x) =
        (openCurves.app d').app (op ⦋0⦌) ((openBord.map u).app (op ⦋0⦌) x) :=
    fun u x ↦ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (openCurves.naturality u) (op ⦋0⦌)) x).symm
  have hc : (toListBord.app _).app (op ⦋0⦌) c = familyVertex (DimensionOne.Lists.capPoints
      (sideName_injective.ne (by decide : true ≠ false))) :=
    toListBord_forgetOpen openEndsVertex fun φ hφ s ↦
      crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s
  refine ⟨(openCurves.app _).app (op ⦋0⦌) c, ?_, ?_,
    sideName false, (openBord.map (pointArrow 1)).app (op ⦋0⦌) c, (hnat _ _).symm, ?_⟩
  · have hside : (curves.map (side 0)).app (op ⦋0⦌) σ =
        (openCurves.app _).app (op ⦋0⦌) (((forgetOpen ℝ).app _).app (op ⦋0⦌) openArrowVertex) := by
      have e : SimplexCategory.δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
      refine Eq.trans ?_ (forgetColour_recolour_open (g.comp (circlePoint 1)) openArrowVertex)
      rw [← hσ]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((forgetColour Y).naturality (side 0)) (op ⦋0⦌)) _).symm.trans ?_
      refine congrArg (((forgetColour Y).app _).app (op ⦋0⦌)) ?_
      refine Eq.trans ?_ (map_circleVertex_upper g)
      exact congrArg (fun θ ↦ ((Opens.fieldBord (colouredFrameType Y)).map
        ((𝟙 _, Quiver.Hom.op fun _ ↦ θ) : Index.mk 1 2 ⟶ Index.mk 1 1)).app (op ⦋0⦌)
          (circleVertex g)) e
    rw [hnat, ← map_endArrow_side σ 0 1 (k := 1) rfl, hside, hnat]
    refine congrArg ((openCurves.app _).app (op ⦋0⦌)) ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((forgetOpen ℝ).naturality foldTwo) (op ⦋0⦌)) _).symm.trans
      ((congrArg (((forgetOpen ℝ).app _).app (op ⦋0⦌)) ?_).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((forgetOpen ℝ).naturality (endArrow 1)) (op ⦋0⦌)) _))
    exact Subtype.ext map_lineElbow_source.symm
  · have key := π₀_mk_openEnds_first
    rw [hnat]
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (show (openCurves.app _).app (op ⦋0⦌) openPoint =
      framesPoint 1 from rfl))
    exact HigherCat.Bridge.π₀_mk_app_eq (openCurves.app (Index.mk 1 0)) key
  · refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toListBord.naturality (pointArrow 1)) (op ⦋0⦌)) _).trans ?_
    refine (congrArg ((listsDiagram.map _).app (op ⦋0⦌)) hc).trans ?_
    exact (map_familyVertex (pointArrow 1) _).trans
      (congrArg familyVertex DimensionOne.Lists.capPoints_second)

end FusionFieldTheory.CircleValue
