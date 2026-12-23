/-
The points and circles of coloured chains on curves with parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.MovedPair
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice

/-!
# The points of a loop on curves with parameters

At a parameter with a still colour a curve with that parameter has this colour, and along an edge
of parameters whose colours run along a path it is the edge of that path of colours.  So the
points, the chains and the middle of the coloured circle are values of curves with parameters.

## Main results

* `FusionFieldTheory.CircleValue.colourCurves_vertex`, `colourCurves_edge`: **the two cases.**
* `FusionFieldTheory.CircleValue.colourCurves_circle`, `colourCurves_lineEnds`: the constant
  circle and the start of the path of the middle.
* `FusionFieldTheory.CircleValue.colourCurves_forgetColour`: forgetting the colours.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism
open CobordismLow (extComplex stdRestrict)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (colouredFrameType recolour colourEdge circleVertex lineEndsVertex
  loopTurn middlePoint)
open FusionFieldTheory.Extension (forgetColour)
open FusionFieldTheory.Codiagonal (lineIndex)
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {K : SSet.{0}}
  (k : K ⟶ extComplex Y)

/-- Curves with the colours of their parameters forget to the curves. -/
theorem colourCurves_forgetColour :
    colourCurves k ≫ forgetColour Y = Canon.mapSpace.proj curves K := by
  ext d L ⟨x, u⟩
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- **At a still parameter** a curve has its colour. -/
theorem colourCurves_vertex {d : CobordismLow.Local.Index 1}
    (c : ((fieldBord (colouredFrameType X)).obj d) _⦋0⦌) {s : K _⦋0⦌} {y : Y}
    (hs : k.app (op ⦋0⦌) s = (ContinuousMap.const (ExtSimplex 0) y : C(ExtSimplex 0, Y))) :
    ((colourCurves k).app d).app (op ⦋0⦌) (((forgetColour X).app d).app (op ⦋0⦌) c, s) =
      ((recolour (ContinuousMap.const X y)).app d).app (op ⦋0⦌) c :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl
    (congrArg (fun w : C(ExtSimplex 0, Y) ↦ stdRestrict w p.2) hs)

/-- A point of the standard edge is that of its parameter. -/
theorem stdToExt_eq_edgePoint (t : Canon.TopologicalSimplex 1) :
    stdToExt t = ExtSimplex.edgePoint (t.1 1) := by
  have h : t.1 0 + t.1 1 = 1 := (Fin.sum_univ_two t.1).symm.trans t.2.2
  refine ExtSimplex.ext (funext fun i ↦ ?_)
  fin_cases i
  · change t.1 0 = 1 - t.1 1
    linarith
  · rfl

/-- **Along an edge of parameters** a curve has the edge of the path of their colours. -/
theorem colourCurves_edge {d : CobordismLow.Local.Index 1}
    (c : ((fieldBord (colouredFrameType X)).obj d) _⦋0⦌) {e : K _⦋1⦌} {δ : C(I, Y)}
    (he : ∀ t : I, (show C(ExtSimplex 1, Y) from k.app (op ⦋1⦌) e) (ExtSimplex.edgePoint t) =
      δ t) :
    ((colourCurves k).app d).app (op ⦋1⦌)
        ((curves.obj d).σ 0 (((forgetColour X).app d).app (op ⦋0⦌) c), e) =
      colourEdge (δ.comp ⟨Prod.fst, continuous_fst⟩) c := by
  refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl ?_
  change (show C(ExtSimplex 1, Y) from k.app (op ⦋1⦌) e) (stdToExt p.2) =
    δ (edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) p.2)
  have ht : (edgeParam (L := op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) p.2 : ℝ) =
      p.2.1 1 :=
    congrArg (fun g : C(Canon.TopologicalSimplex 1, Canon.TopologicalSimplex 1) ↦ (g p.2).1 1)
      (Canon.TopologicalSimplex.map_id ⦋1⦌)
  rw [stdToExt_eq_edgePoint, ← ht]
  exact he _

variable {s : K _⦋0⦌} {y : Y}
  (hs : k.app (op ⦋0⦌) s = (ContinuousMap.const (ExtSimplex 0) y : C(ExtSimplex 0, Y)))

include hs in
/-- The curve of a circle at a still parameter is the constant chain. -/
theorem colourCurves_circle (g : C(CobordismLow.Slices.UnitCircle, X)) :
    ((colourCurves k).app (lineIndex 1 ⦋2⦌)).app (op ⦋0⦌)
        (((forgetColour X).app (lineIndex 1 ⦋2⦌)).app (op ⦋0⦌) (circleVertex g), s) =
      circleChain (𝟙 _) (ContinuousMap.const CobordismLow.Slices.UnitCircle y) :=
  (colourCurves_vertex k (circleVertex g) hs).trans
    (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)

include hs in
/-- The curve of the two middle points at a still parameter is the start of their path. -/
theorem colourCurves_lineEnds {δ : C(I, Y)} (hδ : δ 0 = y) :
    ((colourCurves k).app (lineIndex 2 ⦋0⦌)).app (op ⦋0⦌)
        (((forgetColour ℝ).app (lineIndex 2 ⦋0⦌)).app (op ⦋0⦌) lineEndsVertex, s) =
      ((fieldBord (colouredFrameType Y)).obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath (𝟙 _) δ) := by
  refine (colourCurves_vertex k _ hs).trans ?_
  refine Eq.trans ?_ (CobordismLow.Slices.δ_colourEdge (loopTurn δ) lineEndsVertex).1.symm
  rw [CobordismLow.Slices.colourAt_loopTurn_zero, hδ]
  rfl

variable {e : K _⦋1⦌} {δ : C(I, Y)}
  (he : ∀ t : I, (show C(ExtSimplex 1, Y) from k.app (op ⦋1⦌) e) (ExtSimplex.edgePoint t) = δ t)

include he in
/-- The curve of the first middle point along the edge is its loop. -/
theorem colourCurves_pointLoop :
    ((colourCurves k).app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
        ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
          (((forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0)), e) =
      pointLoop (𝟙 _) δ :=
  colourCurves_edge k (middlePoint 0) he

include he in
/-- The curve of the second middle point along the edge is its loop. -/
theorem colourCurves_sndPointLoop :
    ((colourCurves k).app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
        ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
          (((forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 1)), e) =
      sndPointLoop (𝟙 _) δ :=
  colourCurves_edge k (middlePoint 1) he

end FusionFieldTheory.CircleValue

end
