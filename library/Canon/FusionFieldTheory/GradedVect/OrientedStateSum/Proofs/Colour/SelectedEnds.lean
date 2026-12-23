/-
The sides of a square of values from the edges at the ends of a slab of lifts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCubeCells
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner

/-!
# Sides of squares of values at the ends of slabs

Let the edges of the undercategory at the ends of a slab be the values of lifts with exact boxes at
the curve of a closed arc and at the curve standing still at its start. Read in two directions
through a map to a first row, the one at the arc is the strict value of the lifts at the arc, the
other is the point, and both have the point at the ends of the arc.

## Main definitions

* `FusionFieldTheory.Colour.endReading`: an edge read at an index in two directions.

## Main results

* `FusionFieldTheory.LiftFamily.endEdge_arc`: **the side at the arc.**
* `FusionFieldTheory.LiftFamily.endEdge_idle`, `endEdge_arcEnd`: **the sides at the point.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex decalage
open HigherBord CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (model Index toPoint)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (curves exactLifts rowLine rowBack)
open FusionFieldTheory.Codiagonal (CubeCells decalage lineIndex lineMap rowCells lifts proj
  pointIndex)
open FusionFieldTheory.TwoDim (closedArcs emptyCurves pointDiagram pointCell)

noncomputable section

namespace FusionFieldTheory

/-- An edge of an undercategory read at an index in two directions through a map to a first row. -/
abbrev Colour.endReading {B L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (f : Codiagonal.obj (decalage B) ⟶ rowCells L) (d : Index 2)
    (a : lineIndex 1 ⦋1⦌ ⟶ forgetLast.obj d) :
    (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj (lineIndex 1 ⦋1⦌) ⟶ (model L).obj d :=
  (Functor.uncurry.obj (Codiagonal.obj (decalage B))).map a ≫
    (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d

namespace LiftFamily

open Extension (cutsAt)

variable {C B L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u)) (ρ : model C ⟶ Functor.uncurry.obj B)
  (f : Codiagonal.obj (decalage B) ⟶ rowCells L) {c : CubeCells B 1 K} {j : Fin 2}
  (t : (closedArcs : SSet.{0}) _⦋0⦌)

/-- **The side at the arc** is the strict value of the lifts there. -/
theorem endEdge_arc
    (hc : c.endEdge j = LF.exactValue π ρ ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1)) :
    lift (SSet.const t.1) (𝟙 K) ≫ (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory (π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫
          hoFiber.ι _ _ ≫ Colour.rowTheories f))).app (Index.mk 1 (cellIndex 1 0)) =
      CategoryStruct.comp
        (Y := (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj (lineIndex 1 ⦋1⦌))
        (c.endEdge j) (Colour.endReading f _ (rowLine 1 1)) := by
  have h := CubeCells.endEdge_strictHom ρ LF.joinCells LF.joinCells_head LF.joinCells_tail hc f
    (Index.mk 1 (cellIndex 1 0)) (rowLine 1 1)
  rwa [CircleValue.map_rowLine_rowBack_arc] at h

variable {point : pointDiagram ⟶ model L}
  (hpoint : Functor.whiskerRight emptyCurves.ι (tensorRight K) ≫
      strictHom (familyTheory (π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫
        hoFiber.ι _ _ ≫ Colour.rowTheories f)) =
    Canon.mapSpace.proj _ K ≫ toPoint emptyCurves.toDiagram ≫ point)

include hpoint in
/-- **The side standing still** at the start of the arc is the point at every index. -/
theorem endEdge_idle
    (hc : c.endEdge j = LF.exactValue π ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1)))) (a b : ℕ)
    (g : lineIndex 1 ⦋1⦌ ⟶ forgetLast.obj (Index.mk 1 (cellIndex a b))) :
    SSet.const (pointCell point a b) = CategoryStruct.comp
      (Y := (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj (lineIndex 1 ⦋1⦌))
      (c.endEdge j) (Colour.endReading f _ g) := by
  obtain ⟨z, hz⟩ := CircleValue.exists_emptyCurve_vertex t 0 (Index.mk 1 (cellIndex a b))
    (lineMap 1 (SimplexCategory.σ (0 : Fin 1)) ≫ g)
  refine CubeCells.endEdge_pointValue ρ LF.joinCells LF.joinCells_head LF.joinCells_tail hc f
    hpoint _ g z ?_
  rw [hz, curves.map_comp, curves.map_comp]
  rfl

include hpoint in
/-- **The ends of the side at the arc** are the point at every index. -/
theorem endEdge_arcEnd
    (hc : c.endEdge j = LF.exactValue π ρ ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1))
    (i : Fin 2) (a b : ℕ) (g : lineIndex 1 ⦋0⦌ ⟶ forgetLast.obj (Index.mk 1 (cellIndex a b))) :
    SSet.const (pointCell point a b) = CategoryStruct.comp
      (Y := (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj (lineIndex 1 ⦋1⦌))
      (c.endEdge j)
      (Colour.endReading f _ (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ g)) := by
  obtain ⟨z, hz⟩ := CircleValue.exists_emptyCurve_vertex t i (Index.mk 1 (cellIndex a b)) g
  exact CubeCells.endEdge_pointValue ρ LF.joinCells LF.joinCells_head LF.joinCells_tail hc f
    hpoint _ _ z hz

end LiftFamily

end FusionFieldTheory
