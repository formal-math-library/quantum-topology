import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowFalling
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowPairing
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowRising
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowTop
import Canon.CobordismProgram.Wall.Proofs.Base.Two.EndsLift
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.Two.OffWallPairing
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Sides
import Canon.CobordismProgram.Wall.Proofs.Base.Two.TransposedEdge

/-!
# The upper half in dimension two as pairs over the turned edge

The turned edge moved along the first position is, after a cut, two legs composed with a universal
pairing off the wall, the leg labelled one crossing the wall and the other shrinking to a point.
The upper half is pairs over the overlap with the crossing leg, so with the moved edge, and the
path back keeps the ends off the wall.

## Main results

* `CobordismProgram.Walls.endsPart_eq_part_boundary`: the ends of an edge are its boundary.
* `CobordismProgram.Walls.exists_isPairsForm_turnedCapEdge`
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.DimensionOne (Index endsPart dualBase labelsIndex vertexIndex)
open CobordismLow.Local (part boundary Sub.homOfLE)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Generation (cubeIndex)
open CobordismGeneral.Values (IsPairsForm)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-- The ends of an edge at one label are its boundary. -/
theorem endsPart_eq_part_boundary : endsPart = part (boundary 1 (cubeIndex 1)) := by
  refine (DimensionOne.part_congr (t := DimensionOne.boundary 1 1) fun G hG ↦ ?_).trans
    (congrArg part (DimensionOne.toFaces_boundary 1 1))
  rw [DimensionOne.mem_endFaces, DimensionOne.mem_boundary]
  revert hG G
  decide

/-- A pairs form with all caps passes to an equal part. -/
theorem exists_isPairsForm_of_eq {d : Index} {S S' : Local.Sub (Local.corep d)} (h : S = S')
    {N T Z : Local.Diagram 1} {a : N ⟶ T} {e : Local.corep d ⟶ T} {v : S.toDiagram ⟶ N}
    {w : v ≫ a = S.ι ≫ e} (hP : IsPairsForm (Z := Z) w Set.univ) :
    ∃ (v' : S'.toDiagram ⟶ N) (w' : v' ≫ a = S'.ι ≫ e), IsPairsForm (Z := Z) w' Set.univ := by
  subst h
  exact ⟨v, w, hP⟩

/-- A map out of a diagram takes the class of an index to the point it is given by. -/
theorem app_app_id_of_comp_eq {d : Index} {F G : Local.Diagram 1} {f : Local.corep d ⟶ F}
    {g : F ⟶ G} {x : (G.obj d) _⦋0⦌} (h : f ≫ g = elementMap x) :
    (g.app d).app (op ⦋0⦌) ((f.app d).app (op ⦋0⦌) (𝟙 d)) = x :=
  (congrArg (fun t ↦ (t.app d).app (op ⦋0⦌) (𝟙 d)) h).trans (Slices.elementMap_app_id x)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **The upper half is pairs over both halves with the turned edge.** -/
theorem exists_isPairsForm_turnedCapEdge (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) :
    ∃ (v : (part (boundary 1 (cubeIndex 1))).toDiagram ⟶
        (slicedWallSubOn (InBothHalves (k := 0))).toDiagram)
      (w : v ≫ Sub.homOfLE (slicedWallSubOn_inBothHalves_le 0) =
        (part (boundary 1 (cubeIndex 1))).ι ≫ elementMap (turnedCapEdge 0)),
      IsPairsForm (Z := Local.model D) w Set.univ := by
  have hleg : IsPairsForm (Z := Local.model D) (endsLift_comp
      ((upperSlices.toDiagram.map (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app (op ⦋0⦌)
        elbowLegs)) Set.univ :=
    isPairsForm_halfEdge hD hd _ π₀_mk_risingLeg _
  have hmoved : IsPairsForm (Z := Local.model D) (endsLift_comp
      ((upperSlices.toDiagram.map (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌)
        elbowCut)) Set.univ :=
    isPairsForm_transposedEdge hD bothToUpper elbowCut elbowLegs map_labelsIndex_elbowLegs
      elbowPairing
      (congrArg ((bothToUpper.app _).app _) (app_app_id_of_comp_eq (arrow_pairingOf _ _ _ _ _)))
      (congrArg ((bothToUpper.app _).app _) (app_app_id_of_comp_eq (points_pairingOf _ _ _ _ _)))
      (elbowPoints 0) rfl fallingLeg rfl
      fallingPoint π₀_mk_fallingLeg (isUniversalPairing_elbowPairing hD) _ _ hleg
  have hstart : IsPairsForm (Z := Local.model D) (endsLift_comp (turnedCapEdge 0)) Set.univ :=
    isPairsForm_endsLift_of_π₀_eq hD
      ((congrArg SSet.π₀.mk map_vertexIndex_elbowCut).trans π₀_mk_elbowMoved) hmoved
  exact exists_isPairsForm_of_eq endsPart_eq_part_boundary hstart

end CobordismProgram.Walls
