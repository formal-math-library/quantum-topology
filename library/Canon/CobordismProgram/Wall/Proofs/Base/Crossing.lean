import Canon.CobordismProgram.Wall.Proofs.Base.CornerPairs
import Canon.CobordismProgram.Wall.Proofs.Labels.Local
import Canon.CobordismProgram.Wall.Proofs.Overlap.Crossing

/-!
# The crossing among the regular walls

For walls of positive dimension the crossing interval is a bordism with a regular wall: at its
wall the times before the last are free.  As the collared bordisms with regular walls map to all of
these by weak equivalences at every index, its component holds a collared bordism, which without
labels is in the component of the crossing among the bordisms with a wall.

## Main definitions

* `CobordismProgram.Walls.crossingBase n`: the crossing among the regular walls.
* `CobordismProgram.Walls.collarCrossing n`: a collared crossing.

## Main results

* `CobordismProgram.Walls.π₀_mk_forgetCollar_collarCrossing`: its component.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.Sub.homOfLE Opens.value)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Collar (collarFiltration)
open CobordismProgram.Wall (wallSide crossingIndex sideCrossing crossingVec forgetCollar)

noncomputable section

namespace CobordismProgram.Walls

variable (n : ℕ)

/-- The crossing has a regular wall. -/
theorem mem_baseSub_sideCrossing :
    (baseSub (n + 1)).Mem (d := crossingIndex (n + 1)) (sideCrossing (n + 1)).1 := by
  refine (sideSub_placeSide isOpen_basePlace crossesWall_basePlace).le _
    ⟨fun p _ ↦ ?_, (sideCrossing (n + 1)).2.2⟩
  change IsRegularPair (lastTimes (Opens.value (sideCrossing (n + 1)).1 p))
    (wallDiff (Opens.value (sideCrossing (n + 1)).1 p))
  rw [Wall.value_sideCrossing]
  have e : wallDiff (crossingVec (n + 1)) = Pi.single (Fin.last (n + 1)) 1 := funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp [wallDiff, wallCoord, Wall.crossingVec_last]
    | cast i => simp [wallDiff, wallCoord, Wall.crossingVec_castSucc]
  rw [e]
  exact isRegularPair_single ⟨Fin.last n, by
    simp [CobordismGeneral.Slices.lastTimes, Wall.crossingVec_castSucc]⟩

/-- The crossing among the framed bordisms with regular walls. -/
def crossingBase : ((baseSub (n + 1)).toDiagram.obj (crossingIndex (n + 1))) _⦋0⦌ :=
  ⟨(sideCrossing (n + 1)).1, mem_baseSub_sideCrossing n⟩

/-- Its component holds a collared bordism. -/
theorem exists_π₀_mk_collarToBase :
    ∃ x : ((collarFiltration (n + 1) 0).toDiagram.obj (crossingIndex (n + 1))) _⦋0⦌,
      SSet.π₀.mk (((collarToBase (n + 1)).app (crossingIndex (n + 1))).app (op ⦋0⦌) x) =
        SSet.π₀.mk (crossingBase n) := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_collarToBase_app (n + 1)
    (crossingIndex (n + 1))).bijective_mapπ₀.2 (SSet.π₀.mk (crossingBase n))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

/-- A collared crossing: any choice is in one component, as the comparison is a weak
equivalence. -/
def collarCrossing : ((collarFiltration (n + 1) 0).toDiagram.obj (crossingIndex (n + 1))) _⦋0⦌ :=
  (exists_π₀_mk_collarToBase n).choose

/-- It maps into the component of the crossing among the regular walls. -/
theorem π₀_mk_collarToBase_collarCrossing :
    SSet.π₀.mk (((collarToBase (n + 1)).app (crossingIndex (n + 1))).app (op ⦋0⦌)
      (collarCrossing n)) = SSet.π₀.mk (crossingBase n) :=
  (exists_π₀_mk_collarToBase n).choose_spec

/-- **Without labels it is in the component of the crossing.** -/
theorem π₀_mk_forgetCollar_collarCrossing :
    SSet.π₀.mk (((forgetCollar n 0).app (crossingIndex (n + 1))).app (op ⦋0⦌)
      (collarCrossing n)) = SSet.π₀.mk (sideCrossing (n + 1)) := by
  have h := congrArg (SSet.mapπ₀ ((Local.Sub.homOfLE (baseSub_le_wallSide (n + 1))).app
    (crossingIndex (n + 1)))) (π₀_mk_collarToBase_collarCrossing n)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact h

end CobordismProgram.Walls
