import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedTop
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedUpper
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CapElements

/-!
# The top of the sheared caps at the start

At the start the upper image of the path of the boundary is, at the top triangle, the sheared
lower hemisphere itself.  So the lower cap and the reversed upper one begin with the same top.

## Main definitions

* `CobordismGeneral.Values.shearedUpperBoundaryStart j`: where the upper image of the boundary
  starts.

## Main results

* `CobordismGeneral.Values.ι₀_shearedUpperBoundaryPath`: it starts there.
* `CobordismGeneral.Values.shearedUpperBoundaryStart_topPoint`: **the common top.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (part part_mono face)
open CobordismGeneral.Slices (forgetLast appendLast)
open CobordismGeneral.Generation (cubeCornerBoundary cubeCornerBoundary_le lastFace lastFace_mono)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

variable (j) in
/-- **The start of the upper image of the path of the boundary.** -/
def shearedUpperBoundaryStart : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
    (part (cubeCornerBoundary j)).toDiagram ⟶ overlapDiagram (j + 1) :=
  Functor.whiskerLeft (forgetLast (j + 2))
    (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (shearedLowerBoundaryStart j) ≫
      upperOverlapImage (j + 1))

/-- The upper image of the path of the boundary starts there. -/
theorem ι₀_shearedUpperBoundaryPath (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (shearedUpperBoundaryPath j).app d = (shearedUpperBoundaryStart j).app d :=
  congrArg (· ≫ (upperOverlapImage (j + 1)).app _) (ι₀_shearedLowerBoundaryPath _)

/-- The last time of the top runs through the middle interval only. -/
theorem lastFace_topPoint_subset (j : ℕ) :
    (lastFace j (face (topPoint j).1)).1 1 ⊆ {1} := by
  obtain ⟨e, he⟩ := topPoint_val j
  rw [he]
  refine ((lastFace_mono j (Local.face_comp_le _ _)).1 1).trans ?_
  refine (subset_of_eq (congrFun (lastFace_face_prefixHom j topElement.1) 1)).trans ?_
  intro w hw
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
  exact Finset.mem_singleton_self _

/-- **At the top the start of the upper image is the start of the lower path.** -/
theorem shearedUpperBoundaryStart_topPoint :
    ((shearedUpperBoundaryStart j ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Local.Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)))).app
          ((appendLast (j + 2)).obj ((lastTwo j).obj
            (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))))).app (op ⦋0⦌) (topPoint j) =
      ((Functor.whiskerLeft (forgetLast (j + 2)) (shearedLowerStart j)).app _).app (op ⦋0⦌)
        (((Functor.whiskerLeft (forgetLast (j + 2))
          (Local.Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))).app _).app (op ⦋0⦌)
            (topPoint j)) := by
  let D := (forgetLast (j + 2)).obj ((appendLast (j + 2)).obj ((lastTwo j).obj
    (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 2 0))))
  have hz : face (topPoint j).1 ∈ Generation.cubeCorner j :=
    cubeCornerBoundary_le j (topPoint j).2
  have e := shearedFamily_congr (z := (topPoint j).1) rfl
    (congrArg hemisphereMember intervalReading_read.1) hz hz
    (isCapLike_hemisphereMember _) (isCapLike_hemisphereMember _)
  refine Subtype.ext ?_
  refine Eq.trans ?_ ((upperImageMap_shearedFamily_eq_self hz (lastFace_topPoint_subset j)).trans
    e.symm)
  exact congrArg (((upperImageMap (j + 1)).app D).app (op ⦋0⦌)) e

end CobordismGeneral.Values
