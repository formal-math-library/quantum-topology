import Canon.CobordismGeneral.Values.Proofs.StepPath.Path
import Canon.CobordismProgram.Host.Proofs.StepPath.Corner
import Canon.CobordismProgram.Host.Proofs.LevelModels

/-!
# The path between the box of the exchange and the corner of a pair, in a host

The four segments of corners of saddles, over the interval and at the coordinate framing, meet at
their ends: one ends where the next starts. So the first corner and the last one are in one
component of the maps into the filtration. The first is the box of the sheared exchange at `-1`,
with the label of its saddle. This is shown here in the classes of a host, for models level in the
last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Local (insertParam pairIndex)

open CobordismLow.Sites (intervalReading pairGrid)

open Canon (mapSpace)

open scoped unitInterval

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} (hk : c + 2 ≤ j + 2)

variable (hc : c ≤ j + 1)

omit [Host] in
/-- The framing of the path is level. -/
theorem isLevelFraming_pathFraming (P : Type) [TopologicalSpace P] :
    IsLevelFraming (pathFraming (hk.trans (j + 2).le_succ) P) := fun _ i ↦ by
  simp [pathFraming, coordinateTuple, Fin.ext_iff,
    (i.2.trans_le hk).ne']

/-- The coordinate framing without last vector, as a point. -/
abbrev levelCoordinatePoint : FramingSpace (c + 2) (j + 3) :=
  ⟨coordinateTuple (hk.trans (j + 2).le_succ), coordinateTuple_mem (hk.trans (j + 2).le_succ)⟩

/-- It is level. -/
instance isLevelPoint_coordinate : IsLevelPoint (levelCoordinatePoint hk) :=
  ⟨isLevelFraming_pathFraming hk PUnit.{1} PUnit.unit⟩

/-- **The box of the sheared exchange at minus one**, as a corner of saddles: the deformation
at time zero, with the label of a saddle. -/
def exchangeCorner : (Local.part (cubeCorner (j + 1))).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 0) ≫
    IsSaddleCorner.map hc bendTime intervalReading isSaddleCorner_bend
      (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I)) (isLevelFraming_pathFraming hk I)

/-- The end of the path, with the standard cubic of a pair as profile. -/
def turnedPairCorner : (Local.part (cubeCorner (j + 1))).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 1) ≫
    IsSaddleCorner.map hc 1 intervalReading isSaddleCorner_turn
      (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I)) (isLevelFraming_pathFraming hk I)

/-- **The two ends of the path are in one component** of the maps into the filtration. -/
theorem π₀_mk_exchangeCorner :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hk hc)) =
      SSet.π₀.mk (mapSpace.ofHom (turnedPairCorner hk hc)) := by
  have h₁ := IsSaddleCorner.map_congr (h := isSaddleCorner_bend) (hBl := isLevelFraming_pathFraming
      hk I)
    (hBl' := isLevelFraming_pathFraming hk I) hc bendTime intervalReading
    (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I))
    1 isSaddleCorner_grow (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I))
        intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ (linearGrid_zero (gammaGrid Unit) (centredPairGrid Unit) r x).imp Eq.symm Eq.symm)
    (fun r x ↦ (linearGrid_zero (exchangeEdge Unit) (pairEdge Unit) r x).imp Eq.symm Eq.symm)
    (fun r x ↦ (linearGrid_zero (gammaEdge Unit) (pairEdge Unit) r x).imp Eq.symm Eq.symm)
    (fun z ↦ by simp [bentProfile, bendTime, foldPlane, Sites.ExchangePlane.bent_one])
    (funext fun i ↦ by fin_cases i <;> simp [exchangeCovector, turnCovector]) rfl rfl
  have h₂ := IsSaddleCorner.map_congr (h := isSaddleCorner_grow) (hBl := isLevelFraming_pathFraming
      hk I)
    (hBl' := isLevelFraming_pathFraming hk I) hc 1 intervalReading (pathFraming_dotProduct (hk.trans
        (j + 2).le_succ) (P := I))
    1 isSaddleCorner_lower (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I))
        intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ linearGrid_one (gammaGrid Unit) (centredPairGrid Unit) r x)
    (fun r x ↦ linearGrid_one (exchangeEdge Unit) (pairEdge Unit) r x)
    (fun r x ↦ linearGrid_one (gammaEdge Unit) (pairEdge Unit) r x)
    (fun z ↦ by simp [foldPlane])
    (funext fun i ↦ by fin_cases i <;> norm_num [turnCovector]) rfl rfl
  have h₃ := IsSaddleCorner.map_congr (h := isSaddleCorner_lower) (hBl := isLevelFraming_pathFraming
      hk I)
    (hBl' := isLevelFraming_pathFraming hk I) hc 1 intervalReading
    (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I))
    1 isSaddleCorner_turn (pathFraming_dotProduct (hk.trans (j + 2).le_succ) (P := I))
        intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ (linearGrid_zero (centredPairGrid Unit) (pairGrid Unit) r x).imp Eq.symm Eq.symm)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun z ↦ by simp [foldPlane, turnedProfile]; ring) rfl rfl rfl
  rw [exchangeCorner, π₀_mk_pathVertex, h₁, π₀_mk_pathVertex, h₂,
    π₀_mk_pathVertex, h₃, π₀_mk_pathVertex, turnedPairCorner]

end CobordismProgram.Host
