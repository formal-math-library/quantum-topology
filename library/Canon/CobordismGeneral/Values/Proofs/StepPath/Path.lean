import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Values.Proofs.StepPath.Segments
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath

/-!
# The path between the box of the exchange and the corner of a pair

The four segments of corners of saddles, over the interval and at the coordinate framing, meet at
their ends: one ends where the next starts.  So the first corner and the last
one are in one component of the maps into the filtration.  The first is the
box of the sheared exchange at `-1`, with the label of its saddle.

## Main definitions

* `CobordismGeneral.Values.pathFraming`: the coordinate framing over any parameters.
* `CobordismGeneral.Values.pathVertex`: the ends of the interval.
* `CobordismGeneral.Values.exchangeCorner`, `turnedPairCorner`: the two ends of the path.

## Main results

* `CobordismGeneral.Values.π₀_mk_exchangeCorner`: they are in one component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam pairIndex)
open CobordismLow.Sites (intervalReading pairGrid)
open Canon (mapSpace)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} (hk : c + 2 ≤ j + 3)

/-- The coordinate framing, constant over the parameters. -/
def pathFraming (P : Type) [TopologicalSpace P] : C(P, FramingSpace (c + 2) (j + 3)) :=
  ContinuousMap.const P ⟨coordinateTuple hk, coordinateTuple_mem hk⟩

/-- It is orthonormal. -/
theorem pathFraming_dotProduct {P : Type} [TopologicalSpace P] (p : P) (i l : Fin (c + 2)) :
    (pathFraming hk P p).1 i ⬝ᵥ (pathFraming hk P p).1 l = if i = l then 1 else 0 := by
  simp [pathFraming, coordinateTuple, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- The ends of the interval as vertices. -/
def pathVertex (v : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm v

/-- An end is read as itself. -/
theorem read_pathVertex (v : Fin 2) (x : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    intervalReading.read (pathVertex v) x = if v = 0 then 0 else 1 :=
  Subtype.ext ((edgeParam_const (L := op ⦋0⦌) v x).trans (by fin_cases v <;> simp))

/-- The two ends of a segment lie in one component of the maps. -/
theorem π₀_mk_pathVertex {X Y : Local.Diagram (j + 3)}
    (f : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) :
    SSet.π₀.mk (mapSpace.ofHom (insertParam X (pathVertex 0) ≫ f)) =
      SSet.π₀.mk (mapSpace.ofHom (insertParam X (pathVertex 1) ≫ f)) := by
  have e : ∀ s, (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (mapSpace.ofHom f)) ≫
      Local.member X Y Δ[1]).app (op ⦋0⦌) s = mapSpace.ofHom (insertParam X s ≫ f) := fun s ↦ by
    rw [← mapSpace.precomp_ofHom, ← Local.member_eq_precomp_insertParam, NatTrans.comp_app_apply]
    rfl
  have h := congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.const (mapSpace.ofHom f)) ≫ Local.member X Y Δ[1]))
    (Subsingleton.elim (SSet.π₀.mk (pathVertex 0)) (SSet.π₀.mk (pathVertex 1)))
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h

/-- The intervals moving linearly start at the first. -/
theorem linearGrid_zero {n : ℕ} {k : Fin n → ℕ} (D D' : MovingGrid Unit k) (r : Fin n)
    (x : Fin (k r + 1)) :
    (linearGrid D D').lo r x 0 = D.lo r x () ∧ (linearGrid D D').hi r x 0 = D.hi r x () := by
  simp

/-- They end at the second. -/
theorem linearGrid_one {n : ℕ} {k : Fin n → ℕ} (D D' : MovingGrid Unit k) (r : Fin n)
    (x : Fin (k r + 1)) :
    (linearGrid D D').lo r x 1 = D'.lo r x () ∧ (linearGrid D D').hi r x 1 = D'.hi r x () := by
  simp

variable (hc : c ≤ j + 1)

/-- **The box of the sheared exchange at minus one**, as a corner of saddles: the deformation
at time zero, with the label of a saddle. -/
def exchangeCorner : (Local.part (cubeCorner (j + 1))).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 0) ≫
    isSaddleCorner_bend.map hc bendTime intervalReading (pathFraming_dotProduct hk (P := I))

/-- The end of the path, with the standard cubic of a pair as profile. -/
def turnedPairCorner : (Local.part (cubeCorner (j + 1))).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 1) ≫
    isSaddleCorner_turn.map hc 1 intervalReading (pathFraming_dotProduct hk (P := I))

/-- **The two ends of the path are in one component** of the maps into the filtration. -/
theorem π₀_mk_exchangeCorner :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hk hc)) =
      SSet.π₀.mk (mapSpace.ofHom (turnedPairCorner hk hc)) := by
  have h₁ := isSaddleCorner_bend.map_congr hc bendTime intervalReading
    (pathFraming_dotProduct hk (P := I))
    1 isSaddleCorner_grow (pathFraming_dotProduct hk (P := I)) intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ (linearGrid_zero (gammaGrid Unit) (centredPairGrid Unit) r x).imp Eq.symm Eq.symm)
    (fun r x ↦ (linearGrid_zero (exchangeEdge Unit) (pairEdge Unit) r x).imp Eq.symm Eq.symm)
    (fun r x ↦ (linearGrid_zero (gammaEdge Unit) (pairEdge Unit) r x).imp Eq.symm Eq.symm)
    (fun z ↦ by simp [bentProfile, bendTime, foldPlane, Sites.ExchangePlane.bent_one])
    (funext fun i ↦ by fin_cases i <;> simp [exchangeCovector, turnCovector]) rfl rfl
  have h₂ := isSaddleCorner_grow.map_congr hc 1 intervalReading (pathFraming_dotProduct hk (P := I))
    1 isSaddleCorner_lower (pathFraming_dotProduct hk (P := I)) intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ linearGrid_one (gammaGrid Unit) (centredPairGrid Unit) r x)
    (fun r x ↦ linearGrid_one (exchangeEdge Unit) (pairEdge Unit) r x)
    (fun r x ↦ linearGrid_one (gammaEdge Unit) (pairEdge Unit) r x)
    (fun z ↦ by simp [foldPlane])
    (funext fun i ↦ by fin_cases i <;> norm_num [turnCovector]) rfl rfl
  have h₃ := isSaddleCorner_lower.map_congr hc 1 intervalReading
    (pathFraming_dotProduct hk (P := I))
    1 isSaddleCorner_turn (pathFraming_dotProduct hk (P := I)) intervalReading
    (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ (linearGrid_zero (centredPairGrid Unit) (pairGrid Unit) r x).imp Eq.symm Eq.symm)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun z ↦ by simp [foldPlane, turnedProfile]; ring) rfl rfl rfl
  rw [exchangeCorner, π₀_mk_pathVertex, h₁, π₀_mk_pathVertex, h₂,
    π₀_mk_pathVertex, h₃, π₀_mk_pathVertex, turnedPairCorner]

end CobordismGeneral.Values
