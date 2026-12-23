import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleSegments
import Canon.CobordismGeneral.Values.Proofs.StepPath.Path

/-!
# The path from the handle of the exchange to a mirrored upper right box

The saddle models of the handle of the exchange at `1` give four paths of maps of the upper box of a
mirrored pair with the triangle below it into the filtration, at a constant orthonormal framing:
the covector of the saddle turns, the function bends to `a ^ 2 - b ^ 2`, the intervals grow and
the maximum moves up.  The first map is the handle of the exchange with the covector of the path
of the exchange; the last is the standard cubic of a pair read backwards.

## Main definitions

* `CobordismGeneral.Values.exchangeHandle`, `raisedHandle`: the two ends of the path.

## Main results

* `CobordismGeneral.Values.π₀_mk_exchangeHandle`: they are in one component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam)
open CobordismLow.Sites (intervalReading)
open Canon (mapSpace)
open CobordismGeneral.Sites.ExchangePlane (bentHessianForm hessianForm bent bent_one)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} (hc : c ≤ j + 1) {B : C(I, FramingSpace (c + 2) (j + 3))}

/-- **The covector turns** at the handle of the exchange. -/
theorem isSaddleModel_handleTurn (hc : c ≤ j + 1) :
    IsSaddleModel (cubeFaces (j + 1) handleShape)
      (saddleGrid (handleGrid I) (exchangeEdge I) (handleEdge I) j) (bentProfile 1 0)
      (turningCovector bendTime) B := by
  refine isSaddleModel_bentHandle hc (fun _ ↦ by simp) (fun p h ↦ ?_) fun p ↦ ?_
  · have := congrFun h 0
    simp [turningCovector, bendTime] at this
    linarith [p.2.2]
  · simpa [bentHessianForm, hessianForm] using
      @turningCovector_pos I _ 1 p bendTime p.2 rfl

/-- **The handle bends** to `a ^ 2 - b ^ 2`. -/
theorem isSaddleModel_handleBend (hc : c ≤ j + 1) :
    IsSaddleModel (cubeFaces (j + 1) handleShape)
      (saddleGrid (handleGrid I) (exchangeEdge I) (handleEdge I) j) (bentProfile 1 bendTime)
      (turningCovector 1) B :=
  isSaddleModel_bentHandle hc (fun p ↦ p.2) (fun _ h ↦ by
    have := congrFun h 1
    norm_num [turningCovector] at this)
    fun p ↦ by simpa using turningCovector_bent_pos (τ := bendTime) (t := 1) rfl p.2

variable (b : FramingSpace (c + 2) (j + 3))
  (hb : ∀ i l, b.1 i ⬝ᵥ b.1 l = if i = l then 1 else 0)

/-- **The handle of the exchange at one**, with the covector of the path of the exchange. -/
def exchangeHandle : (Local.part (cubeFaces (j + 1) handleShape)).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 0) ≫
    (isSaddleModel_handleTurn (B := ContinuousMap.const I b) hc).saddleMap (fun _ ↦ hb)
      intervalReading

/-- The end of the path: the standard cubic read backwards in the intervals of a pair. -/
def raisedHandle : (Local.part (cubeFaces (j + 1) handleShape)).toDiagram ⟶
    (filtration (j + 2) (c + 2)).toDiagram :=
  insertParam _ (pathVertex 1) ≫
    (isSaddleModel_raise (B := ContinuousMap.const I b) hc).saddleMap (fun _ ↦ hb) intervalReading

/-- **The two ends of the path are in one component.** -/
theorem π₀_mk_exchangeHandle :
    SSet.π₀.mk (mapSpace.ofHom (exchangeHandle hc b hb)) =
      SSet.π₀.mk (mapSpace.ofHom (raisedHandle hc b hb)) := by
  have h₁ := (isSaddleModel_handleTurn (B := ContinuousMap.const I b) hc).saddleMap_congr
    (fun _ ↦ hb) intervalReading (isSaddleModel_handleBend (B := ContinuousMap.const I b) hc)
    (fun _ ↦ hb) intervalReading (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ by refine saddleGrid_congr ?_ ?_ ?_ r x <;> exact fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun z ↦ by simp [bentProfile, bendTime]) rfl
    (funext fun i ↦ by fin_cases i <;> simp [turningCovector, bendTime])
  have h₂ := (isSaddleModel_handleBend (B := ContinuousMap.const I b) hc).saddleMap_congr
    (fun _ ↦ hb) intervalReading (isSaddleModel_grow (B := ContinuousMap.const I b) hc)
    (fun _ ↦ hb) intervalReading (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ by
      refine saddleGrid_congr ?_ ?_ ?_ r x
      exacts [
        fun r x ↦ (linearGrid_zero (handleGrid Unit) (grownGrid Unit) r x).imp Eq.symm Eq.symm,
        fun r x ↦
          (linearGrid_zero (exchangeEdge Unit) (shiftedEdge Unit) r x).imp Eq.symm Eq.symm,
        fun r x ↦ (linearGrid_zero (handleEdge Unit) (pairEdge Unit) r x).imp Eq.symm Eq.symm])
    (fun z ↦ by simp [bentProfile, bendTime, shiftedProfile, bent_one]; ring) rfl
    (funext fun i ↦ by fin_cases i <;> norm_num [turningCovector, raiseCovector])
  have h₃ := (isSaddleModel_grow (B := ContinuousMap.const I b) hc).saddleMap_congr
    (fun _ ↦ hb) intervalReading (isSaddleModel_raise (B := ContinuousMap.const I b) hc)
    (fun _ ↦ hb) intervalReading (read_pathVertex 1) (read_pathVertex 0)
    (fun r x ↦ saddleGrid_congr
      (fun r x ↦ ⟨(linearGrid_one (handleGrid Unit) (grownGrid Unit) r x).1.trans
          (linearGrid_zero (grownGrid Unit) (mirroredPairGrid Unit) r x).1.symm,
        (linearGrid_one (handleGrid Unit) (grownGrid Unit) r x).2.trans
          (linearGrid_zero (grownGrid Unit) (mirroredPairGrid Unit) r x).2.symm⟩)
      (fun r x ↦ linearGrid_one (exchangeEdge Unit) (shiftedEdge Unit) r x)
      (fun r x ↦ linearGrid_one (handleEdge Unit) (pairEdge Unit) r x) r x)
    (fun z ↦ by simp [shiftedProfile, topProfile]) rfl
    (funext fun i ↦ by fin_cases i <;> norm_num [raiseCovector])
  rw [exchangeHandle, π₀_mk_pathVertex, h₁, π₀_mk_pathVertex, h₂, π₀_mk_pathVertex, h₃,
    π₀_mk_pathVertex, raisedHandle]

end CobordismGeneral.Values
