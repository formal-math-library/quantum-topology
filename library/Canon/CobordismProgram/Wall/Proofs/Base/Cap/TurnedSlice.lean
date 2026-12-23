import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Collar
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Turn

/-!
# Slicing commutes with turning

Turning moves only positions and exchanges and negates frame vectors.  So the cut of a turned
framed family without critical points of the last time is the turned cut.

## Main results

* `CobordismProgram.Walls.sliceValue_turnedFrame`: sliced values of turned frames.
* `CobordismProgram.Walls.slice_turnFrames`: the cut of a turned family.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism Matrix
open CobordismLow (Local.Index)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (IsRegular levelPoint middle)
open CobordismGeneral.Slices (slicedType lastTimes levelPart sliceValue dropVec slice forgetLast)
open CobordismGeneral.Values (timeSign frameFraming)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

/-- The last times of a turned frame are exchanged, and the last negated. -/
theorem lastTimes_turnedFrame (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) (i : Fin (k + 1 + 1)) :
    lastTimes (turnedFrame k ((frameType (k + 1 + 1) (k + 1 + 1)).map
        ((turnPositions k).place (k + 1 + 1) : Ambient (k + 1 + 1) →ₗ[ℝ] Ambient (k + 1 + 1))
          w)) i =
      timeSign (Fin.last (k + 1)) i * lastTimes w (heightSwap k i) :=
  rfl

/-- **The sliced value of a turned frame is the turned sliced value.** -/
theorem sliceValue_turnedFrame (w : Fin (k + 1 + 1) → Ambient (k + 1 + 1)) (h : lastTimes w ≠ 0)
    (h' : lastTimes (turnedFrame k ((frameType (k + 1 + 1) (k + 1 + 1)).map
      ((turnPositions k).place (k + 1 + 1) : Ambient (k + 1 + 1) →ₗ[ℝ] Ambient (k + 1 + 1)) w)) ≠
        0) :
    sliceValue (turnedFrame k ((frameType (k + 1 + 1) (k + 1 + 1)).map
        ((turnPositions k).place (k + 1 + 1) : Ambient (k + 1 + 1) →ₗ[ℝ] Ambient (k + 1 + 1)) w))
        h' =
      turnedValue k ((slicedType (k + 1)).map
        ((turnPositions k).place (k + 1) : Ambient (k + 1) →ₗ[ℝ] Ambient (k + 1))
        (sliceValue w h)) := by
  let P := (turnPositions k).place (k + 1 + 1)
  let s := timeSign (Fin.last (k + 1))
  let w' : Fin (k + 1 + 1) → Ambient (k + 1 + 1) := fun i ↦ s i • P (w (heightSwap k i))
  have hb : ∀ i, lastTimes w' i = s i * lastTimes w (heightSwap k i) := lastTimes_turnedFrame w
  have hs : ∀ i, s i * s i = 1 := CobordismGeneral.Values.timeSign_mul_self _
  have hdot : lastTimes w' ⬝ᵥ lastTimes w' = lastTimes w ⬝ᵥ lastTimes w := by
    simp only [dotProduct, hb, mul_mul_mul_comm, hs, one_mul]
    exact Equiv.sum_comp (heightSwap k) fun i ↦ lastTimes w i * lastTimes w i
  have hsum : ∑ c, lastTimes w' c • w' c = P (∑ c, lastTimes w c • w c) := by
    rw [map_sum, ← Equiv.sum_comp (heightSwap k) fun c ↦ P (lastTimes w c • w c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hb, map_smul]
    change (s c * lastTimes w (heightSwap k c)) • s c • P (w (heightSwap k c)) = _
    rw [smul_smul, mul_right_comm, hs, one_mul]
  have hpart : ∀ i, levelPart w' i = s i • P (levelPart w (heightSwap k i)) := fun i ↦ by
    rw [levelPart, levelPart, hdot, hsum, hb, map_sub, map_smul, smul_sub, smul_smul, mul_div_assoc]
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (funext hb))
  change dropVec (levelPart w' i) =
    s i • (turnPositions k).place (k + 1) (dropVec (levelPart w (heightSwap k i)))
  rw [hpart, map_smul]
  rfl

variable {d : Local.Index (k + 1 + 1)} {L : SimplexCategoryᵒᵖ}

/-- **The cut of a turned family is the turned cut.** -/
theorem slice_turnFrames
    (σ : StructuredFamily (fieldStructure (frameType (k + 1 + 1) (k + 1 + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop)
    (h : IsRegular (frameFraming σ).family)
    (h' : IsRegular (frameFraming (((turnFrames k).app d).app L σ :
      StructuredFamily (fieldStructure (frameType (k + 1 + 1) (k + 1 + 1))) _
        (fun i ↦ (d.2.unop i).len) L.unop)).family) :
    slice _ h' = ((turnSliced k).app ((forgetLast (k + 1)).obj d)).app L (slice _ h) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ rfl))
    fun p hp hp' ↦ ?_
  exact sliceValue_turnedFrame _ _ _

end CobordismProgram.Walls
