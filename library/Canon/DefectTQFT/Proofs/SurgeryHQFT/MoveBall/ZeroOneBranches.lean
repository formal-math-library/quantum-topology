/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltNeighbours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneNumbers

/-!
# The branches of the drawings of the pattern `{0, 1}`

Which branches of the plan of `{0, 1}` cross or avoid a height, in the tables of the plan: the
middle levels, the rates, the ends, the legs that turn and lower bounds on their peaks.

## Main results

* `DefectTQFT.MoveBall.isBranchKey_zeroOnePlan`: the names of the branches.
* `DefectTQFT.MoveBall.le_peak_zeroOnePlan`: the bounds on the peaks.
* `DefectTQFT.MoveBall.keyCrosses_zeroOnePlan`, `DefectTQFT.MoveBall.keyAvoids_zeroOnePlan`: the
  numbers of a crossing.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

/-- The levels of the coupons of `{0, 1}` by cell. -/
def zeroOneMiddle : Fin 5 → ℝ :=
  ![1, 3, 2, 1 / 2, 7 / 2]

/-- The sizes of the coupons of `{0, 1}` in height by cell. -/
def zeroOneRate : Fin 5 → ℝ :=
  ![9 / 200000, 1 / 200000, 1 / 200000, 3 / 25000, 3 / 175000]

/-- Lower bounds on the peaks of the turns of `{0, 1}` by cell. -/
def zeroOnePeak : Fin 5 → ℝ :=
  ![17 / 5000, 0, 0, 47 / 12500, 27 / 17500]

/-- The reach of the offsets of `{0, 1}` by cell. -/
def zeroOneReach : Fin 5 → ℝ :=
  ![5, 31 / 6, 22 / 3, 91 / 12, 35 / 6]

theorem middleLevel_zeroOnePlan (k : Fin 5) :
    middleLevel (zeroOnePlan.places.symm k) = zeroOneMiddle k := by
  fin_cases k <;> simp [zeroOnePlan, zeroOneMiddle, middleLevel]

theorem keyHeight_zeroOnePlan (x : Fin 5 × Fin 4 × Bool) (z : ℝ) :
    zeroOnePlan.keyHeight x z = outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) := by
  rw [PatternPlan.keyHeight, slotSign_zeroOnePlan, middleLevel_zeroOnePlan]

theorem keyRate_zeroOnePlan (x : Fin 5 × Fin 4 × Bool) :
    zeroOnePlan.keyRate x = zeroOneRate x.1 := by
  obtain ⟨k, j, b⟩ := x
  rw [PatternPlan.keyRate, abs_rate_zeroOne]
  fin_cases k <;> simp [zeroOneRate] <;> norm_num

theorem abs_faceOffset_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    |zeroOnePlan.faceOffset k j| ≤ zeroOneReach k := by
  rw [faceOffset_zeroOnePlan, abs_le]
  fin_cases k <;> fin_cases j <;> simp [zeroOneOffset, zeroOneReach] <;> norm_num

/-- **The names of the branches of a side of `{0, 1}`.** -/
theorem isBranchKey_zeroOnePlan {i : Bool} {x : Fin 5 × Fin 4 × Bool} :
    zeroOnePlan.IsBranchKey {0, 1} i x ↔
      x.1 ∈ sideSet ({0, 1} : Finset (Fin 5)) i ∧
        (x.2.2 = false → zeroOneTurned x.1 x.2.1 = true) := by
  rw [PatternPlan.IsBranchKey, isTurned_zeroOnePlan]

/-- **The peaks of the turns of `{0, 1}`.** -/
theorem le_peak_zeroOnePlan (k : Fin 5) (j : Fin 4) (hn : zeroOnePlan.IsTurned k j) :
    zeroOnePeak k ≤ zeroOnePlan.loopHeight k j (zeroOnePlan.turnTime k j) := by
  have h := fun c hc => PatternPlan.turnProfile_le_peak (c := c) isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan hn hc
  have hn' := (isTurned_zeroOnePlan k j).1 hn
  fin_cases k
  · exact profile_zeroOne_zero.ge.trans (h _ ⟨by norm_num, by norm_num⟩)
  · revert hn'; fin_cases j <;> simp [zeroOneTurned]
  · revert hn'; fin_cases j <;> simp [zeroOneTurned]
  · exact profile_zeroOne_three.2.ge.trans (h _ ⟨by norm_num, by norm_num⟩)
  · exact profile_zeroOne_four.2.ge.trans (h _ ⟨by norm_num, by norm_num⟩)

/-- **The numbers of a crossing in `{0, 1}`**, in the tables. -/
theorem keyCrosses_zeroOnePlan {i : Bool} {x : Fin 5 × Fin 4 × Bool} {z : ℝ}
    (hk : x.1 ∈ sideSet ({0, 1} : Finset (Fin 5)) i)
    (h : (if x.2.2 then
        bif zeroOneTurned x.1 x.2.1 then
          zeroOneRate x.1 < -(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)) ∧
            -(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)) < zeroOnePeak x.1
        else zeroOneRate x.1 < outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) ∧
          outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) <
            outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1)
      else -zeroOnePeak x.1 < outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) ∧
        outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) <
          outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1)) ∨
      (z = zeroOneEnd x.1 x.2.1 ∧ x.1.succAbove x.2.1 ∉ sideSet ({0, 1} : Finset (Fin 5)) i ∧
        x.2.2 = !zeroOneTurned x.1 x.2.1)) :
    zeroOnePlan.KeyCrosses {0, 1} i (fun k _ => zeroOnePeak k) z x := by
  simp only [PatternPlan.KeyCrosses, PatternPlan.keyEnd, keyHeight_zeroOnePlan,
    keyRate_zeroOnePlan, endLevel_zeroOnePlan hk, isTurned_zeroOnePlan]
  revert h
  cases zeroOneTurned x.1 x.2.1 <;> cases x.2.2 <;> simp

/-- **The numbers of an avoided height in `{0, 1}`**, in the tables. -/
theorem keyAvoids_zeroOnePlan {i : Bool} {x : Fin 5 × Fin 4 × Bool} {z : ℝ}
    (hk : x.1 ∈ sideSet ({0, 1} : Finset (Fin 5)) i)
    (h : if x.2.2 then
        bif zeroOneTurned x.1 x.2.1 then
          (-(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)) < zeroOneRate x.1 ∧
            -(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)) < zeroOnePeak x.1) ∨
          (1 / 160 < -(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)) ∧
            zeroOneRate x.1 < -(outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1)))
        else (outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) < zeroOneRate x.1 ∧
            outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) <
              outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1)) ∨
          (outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1) <
              outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) ∧
            zeroOneRate x.1 < outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1))
      else (outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) < -(1 / 160) ∧
          outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) <
            outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1)) ∨
        (outward (zeroOneUp x.1 x.2.1) * (zeroOneEnd x.1 x.2.1 - zeroOneMiddle x.1) <
            outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1) ∧
          -zeroOnePeak x.1 < outward (zeroOneUp x.1 x.2.1) * (z - zeroOneMiddle x.1))) :
    zeroOnePlan.KeyAvoids {0, 1} i (fun k _ => zeroOnePeak k) z x := by
  simp only [PatternPlan.KeyAvoids, PatternPlan.keyEnd, keyHeight_zeroOnePlan,
    keyRate_zeroOnePlan, endLevel_zeroOnePlan hk, isTurned_zeroOnePlan]
  revert h
  cases zeroOneTurned x.1 x.2.1 <;> cases x.2.2 <;> simp

end DefectTQFT.MoveBall

end
