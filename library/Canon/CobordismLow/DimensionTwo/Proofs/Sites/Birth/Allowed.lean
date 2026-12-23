import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Data

/-!
# Allowed births are aligned

At a birth with the slope of its step the first time rises along the kernel in the direction of
the cubic term, and the Hessian on the kernel of the first time has the sign of the step.  A fold
which has such data at a point is aligned there with its frame and label.

## Main results

* `CobordismLow.Sites.birthZeroOne_kernel`, `birthOneTwo_kernel`: the kernel at an allowed birth.
* `CobordismLow.Sites.IsFoldData.isAligned_of_coneSlope`, `isAligned_of_foldSlope`.
-/

open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

/-- A product of positive pairs with a common factor is positive. -/
theorem mul_pos_of_common {a b c : ℝ} (hb : 0 < a * b) (hc : 0 < a * c) : 0 < b * c := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hb with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · exact mul_pos hb' ((mul_pos_iff_of_pos_left ha).1 hc)
  · exact mul_pos_of_neg_of_neg hb' (neg_of_mul_pos_right hc ha.le)

/-- The Hessian on the kernel of the first time, times that on the second vector. -/
theorem hessVV_mul_slopeForm (J : CriticalData) :
    J.hessVV * J.slopeForm = J.normalSlope ^ 2 + J.det * J.slopeV ^ 2 := by
  simp only [CriticalData.slopeForm, CriticalData.normalSlope, CriticalData.det]
  ring

/-- A birth of indices zero and one with a cone slope is positive on the kernel of the first time,
and the first time rises along its kernel with the cubic term. -/
theorem birthZeroOne_kernel (z : CriticalJet) (hb : (ofJet z).IsBirthZeroOne)
    (hs : (ofJet z).IsConeSlope) :
    (ofJet z).det = 0 ∧ 0 < (ofJet z).slopeForm ∧
      (((ofJet z).hessVV ≠ 0 ∧
          0 < (ofJet z).slope (ofJet z).normalVector * (ofJet z).cubic (ofJet z).normalVector) ∨
        ((ofJet z).hessVV = 0 ∧ 0 < (ofJet z).slope (0, 1) * (ofJet z).cubic (0, 1))) := by
  obtain ⟨hd, hb⟩ := hb
  obtain ⟨hq, hs⟩ := hs
  refine ⟨hd, hq, ?_⟩
  rcases hb with ⟨hV, hc⟩ | ⟨hV, -, hc⟩
  · refine Or.inl ⟨hV.ne', ?_⟩
    rw [ofJet_slope_normalVector]
    rcases hs with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hV.not_ge
    · exact mul_pos_of_common h hc
  · refine Or.inr ⟨hV, ?_⟩
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩
    · exact mul_pos_of_common h hc
    · exact absurd hV h.ne'

/-- A birth of indices one and two with a fold slope is negative on the kernel of the first time,
and the first time rises along its kernel with the cubic term. -/
theorem birthOneTwo_kernel (z : CriticalJet) (hb : (ofJet z).IsBirthOneTwo)
    (hs : (ofJet z).IsFoldSlope) :
    (ofJet z).det = 0 ∧ (ofJet z).slopeForm < 0 ∧ (ofJet z).hessVV ≠ 0 ∧
      0 < (ofJet z).slope (ofJet z).normalVector * (ofJet z).cubic (ofJet z).normalVector := by
  obtain ⟨hd, hV, -, hc⟩ := hb
  have hne : (ofJet z).normalSlope ≠ 0 := right_ne_zero_of_mul (ne_of_gt hs)
  refine ⟨hd, ?_, hV.ne, ?_⟩
  · have e := hessVV_mul_slopeForm (ofJet z)
    rw [hd, zero_mul, add_zero] at e
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg hV.le (not_lt.1 h)
    linarith [pow_two_pos_of_ne_zero hne]
  · rw [ofJet_slope_normalVector]
    exact mul_pos_of_common hs hc

namespace IsFoldData

variable {κ : ℝ} {M : Fin 2 → Fin 2 → ℝ} {a : ℝ × ℝ} {J : CriticalData}

/-- A fold of sign one and curvature zero with a cone slope is aligned. -/
theorem isAligned_of_coneSlope (hJ : IsFoldData 1 0 κ M a J) (hd : frameDet M ≠ 0)
    (hs : J.IsConeSlope) : IsAligned 1 0 M a := by
  have hX : 0 < labelX M a := by
    by_contra h
    rcases hs.2 with ⟨hV, hg⟩ | ⟨-, hg⟩
    · have h1 : M 1 1 = 0 := by
        rw [hJ.hessian.hessVV] at hV
        nlinarith
      rw [hJ.label, CriticalData.slopeV, hJ.slope, ← label_snd hd a, h1] at hg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg (M 1 0))]
    · rw [hJ.hessian.normalLabel_eq hd hJ.label, hJ.normalSlope_eq] at hg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg (M 1 1 * frameDet M))]
  exact ⟨hd, Or.inl ⟨rfl, hX, by nlinarith⟩⟩

/-- A fold of sign minus one and curvature zero with a fold slope is aligned. -/
theorem isAligned_of_foldSlope (hJ : IsFoldData (-1) 0 κ M a J) (hd : frameDet M ≠ 0)
    (hg : a.2 ≠ 0) (hs : J.IsFoldSlope) : IsAligned (-1) 0 M a := by
  rw [CriticalData.IsFoldSlope, hJ.hessian.normalLabel_eq hd hJ.label, hJ.normalSlope_eq] at hs
  have h1 : M 1 1 ≠ 0 := fun h ↦ by simp [h] at hs
  have hX : 0 < labelX M a := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg (M 1 1 * frameDet M))]
  refine ⟨hd, Or.inr ⟨rfl, h1, ?_, hg, by simpa using hX⟩⟩
  have := pow_two_pos_of_ne_zero h1
  linarith

end IsFoldData

end CobordismLow.Sites
