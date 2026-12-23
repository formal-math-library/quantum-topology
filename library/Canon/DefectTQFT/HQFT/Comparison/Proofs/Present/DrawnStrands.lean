/-
The strands of a drawn closed braid, turn by turn.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.DrawnArc
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# The strands of a drawn closed braid, turn by turn

## Main results

* `FieldTheoryResults.SurgeryHQFT.add_ne_drawnPoint`: a point near a drawn strand is on no drawn strand.
* `FieldTheoryResults.SurgeryHQFT.drawnPoint_of_abs_sub_le`: a drawn strand near a full turn.
-/

open Set Braid Braid.ClosedBraid
open Complex (I)

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ}

/-- An angle with a large cosine is near a full turn. -/
theorem exists_abs_sub_le_of_cos_le {a θ : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (h : Real.cos a ≤ Real.cos θ) : ∃ j : ℤ, |θ - j * (2 * Real.pi)| ≤ a := by
  refine ⟨round (θ / (2 * Real.pi)), ?_⟩
  have hr := abs_sub_round (θ / (2 * Real.pi))
  have hle : |θ - round (θ / (2 * Real.pi)) * (2 * Real.pi)| ≤ Real.pi := by
    rw [show θ - round (θ / (2 * Real.pi)) * (2 * Real.pi) =
      (θ / (2 * Real.pi) - round (θ / (2 * Real.pi))) * (2 * Real.pi) by field_simp, abs_mul,
      abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  refine (Real.strictAntiOn_cos.le_iff_ge ha ⟨abs_nonneg _, hle⟩).1 ?_
  rwa [Real.cos_abs, Real.cos_sub_int_mul_two_pi]

/-! ### Drawn strands -/

variable (w : List (Fin (n - 1) × Bool))

/-- A point near a drawn strand, not on it, is on no drawn strand. -/
theorem add_ne_drawnPoint {o : ℂ} (ho : o ≠ 0) (ho' : ‖o‖ < 1) (k l : Fin n) (θ : ℝ) :
    drawnPoint w k θ + o ≠ drawnPoint w l θ := fun e => by
  rcases eq_or_ne k l with rfl | h
  · exact ho (by simpa using e)
  · have := Exact.one_le_norm_drawnPoint_sub w h θ
    rw [← e, sub_add_cancel_left, norm_neg] at this
    linarith

/-- A drawn strand is continuous. -/
theorem continuous_drawnPoint (k : Fin n) : Continuous (drawnPoint w k) := by
  have h := isConfLoop_drawnPoint w
  have e : drawnPoint w k = fun θ => ((((n : ℝ) - (pagePos n (drawnPoint w k θ)).1 : ℝ) : ℂ) +
      ((-(pagePos n (drawnPoint w k θ)).2 : ℝ) : ℂ) * I) := funext fun θ => by
    apply Complex.ext <;> simp [pagePos]
  rw [e]
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub (h.continuous_r k))).add
    ((Complex.continuous_ofReal.comp (h.continuous_z k).neg).mul continuous_const))

/-- Near a full turn a drawn strand stands in the slot that it has reached. -/
theorem drawnPoint_of_abs_sub_le (k : Fin n) {θ : ℝ} (j : ℤ)
    (h : |θ - j * (2 * Real.pi)| ≤ Real.pi / 2) :
    drawnPoint w k θ = (((strandPerm w ^ j) k).val : ℂ) := by
  rw [show θ = θ - j * (2 * Real.pi) + j * (2 * Real.pi) by ring, Exact.drawnPoint_add_int_mul]
  have e := pagePos_drawnPoint_of_abs_le w ((strandPerm w ^ j) k) h
  rw [← pagePos_natCast n] at e
  exact pagePos_injective n e

/-- Over the middle half of a turn a drawn strand runs through the word. -/
theorem drawnPoint_middle (k : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    drawnPoint w k (Real.pi / 2 + Real.pi * s) = strand w k (w.length * s) := by
  have e : (Real.pi / 2 + Real.pi * s) / (2 * Real.pi) = 1 / 4 + s / 2 := by
    field_simp
    ring
  have hf : ⌊(1 / 4 : ℝ) + s / 2⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [drawnPoint, e, hf, zpow_zero, Equiv.Perm.one_apply, Int.fract, hf, Int.cast_zero, sub_zero]
  congr 2
  ring

/-- A drawn strand is real where the cosine of the angle is not negative. -/
theorem exists_drawnPoint_eq_natCast (k : Fin n) {θ : ℝ} (h : 0 ≤ Real.cos θ) :
    ∃ i : Fin n, drawnPoint w k θ = (i.val : ℂ) := by
  obtain ⟨j, hj⟩ := exists_abs_sub_le_of_cos_le (θ := θ) (a := Real.pi / 2)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using h)
  exact ⟨_, drawnPoint_of_abs_sub_le w k j hj⟩

end FieldTheoryResults.SurgeryHQFT

end
