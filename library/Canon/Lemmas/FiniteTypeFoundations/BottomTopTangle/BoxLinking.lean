/-
The linking numbers of the closed components of a framed tangle in the coordinates of its box.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Tangle.StringLinkClosure

/-!
# Linking numbers in the box

The linking number of two closed components, read with the period `2π` in space, is that of the
Gauss integral of period `1` in the coordinates of the box.

## Main results

* `FiniteTypeFoundations.curveLinkingNumber_eq`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {a k : ℕ}

/-- The Gauss integral of period `2π` of the closed components in the coordinates of the box is
that of period `1`. -/
theorem curveLinkingNumber_eq (T : FramedTangleB a k) (i j : Fin k) (ε : ℝ) :
    Knot.curveLinkingNumber (fun s => TangleB.toSpace (T.circle i (s / (2 * Real.pi))))
      (fun s => TangleB.toSpace (T.circle j (s / (2 * Real.pi)) +
        ε • T.circleFrame j (s / (2 * Real.pi)))) =
      round (GaussLinking.gaussLinking 1 (T.circle i)
        (fun t => T.circle j t + ε • T.circleFrame j t) / (4 * Real.pi)) := by
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have e := GaussLinking.gaussLinking_comp_mul_left hπ 1 (T.circle i)
    (fun t => T.circle j t + ε • T.circleFrame j t)
  rw [div_inv_eq_mul, one_mul] at e
  rw [← e]
  unfold Knot.curveLinkingNumber Knot.linkingIntegral
  have h : ∀ v : ℝ × ℝ × ℝ, Knot.coords3 (TangleB.toSpace v) = v := fun v => by
    simp [Knot.coords3_apply, TangleB.toSpace]
  simp only [h, div_eq_inv_mul _ (2 * Real.pi)]

end FiniteTypeFoundations
