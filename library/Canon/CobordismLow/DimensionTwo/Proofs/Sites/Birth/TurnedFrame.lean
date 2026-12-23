import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Aligned
import Mathlib.Analysis.Convex.Basic

/-!
# Turning a frame to the rotated one

A positively oriented frame of the plane turns linearly, keeping the first coordinates of its
vectors, to the rotated frame with these first coordinates, and stays positively oriented.

## Main definitions

* `CobordismLow.Sites.turnedTowards`: the turning frame.

## Main results

* `CobordismLow.Sites.frameDet_turnedTowards_pos`: it is positively oriented.
-/

open Set

noncomputable section

namespace CobordismLow.Sites

/-- A frame turned by the share `t` towards the rotated one with the same first coordinates. -/
def turnedTowards (t : ℝ) (M : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![M 0 0, (1 - t) * M 0 1 - t * M 1 0], ![M 1 0, (1 - t) * M 1 1 + t * M 0 0]]

/-- The turning frames stay positively oriented. -/
theorem frameDet_turnedTowards_pos {M : Fin 2 → Fin 2 → ℝ} (h : 0 < frameDet M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < frameDet (turnedTowards t M) := by
  have h' : 0 < M 0 0 ^ 2 + M 1 0 ^ 2 := by
    by_contra h'
    have h₀ : M 0 0 = 0 := by nlinarith [sq_nonneg (M 1 0)]
    have h₁ : M 1 0 = 0 := by nlinarith [sq_nonneg (M 0 0)]
    simp [frameDet, h₀, h₁] at h
  rw [show frameDet (turnedTowards t M) =
    (1 - t) * frameDet M + t * (M 0 0 ^ 2 + M 1 0 ^ 2) by simp [frameDet, turnedTowards]; ring]
  exact (convex_Ioi (0 : ℝ)) h h' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)

end CobordismLow.Sites
