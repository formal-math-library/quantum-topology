import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.AxisStage
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.CellStage
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.GraphBox
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Recursion
import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.Stage

/-!
# The Euclidean core

The core in every number of variables, by recursion on it: the step in one cell with a block of
size `m` asks for the core in the remaining variables.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.core`: a small change puts the critical points of a
  family on Euclidean space in position over a compact set of parameters.
-/

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

/-- **The Euclidean core** in every number of variables. -/
theorem core (n : ℕ) : Core n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · exact core_zero
    refine core_of_stages (axisStage n) (lipsStage n) (cellStage (n + 1)) fun m hm₁ hm₂ ↦ ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le hm₂)
    have h := boxStage (m := m) (ih r (by omega))
    rwa [← hr] at h

end CobordismGeneral.FramedFunctions.Euclidean
