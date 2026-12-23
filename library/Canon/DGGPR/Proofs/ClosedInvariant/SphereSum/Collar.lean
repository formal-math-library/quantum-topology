/-
The heights of the window column and the turn of the collar.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumBox

/-!
# The window column and the turn of the collar

The points of the window column over a height lie on one sphere about the origin, whose radius
falls as the height grows.  The turn of the collar is differentiable off the origin.

## Main definitions

* `DGGPR.SphereSum.heightRadius`: the radius of the column over a height.
* `DGGPR.SphereSum.columnPart`: the part of the column between two heights.

## Main results

* `DGGPR.SphereSum.norm_boxShell_column`, `DGGPR.SphereSum.strictAnti_heightRadius`
* `DGGPR.SphereSum.differentiableAt_sphereTurn`
-/

noncomputable section

open Canon CircleSurgery Real Set

namespace DGGPR.SphereSum

/-- The turn of the collar is differentiable off the origin. -/
theorem differentiableAt_sphereTurn {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    DifferentiableAt ℝ Canon.sphereTurn v := by
  have hn : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) v :=
    differentiableAt_id.norm ℝ hv
  have h : DifferentiableAt ℝ (fun w => 4 / ‖w‖ ^ 2) v := by
    fun_prop (disch := simpa using hv)
  exact h.smul ModifiedStrand.mirror.differentiableAt

/-- The distance from the origin of the points of the window column over the height `y`. -/
def heightRadius (y : ℝ) : ℝ := 2 * exp (2 * π * windowTime (columnTime y))

/-- The part of the window column over the open square, strictly between two heights. -/
def columnPart (f : ℝ → ℝ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxShell ∘ windowColumn f '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}

theorem norm_boxShell_column (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖boxShell (windowColumn f z)‖ = heightRadius (z 1) := by
  simp [norm_boxShell, windowColumn, heightRadius]

theorem heightRadius_mem (y : ℝ) : heightRadius y ∈ Ioo (2 : ℝ) 3 := by
  have h := norm_boxShell_windowColumn_mem id !₂[0, y, 0]
  rwa [norm_boxShell_column] at h

theorem continuous_heightRadius : Continuous heightRadius := by
  unfold heightRadius windowTime columnTime
  fun_prop

theorem strictAnti_heightRadius : StrictAnti heightRadius := fun a b h => by
  unfold heightRadius windowTime columnTime
  gcongr

end DGGPR.SphereSum

end
