/-
The Turaev–Viro invariant of level three of a knot exterior.
-/
import Canon.Bridge.Proofs.TuraevViro.LinkLevelThree

/-!
# Level three of the Turaev–Viro invariant of a knot exterior

A knot is a link of one component, so at level three the invariant of its exterior is trivial.

## Main results

* `Knot.Tube.invariant_eq_turaevViroSO3`: at odd levels the invariant is the `SO(3)` state sum.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)

/-- At odd levels the Turaev–Viro invariant of a space homeomorphic to the exterior of a tube of
a knot of the 3-sphere is the `SO(3)` state sum, on every triangulation. -/
theorem invariant_eq_turaevViroSO3 {M : Type*} [TopologicalSpace M] (e : M ≃ₜ T.exterior)
    (G : TuraevViro.GluedTetrahedra M) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * r)) : G.invariant r A = G.turaevViroSO3 r A := by
  rw [T.invariant_eq_two_pow_mul_turaevViroSO3 one_pos e G hr hr3 hA, Nat.sub_self, pow_zero,
    one_mul]

end Knot.Tube
