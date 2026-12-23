import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.LongKnot.PlanarUnknot

/-!
# Links of period one

* `Knot.Link.toPeriodOne_ofPeriodOne`: every link of period one is the period-one form of a link.
-/

noncomputable section

open scoped Manifold
open Real

namespace Knot

namespace Link

/-- Every link of period one is the period-one form of a link. -/
theorem toPeriodOne_ofPeriodOne (M : Canon.Link) :
    (ofPeriodOne M (Equiv.refl _)).toPeriodOne = M := by
  obtain ⟨m, c, _, _, _, _⟩ := M
  refine Canon.Link.mk_congr ?_ ..
  change ∀ (i : Fin m) (t : ℝ), c i ((2 * π)⁻¹ * (2 * π * t)) = c i t
  intro i t
  rw [inv_mul_cancel_left₀ (by positivity)]

end Link

end Knot
