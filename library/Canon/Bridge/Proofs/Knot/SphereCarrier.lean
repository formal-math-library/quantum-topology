/-
The sphere image of a link of period one.
-/
import Canon.Bridge.Proofs.Knot.Sphere

/-!
# The carrier in the 3-sphere of a link of period one

## Main results

* `Knot.sphereImage_eq_carrier_ofPeriodOne`
-/

open Set
open scoped Manifold Real

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The sphere image of a link of period one is the carrier of its form of period `2π` in the
sphere. -/
theorem sphereImage_eq_carrier_ofPeriodOne (F : Canon.Link) (e : Fin n ≃ Fin F.numComponents) :
    F.sphereImage = (Link.ofPeriodOne F e).toSphere.carrier := by
  rw [← Link.sphereImage_toPeriodOne]
  refine congrArg (Canon.toSphereThree '' ·) ?_
  ext x
  simp only [Canon.Link.image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, t, show F.curve (e i) ((2 * π)⁻¹ * (2 * π * t)) = F.curve (e i) t by
      rw [inv_mul_cancel_left₀ (by positivity)]⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨e i, (2 * π)⁻¹ * (2 * π * t), rfl⟩

end Knot

end
