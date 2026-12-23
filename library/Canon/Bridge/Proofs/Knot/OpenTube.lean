/-
The open tube of a link in circle coordinates.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# The open tube in circle coordinates

## Main results

* `Knot.Tube.openTube_eq_iUnion_circleTube`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace Knot.Tube

open Canon

/-- The open tube in circle coordinates. -/
theorem openTube_eq_iUnion_circleTube {n : ℕ} {L : Link (𝓡 3) SphereThree n} (T : Tube L) :
    T.openTube = ⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1) := by
  refine iUnion_congr fun i => ?_
  rw [← T.circleTube_comp_exp i, image_comp]
  refine congrArg (T.circleTube i '' ·) ?_
  ext ⟨z, w⟩
  refine ⟨fun ⟨p, hp, e⟩ => ⟨mem_univ _, e ▸ hp.2⟩, 
    fun h => ⟨((Complex.arg (z : ℂ) : ℝ), w), ⟨mem_univ _, h.2⟩, ?_⟩⟩
  exact Prod.ext (Circle.exp_arg z) rfl

end Knot.Tube

end
