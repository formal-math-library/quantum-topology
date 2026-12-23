import Canon.Knot.Tube
import Mathlib.Analysis.Complex.Circle

/-!
# Cores of the solid tori glued by a surgery

## Main definitions

* `Export.IsSurgeryCore`: a closed curve is the core of the solid torus glued in along one
  component of a link.
-/

open Filter
open scoped Manifold Topology

noncomputable section

namespace Export

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {M : Type*} [TopologicalSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) Y n}

/-- The closed curve `c` of `M` is the new core of the component `i` of `L` for the surgery map
`g` along the tube `Tb`: for each point of the component and each direction `z` of the normal
disc there, the image under `g` of the point at distance `ε` in that direction tends to `c z` as
`ε` tends to `0` from above.  For surgery with coefficient `0 / 1`, framed by the parallels of
the tube, the meridian discs of the new solid torus are bounded by parallels, so the shrinking
meridians of the tube tend to the core of the new torus, wherever they stand along the component.

See more: standard textbooks
Convention: meant for surgery along the parallels of the tube, coefficient `0 / 1`; the core is run as the meridian of the tube, counterclockwise in the disc coordinate. -/
def IsSurgeryCore (Tb : Knot.Tube L) (g : Y → M) (i : Fin n) (c : Circle → M) : Prop :=
  ∀ (a : ℝ) (z : Circle),
    Tendsto (fun ε : ℝ => g (Tb i (a, (ε : ℂ) * z))) (𝓝[>] 0) (𝓝 (c z))

end Export

end
