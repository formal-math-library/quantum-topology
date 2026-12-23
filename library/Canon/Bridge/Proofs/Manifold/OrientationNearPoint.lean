/-
A homeomorphism that is the identity near a point preserves orientation.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt

/-!
# Homeomorphisms that are the identity near a point

A topologically orientation-preserving homeomorphism of a connected manifold is detected at one
point, so one that is the identity near a point preserves every orientation.

## Main results

* `Manifold.Orientation.homeomorphPreserves_of_eventuallyEq_id`
-/

open Filter Topology
open scoped Manifold

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {o : Orientation (𝓡 n) M}

/-- A homeomorphism of a connected manifold that is the identity near a point preserves every
orientation. -/
theorem homeomorphPreserves_of_eventuallyEq_id [NeZero n] [PreconnectedSpace M] {f : M ≃ₜ M} {x : M}
    (hf : (f : M → M) =ᶠ[𝓝 x] id) : o.HomeomorphPreserves o f := by
  refine (o.homeomorphPreserves_toOther_iff o f).1
    (Canon.isTopologicallyOrientationPreserving_of_at f.continuous f.injective (x := x) ?_)
  exact (((o.homeomorphPreserves_toOther_iff o (Homeomorph.refl M)).2
    (homeomorphPreserves_id o)).at (x := x)).congr hf.symm

end Manifold.Orientation
