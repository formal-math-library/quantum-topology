import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The higher homotopy of ordered configurations of the plane

The space of ordered configurations of points of the plane has no homotopy above degree one.
-/

open scoped Topology

universe u

namespace RefAgreement.Braid

/-- **Fadell–Neuwirth.** For a space `M` homeomorphic to the Euclidean plane, `n ≥ 1` and
`i ≥ 2`, the `i`-th homotopy group of the space of injective `n`-tuples in `M` is trivial at
every base point. The distinctness of the coordinates is part of the space.

Catalogue: qt-thm-w-ref-add-orderedconfigurationaspherical -/
theorem orderedConfiguration_aspherical {M : Type u} [TopologicalSpace M] (n i : ℕ) (hn : 1 ≤ n)
    (hM : Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2))) (hi : 2 ≤ i)
    (x : TopCat.configurationSpace (Fin n) M) :
    Subsingleton (π_ i (TopCat.configurationSpace (Fin n) M) x) :=
  sorry

end RefAgreement.Braid
