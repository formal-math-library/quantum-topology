/-
The volume as a function on the space of the complete hyperbolic 3-manifolds of finite volume up
to isometry.
-/
import Canon.Hyperbolic.GeometricTopology
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The volume function on the space of finite-volume hyperbolic 3-manifolds

The set `H` of the classes up to isometry of the complete hyperbolic 3-manifolds of finite volume
is a topological space, with the geometric topology. The hyperbolic volume of a manifold depends
only on its class, and it is a function on `H` with positive real values.

## Main definitions

* `Hyperbolic.ManifoldSpace.volume`: the volume function `v` on `H`.
-/

namespace Hyperbolic

namespace ManifoldSpace

/-- The volume function `v : H → ℝ₊` on the space `H` of the complete hyperbolic 3-manifolds of
finite volume taken up to isometry, with the geometric topology: the class of a manifold `M` is
sent to the hyperbolic volume of `M`, a positive real number. Isometric manifolds have the same
volume, so that the value depends on the class alone. The domain is written as the set of the
points of the topological space `H`; the values do not involve the topology.

See more: thurston-gt3m-notes p.130; thurston-gt3m-notes p.130
Convention: `H` is the space of p. 130 of the source that carries the geometric topology, the points of which are the classes of 3-manifolds, the dimension of the chapter of the source; the manifolds are given as orbit spaces of hyperbolic 3-space; two of them are isometric when a bijection preserves their distance functions; the values are real numbers, each of them positive. -/
noncomputable def volume : TopCat.of ManifoldSpace → ℝ :=
  Quotient.lift (fun M : FiniteVolumeManifold => M.hyperbolicStructure.volume.toReal)
    fun _ _ h => congrArg ENNReal.toReal (FiniteVolumeManifold.Isometric.volume_eq h)

end ManifoldSpace

end Hyperbolic
