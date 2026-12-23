/-
The existence of complete hyperbolic 3-manifolds of finite volume.
-/
import Canon.Hyperbolic.CompleteManifold
import Canon.Geometry.Hyperbolic.IsometryGroup
import Canon.Hyperbolic.GeometricNearness
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Connected.PathConnected

/-!
# Existence of complete hyperbolic 3-manifolds of finite volume

There is a connected hyperbolic 3-manifold that is complete and of finite volume; its path
distance is then a metric for its topology, and there is one that is the quotient of hyperbolic
3-space by a group of isometries with a fundamental domain of finite volume.

The structures `Hyperbolic.ManifoldStructure 3 M` are maximal atlases on Hausdorff spaces with
charts in hyperbolic 3-space, whose changes are locally isometries.
-/

open MeasureTheory
open scoped ENNReal

namespace Hyperbolic

/-- There is a path-connected hyperbolic 3-manifold, a Hausdorff space with an atlas into
hyperbolic 3-space whose changes of charts are locally isometries, that is complete for its path
distance and has finite volume.

Catalogue: qt-thm-w-ref-close-openexistscfv -/
theorem exists_complete_finiteVolume :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume := sorry

/-- There is a path-connected hyperbolic 3-manifold that is complete for its path distance, has
finite volume, and has a metric equal to the path distance that induces its topology.

Catalogue: qt-thm-w-ref-close-openexistscfvmetric -/
theorem exists_complete_finiteVolume_metricSpace :
    ∃ (M : Type) (t : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsCompleteOfFiniteVolume ∧
        ∃ m : MetricSpace M, (∀ x y : M, ENNReal.ofReal (m.dist x y) = S.pathEDist x y) ∧
          m.toUniformSpace.toTopologicalSpace = t := sorry

/-- There is a path-connected, complete hyperbolic 3-manifold `M` with a subgroup `Γ` of the isometry
group of hyperbolic 3-space, a continuous local isometry `p` of hyperbolic 3-space onto `M` whose
fibres are the orbits of `Γ`, and a fundamental domain `F` of `Γ` for the hyperbolic volume that
has finite volume.

Catalogue: qt-thm-w-ref-close-openexistscompletequotient -/
theorem exists_complete_quotient_finiteVolume :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure 3 M),
      PathConnectedSpace M ∧ S.IsComplete ∧
        ∃ (Γ : Subgroup (Equiv.Perm _root_.UpperHalfSpace)) (p : _root_.UpperHalfSpace → M)
          (F : Set _root_.UpperHalfSpace),
          Γ ≤ _root_.UpperHalfSpace.isometryGroup ∧
            Continuous p ∧ Function.Surjective p ∧ (∀ x y, p x = p y ↔ ∃ γ ∈ Γ, y = γ x) ∧
            S.IsLocalIsometry p ∧
            IsFundamentalDomain Γ F _root_.UpperHalfSpace.hyperbolicMeasure ∧
            _root_.UpperHalfSpace.hyperbolicMeasure F < ∞ := sorry

end Hyperbolic
