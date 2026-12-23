/-
Manifolds in which all spheres bound balls are irreducible.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Manifold3.Hierarchy.Proofs.CutCore

/-!
# Spheres which bound balls

## Main result

* `CassonGordon.isIrreducible_of_ballsIn_univ`
-/

open Set Canon.Chartwise
open scoped Manifold ContDiff

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [SecondCountableTopology N] [IsManifold (𝓡 3) ∞ N]

/-- A manifold in which smooth spheres bound balls is irreducible, as is every space
homeomorphic to it. -/
theorem isIrreducible_of_ballsIn_univ (o : Manifold.Orientation (𝓡 3) N)
    (h : BallsIn (univ : Set N)) {M : Type*} [TopologicalSpace M] (e : M ≃ₜ N) :
    Manifold3.IsIrreducible M :=
  Manifold3.forall_bicollar_exists_ball_of_homeomorph
    ((Homeomorph.Set.univ N).trans e.symm)
    (SpheresBoundBalls.isIrreducible o.toOther isOpen_univ h.spheresBoundBalls).toManifold3

end CassonGordon
