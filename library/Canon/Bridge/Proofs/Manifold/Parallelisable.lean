/-
Closed oriented three-manifolds are parallelisable.
-/
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.Exists

/-!
# Closed oriented three-manifolds are parallelisable

Stiefel's theorem, in the form of a coframe: three continuous linear forms which are a basis at
every point.

## Main result

* `BordismB.ClosedOrientedManifold.exists_coframe`.
-/

open Function
open scoped Manifold

namespace BordismB.ClosedOrientedManifold

/-- **Stiefel's theorem.**  A closed connected oriented three-manifold has a coframe.

Route: the coframe of the three-sphere, turned along a characteristic sublink of a surgery
presentation, extends over the new solid tori
(`FurtherProofs.SurgeryFrame.exists_coframe`). -/
theorem exists_coframe (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ A : (x : M.carrier) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, Bijective (A x)) ∧
        Continuous fun v : TangentBundle (𝓡 3) M.carrier => A v.proj v.2 :=
  FurtherProofs.SurgeryFrame.exists_coframe M

end BordismB.ClosedOrientedManifold
