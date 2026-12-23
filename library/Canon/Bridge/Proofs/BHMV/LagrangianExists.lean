/-
Closed oriented surfaces have Lagrangian subspaces.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite

/-!
# Lagrangian subspaces of closed surfaces

## Main results

* `BordismB.ClosedOrientedManifold.exists_isLagrangianB`
-/

open scoped Manifold ContDiff
open Module AlgebraicTopology

noncomputable section

namespace BordismB

/-- Every closed oriented surface has a Lagrangian subspace. -/
theorem ClosedOrientedManifold.exists_isLagrangianB (M : ClosedOrientedManifold 2) :
    ∃ L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1), M.IsLagrangianB L := by
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology M.toOther
  obtain ⟨L, hL⟩ := Canon.exists_isLagrangian M.toOther.cupForm_isAlt
  refine ⟨L.comap (otherRealCohomologyEquiv M.carrier).toLinearMap,
    (M.isLagrangian_iff_other _).2 ?_⟩
  rwa [Submodule.map_comap_eq_of_surjective (otherRealCohomologyEquiv M.carrier).surjective]

end BordismB
