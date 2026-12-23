/-
Lagrangian subspaces carried forwards through bordisms of surfaces.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.HalfLives
import Canon.Lemmas.LinearAlgebra.LagrangianRelation

/-!
# Lagrangian subspaces carried forwards

A bordism of surfaces carries Lagrangian subspaces forwards to Lagrangian subspaces.

## Main results

* `BordismB.isLagrangianB_pushLagrangian`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)
  {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
  {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- The subspace carried forwards from a Lagrangian subspace is Lagrangian. -/
theorem isLagrangianB_pushLagrangian (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN)
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : βM.IsLagrangianB L) :
    βN.IsLagrangianB (W.pushLagrangian L) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  exact LinearMap.BilinForm.IsLagrangianB.map_comap hM.isAlt hN.isAlt
    (W.isLagrangianB_range_map_ends hM hN) hL

end BordismB

end
