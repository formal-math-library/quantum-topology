/-
The glued exponent as a solution of the master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedKernels
import Canon.Lemmas.FieldTheory.BVBFV.Glued.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward

/-!
# The glued exponent is a solution

The exponent of the glued state is quadratic, of degree zero, has smooth kernels, and its
exponential is killed by the quantum operator of the pair of residual pairings.

## Main results

* `BVBFV.BoundaryGluing.isSolution_gluedExponent`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}

/-- **The glued exponent is a solution** of the master equation of the two pieces. -/
theorem isSolution_gluedExponent (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) :
    IsSolution (pairForm b₁ b₂) ħ (G.gluedExponent G₁ G₂ hħ) where
  mem := (G.isQuadratic_gluedExponent G₁ G₂ hħ).1
  length := (G.isQuadratic_gluedExponent G₁ G₂ hħ).2.2
  degree := G.hasDegree_gluedExponent G₁ G₂ hħ
  kernels := ((isRegular_iff _).1 (G.isRegular_gluedExponent G₁ G₂ hħ)).2
  master := G.quantumOperator_exp_gluedExponent G₁ G₂ hħ hb₁ hb₂

end BVBFV.BoundaryGluing
