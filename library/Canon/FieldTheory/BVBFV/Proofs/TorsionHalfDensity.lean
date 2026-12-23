/-
Existence of the torsion half-density of a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity

/-!
# Existence of the torsion half-density

Triangulations adapted to the polarisation exist, so every polarised manifold carries a torsion
half-density (`BVBFV.exists_isTorsionHalfDensity`).
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- **Every polarised manifold has a torsion half-density.** -/
theorem exists_isTorsionHalfDensity {n : ℕ} (P : PolarisedManifold n) (ħ : ℝ) :
    ∃ T, IsTorsionHalfDensity P ħ T :=
  let ⟨_, hT, hcov⟩ := exists_adaptedTriangulation P
  exists_isTorsionHalfDensity_of_triangulation hT hcov

end BVBFV
