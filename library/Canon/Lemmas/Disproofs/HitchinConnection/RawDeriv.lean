/-
The differential of a map between manifolds as a map between the model spaces.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Differentials between model spaces

The tangent spaces of a manifold are copies of its model space.  `Disproofs.rawDeriv` is the
differential of a map between manifolds with these identifications made.
-/

open scoped Manifold

noncomputable section

namespace Disproofs

/-- The differential of a map, as a map between the model spaces. -/
def rawDeriv {F E H K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    (J : ModelWithCorners ℝ E K) {P M : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [TopologicalSpace M] [ChartedSpace K M] (f : P → M) (p : P) : F →L[ℝ] E :=
  mfderiv I J f p

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
