import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The inner product of a vector with its projection

The inner product of a vector with its orthogonal projection to a subspace is the squared length of
the projection.  Mathlib has the real part, `Submodule.re_inner_starProjection_eq_normSq`.

## Main result

* `Checks.ProjectionLength.inner_starProjection_self`
-/

open scoped InnerProductSpace

namespace Checks.ProjectionLength

/-- The inner product of a vector with its orthogonal projection is the squared length of the
projection. -/
theorem inner_starProjection_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (v : E) :
    ⟪v, K.starProjection v⟫_𝕜 = ((‖K.starProjection v‖ ^ 2 : ℝ) : 𝕜) := by
  have h := K.inner_starProjection_left_eq_right v (K.starProjection v)
  rw [K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem v)] at h
  rw [← h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

end Checks.ProjectionLength
