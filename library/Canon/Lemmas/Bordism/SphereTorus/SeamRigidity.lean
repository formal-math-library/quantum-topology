/-
The collapse of the torus onto the sphere determines the seam.
-/
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere
import Canon.Lemmas.Bordism.SphereTorus.SeamLimit

/-!
# The collapse determines the seam

Points of the torus whose images under the collapse approach the north pole of the sphere in a
given direction converge to the point of the seam of that direction.  So the seam of glueing
data on the torus is determined by the collapse.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

/-- **The collapse determines the seam**: let `P` be a smooth map of the plane into the sphere
with `P 0` the north pole and with differential `A` at the origin.  If points `y r` of the
torus, for small `r > 0`, are sent by the collapse to the points `P (r cos θ, r sin θ)` and
converge as `r` tends to `0`, then their limit is the point of the seam of the ray of direction
`θ` in the coordinates `P`. -/
theorem eq_seam_of_tendsto_of_collapse_eq
    {P : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 = north)
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) (θ : ℝ)
    {y : ℝ → FlatTorus 2} {y₀ : FlatTorus 2}
    (hy : Filter.Tendsto y (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y₀))
    (hc : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), collapse (y r) = P (polar r θ)) :
    y₀ = seam (Module.Ray.map A (planeRay θ)) := by
  have hσ := Classical.choose_spec
    (exists_planeRay_eq (Module.Ray.map northFrame.symm (Module.Ray.map A (planeRay θ))))
  set σ := Classical.choose
    (exists_planeRay_eq (Module.Ray.map northFrame.symm (Module.Ray.map A (planeRay θ))))
  have h1 : SameRay ℝ (polar 1 σ) (northFrame.symm (A (polar 1 θ))) := by
    have h2 : planeRay σ = rayOfNeZero ℝ (northFrame.symm (A (polar 1 θ)))
        (northFrame.symm.map_ne_zero_iff.2 (A.map_ne_zero_iff.2 (polar_one_ne_zero θ))) := by
      rw [hσ]
      simp only [planeRay, Module.Ray.map_apply]
    exact (ray_eq_iff _ _).1 h2
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := h1.exists_pos (polar_one_ne_zero σ)
    (northFrame.symm.map_ne_zero_iff.2 (A.map_ne_zero_iff.2 (polar_one_ne_zero θ)))
  have h3 : A (polar 1 θ) = (r₁ / r₂) • northFrame (polar 1 σ) := by
    have h4 : northFrame.symm (A (polar 1 θ)) = (r₁ / r₂) • polar 1 σ := by
      rw [div_eq_inv_mul, mul_smul, hr, smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul]
    rw [← map_smul, ← h4, LinearEquiv.apply_symm_apply]
  exact eq_polarTorus_of_tendsto_of_collapse_eq hP hP0 (div_pos hr₁ hr₂)
    (by rw [← hA, ← northFrame_apply]; exact h3) hy hc

end BordismB.SphereTorus
