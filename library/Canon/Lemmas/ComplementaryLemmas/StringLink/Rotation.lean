/-
Rotations are joined to the identity.
-/
import Canon.Lemmas.Topology.ConeExtension
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Rotations are joined to the identity

* `ComplementaryLemmas.StringLink.det_eq_one_of_pos`: a linear isometry of positive determinant has
  determinant `1`.
* `ComplementaryLemmas.StringLink.exists_path_rotation`: a linear isometry of positive determinant of a
  finite-dimensional real inner product space is joined to the identity by a path of linear
  isometries that is continuous for the operator norm.
-/

open Topology

namespace ComplementaryLemmas.StringLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear isometry of positive determinant has determinant `1`. -/
theorem det_eq_one_of_pos (O : E ≃ₗᵢ[ℝ] E)
    (hO : 0 < LinearMap.det (O.toLinearEquiv : E →ₗ[ℝ] E)) :
    LinearMap.det (O.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  have h := O.toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h
  have h' : |LinearMap.det (O.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := h
  rwa [abs_of_pos hO] at h'

/-- The rotation group is path connected: a linear isometry of positive determinant is joined to
the identity by a path of linear isometries, continuous for the operator norm. -/
theorem exists_path_rotation (O : E ≃ₗᵢ[ℝ] E)
    (hO : 0 < LinearMap.det (O.toLinearEquiv : E →ₗ[ℝ] E)) :
    ∃ γ : unitInterval → (E ≃ₗᵢ[ℝ] E),
      Continuous (fun t => ((γ t).toContinuousLinearEquiv : E →L[ℝ] E)) ∧
        γ 0 = LinearIsometryEquiv.refl ℝ E ∧ γ 1 = O := by
  obtain ⟨Γ, hΓ, h0, h1⟩ :=
    LinearIsometryEquiv.joinedToOne_of_det_eq_one O (det_eq_one_of_pos O hO)
  refine ⟨fun t => Γ (1 - (t : ℝ)), ?_, ?_, ?_⟩
  · refine continuous_clm_apply.2 fun y => ?_
    exact hΓ.comp ((continuous_const.sub continuous_subtype_val).prodMk continuous_const)
  · simp only [Set.Icc.coe_zero, sub_zero]
    exact h1
  · simp only [Set.Icc.coe_one, sub_self]
    exact h0

end ComplementaryLemmas.StringLink
