/-
The prequantum connections of the plane and its Hamiltonian vector fields.
-/
import Canon.Lemmas.Checks.FlatConnection.TrivialPrequantum
import Canon.Lemmas.Manifold.FlatKahlerPlane

/-!
# The prequantum bundle of the plane

The trivial line bundle over the plane with the connection `d + πi r (x dy - y dx)` has curvature
`2πi r dx ∧ dy` (`ComplementaryLemmas.PrequantumPlane.exists_prequantum` and `curvature_apply`), so it is a
prequantum bundle of the symplectic form `r dx ∧ dy`. The Hamiltonian vector fields of that form are
computed by `ComplementaryLemmas.PrequantumPlane.hamiltonianVectorField_eq`.
-/

open Bundle Complex Manifold Manifold.FlatKahlerPlane
open scoped Manifold ContDiff Real

noncomputable section

namespace ComplementaryLemmas.PrequantumPlane

/-- The form `πi r (x dy - y dx)`. -/
def potential (r : ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((π * r * I) • ContinuousLinearMap.compL ℝ ℂ ℝ ℂ ofRealCLM).comp areaPair

theorem potential_apply (r : ℝ) (z v : ℂ) : potential r z v = π * r * I * areaPair z v := by
  simp [potential]

/-- The connection `d + πi r (x dy - y dx)`. -/
theorem exists_prequantum (r : ℝ) :
    ∃ P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) (-(2 * π * r) • form),
      ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ,
        P.cov σ z v = fderiv ℝ σ z v + potential r z v * σ z := by
  refine (Checks.TrivialPrequantum.exists_cov_eq_iff _).2 ⟨(potential r).contDiff, fun z v => ?_,
    fun z v w => ?_⟩
  · simp [potential_apply]
  · rw [(potential r).fderiv, potential_apply, potential_apply]
    show _ = -(I * ((-(2 * π * r) * areaPair v w : ℝ) : ℂ))
    simp only [areaPair_apply]
    push_cast
    ring

variable {r : ℝ} {Ω : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ}
  {P : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) Ω} {sω : SymplecticForm 𝓘(ℝ, ℂ) ℂ}

/-- The curvature of the connection `d + πi r (x dy - y dx)` is `2πi r dx ∧ dy`. -/
theorem curvature_apply (hP : ∀ σ : ℂ → ℂ, ContDiff ℝ ∞ σ → ∀ z v : ℂ,
      P.cov σ z v = fderiv ℝ σ z v + potential r z v * σ z)
    (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w) (z v w : ℂ) :
    -(I * (Ω z v w : ℂ)) = 2 * π * I * sω.toFun z ![v, w] := by
  have h := (Checks.TrivialPrequantum.conditions_of_cov_eq P hP).2.2 z v w
  rw [(potential r).fderiv, potential_apply, potential_apply] at h
  rw [← h, hω]
  simp only [areaPair_apply]
  push_cast
  ring

theorem eq_of_areaPair_eq (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w) {u v : ℂ}
    (h : ∀ w, r * areaPair u w = r * areaPair v w) : u = v := by
  have h1 (w : ℂ) : r * areaPair (u - v) w = 0 := by
    rw [map_sub, sub_apply, mul_sub, h, sub_self]
  exact sub_eq_zero.1 (sω.nondegenerate 0 (u - v) fun w => (hω ..).trans (h1 w))

theorem hamiltonianVectorField_eq (hω : ∀ z v w : ℂ, sω.toFun z ![v, w] = r * areaPair v w)
    {F : ℂ → ℝ} {X : ℂ → ℂ} (hX : ∀ z w, r * areaPair (X z) w = fderiv ℝ F z w) (z : ℂ) :
    sω.hamiltonianVectorField F z = X z := by
  have hex : ∃ v : TangentSpace 𝓘(ℝ, ℂ) z, ∀ w, sω.toFun z ![v, w] =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F z w :=
    ⟨X z, fun w => by
      rw [mfderiv_eq_fderiv]
      exact (hω ..).trans (hX z w)⟩
  rw [SymplecticForm.hamiltonianVectorField, dif_pos hex]
  exact eq_of_areaPair_eq hω fun w => by
    rw [hX, ← mfderiv_eq_fderiv]
    exact (hω ..).symm.trans (hex.choose_spec w)

end ComplementaryLemmas.PrequantumPlane
