import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Positive Jacobians from orientations

A map between complex curves that preserves their orientations by `1, i` has positive Jacobian.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']

/-- A map between complex curves that preserves their orientations by `1, i` has positive
Jacobian. -/
theorem det_mfderiv_pos_of_preserves [IsManifold 𝓘(ℝ, ℂ) 1 S] [IsManifold 𝓘(ℝ, ℂ) 1 S']
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oS' : Manifold.Orientation 𝓘(ℝ, ℂ) S'}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hoS' : ∀ x, oS'.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {f : S → S'} {x : S} (hf : oS.PreservesAt oS' f x) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨A, hA, h⟩ := hf
  rw [hoS x, hoS' (f x)] at h
  let L : ℂ ≃ₗ[ℝ] ℂ := A
  have hd := (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff L L.finrank_eq _).1 h
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have e : (D : ℂ →ₗ[ℝ] ℂ) = (L : ℂ →ₗ[ℝ] ℂ) := LinearMap.ext fun v => (hA v).symm
  show 0 < LinearMap.det (D : ℂ →ₗ[ℝ] ℂ)
  rw [e]
  exact hd

end FloerAnalysis.Surgery
