import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.KrullDimension.PID


open CategoryTheory Limits

namespace SemismallDefectWidening

open AlgebraicGeometry

theorem semismallDefect_id_specInt : Scheme.Hom.semismallDefect (𝟙 (Spec (.of ℤ))) = 0 := by
  unfold Scheme.Hom.semismallDefect
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (pullback.fst (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))).homeomorph.isHomeomorph]
  exact tsub_self _

theorem topologicalKrullDim_pullback_id_specInt :
    topologicalKrullDim ↥(pullback (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ))) : Scheme) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (pullback.fst (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))).homeomorph.isHomeomorph,
    ← IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℤ

theorem isEmpty_specInt_hom_specField (K : Type) [Field K] :
    IsEmpty (Spec (.of ℤ) ⟶ Spec (.of K)) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨φ, -⟩ := Spec.map_surjective g
  have ψ : K →+* ℤ := φ.hom
  by_cases h2 : (2 : K) = 0
  · have h : ψ (2 : K) = 2 := map_ofNat ψ 2
    rw [h2, map_zero] at h
    omega
  · have h : ψ (2⁻¹ : K) * ψ 2 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    rw [map_ofNat] at h
    omega

end SemismallDefectWidening
