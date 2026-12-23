import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.Analysis.Complex.Basic


open CategoryTheory Limits

namespace SemismallMapWidening

open AlgebraicGeometry

theorem isSemismall_id_specInt : Scheme.Hom.IsSemismall (𝟙 (Spec (.of ℤ))) :=
  ⟨inferInstance, inferInstance,
    (IsHomeomorph.topologicalKrullDim_eq _
      (pullback.fst (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))).homeomorph.isHomeomorph).le⟩

theorem topologicalKrullDim_specInt : topologicalKrullDim ↥(Spec (.of ℤ)) = 1 := by
  rw [← IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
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

theorem isSemismall_id_specComplex : Scheme.Hom.IsSemismall (𝟙 (Spec (.of ℂ))) :=
  ⟨inferInstance, inferInstance,
    (IsHomeomorph.topologicalKrullDim_eq _
      (pullback.fst (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ)))).homeomorph.isHomeomorph).le⟩

end SemismallMapWidening
