/-
Homomorphisms of the complex numbers that scale a transcendental number.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Scaling a transcendental number

Every transcendental complex number goes to each of its nonzero rational multiples by some
homomorphism of the field of complex numbers.

## Main results

* `Disproofs.exists_ringHom_apply_eq_mul`
-/

open MvPolynomial

namespace Disproofs

/-- An injective homomorphism to an algebraically closed field extends along an algebraic
extension. -/
theorem exists_ringHom_extension {R S M : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] [Algebra.IsAlgebraic R S] [Field M] [IsAlgClosed M]
    (g : R →+* M) (hg : Function.Injective g) :
    ∃ σ : S →+* M, ∀ r, σ (algebraMap R S r) = g r := by
  let _ := g.toAlgebra
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).2 hg
  exact ⟨(IsAlgClosed.lift : S →ₐ[R] M).toRingHom, fun r => AlgHom.commutes _ r⟩

/-- Some homomorphism of the complex numbers multiplies a given transcendental number by a given
nonzero rational number. -/
theorem exists_ringHom_apply_eq_mul {a : ℂ} (ha : Transcendental ℚ a) {c : ℚ} (hc : c ≠ 0) :
    ∃ σ : ℂ →+* ℂ, σ a = c * a := by
  obtain ⟨s, has, hs⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := {a})
    (by simpa [AlgebraicIndepOn] using ha)
  have := hs.isAlgebraic
  let scale : ℚ → MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ := fun b => aeval fun i => C b * X i
  have hinv : (scale c⁻¹).comp (scale c) = AlgHom.id ℚ _ := algHom_ext fun i => by
    simp only [scale]
    rw [AlgHom.comp_apply, aeval_X, map_mul, aeval_X, aeval_C, ← mul_assoc, algebraMap_eq, ← C_mul,
      mul_inv_cancel₀ hc, C_1, one_mul, AlgHom.id_apply]
  have hsc : Function.Injective (scale c) :=
    Function.LeftInverse.injective (g := scale c⁻¹) fun p => DFunLike.congr_fun hinv p
  set f : MvPolynomial s ℚ →ₐ[ℚ] ℂ := (aeval (Subtype.val : s → ℂ)).comp (scale c) with hf
  obtain ⟨σ, hσ⟩ := exists_ringHom_extension (S := ℂ)
    (f.toRingHom.comp hs.1.aevalEquiv.symm.toRingEquiv.toRingHom)
    ((Function.Injective.comp hs.1 hsc).comp hs.1.aevalEquiv.symm.injective)
  refine ⟨σ, ?_⟩
  have h := hσ (hs.1.aevalEquiv (X ⟨a, has rfl⟩))
  simpa [hf, scale] using h

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
