import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Finitely generated projective modules over isomorphic rings

A semilinear bijection over an isomorphism of commutative rings carries finitely generated
projective modules to such modules, of the same ranks.

## Main results

* `ComplementaryLemmas.FiniteFlat.finite_projective_rank_of_semilinear`
-/

open TensorProduct

namespace ComplementaryLemmas.FiniteFlat

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N]

/-- A bijection is a base change along a bijective map of rings. -/
theorem isBaseChange_of_bijective [Algebra R S] [Module R N] [IsScalarTower R S N]
    (hS : Function.Bijective (algebraMap R S)) {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    IsBaseChange S f := by
  let e : M ≃ₗ[R] N := .ofBijective f hf
  refine IsBaseChange.of_lift_unique f fun Q _ _ _ _ g ↦ ⟨⟨(g ∘ₗ e.symm.toLinearMap).toAddHom,
    fun s n ↦ ?_⟩, LinearMap.ext fun m ↦ congrArg g (e.symm_apply_apply m), fun g' hg ↦
      LinearMap.ext fun n ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hS.2 s
    simp
  · obtain ⟨m, rfl⟩ := e.surjective n
    exact (LinearMap.congr_fun hg m).trans (congrArg g (e.symm_apply_apply m).symm)

/-- **A semilinear bijection keeps finitely generated projective modules** and their ranks. -/
theorem finite_projective_rank_of_semilinear [Module.Finite R M]
    [Module.Projective R M] (e : R ≃+* S)
    (ψ : M ≃+ N) (h : ∀ r m, ψ (r • m) = e r • ψ m) : Module.Finite S N ∧ Module.Projective S N ∧
      ∀ q, ∃ p, Module.rankAtStalk (R := S) N q = Module.rankAtStalk (R := R) M p := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  let _ : Module R N := Module.compHom N e.toRingHom
  have : IsScalarTower R S N := ⟨fun r s n ↦ mul_smul (e r) s n⟩
  have hb := isBaseChange_of_bijective (S := S) e.bijective
    (f := { ψ.toAddHom with map_smul' := h })
    ψ.bijective
  exact ⟨Module.Finite.equiv hb.equiv, Module.Projective.of_equiv hb.equiv,
    fun q ↦ ⟨_, Module.rankAtStalk_isBaseChange hb q⟩⟩

end ComplementaryLemmas.FiniteFlat
