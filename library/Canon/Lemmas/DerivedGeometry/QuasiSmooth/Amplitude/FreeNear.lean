import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Free

/-!
# A finitely generated projective module is free near a prime

Near a prime, in the form without localised modules: after multiplication by an element outside
the prime, the module has finitely many elements with dual functionals.
-/

universe u

open Submodule

namespace Module

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- For a finitely generated projective module and a prime there are an element `g` outside the
prime, elements `bⱼ` and functionals `cₗ` with `cₗ bⱼ = g δⱼₗ` and `g x = ∑ cₗ(x) bₗ`. -/
theorem exists_dual_pairs_notMem [Module.Finite R M] [Module.Projective R M] (p : Ideal R)
    [p.IsPrime] : ∃ g ∉ p, ∃ (m : ℕ) (b : Fin m → M) (c : Fin m → M →ₗ[R] R),
      (∀ j l, c l (b j) = if j = l then g else 0) ∧ ∀ x, g • x = ∑ l, c l x • b l := by
  classical
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let S := p.primeCompl
  let Rp := Localization.AtPrime p
  let Mp := LocalizedModule S M
  let f : M →ₗ[R] Mp := LocalizedModule.mkLinearMap S M
  have : Module.Finite Rp Mp := Module.Finite.of_isLocalizedModule S (Rₚ := Rp) f
  have : Module.Projective Rp Mp := Module.projective_of_isLocalizedModule S f
  have : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  obtain ⟨m, ⟨e₀⟩⟩ : ∃ m : ℕ, Nonempty (Mp ≃ₗ[Rp] (Fin m →₀ Rp)) :=
    ⟨Fintype.card (Module.Free.ChooseBasisIndex Rp Mp),
      ⟨((Module.Free.chooseBasis Rp Mp).reindex (Fintype.equivFin _)).repr⟩⟩
  let e : Mp ≃ₗ[R] (Fin m →₀ Rp) := e₀.restrictScalars R
  let fN : (Fin m →₀ R) →ₗ[R] (Fin m →₀ Rp) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R Rp)
  have : Module.FinitePresentation R (Fin m →₀ R) := Module.finitePresentation_of_projective _ _
  obtain ⟨c, s, hc⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S fN
    (e.toLinearMap ∘ₗ f)
  obtain ⟨b, t, hb⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S f
    (e.symm.toLinearMap ∘ₗ fN)
  have h₁ : fN ∘ₗ (c ∘ₗ b) = fN ∘ₗ ((s * t : S) • LinearMap.id) := LinearMap.ext fun v => by
    have hc' := LinearMap.congr_fun hc (b v)
    have hb' := congrArg e (LinearMap.congr_fun hb v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower,
      LinearEquiv.coe_coe, Submonoid.smul_def] at hc' hb' ⊢
    rw [hc', hb', map_smul, LinearEquiv.apply_symm_apply, smul_smul, LinearMap.id_apply,
      Submonoid.coe_mul]
  have h₂ : f ∘ₗ (b ∘ₗ c) = f ∘ₗ ((s * t : S) • LinearMap.id) := LinearMap.ext fun x => by
    have hc' := congrArg e.symm (LinearMap.congr_fun hc x)
    have hb' := LinearMap.congr_fun hb (c x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Submonoid.smul_def,
      map_smul, LinearEquiv.symm_apply_apply] at hc' hb' ⊢
    rw [hb', hc', smul_smul, LinearMap.id_apply, Submonoid.coe_mul, mul_comm (s : R)]
  obtain ⟨s₁, hs₁⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S fN _ _ h₁
  obtain ⟨s₂, hs₂⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S f _ _ h₂
  have hs₁' : ∀ v, (s₁ : R) • c (b v) = ((s₁ : R) * ((s : R) * t)) • v := fun v => by
    simpa [Submonoid.smul_def, smul_smul] using LinearMap.congr_fun hs₁ v
  have hs₂' : ∀ x, (s₂ : R) • b (c x) = ((s₂ : R) * ((s : R) * t)) • x := fun x => by
    simpa [Submonoid.smul_def, smul_smul] using LinearMap.congr_fun hs₂ x
  refine ⟨(s₁ * s₂ * (s * t) : S), (s₁ * s₂ * (s * t) : S).2, m, fun j => b (Finsupp.single j 1),
    fun l => ((s₁ : R) * s₂) • (Finsupp.lapply l ∘ₗ c), fun j l => ?_, fun x => ?_⟩
  · have := DFunLike.congr_fun (hs₁' (Finsupp.single j 1)) l
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero] at this
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lapply_apply, smul_eq_mul,
      Submonoid.coe_mul]
    rw [mul_comm (s₁ : R) s₂, mul_assoc, this, mul_ite, mul_zero]
    exact if_congr Iff.rfl (by ring) rfl
  · have hsum : b (c x) = ∑ l, (c x l) • b (Finsupp.single l 1) := by
      conv_lhs => rw [← Finsupp.univ_sum_single (c x), map_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lapply_apply, smul_eq_mul,
      ← smul_smul, ← Finset.smul_sum, ← hsum, Submonoid.coe_mul]
    rw [hs₂']
    simp only [smul_smul]

end Module
