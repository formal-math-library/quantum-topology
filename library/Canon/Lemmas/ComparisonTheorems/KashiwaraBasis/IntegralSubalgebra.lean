/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.BaseChange

/-!
# The integral form of `O_q(SL(2))` over a subring

Let `R` be an algebra over `S` such that `S → R` is injective, and let the unit `r` of `R` be the
image of the unit `s` of `S`. The elements of `O_r(SL(2))` over `R` whose coefficients in the basis
of monomials come from `S` form an `S`-subalgebra, and this subalgebra is `O_s(SL(2))` over `S`.

## Main results

* `ComparisonTheorems.KashiwaraBasis.exists_algEquiv_subalgebra`: the isomorphism.
-/

open QuantumGroup TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] (s : Sˣ) (r : Rˣ)
  (h : algebraMap S R s = r)

/-- In the bases of monomials, the coefficients of the image in `O_r(SL(2))` over `R` of an element
of `O_s(SL(2))` over `S` are the images of its coefficients. -/
theorem repr_baseChangeEquiv (x : OqSL2 S s) (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    (OqSL2.monomialBasis R r).repr (baseChangeEquiv s r h (1 ⊗ₜ x)) i =
      algebraMap S R ((OqSL2.monomialBasis S s).repr x i) := by
  obtain ⟨g, rfl⟩ := (OqSL2.monomialBasis S s).repr.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, Finsupp.add_apply, hf, hg,
      Finsupp.add_apply, map_add]
  | single j a =>
    rw [Module.Basis.repr_symm_single, TensorProduct.tmul_smul, ← algebraMap_smul R a, map_smul,
      OqSL2.coe_monomialBasis, baseChangeEquiv_monomial, map_smul, ← OqSL2.coe_monomialBasis,
      Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Finsupp.single_eq_of_ne' hij]

variable {C : Type*} [Ring C] [Algebra R C] [Algebra S C] [IsScalarTower S R C]

include h in
/-- **The integral form of `O_q(SL(2))`.** Let `Θ` be an isomorphism from `O_r(SL(2))` over `R` to
an algebra `C`, and let `I` be the `S`-subalgebra of `C` whose elements are the `Θ x` for the `x`
whose coefficients in the basis of monomials come from `S`. If `S → R` is injective, then some
isomorphism from `O_s(SL(2))` over `S` to `I` sends the four generators to their images under
`Θ`. -/
theorem exists_algEquiv_subalgebra (hinj : Function.Injective (algebraMap S R))
    (Θ : OqSL2 R r ≃ₐ[R] C) (I : Subalgebra S C)
    (hI : ∀ x, Θ x ∈ I ↔ ∀ i, (OqSL2.monomialBasis R r).repr x i ∈ (algebraMap S R).range) :
    ∃ e : OqSL2 S s ≃ₐ[S] I, (e OqSL2.a : C) = Θ OqSL2.a ∧ (e OqSL2.b : C) = Θ OqSL2.b ∧
      (e OqSL2.c : C) = Θ OqSL2.c ∧ (e OqSL2.d : C) = Θ OqSL2.d := by
  let f : OqSL2 S s →ₐ[S] C :=
    ((Θ.toAlgHom.comp (baseChangeEquiv s r h).toAlgHom).restrictScalars S).comp
      Algebra.TensorProduct.includeRight
  have hf : ∀ x, f x = Θ (baseChangeEquiv s r h (1 ⊗ₜ x)) := fun x => rfl
  have hfI : ∀ x, f x ∈ I := fun x => by
    rw [hf, hI]
    exact fun i => ⟨_, (repr_baseChangeEquiv s r h x i).symm⟩
  have hbij : Function.Bijective (f.codRestrict I hfI) := by
    constructor
    · intro x y hxy
      have h1 : f x = f y := congrArg Subtype.val hxy
      rw [hf, hf] at h1
      have h2 := Θ.injective h1
      refine (OqSL2.monomialBasis S s).repr.injective (Finsupp.ext fun i => hinj ?_)
      rw [← repr_baseChangeEquiv s r h, ← repr_baseChangeEquiv s r h, h2]
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := Θ.surjective z
      choose u hu using (hI x).mp hz
      have h1 : ∀ i, u i ≠ 0 → i ∈ ((OqSL2.monomialBasis R r).repr x).support := fun i hi =>
        Finsupp.mem_support_iff.mpr fun h0 => hi (hinj (by rw [hu, h0, map_zero]))
      refine ⟨(OqSL2.monomialBasis S s).repr.symm (Finsupp.onFinset _ u h1), Subtype.ext ?_⟩
      change f _ = Θ x
      rw [hf]
      congr 1
      refine (OqSL2.monomialBasis R r).repr.injective (Finsupp.ext fun i => ?_)
      rw [repr_baseChangeEquiv, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, hu]
  have hval : ∀ x, ((AlgEquiv.ofBijective _ hbij x : I) : C) = Θ (baseChangeEquiv s r h (1 ⊗ₜ x)) :=
    fun x => rfl
  exact ⟨AlgEquiv.ofBijective _ hbij, by rw [hval, baseChangeEquiv_a],
    by rw [hval, baseChangeEquiv_b], by rw [hval, baseChangeEquiv_c],
    by rw [hval, baseChangeEquiv_d]⟩

end ComparisonTheorems.KashiwaraBasis
