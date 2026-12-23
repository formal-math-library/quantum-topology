import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Forms of vector spaces over Galois extensions

Let `Ω` be a Galois extension of a field `K` and `N` a vector space over `Ω` with a `K`-form `W`. If
the automorphisms of `Ω` over `K` act on `N` by semilinear maps that fix `W`, then `W` is all that
they fix.

## Main results

All names are in `ComplementaryLemmas.GaloisForms`.

* `exists_one_tmul_eq`: what all automorphisms fix in `Ω ⊗ W` lies in `W`.
* `range_eq_of_isBaseChange`: a form is the set of the fixed vectors.
* `exists_restriction`: an automorphism of an extension of a normal field restricts to this field.
-/

open scoped TensorProduct

namespace ComplementaryLemmas.GaloisForms

section Forms

variable {K Ω W : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [AddCommGroup W]
  [Module K W]

/-- What all automorphisms of a Galois extension fix in `Ω ⊗ W` lies in `W`. -/
theorem exists_one_tmul_eq {y : Ω ⊗[K] W}
    (h : ∀ τ : Ω ≃ₐ[K] Ω, τ.toLinearMap.rTensor W y = y) : ∃ w, 1 ⊗ₜ w = y := by
  let B := Algebra.TensorProduct.basis Ω (Module.Basis.ofVectorSpace K W)
  have h1 (τ : Ω ≃ₐ[K] Ω) (i) (z) : B.repr (τ.toLinearMap.rTensor W z) i = τ (B.repr z i) := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp [hz, hz']
    | tmul ω w => simp [B]
  choose c hc using fun i => IntermediateField.mem_bot.1
    ((InfiniteGalois.mem_bot_iff_fixed (k := K) (B.repr y i)).2 fun τ => by rw [← h1, h])
  refine ⟨∑ i ∈ (B.repr y).support, c i • Module.Basis.ofVectorSpace K W i, ?_⟩
  conv_rhs => rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc, algebraMap_smul, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul]

/-- **A form is the set of the fixed vectors**, whatever semilinear maps fix it. -/
theorem range_eq_of_isBaseChange {N : Type*} [AddCommGroup N] [Module K N] [Module Ω N]
    [IsScalarTower K Ω N] {i : W →ₗ[K] N} (hi : IsBaseChange Ω i) (T : (Ω ≃ₐ[K] Ω) → N →+ N)
    (hT : ∀ τ ω x, T τ (ω • x) = τ ω • T τ x) (hTi : ∀ τ w, T τ (i w) = i w) :
    Set.range i = {x | ∀ τ, T τ x = x} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun w τ => hTi τ w) fun x hx => ?_
  have h (τ : Ω ≃ₐ[K] Ω) (y) : hi.equiv (τ.toLinearMap.rTensor W y) = T τ (hi.equiv y) := by
    induction y with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul ω w =>
      rw [LinearMap.rTensor_tmul, hi.equiv_tmul, hi.equiv_tmul, hT, hTi]
      rfl
  obtain ⟨w, hw⟩ := exists_one_tmul_eq (y := hi.equiv.symm x) fun τ => hi.equiv.injective <| by
    rw [h, hi.equiv.apply_symm_apply, hx]
  refine ⟨w, ?_⟩
  rw [← hi.equiv.apply_symm_apply x, ← hw, hi.equiv_tmul, one_smul]

end Forms

/-- An automorphism of an extension of a normal field restricts to this field. -/
theorem exists_restriction {L Ω : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L] [Field Ω]
    [Algebra L Ω] (τ : Ω ≃+* Ω) :
    ∃ σ : L ≃ₐ[ℚ] L, ∀ c, τ (algebraMap L Ω c) = algebraMap L Ω (σ c) := by
  let : Algebra ℚ Ω := ((algebraMap L Ω).comp (algebraMap ℚ L)).toAlgebra
  have : IsScalarTower ℚ L Ω := .of_algebraMap_eq fun _ => rfl
  let τ' : Ω ≃ₐ[ℚ] Ω := AlgEquiv.ofRingEquiv (f := τ) fun q => by
    rw [eq_ratCast, map_ratCast]
  exact ⟨τ'.restrictNormal L, fun c => (τ'.restrictNormal_commutes L c).symm⟩

end ComplementaryLemmas.GaloisForms
