import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# A group algebra over the group algebra of a subgroup

The group algebra of a commutative group `M` is a free module over the group algebra of a subgroup,
with the representatives of the cosets as a basis. So it is faithfully flat over it.

## Main results

* `ComplementaryLemmas.GroupAlgebra.nonempty_linearEquiv`: the basis.
* `ComplementaryLemmas.GroupAlgebra.faithfullyFlat_of_injective`
-/

noncomputable section

namespace ComplementaryLemmas.GroupAlgebra

open MonoidAlgebra

variable (R : Type*) {K M : Type*} [CommRing R] [CommGroup K] [CommGroup M] {φ : K →* M}

/-- Every element of a group is a representative of its coset times an element of the subgroup. -/
theorem bijective_mul_out (hφ : Function.Injective φ) :
    Function.Bijective fun p : Σ _ : M ⧸ φ.range, K ↦ φ p.2 * p.1.out := by
  have key (t : M ⧸ φ.range) (k : K) : ((φ k * t.out : M) : M ⧸ φ.range) = t := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq',
      (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨k, rfl⟩), one_mul]
  refine ⟨fun ⟨t, k⟩ ⟨t', k'⟩ h ↦ ?_, fun m ↦ ?_⟩
  · obtain rfl : t = t' := (key t k).symm.trans ((congrArg _ h).trans (key t' k'))
    exact congrArg (Sigma.mk t) (hφ (mul_right_cancel h))
  · obtain ⟨k, hk⟩ : m * (m : M ⧸ φ.range).out⁻¹ ∈ φ.range := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.out_eq', mul_inv_cancel]
    exact ⟨⟨m, k⟩, (congrArg (· * _) hk).trans (inv_mul_cancel_right _ _)⟩

/-- **A group algebra is free over the group algebra of a subgroup**, with a basis of the cosets. -/
theorem nonempty_linearEquiv (hφ : Function.Injective φ) :
    letI := (mapDomainRingHom R φ).toAlgebra
    Nonempty (((M ⧸ φ.range) →₀ MonoidAlgebra R K) ≃ₗ[MonoidAlgebra R K] MonoidAlgebra R M) := by
  let _ := (mapDomainRingHom R φ).toAlgebra
  have : IsScalarTower R (MonoidAlgebra R K) (MonoidAlgebra R M) :=
    .of_algebraMap_eq' (mapDomainAlgHom R R φ).comp_algebraMap.symm
  let F := Finsupp.linearCombination (MonoidAlgebra R K) fun t : M ⧸ φ.range ↦
    (single t.out 1 : MonoidAlgebra R M)
  let b := Finsupp.basis fun _ : M ⧸ φ.range ↦ basis K R
  let E := b.equiv (basis M R) (Equiv.ofBijective _ (bijective_mul_out hφ))
  have h : F.restrictScalars R = E := b.ext fun ⟨t, k⟩ ↦ by
    have hb : b ⟨t, k⟩ = Finsupp.single t (single k 1) := by simp [b]
    have h₁ : (mapDomain φ (single k 1) : MonoidAlgebra R M) * single t.out 1 =
        single (φ k * t.out) 1 := by simp
    have h₂ : E (b ⟨t, k⟩) = single (φ k * t.out) 1 :=
      (b.equiv_apply _ _ _).trans (basis_apply R _)
    exact ((congrArg F hb).trans ((Finsupp.linearCombination_single _ _ _).trans h₁)).trans h₂.symm
  exact ⟨LinearEquiv.ofBijective F
    ((congrArg (fun G ↦ Function.Bijective (G : _ →ₗ[R] _)) h).mpr E.bijective)⟩

/-- A group algebra is faithfully flat over the group algebra of a subgroup. -/
theorem faithfullyFlat_of_injective (hφ : Function.Injective φ) :
    (mapDomainRingHom R φ).FaithfullyFlat := by
  let _ := (mapDomainRingHom R φ).toAlgebra
  obtain ⟨e⟩ := nonempty_linearEquiv R hφ
  exact Module.FaithfullyFlat.of_linearEquiv _ _ e.symm

end ComplementaryLemmas.GroupAlgebra
