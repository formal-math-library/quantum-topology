import Canon.Lemmas.GroupTheory.LeadingLieNatural

/-!
# Contracting generators tensor Lie polynomials with functionals

A functional on the free module `H` on `X` contracts an element of `H ⊗ L(H)` to a Lie
polynomial. The contractions with the coordinate functionals determine the element, and
contraction commutes with a linear change of generators.

## Main results

* `FreeLieAlgebra.eq_of_forall_contract_lapply_eq`: the coordinates determine the element.
* `FreeLieAlgebra.sum_single_tmul_mem_range`, `FreeLieAlgebra.contract_sum`: elements with
  prescribed contractions.
* `FreeLieAlgebra.contract_tensorMap`: naturality.
-/

noncomputable section

open scoped TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- The contraction of the first factor with a functional. -/
abbrev contract (χ : (X →₀ R) →ₗ[R] R) (t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) :
    FreeLieAlgebra R X :=
  TensorProduct.lid R (FreeLieAlgebra R X) (LinearMap.rTensor (FreeLieAlgebra R X) χ t)

/-- The contraction of a pure tensor. -/
theorem contract_tmul (χ : (X →₀ R) →ₗ[R] R) (a : X →₀ R) (y : FreeLieAlgebra R X) :
    contract χ (a ⊗ₜ y) = χ a • y := by
  simp [contract]

/-- The contraction of a sum of pure tensors at the generators. -/
theorem contract_sum {ι : Type*} (χ : (X →₀ R) →ₗ[R] R) (s : Finset ι) (x : ι → X)
    (y : ι → FreeLieAlgebra R X) :
    contract χ (∑ i ∈ s, Finsupp.single (x i) (1 : R) ⊗ₜ[R] y i) =
      ∑ i ∈ s, χ (Finsupp.single (x i) 1) • y i := by
  simp [contract]

/-- A sum of pure tensors at the generators with entries in a submodule comes from that
submodule. -/
theorem sum_single_tmul_mem_range {ι : Type*} (M : Submodule R (FreeLieAlgebra R X))
    (s : Finset ι) (x : ι → X) (y : ι → FreeLieAlgebra R X) (hy : ∀ i ∈ s, y i ∈ M) :
    ∑ i ∈ s, Finsupp.single (x i) (1 : R) ⊗ₜ[R] y i ∈
      LinearMap.range (LinearMap.lTensor (X →₀ R) M.subtype) :=
  Submodule.sum_mem _ fun i hi => ⟨Finsupp.single (x i) (1 : R) ⊗ₜ ⟨y i, hy i hi⟩, rfl⟩

/-- The coordinates determine an element of `H ⊗ L(H)`. -/
theorem eq_of_forall_contract_lapply_eq {t t' : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (h : ∀ x, contract (Finsupp.lapply x) t = contract (Finsupp.lapply x) t') : t = t' := by
  classical
  apply (TensorProduct.finsuppScalarLeft R (FreeLieAlgebra R X) X).injective
  ext x
  rw [TensorProduct.finsuppScalarLeft_apply, TensorProduct.finsuppScalarLeft_apply]
  exact h x

/-- Contraction commutes with a linear change of generators. -/
theorem contract_tensorMap (f : (X →₀ R) →ₗ[R] (Y →₀ R)) (χ : (Y →₀ R) →ₗ[R] R)
    (t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) :
    contract χ (TensorProduct.map f
        (linearLift f : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R Y) t) =
      linearLift f (contract (χ.comp f) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [contract]
  | tmul a y => simp [contract]
  | add u v hu hv => simp only [contract, map_add] at hu hv ⊢; rw [hu, hv]

/-- A change of generators maps what comes from a homogeneous part to the same. -/
theorem tensorMap_mem_range (f : (X →₀ R) →ₗ[R] (Y →₀ R)) {n : ℕ}
    {t : (X →₀ R) ⊗[R] FreeLieAlgebra R X}
    (ht : t ∈ LinearMap.range (LinearMap.lTensor (X →₀ R) (gradedPart R X n).subtype)) :
    TensorProduct.map f (linearLift f : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R Y) t ∈
      LinearMap.range (LinearMap.lTensor (Y →₀ R) (gradedPart R Y n).subtype) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a y => exact ⟨f a ⊗ₜ ⟨_, linearLift_mem_gradedPart f y.2⟩, rfl⟩
  | add u v hu hv =>
    rw [map_add, map_add]
    exact add_mem hu hv

end FreeLieAlgebra

end
