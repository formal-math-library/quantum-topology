import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Extending the scalars of a ring from the integers

For a commutative ring `S` and a commutative ring `K`, a `K`-linear map on `K ⊗[ℤ] S` is
determined by its values on the tensors `1 ⊗ a`, and it is multiplicative as soon as it is
multiplicative on them.  If `S` is a subring of a `K`-algebra `A`, for a field `K` of
characteristic zero, and `S` is the set of the combinations with integer coefficients of a basis
of `A`, then `K ⊗[ℤ] S` is `A`.

## Main results

* `TensorProduct.linearMap_ext_one_tmul`: two `K`-linear maps on `K ⊗[ℤ] S` which agree on the
  tensors `1 ⊗ a` are equal.
* `TensorProduct.map_mul_of_map_one_tmul_mul`: a `K`-linear map on `K ⊗[ℤ] S` which carries the
  products of the tensors `1 ⊗ a` to products carries all products to products.
* `Subring.exists_linearEquiv_tensor`: the linear isomorphism `z ⊗ a ↦ z • a` from `K ⊗[ℤ] S`
  onto `A`, for a subring `S` spanned over the integers by a basis of `A`.
-/

open scoped TensorProduct

noncomputable section

namespace TensorProduct

variable {K : Type*} [CommRing K] {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
  [Module K M]

/-- Two `K`-linear maps on `K ⊗[ℤ] S` which agree on the tensors `1 ⊗ a` are equal. -/
theorem linearMap_ext_one_tmul {f g : K ⊗[ℤ] S →ₗ[K] M}
    (h : ∀ a : S, f (1 ⊗ₜ a) = g (1 ⊗ₜ a)) : f = g := by
  refine TensorProduct.AlgebraTensorModule.ext fun z a => ?_
  have hz : z ⊗ₜ[ℤ] a = z • ((1 : K) ⊗ₜ[ℤ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz, map_smul, map_smul, h]

/-- A `K`-linear map `φ` from `K ⊗[ℤ] S` to a module with a bilinear product `m` which carries
the products of the tensors `1 ⊗ a` to products carries all products to products. -/
theorem map_mul_of_map_one_tmul_mul (m : M ⊗[K] M →ₗ[K] M) (φ : K ⊗[ℤ] S →ₗ[K] M)
    (h : ∀ a b : S, φ (1 ⊗ₜ (a * b)) = m (φ (1 ⊗ₜ a) ⊗ₜ φ (1 ⊗ₜ b))) (s t : K ⊗[ℤ] S) :
    φ (s * t) = m (φ s ⊗ₜ φ t) := by
  have hz : ∀ (z : K) (a : S), z ⊗ₜ[ℤ] a = z • ((1 : K) ⊗ₜ[ℤ] a) := fun z a => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, TensorProduct.zero_tmul, map_zero]
  | add s₁ s₂ h₁ h₂ => rw [add_mul, map_add, map_add, TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul z a =>
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, TensorProduct.tmul_zero, map_zero]
    | add t₁ t₂ h₁ h₂ => rw [mul_add, map_add, map_add, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul w b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hz (z * w), hz z a, hz w b, map_smul, map_smul,
        map_smul, h, TensorProduct.smul_tmul_smul, map_smul]

end TensorProduct

namespace Subring

/-- A subring `S` of an algebra `A` over a field `K` of characteristic zero which is the set of
the combinations with integer coefficients of a basis of `A` over `K` gives `A` back when its
scalars are extended to `K`: the map `z ⊗ a ↦ z • a` is a linear isomorphism from `K ⊗[ℤ] S`
onto `A`. -/
theorem exists_linearEquiv_tensor {K : Type*} [Field K] [CharZero K] {A : Type*} [CommRing A]
    [Algebra K A] (S : Subring A) {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → A)
    (hli : LinearIndependent K v) (hcard : Fintype.card ι = Module.finrank K A)
    (hv : ∀ i, v i ∈ S) (hS : ∀ a ∈ S, ∃ c : ι → ℤ, ∑ i, c i • v i = a) :
    ∃ e : K ⊗[ℤ] S ≃ₗ[K] A, ∀ (z : K) (a : S), e (z ⊗ₜ a) = z • (a : A) := by
  let b : Module.Basis ι K A := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ∀ i, b i = v i := fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let w : ι → S := fun i => ⟨v i, hv i⟩
  have hwli : LinearIndependent ℤ w := by
    have h1 : LinearIndependent ℤ v :=
      hli.restrict_scalars (R := ℤ) fun a b h => by simpa using h
    exact LinearIndependent.of_comp S.subtype.toAddMonoidHom.toIntLinearMap h1
  have hwsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    rintro ⟨a, ha⟩ -
    obtain ⟨c, rfl⟩ := hS a ha
    have h : (⟨∑ i, c i • v i, ha⟩ : S) = ∑ i, c i • w i := by
      apply Subtype.ext
      simp [w]
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bS : Module.Basis ι ℤ S := Module.Basis.mk hwli hwsp
  let bK : Module.Basis ι K (K ⊗[ℤ] S) := Algebra.TensorProduct.basis K bS
  let e : K ⊗[ℤ] S ≃ₗ[K] A := bK.equiv b (Equiv.refl ι)
  refine ⟨e, fun z a => ?_⟩
  have he : e.toLinearMap =
      LinearMap.liftBaseChange K S.subtype.toAddMonoidHom.toIntLinearMap := by
    refine bK.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb,
      Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul,
      Module.Basis.mk_apply]
    rfl
  have h := LinearMap.congr_fun he (z ⊗ₜ a)
  rw [LinearMap.liftBaseChange_tmul] at h
  exact h

end Subring
