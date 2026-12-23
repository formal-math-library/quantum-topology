import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Idempotents

/-!
# Almost elements

Let `𝔪` be an ideal of a commutative ring `V` with `𝔪² = 𝔪` and `𝔪` flat over `V`, the standing
situation of almost mathematics (`V` the integers of a perfectoid field and `𝔪` its maximal ideal).
The almost elements of a `V`-module `M` are the linear maps from `𝔪` to `M`.

A linear map whose kernel and cokernel are killed by `𝔪` induces a bijection on almost elements.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {V : Type*} [CommRing V] {𝔪 : Ideal V}

/-- The multiplication map from `𝔪 ⊗ 𝔪` to `𝔪`. -/
noncomputable def mulMap (𝔪 : Ideal V) : 𝔪 ⊗[V] 𝔪 →ₗ[V] 𝔪 :=
  TensorProduct.lift ((LinearMap.lsmul V 𝔪).comp 𝔪.subtype)

@[simp]
theorem mulMap_tmul (ε δ : 𝔪) : mulMap 𝔪 (ε ⊗ₜ δ) = (ε : V) • δ := rfl

/-- If `𝔪² = 𝔪`, every element of `𝔪` is a sum of products of two elements of `𝔪`. -/
theorem mulMap_surjective (h𝔪 : IsIdempotentElem 𝔪) : Function.Surjective (mulMap 𝔪) := by
  rintro ⟨ε, hε⟩
  have hε' := hε
  rw [← h𝔪.eq] at hε'
  induction hε' using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn => exact ⟨⟨m, hm⟩ ⊗ₜ ⟨n, hn⟩, rfl⟩
  | add x hx y hy hx' hy' =>
    obtain ⟨s, hs⟩ := hx' (h𝔪.eq ▸ hx)
    obtain ⟨t, ht⟩ := hy' (h𝔪.eq ▸ hy)
    exact ⟨s + t, by rw [map_add, hs, ht]; rfl⟩

/-- If `𝔪` is flat, the multiplication map from `𝔪 ⊗ 𝔪` to `𝔪` is injective. -/
theorem mulMap_injective [Module.Flat V 𝔪] : Function.Injective (mulMap 𝔪) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := 𝔪) 𝔪.subtype
    Subtype.val_injective
  have e : (mulMap 𝔪) = (TensorProduct.lid V 𝔪).toLinearMap ∘ₗ 𝔪.subtype.rTensor 𝔪 :=
    TensorProduct.ext' fun ε δ => rfl
  rw [e]
  exact (TensorProduct.lid V 𝔪).injective.comp h

/-- The isomorphism between `𝔪 ⊗ 𝔪` and `𝔪`. -/
noncomputable def mulEquiv [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪) : 𝔪 ⊗[V] 𝔪 ≃ₗ[V] 𝔪 :=
  LinearEquiv.ofBijective (mulMap 𝔪) ⟨mulMap_injective, mulMap_surjective h𝔪⟩

@[simp]
theorem mulEquiv_symm_smul [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪) (ε δ : 𝔪) :
    (mulEquiv h𝔪).symm ((ε : V) • δ) = ε ⊗ₜ δ :=
  (mulEquiv h𝔪).symm_apply_eq.2 rfl

/-- Two linear maps on `𝔪` that agree on products of two elements of `𝔪` are equal. -/
theorem hom_ext (h𝔪 : IsIdempotentElem 𝔪) {M : Type*} [AddCommGroup M] [Module V M]
    {g h : 𝔪 →ₗ[V] M} (H : ∀ ε δ : 𝔪, (ε : V) • g δ = (ε : V) • h δ) : g = h := by
  have : g ∘ₗ mulMap 𝔪 = h ∘ₗ mulMap 𝔪 := TensorProduct.ext' fun ε δ => by
    simp only [LinearMap.comp_apply, mulMap_tmul, map_smul, H]
  exact LinearMap.ext fun ε => by
    obtain ⟨t, rfl⟩ := mulMap_surjective h𝔪 ε
    exact LinearMap.congr_fun this t

/-- A bilinear map on `𝔪` comes from a unique linear map on `𝔪`: the almost elements of the module
of almost elements of `M` are the almost elements of `M`. -/
theorem exists_hom_of_bilinear [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪) {M : Type*}
    [AddCommGroup M] [Module V M] (b : 𝔪 →ₗ[V] 𝔪 →ₗ[V] M) :
    ∃ h : 𝔪 →ₗ[V] M, ∀ ε δ : 𝔪, (ε : V) • h δ = b ε δ :=
  ⟨TensorProduct.lift b ∘ₗ (mulEquiv h𝔪).symm.toLinearMap, fun ε δ => by
    rw [← map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, mulEquiv_symm_smul,
      TensorProduct.lift.tmul]⟩

variable {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

/-- A linear map whose kernel and cokernel are killed by `𝔪` induces a bijection on almost
elements: every almost element of the target lifts in one way. -/
theorem existsUnique_lift [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪) (f : M →ₗ[V] N)
    (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y)
    (g : 𝔪 →ₗ[V] N) : ∃! h : 𝔪 →ₗ[V] M, f ∘ₗ h = g := by
  have hrange : ∀ δ : 𝔪, g δ ∈ LinearMap.range f := fun δ => by
    obtain ⟨t, rfl⟩ := mulMap_surjective h𝔪 δ
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul ε δ =>
      rw [mulMap_tmul, map_smul]
      exact hcoker _ _ ε.2
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  let g' : 𝔪 →ₗ[V] M ⧸ LinearMap.ker f :=
    f.quotKerEquivRange.symm.toLinearMap ∘ₗ g.codRestrict (LinearMap.range f) hrange
  have hg' : ∀ (δ : 𝔪) (x : M), Submodule.Quotient.mk x = g' δ → f x = g δ := fun δ x hx => by
    have := congrArg f.quotKerEquivRange hx
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact congrArg Subtype.val this
  let Φ : 𝔪 →ₗ[V] M ⧸ LinearMap.ker f →ₗ[V] M :=
    { toFun := fun ε => (LinearMap.ker f).liftQ ((ε : V) • LinearMap.id) fun x hx =>
        LinearMap.mem_ker.2 (hker x hx ε ε.2)
      map_add' := fun ε δ => by
        ext x
        exact add_smul (ε : V) (δ : V) x
      map_smul' := fun c ε => by
        ext x
        exact mul_smul c (ε : V) x }
  have hΦ : ∀ (ε : 𝔪) (x : M), Φ ε (Submodule.Quotient.mk x) = (ε : V) • x := fun _ _ => rfl
  obtain ⟨h, hh⟩ := exists_hom_of_bilinear h𝔪 (Φ.compl₂ g')
  refine ⟨h, hom_ext h𝔪 fun ε δ => ?_, fun h' hh' => hom_ext h𝔪 fun ε δ => ?_⟩
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (g' δ)
    rw [LinearMap.comp_apply, ← map_smul, hh, LinearMap.compl₂_apply, ← hx, hΦ, map_smul,
      hg' δ x hx]
  · have hx : (Submodule.Quotient.mk (h' δ) : M ⧸ LinearMap.ker f) = g' δ := by
      refine f.quotKerEquivRange.injective (Subtype.ext ?_)
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun hh' δ
    rw [hh, LinearMap.compl₂_apply, ← hx, hΦ]

end ComplementaryLemmas.Almost
