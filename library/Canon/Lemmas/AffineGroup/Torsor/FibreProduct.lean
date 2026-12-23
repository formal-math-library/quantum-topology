/-
Functions on an affine torsor over a fibre product of rings.
-/
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Torsors over fibre products of rings

Functions on two restrictions of an affine torsor that agree over the overlap come from a function
on the torsor, if this is so for the base.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.exists_tensorEquiv`: the functions on a restriction.
* `HopfAlgebra.AffineTorsor.exists_apply_eq_and`: the functions on two restrictions.
-/

open TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- The functions on the source of a map of torsors, with scalars of the new base, are those on the
target. -/
theorem Hom.exists_tensorEquiv {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (f : Hom ψ T T') :
    let _ : Algebra B B' := ψ.toAlgebra
    ∃ e : B' ⊗[B] T.A ≃+ T'.A, ∀ b a, e (b ⊗ₜ a) = algebraMap B' T'.A b * f.toAlgHom a := by
  intro _
  obtain ⟨e, hbij, he⟩ := f.exists_hom_baseChange
  have : IsScalarTower k B B' := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let e₀ : B' ⊗[B] T.A →ₐ[k] T'.A := e.toAlgHom
  refine ⟨AddEquiv.ofBijective e₀.toRingHom.toAddMonoidHom hbij, fun b a ↦ ?_⟩
  have h1 : e₀ (1 ⊗ₜ a) = f.toAlgHom a := DFunLike.congr_fun he a
  have h2 : e₀ (b ⊗ₜ 1) = algebraMap B' T'.A b := by
    have hb : algebraMap B' (B' ⊗[B] T.A) b = b ⊗ₜ[B] 1 := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    exact (congrArg e₀ hb.symm).trans (e.map_algebraMap b)
  show e₀ (b ⊗ₜ a) = _
  rw [← h1, ← h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **Functions on a torsor over a fibre product of rings.** -/
theorem exists_apply_eq_and {B₁ B₂ B₃ : Type u} [CommRing B₁]
    [Algebra k B₁] [CommRing B₂] [Algebra k B₂] [CommRing B₃] [Algebra k B₃] {φ₁ : B →ₐ[k] B₁}
    {φ₂ : B →ₐ[k] B₂} {ψ₁ : B₁ →ₐ[k] B₃} {ψ₂ : B₂ →ₐ[k] B₃}
    (hψ : ∀ b, ψ₁ (φ₁ b) = ψ₂ (φ₂ b))
    (hB : ∀ x y, ψ₁ x = ψ₂ y → ∃ b, φ₁ b = x ∧ φ₂ b = y) {P : AffineTorsor k H B}
    {P₁ : AffineTorsor k H B₁} {P₂ : AffineTorsor k H B₂} {P₃ : AffineTorsor k H B₃}
    (f₁ : Hom φ₁ P P₁) (f₂ : Hom φ₂ P P₂) (g₁ : Hom ψ₁ P₁ P₃) (g₂ : Hom ψ₂ P₂ P₃)
    (h : ∀ a, g₁.toAlgHom (f₁.toAlgHom a) = g₂.toAlgHom (f₂.toAlgHom a)) {x y}
    (hxy : g₁.toAlgHom x = g₂.toAlgHom y) : ∃ a, f₁.toAlgHom a = x ∧ f₂.toAlgHom a = y := by
  let _ : Algebra B B₁ := φ₁.toAlgebra
  let _ : Algebra B B₂ := φ₂.toAlgebra
  let _ : Algebra B B₃ := (ψ₁.comp φ₁).toAlgebra
  obtain ⟨e₁, he₁⟩ := f₁.exists_tensorEquiv
  obtain ⟨e₂, he₂⟩ := f₂.exists_tensorEquiv
  obtain ⟨e₃, he₃⟩ := (g₁.comp f₁ (χ := ψ₁.comp φ₁) fun _ ↦ rfl).exists_tensorEquiv
  let Φ : B →ₗ[B] B₁ × B₂ := (Algebra.linearMap B B₁).prod (Algebra.linearMap B B₂)
  let p₁ : B₁ →ₗ[B] B₃ :=
    { toFun := ψ₁, map_add' := map_add ψ₁, map_smul' := fun b x ↦ map_mul ψ₁ (φ₁ b) x }
  let p₂ : B₂ →ₗ[B] B₃ :=
    { toFun := ψ₂, map_add' := map_add ψ₂, map_smul' := fun b x ↦
        (map_mul ψ₂ (φ₂ b) x).trans (congrArg (· * ψ₂ x) (hψ b).symm) }
  have hex : Function.Exact Φ (p₁.coprod (-p₂)) := fun z ↦ by
    constructor
    · intro hz
      obtain ⟨b, hb₁, hb₂⟩ := hB z.1 z.2 (sub_eq_zero.1 ((sub_eq_add_neg _ _).trans hz))
      exact ⟨b, Prod.ext hb₁ hb₂⟩
    · rintro ⟨b, rfl⟩
      exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.2 (hψ b))
  have := P.isTorsor.faithfullyFlat
  have h₁ (u : B₁ ⊗[B] P.A) : e₃ (p₁.rTensor P.A u) = g₁.toAlgHom (e₁ u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b a =>
      rw [LinearMap.rTensor_tmul, he₃, he₁, map_mul, g₁.map_algebraMap]
      rfl
  have h₂ (u : B₂ ⊗[B] P.A) : e₃ (p₂.rTensor P.A u) = g₂.toAlgHom (e₂ u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b a =>
      rw [LinearMap.rTensor_tmul, he₃, he₂, map_mul, g₂.map_algebraMap, ← h]
      rfl
  let z := (LinearMap.inl B B₁ B₂).rTensor P.A (e₁.symm x) +
    (LinearMap.inr B B₁ B₂).rTensor P.A (e₂.symm y)
  have hz : (p₁.coprod (-p₂)).rTensor P.A z = 0 := by
    refine e₃.injective ?_
    rw [map_add, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
      LinearMap.coprod_inl, LinearMap.coprod_inr, LinearMap.rTensor_neg, LinearMap.neg_apply,
      map_add, map_neg, h₁, h₂, e₁.apply_symm_apply, e₂.apply_symm_apply, hxy, add_neg_cancel,
      map_zero]
  obtain ⟨w, hw⟩ := (Module.Flat.rTensor_exact P.A hex z).1 hz
  obtain ⟨a, rfl⟩ := (TensorProduct.lid B P.A).symm.surjective w
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul] at hw
  refine ⟨a, ?_, ?_⟩
  · have h3 := congrArg (fun z ↦ e₁ ((LinearMap.fst B B₁ B₂).rTensor P.A z)) hw
    simp only [z, map_add, ← LinearMap.rTensor_comp_apply, LinearMap.fst_comp_inl,
      LinearMap.fst_comp_inr, LinearMap.rTensor_id_apply, LinearMap.rTensor_zero,
      LinearMap.zero_apply, add_zero, e₁.apply_symm_apply, LinearMap.rTensor_tmul,
      he₁] at h3
    simpa [Φ] using h3
  · have h3 := congrArg (fun z ↦ e₂ ((LinearMap.snd B B₁ B₂).rTensor P.A z)) hw
    simp only [z, map_add, ← LinearMap.rTensor_comp_apply, LinearMap.snd_comp_inl,
      LinearMap.snd_comp_inr, LinearMap.rTensor_id_apply, LinearMap.rTensor_zero,
      LinearMap.zero_apply, zero_add, e₂.apply_symm_apply, LinearMap.rTensor_tmul,
      he₂] at h3
    simpa [Φ] using h3

end HopfAlgebra.AffineTorsor
