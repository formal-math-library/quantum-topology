/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Invariant forms on modules over a Hopf algebra

Linchenko and Montgomery let a Hopf algebra `H` act on the dual of a module `V` through the
antipode, `(h • f) v = f (S h • v)`. A bilinear form on `V` is invariant exactly when it is a
homomorphism from `V` to this dual, so the non-degenerate invariant forms on a finite-dimensional
module are its isomorphisms with the dual.

## Main results

* `Checks.InvariantForm.isInvariantForm_iff_isRepHom`: the first statement.
* `Checks.InvariantForm.exists_nondegenerate_iff`: the second one.
-/

namespace Checks.InvariantForm

open Coalgebra Hopf HopfAlgebra

open scoped TensorProduct

section Ring

universe u

variable {R V : Type*} {A : Type u} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V]
  [Module R V] {ρ : A →ₐ[R] Module.End R V} {β : V →ₗ[R] V →ₗ[R] R}

/-- Invariance in the notation of Sweedler. -/
theorem isInvariantForm_iff_sum : IsInvariantForm ρ β ↔
    ∀ {ι : Type u} (s : Finset ι) (x y : ι → A) (h : A), ∑ i ∈ s, x i ⊗ₜ[R] y i = comul h →
      ∀ v w : V, ∑ i ∈ s, β (ρ (x i) v) (ρ (y i) w) = (counit h : R) * β v w := by
  have key {ι : Type u} (s : Finset ι) (x y : ι → A) (h : A)
      (hs : ∑ i ∈ s, x i ⊗ₜ[R] y i = comul h) (v w : V) :
      ∑ i ∈ s, β (ρ (x i) v) (ρ (y i) w) =
        TensorProduct.lift β (tensorRep ρ ρ h (v ⊗ₜ[R] w)) := by
    rw [tensorRep]
    simp [← hs, map_sum, LinearMap.sum_apply, Module.endTensorEndAlgHom_apply]
  exact ⟨fun hβ _ s x y h hs v w => (key s x y h hs v w).trans (hβ h v w),
    fun hβ h v w => (key _ _ _ h (ℛ R h).eq v w).symm.trans (hβ _ _ _ h (ℛ R h).eq v w)⟩

/-- **Invariant forms are the homomorphisms to the dual**, on which `h` acts through its
antipode. -/
theorem isInvariantForm_iff_isRepHom : IsInvariantForm ρ β ↔ IsRepHom ρ (dualRep ρ) β := by
  have hdual : IsRepHom ρ (dualRep ρ) β ↔
      ∀ (h : A) (v w : V), β (ρ h v) w = β v (ρ (antipode R h) w) :=
    forall_congr' fun h => by
      rw [LinearMap.ext_iff]
      exact forall_congr' fun v => LinearMap.ext_iff
  rw [hdual]
  constructor
  · intro hβ h v w
    have hsum (a : A) := isInvariantForm_iff_sum.1 hβ _ _ _ a (ℛ R a).eq
    let P : A →ₗ[R] V := LinearMap.applyₗ v ∘ₗ ρ.toLinearMap
    let Q : A ⊗[R] A →ₗ[R] V := (LinearMap.applyₗ w ∘ₗ ρ.toLinearMap) ∘ₗ
      LinearMap.mul' R A ∘ₗ (antipode R).lTensor A
    let r := ℛ R h
    have e := congrArg (TensorProduct.lift (β.compl₁₂ P Q))
      (sum_tmul_tmul_eq r (fun i => ℛ R (r.left i)) fun i => ℛ R (r.right i))
    simp only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, P, Q,
      LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, hsum, map_mul,
      Module.End.mul_apply] at e
    have e₁ := congrArg (fun a => β v (ρ (antipode R a) w)) (sum_counit_smul r)
    have e₂ := congrArg (fun a => β (ρ a v) w)
      (congrArg (TensorProduct.lift (LinearMap.lsmul R A).flip) (sum_tmul_counit_eq r))
    simp only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
      map_smul, LinearMap.sum_apply, LinearMap.smul_apply, one_smul, smul_eq_mul] at e₁ e₂
    rw [← e₁, ← e₂, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Module.End.mul_apply, ← map_mul, ← map_sum, ← LinearMap.sum_apply]
    rw [sum_mul_antipode_eq_smul]
    simp
  · intro hβ
    refine isInvariantForm_iff_sum.2 fun s x y h hs v w => ?_
    have e := sum_antipode_mul_eq_smul (R := R) (a := h) ⟨s, x, y, hs⟩
    simp only [hβ, ← map_sum, ← Module.End.mul_apply, ← map_mul, ← LinearMap.sum_apply]
    simp_all

end Ring

/-- **A finite-dimensional module has a non-degenerate invariant form exactly when it is isomorphic
to its dual.** -/
theorem exists_nondegenerate_iff {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : A →ₐ[k] Module.End k V) :
    (∃ β : LinearMap.BilinForm k V, β.Nondegenerate ∧ IsInvariantForm ρ β) ↔
      ∃ e : V ≃ₗ[k] Module.Dual k V, IsRepHom ρ (dualRep ρ) e := by
  constructor
  · rintro ⟨β, hβ, h⟩
    exact ⟨β.toDual hβ, isInvariantForm_iff_isRepHom.1 h⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ⟨LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 e.injective),
      fun v hv => (Module.forall_dual_apply_eq_zero_iff k v).1 fun f => ?_⟩,
      isInvariantForm_iff_isRepHom.2 he⟩
    obtain ⟨w, rfl⟩ := e.surjective f
    exact hv w

end Checks.InvariantForm
