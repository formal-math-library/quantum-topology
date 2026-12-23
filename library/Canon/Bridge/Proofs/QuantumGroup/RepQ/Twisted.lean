/-
Modules with the scalars acting through an involutive automorphism.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Modules twisted by an involutive automorphism of the scalars

`QuantumGroup.Twisted σ M` is `M` with `c` acting as `σ c`; `QuantumGroup.toTwisted σ` is the
identity map, a semilinear equivalence.

## Main definitions

* `QuantumGroup.Twisted`, `QuantumGroup.toTwisted`, `QuantumGroup.twistEnd`
* `QuantumGroup.twistedTensorEquiv`: twisting commutes with tensor products.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

universe u

variable {k : Type*} [CommRing k] (σ : k →+* k)

/-- The module `M` with the scalar `c` acting as `σ c`. -/
def Twisted (_σ : k →+* k) (M : Type u) : Type u :=
  M

variable (M : Type u) [AddCommGroup M] [Module k M]

instance : AddCommGroup (Twisted σ M) :=
  inferInstanceAs (AddCommGroup M)

instance : Module k (Twisted σ M) :=
  Module.compHom M σ

variable [RingHomInvPair σ σ]

/-- The identity, as a semilinear equivalence to the twisted module. -/
def toTwisted : M ≃ₛₗ[σ] Twisted σ M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' c m := by
    show c • m = σ (σ c) • m
    rw [show σ (σ c) = c from RingHomInvPair.comp_apply_eq]
  left_inv _ := rfl
  right_inv _ := rfl

variable {M}

/-- The endomorphisms of the twisted module. -/
def twistEnd : Module.End k M ≃+* Module.End k (Twisted σ M) :=
  (toTwisted σ M).conjRingEquiv

@[simp]
theorem twistEnd_apply (f : Module.End k M) (m : M) :
    twistEnd σ f (toTwisted σ M m) = toTwisted σ M (f m) :=
  rfl

theorem twistEnd_smul (c : k) (f : Module.End k M) :
    twistEnd σ (c • f) = σ c • twistEnd σ f :=
  LinearMap.ext fun m => by
    obtain ⟨m, rfl⟩ := (toTwisted σ M).surjective m
    rw [twistEnd_apply, LinearMap.smul_apply, LinearMap.smul_apply, twistEnd_apply, map_smulₛₗ]

variable (M)

instance [Module.Finite k M] : Module.Finite k (Twisted σ M) :=
  haveI : RingHomSurjective σ := ⟨fun c => ⟨σ c, RingHomInvPair.comp_apply_eq⟩⟩
  Module.Finite.of_surjective (toTwisted σ M).toLinearMap (toTwisted σ M).surjective

instance [Module.Free k M] : Module.Free k (Twisted σ M) :=
  let b := Module.Free.chooseBasis k M
  Module.Free.of_basis <| Module.Basis.mk (v := fun i => toTwisted σ M (b i))
    (linearIndependent_iff'.2 fun s g hg i hi => by
      have h : ∑ j ∈ s, σ (g j) • b j = 0 := (toTwisted σ M).injective <| by
        simpa [map_sum, map_smulₛₗ, RingHomInvPair.comp_apply_eq] using hg
      have h' := linearIndependent_iff'.1 b.linearIndependent s _ h i hi
      simpa [RingHomInvPair.comp_apply_eq] using congrArg σ h')
    (fun m _ => by
      obtain ⟨m, rfl⟩ := (toTwisted σ M).surjective m
      rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply, map_finsuppSum]
      refine Submodule.sum_mem _ fun i _ => ?_
      show toTwisted σ M (b.repr m i • b i) ∈ _
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

variable (N : Type*) [AddCommGroup N] [Module k N]

/-- Twisting commutes with tensor products. -/
def twistedTensorEquiv : Twisted σ M ⊗[k] Twisted σ N ≃ₗ[k] Twisted σ (M ⊗[k] N) :=
  LinearEquiv.ofBijective
    (TensorProduct.lift <| LinearMap.mk₂ k
      (fun x y => toTwisted σ _ ((toTwisted σ M).symm x ⊗ₜ[k] (toTwisted σ N).symm y))
      (fun _ _ _ => by simp [TensorProduct.add_tmul])
      (fun c _ _ => by rw [map_smulₛₗ, ← TensorProduct.smul_tmul', map_smulₛₗ,
        RingHomInvPair.comp_apply_eq])
      (fun _ _ _ => by simp [TensorProduct.tmul_add])
      (fun c _ _ => by simp [map_smulₛₗ]))
    (Function.bijective_iff_has_inverse.2 ⟨
      fun t => TensorProduct.lift
        (LinearMap.mk₂'ₛₗ σ σ (fun m n => toTwisted σ M m ⊗ₜ[k] toTwisted σ N n)
          (fun _ _ _ => by simp [TensorProduct.add_tmul])
          (fun c _ _ => by simp [map_smulₛₗ, TensorProduct.smul_tmul'])
          (fun _ _ _ => by simp [TensorProduct.tmul_add])
          (fun c _ _ => by simp [map_smulₛₗ]))
        ((toTwisted σ _).symm t),
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [LinearMap.mk₂'ₛₗ]
        | add x y hx hy => simp only [map_add, hx, hy],
      fun t => by
        obtain ⟨t, rfl⟩ := (toTwisted σ (M ⊗[k] N)).surjective t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [LinearMap.mk₂'ₛₗ]
        | add x y hx hy => simp only [map_add, LinearEquiv.symm_apply_apply] at hx hy ⊢
                           simp only [hx, hy]⟩)

@[simp]
theorem twistedTensorEquiv_tmul (m : M) (n : N) :
    twistedTensorEquiv σ M N (toTwisted σ M m ⊗ₜ[k] toTwisted σ N n) =
      toTwisted σ (M ⊗[k] N) (m ⊗ₜ[k] n) := by
  simp [twistedTensorEquiv]

end QuantumGroup

end
