import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of rings of functions

An element of the tensor product over `ℤ` of two rings of `ℚ`-valued functions is determined by its
values at pairs of points.
-/

open TensorProduct

namespace ComplementaryLemmas.FunctionTensor

variable {S T : Type*} (A : Subring (S → ℚ)) (B : Subring (T → ℚ))

/-- The value of an element of the tensor product at a pair of points. -/
noncomputable def evalPair (s : S) (t : T) : A ⊗[ℤ] B →+* ℚ :=
  (Algebra.TensorProduct.productMap ((Pi.evalRingHom _ s).comp A.subtype).toIntAlgHom
    ((Pi.evalRingHom _ t).comp B.subtype).toIntAlgHom).toRingHom

variable {A B}

theorem evalPair_tmul (s : S) (t : T) (a : A) (b : B) :
    evalPair A B s t (a ⊗ₜ b) = a.1 s * b.1 t :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- An element of the tensor product whose values are all zero is zero. -/
theorem eq_zero_of_evalPair {z : A ⊗[ℤ] B} (h : ∀ s t, evalPair A B s t z = 0) : z = 0 := by
  obtain ⟨B', hB', hz⟩ := exists_finite_submodule_right_of_setFinite {z} (Set.finite_singleton z)
  obtain ⟨x, rfl⟩ := hz rfl
  let ι : B' →ₗ[ℤ] T → ℚ := B.subtype.toAddMonoidHom.toIntLinearMap ∘ₗ B'.subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have : Module.IsTorsionFree ℤ B' := hι.moduleIsTorsionFree ι (map_smul ι)
  let β := Module.Free.chooseBasis ℤ B'
  obtain ⟨a, ha⟩ := eq_repr_basis_right β x
  have hβ : LinearIndependent ℚ (ι ∘ β) := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (β.linearIndependent.map' ι (LinearMap.ker_eq_bot.2 hι))
  have h0 : a = 0 := by
    ext i s
    refine DFunLike.congr_fun (f := a.mapRange (fun f : A ↦ f.1 s) rfl) (g := 0)
      (linearIndependent_iff.1 hβ _ (funext fun t ↦ ?_)) i
    refine Eq.trans ?_ (h s t)
    rw [← ha, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
      (h := fun i (c : ℚ) ↦ c • (ι ∘ β) i) fun i ↦ zero_smul ℚ _]
    simp only [Finsupp.sum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (evalPair_tmul s t (a i) (β i : B)).symm
  rw [← ha, h0, Finsupp.sum_zero_index, map_zero]

end ComplementaryLemmas.FunctionTensor
