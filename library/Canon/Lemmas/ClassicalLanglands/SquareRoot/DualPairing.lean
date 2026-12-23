import Canon.ClassicalLanglands.Representation.Regular
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairingTensor

/-!
# The evaluation pairing of a representation with its contragredient

The evaluation of `V^∨` on `V` is invariant: with coefficients in the functions on the group, the
pairing of the two coacted vectors is the constant value of the functional.

## Main results

* `FDComod.pairTensor_dual`, `FDComod.bijective_dualEvalPairing`.
-/

noncomputable section

universe u v

open TensorProduct

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] (V : FDComod k H)

/-- The evaluation of the contragredient of a representation on it. -/
def dualEvalPairing : dual V →ₗ[k] V →ₗ[k] k :=
  (LinearMap.id : Module.Dual k V →ₗ[k] Module.Dual k V)

/-- The evaluation pairing is perfect. -/
theorem bijective_dualEvalPairing : Function.Bijective (dualEvalPairing V) :=
  Function.bijective_id

/-- The evaluation pairing is invariant. -/
theorem pairTensor_dual (φ : dual V) (v : V) :
    ClassicalLanglands.SquareRoot.pairTensor (dualEvalPairing V) H
        (TensorProduct.comm k (dual V) H ((dual V).coact φ))
        (TensorProduct.comm k V H (V.coact v)) =
      algebraMap k H (dualEvalPairing V φ v) := by
  classical
  let b := Module.finBasis k V
  let B : Module.Dual k V →ₗ[k] V →ₗ[k] k := LinearMap.id
  have h := b.dualBasis.ext
    (f₁ := ((ClassicalLanglands.SquareRoot.pairTensor B H).restrictScalars₁₂ k k).compl₁₂
      ((TensorProduct.comm k (Module.Dual k V) H).toLinearMap ∘ₗ dualCoact V)
      ((TensorProduct.comm k V H).toLinearMap ∘ₗ V.coact))
    (f₂ := (Algebra.linearMap k H).compRight k ∘ₗ B) fun i => b.ext fun j => ?_
  · exact LinearMap.congr_fun₂ h φ v
  · have hB : ∀ l m, B (b.coord l) (b m) = if l = m then (1 : k) else 0 := fun l m => by
      simp [B, Finsupp.single_apply, eq_comm]
    simp only [LinearMap.compl₁₂_apply, LinearMap.restrictScalars₁₂_apply_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.compRight_apply,
      Algebra.linearMap_apply, Module.Basis.coe_dualBasis, dualCoact_coord, coact_basis V b,
      map_sum, LinearMap.sum_apply, TensorProduct.comm_tmul,
      ClassicalLanglands.SquareRoot.pairTensor_tmul, hB]
    rw [Finset.sum_comm]
    simp only [apply_ite (algebraMap k H), map_one, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (isComatrix_coeff V b).sum_antipode_mul i j

end FDComod
