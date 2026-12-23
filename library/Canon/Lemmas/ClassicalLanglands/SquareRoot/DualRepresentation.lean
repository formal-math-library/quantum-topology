import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairingTensor
import Canon.Lemmas.Comodule.Dual

/-!
# The dual representation as an invariant pairing

Over a Hopf algebra every finite-dimensional comodule has a comodule of the same dimension with
an invariant perfect pairing to it.
-/

noncomputable section

universe u

open TensorProduct

namespace ClassicalLanglands.SquareRoot

/-- Every representation has a dual with an invariant perfect pairing. -/
theorem exists_invariant_pairing {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] (V : FDComod.{u, u} k H) :
    ∃ (V' : FDComod.{u, u} k H) (B : V' →ₗ[k] V →ₗ[k] k), Function.Bijective B ∧
      ∀ v' v, pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
        (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v) := by
  classical
  let b := Module.finBasis k V
  have hc := FDComod.isComatrix_coeff V b
  let c' : Fin (Module.finrank k V) → Fin (Module.finrank k V) → H :=
    fun i j => HopfAlgebra.antipode k (FDComod.coeff V b j i)
  let V' := FDComod.ofMatrix c' hc.transpose_antipode
  let e : (Fin (Module.finrank k V) → k) ≃ₗ[k] Module.Dual k V :=
    (Pi.basisFun k _).equiv b.dualBasis (Equiv.refl _)
  refine ⟨V', e.toLinearMap, e.bijective, ?_⟩
  have he : ∀ i j, e (Pi.single i 1) (b j) = if i = j then (1 : k) else 0 := fun i j => by
    have h : e (Pi.single i 1) = b.dualBasis i := by
      rw [← Pi.basisFun_apply k (Fin _) i, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [h, Module.Basis.dualBasis_apply_self]
    exact if_congr eq_comm rfl rfl
  suffices h : ∀ i j, pairTensor (B := (e.toLinearMap : V' →ₗ[k] V →ₗ[k] k)) H
      (TensorProduct.comm k V' H (V'.coact (Pi.single i 1)))
      (TensorProduct.comm k V H (V.coact (b j))) =
        algebraMap k H (e (Pi.single i 1) (b j)) by
    intro v' v
    have := (Pi.basisFun k (Fin (Module.finrank k V))).ext
      (f₁ := ((pairTensor (B := (e.toLinearMap : V' →ₗ[k] V →ₗ[k] k)) H).restrictScalars₁₂ k k).compl₁₂
        ((TensorProduct.comm k V' H).toLinearMap ∘ₗ V'.coact)
        ((TensorProduct.comm k V H).toLinearMap ∘ₗ V.coact))
      (f₂ := (Algebra.linearMap k H).compRight k ∘ₗ e.toLinearMap)
      (fun i => b.ext fun j => by
        rw [Pi.basisFun_apply]
        exact h i j)
    exact LinearMap.congr_fun₂ this v' v
  intro i j
  rw [FDComod.ofMatrix_coact_single, FDComod.coact_basis V b, he]
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  simp only [pairTensor_tmul, LinearEquiv.coe_coe, he, apply_ite (algebraMap k H), map_one,
    map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hc.sum_antipode_mul i j

end ClassicalLanglands.SquareRoot
