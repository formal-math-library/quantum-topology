import Canon.LinearAlgebra.TensorPowerSite
import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces

/-!
# Operators on two neighbouring factors

The operator `TensorPower.adjacentOperator` is `Canon.pairMap` at two neighbouring places.
-/

open scoped TensorProduct

namespace Bridge.TensorPower

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]

section Places

variable {ι : Type*} [DecidableEq ι]

/-- The splitting off of two factors, on pure tensors. -/
theorem pairSplit_tprod {i j : ι} (h : i ≠ j) (f : ι → W) :
    PiTensorProduct.pairSplit k W i j h (PiTensorProduct.tprod k f) =
      (f i ⊗ₜ[k] f j) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun a : {a : ι // a ≠ i ∧ a ≠ j} => f a) := by
  unfold PiTensorProduct.pairSplit
  simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply, Equiv.symm_symm]
  rfl

/-- Putting two factors back is the insertion of the pair. -/
theorem pairSplit_insertPair {i j : ι} (h : i ≠ j) (v : ι → W) (z : W ⊗[k] W) :
    PiTensorProduct.pairSplit k W i j h (Canon.insertPair h v z) =
      z ⊗ₜ[k] PiTensorProduct.tprod k (fun a : {a : ι // a ≠ i ∧ a ≠ j} => v a) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
  | tmul x y =>
    rw [Canon.insertPair_tmul, pairSplit_tprod]
    congr 1
    · simp [Function.update_of_ne h]
    · congr 1
      funext a
      simp [Function.update_of_ne a.2.1, Function.update_of_ne a.2.2]

end Places

/-- An operator on the neighbouring factors `i`, `i + 1` is the operator on these two places. -/
theorem adjacentOperator_eq_pairMap {n : ℕ} (i : Fin (n - 1)) (X : Module.End k (W ⊗[k] W))
    {p p' : Fin n} (h : p ≠ p') (hp : (p : ℕ) = i) (hp' : (p' : ℕ) = i + 1) :
    _root_.TensorPower.adjacentOperator k W n i X = Canon.pairMap X h := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := p'
  obtain rfl : a = i.val := hp
  obtain rfl : b = i.val + 1 := hp'
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Canon.pairMap_tprod]
  simp only [_root_.TensorPower.adjacentOperator, LinearEquiv.conj_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm, pairSplit_tprod,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [LinearEquiv.symm_apply_eq, pairSplit_insertPair]

end Bridge.TensorPower
