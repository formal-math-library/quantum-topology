/-
The exchange of the factors of a tensor product with an invariant of the small quantum group.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.Hopf.Representation

/-!
# The exchange of factors is a morphism against invariants of the small quantum group

If all vectors of an object `V` of `Rep_q(G)` are invariant under the small quantum group, then
the exchange of factors `V ⊗ W → W ⊗ V` commutes with Lusztig's quantum group and preserves the
degree, for every object `W`: in the coproducts of `E_i^(n)` and `F_i^(n)` only the terms with
`ℓ ∣ s` act on `V`, on which `K_μ` is the identity, and `K_i^ℓ` is the identity on `W`.

* `ChainFactorization.isRepHom_comm`: the exchange commutes with the action.
* `ChainFactorization.comm_mem_homSubmodule`: the exchange is a morphism of `Rep_q(G)`.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {V : LusztigRep G ℂ q}

/-- The `orderOf q`-th powers of the `K_μ` act as the identity on every object. -/
theorem K_pow_orderOf_eq_one (W : LusztigRep G ℂ q) (μ : Λ →+ ℤ) (m : ℕ) (hm : orderOf q ∣ m) :
    W.ρ (RestrictedUq.K G.latticeDatum ℂ q μ ^ m) = 1 := by
  refine W.linearMap_ext fun x w hw => ?_
  obtain ⟨t, rfl⟩ := hm
  rw [Module.End.one_apply, W.K_pow_apply μ _ hw, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_mul, pow_orderOf_eq_one,
    one_pow, one_zpow, Units.val_one, one_smul]

/-- A power of `q_i^{± 1}` whose exponent is a multiple of the order of `q` is `1`. -/
theorem pow_eq_one_of_orderOf_dvd (i : I) {m : ℕ} (hm : orderOf q ∣ m) :
    ((q ^ G.cartan.d i : ℂˣ) : ℂ) ^ m = 1 ∧ (((q ^ G.cartan.d i)⁻¹ : ℂˣ) : ℂ) ^ m = 1 := by
  obtain ⟨t, rfl⟩ := hm
  have h : (q ^ G.cartan.d i) ^ (orderOf q * t) = 1 := by
    rw [← pow_mul, mul_left_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, h, inv_one, Units.val_one]
  exact ⟨rfl, rfl⟩

variable (hq : G.IsFrobeniusOrder q) (hV : V.smallInvariants = ⊤) (W : LusztigRep G ℂ q)
include hq hV

/-- The exchange of factors commutes with the action when the first factor is invariant under
the small quantum group. -/
theorem isRepHom_comm :
    Hopf.IsRepHom (LusztigRep.tensorObj V W).ρ (LusztigRep.tensorObj W V).ρ
      (TensorProduct.comm ℂ V.V W.V).toLinearMap := by
  classical
  have hk := killsSmall_of_smallInvariants hq hV
  have hK : ∀ μ (m : ℕ), V.ρ (RestrictedUq.K G.latticeDatum ℂ q μ ^ m) = 1 := fun μ m => by
    rw [map_pow, hk.map_K, one_pow]
  change Hopf.IsRepHom (RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ)
    (RestrictedUq.tensorRep G.isFiniteType W.ρ V.ρ) _
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ ℂ q) ?_
  rintro a ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩) <;>
    refine TensorProduct.ext' fun v w => ?_
  · simp only [RestrictedUq.tensorRep_E, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, map_sum, map_smul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul]
    conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [show n + 1 - 1 - s = n - s by omega, show n - (n - s) = s by omega]
    by_cases hd : orderOf q ∣ s
    · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hK,
        K_pow_orderOf_eq_one W _ s hd, (pow_eq_one_of_orderOf_dvd i (hd.mul_right _)).2,
        (pow_eq_one_of_orderOf_dvd i (hd.mul_left _)).2]
      simp
    · simp [map_mul, hk.map_E_of_not_dvd i hd]
  · simp only [RestrictedUq.tensorRep_F, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, map_sum, map_smul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul]
    conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [show n + 1 - 1 - s = n - s by omega, show n - (n - s) = s by omega]
    by_cases hd : orderOf q ∣ s
    · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hK,
        K_pow_orderOf_eq_one W _ s hd, (pow_eq_one_of_orderOf_dvd i (hd.mul_right _)).1,
        (pow_eq_one_of_orderOf_dvd i (hd.mul_left _)).1]
      simp
    · simp [map_mul, hk.map_F_of_not_dvd i hd]
  · simp [RestrictedUq.tensorRep_K]

/-- The exchange of factors is a morphism of `Rep_q(G)` when the first factor is invariant
under the small quantum group. -/
theorem comm_mem_homSubmodule :
    (TensorProduct.comm ℂ V.V W.V).toLinearMap ∈
      LusztigRep.homSubmodule (LusztigRep.tensorObj V W) (LusztigRep.tensorObj W V) :=
  ⟨isRepHom_comm hq hV W, fun _ _ ht => Submodule.comm_mem_tensorGrading ht⟩

end ChainFactorization

end
