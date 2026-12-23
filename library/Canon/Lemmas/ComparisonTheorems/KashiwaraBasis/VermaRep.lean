/-
Verma modules of the quantum group of `sl₂`.
-/
import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Integrable
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Semilinear
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff

/-!
# Verma modules of the quantum group of `sl₂`

The quantum group of `sl₂` acts on the generic Verma module of `QuantumGroup.GenericVerma`, with the
basis `v_j`, `j ≥ 0`, by `K v_j = s q ^ (-2 j) v_j`, `E v_(j+1) = v_j` and `F v_j = c_j v_(j+1)`.

Over `ℚ(v)`, with `s = v⁻¹`, this is the Verma module of highest weight `-1`. It is the sum of its
weight spaces and `E` is locally nilpotent on it, but no power of `F` kills `v_0`.
-/

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo GenericVerma

section

variable {k : Type*} [Field k] (q s : kˣ)

/-- The action of the quantum group of `sl₂` on the generic Verma module. -/
def vermaRep : QuantumSlTwo q →ₐ[k] Module.End k (ℕ →₀ k) :=
  lift q opE (opF q s) (opK q s) ((opK q s)⁻¹ : (Module.End k (ℕ →₀ k))ˣ) (Units.mul_inv _)
    (Units.inv_mul _) ((opK_opE q s).trans (by simp)) ((opK_opF q s).trans (by simp))
    ((opE_opF q s).trans (by simp))

/-- `K v_j = s q ^ (-2 j) v_j`. -/
theorem vermaRep_K_single (j : ℕ) : vermaRep q s (K q) (Finsupp.single j 1) =
    ((s * q ^ (-2 * (j : ℤ)) : kˣ) : k) • Finsupp.single j 1 := by
  rw [vermaRep, lift_K]
  exact opDiag_single _ j

/-- The `n`-th power of `E` kills the vectors `v_j` with `j < n`. -/
theorem vermaRep_E_pow_single {n j : ℕ} (h : j < n) :
    (vermaRep q s (E q) ^ n) (Finsupp.single j 1) = 0 := by
  rw [vermaRep, lift_E]
  induction n generalizing j with
  | zero => exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    rcases j with _ | j
    · rw [opE_single_zero, map_zero]
    · rw [opE_single_succ, ih (Nat.lt_of_succ_lt_succ h)]

/-- On a vector of the Verma module some power of `E` is zero. -/
theorem exists_vermaRep_E_pow_apply : ∀ w : ℕ →₀ k, ∃ n : ℕ, (vermaRep q s (E q) ^ n) w = 0 := by
  refine exists_pow_apply_of_iSup_eq_top Finsupp.iSup_lsingle_range ?_
  rintro j _ ⟨c, rfl⟩
  refine ⟨j + 1, ?_⟩
  rw [Finsupp.lsingle_apply, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
    vermaRep_E_pow_single q s (Nat.lt_succ_self j), smul_zero]

/-- The involution of the quantum group of `sl₂` with `E ↦ F`, `F ↦ E` and `K ↦ K⁻¹`. -/
def chevalley : QuantumSlTwo q →ₐ[k] QuantumSlTwo q :=
  lift q (F q) (E q) (Kinv q) (K q) (Kinv_mul_K q) (K_mul_Kinv q)
    ((Kinv_mul_F_mul_K q).trans (by simp)) ((Kinv_mul_E_mul_K q).trans (by simp)) (by
      rw [← neg_sub (E q * F q), E_mul_F_sub_F_mul_E, ← smul_neg, neg_sub])

/-- The values of the involution at the generators. -/
theorem chevalley_generators :
    chevalley q (E q) = F q ∧ chevalley q (F q) = E q ∧ chevalley q (K q) = Kinv q :=
  ⟨lift_E .., lift_F .., lift_K ..⟩

end

/-- The Verma module of highest weight `-1` is the sum of its weight spaces. -/
theorem iSup_eigenspace_vermaRep :
    ⨆ m : ℤ, Module.End.eigenspace
      (vermaRep (genericParameter ℚ) (genericParameter ℚ)⁻¹ (K (genericParameter ℚ)))
      ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  induction w using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single j c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
    refine Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem (-1 + -2 * (j : ℤ))
      (Module.End.mem_eigenspace_iff.2 ((vermaRep_K_single _ _ j).trans ?_)))
    rw [← zpow_neg_one, ← zpow_add, Units.val_zpow_eq_zpow_val]
    rfl

/-- No power of `F` kills the vector `v_0` of the Verma module of highest weight `-1`. -/
theorem vermaRep_F_pow_ne_zero (n : ℕ) :
    (vermaRep (genericParameter ℚ) (genericParameter ℚ)⁻¹ (F (genericParameter ℚ)) ^ n)
      (Finsupp.single 0 1) ≠ 0 := by
  have hc (j : ℕ) : lowerCoeff (genericParameter ℚ) (genericParameter ℚ)⁻¹ j ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (qInt_ne_zero _ genericParameter_rat_zpow_eq_one (by omega)) ?_)
      (val_sub_val_inv_ne_zero _ genericParameter_rat_zpow_eq_one)
    rw [← Units.val_mul, ← Units.val_mul, sub_ne_zero, inv_inv, ← zpow_neg_one, ← zpow_add,
      ← zpow_one_add]
    intro h
    have h1 := genericParameter_rat_zpow_eq_one ((-1 + -(j : ℤ)) - (1 + j)) (by
      rw [zpow_sub, Units.ext h, mul_inv_cancel])
    omega
  suffices h : ∃ c : RatFunc ℚ, c ≠ 0 ∧
      (vermaRep (genericParameter ℚ) (genericParameter ℚ)⁻¹ (F (genericParameter ℚ)) ^ n)
        (Finsupp.single 0 1) = c • Finsupp.single n 1 by
    obtain ⟨c, hc, h⟩ := h
    rw [h]
    exact smul_ne_zero hc (Finsupp.single_ne_zero.2 one_ne_zero)
  rw [vermaRep, lift_F]
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc', h⟩ := ih
    refine ⟨c * lowerCoeff _ _ n, mul_ne_zero hc' (hc n), ?_⟩
    rw [pow_succ', Module.End.mul_apply, h, map_smul, opF_single, smul_smul]

end ComparisonTheorems.KashiwaraBasis
