import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Weight

/-!
# The chiral algebra of a lattice of rank one

The vectors whose momenta lie in the even lattice `√(2N) ℤ` form a chiral algebra of central
charge one. The sectors are irreducible representations of it.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable (N : ℕ)

theorem vacuum_mem_sector : vacuum ∈ sector N 0 := by
  have h := single_mem_sector N 0 1
  rwa [Int.cast_zero] at h

theorem conformal_mem_sector : conformal ∈ sector N 0 := by
  have h := single_mem_sector N 0 ((2⁻¹ : ℂ) • (X 0 * X 0))
  rwa [Int.cast_zero] at h

variable [NeZero N]

theorem ncoeff_stateField_vacuum (a : FockSum) {n : ℤ} (hn : 0 ≤ n) :
    ncoeff (stateField N a) n vacuum = 0 :=
  (stateField_mem_localFields N a).1 n hn

/-- The products of the conformal vector with itself. -/
theorem ncoeff_conformal_conformal {n : ℤ} (hn : 0 ≤ n) :
    ncoeff (stateField N conformal) n conformal =
      (2⁻¹ : ℂ) • Finsupp.single 0 (mode 0 (-1) (mode 0 (n - 2) 1) + mode 0 (n - 2) (X 0)) := by
  have h0 : Finsupp.single 0 (X 0) = currentMode (root N) (-1) vacuum := by
    rw [currentMode_vacuum, mode_neg_one_one]
  have h := congrArg (ncoeff (stateField N conformal) n) (conformal_eq N)
  rw [map_smul, ncoeff_conformal_currentMode, h0, ncoeff_conformal_currentMode,
    ncoeff_stateField_vacuum N conformal hn, map_zero, zero_sub, neg_smul, neg_neg, one_smul,
    neg_smul, sub_neg_eq_add, one_smul, show n + -1 - 1 = n - 2 by ring, currentMode_vacuum,
    currentMode_vacuum, currentMode_single, currentMode_single, Int.cast_zero, zero_div,
    mode_neg_one_one, ← Finsupp.single_add] at h
  exact h

/-- The weights of the vectors of the lattice are natural numbers. -/
theorem iSup_eigenspace_action :
    ⨆ k : ℕ, Module.End.eigenspace (ncoeff (action N 0 ⟨conformal, conformal_mem_sector N⟩) 1)
      (k : ℂ) = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun v => ?_
  have h : sector N 0 ≤ Submodule.map (sector N 0).subtype
      (⨆ k : ℕ, Module.End.eigenspace
        (ncoeff (action N 0 ⟨conformal, conformal_mem_sector N⟩) 1) (k : ℂ)) :=
    sector_le N fun j hj f => by
      induction f using MvPolynomial.induction_on' with
      | monomial t a =>
        have hm : Finsupp.single j (monomial t a) ∈ sector N 0 := hj ▸ single_mem_sector N j _
        obtain ⟨i, rfl⟩ := exists_eq_of_cast_eq_zero N hj
        refine Submodule.mem_map.2
          ⟨⟨_, hm⟩, Submodule.mem_iSup_of_mem (N * i.natAbs ^ 2 + level t) ?_, rfl⟩
        rw [Module.End.mem_eigenspace_iff]
        refine Subtype.ext ?_
        have h : Finsupp.single (2 * N * i) (monomial t a) =
            a • Finsupp.single (2 * N * i) (monomial t 1) := by
          rw [Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
        rw [coe_ncoeff_action, Submodule.coe_smul]
        dsimp only
        rw [h, map_smul, ncoeff_conformal_one_monomial, weight_two_mul, smul_comm, Rat.cast_natCast]
      | add p q hp hq =>
        rw [Finsupp.single_add]
        exact Submodule.add_mem _ hp hq
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (h v.2)
  rwa [← Subtype.ext hwv]

/-- The chiral algebra of the lattice `√(2N) ℤ`. -/
def latticeAlgebra : ChiralAlgebra (sector N 0) where
  vacuum := ⟨vacuum, vacuum_mem_sector N⟩
  field := action N 0
  conformalVector := ⟨conformal, conformal_mem_sector N⟩
  centralCharge := 1
  vacuum_ne_zero h := one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Subtype.val h))
  ncoeff_field_vacuum n := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [coe_ncoeff_action, stateField_vacuum, ncoeff_identity]
    split_ifs <;> rfl
  ncoeff_neg_one_vacuum a := by
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_stateField_neg_one_vacuum]
  ncoeff_vacuum_of_nonneg a n hn := by
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_stateField_vacuum N _ hn, Submodule.coe_zero]
  borcherds := borcherdsIdentity_action N 0
  ncoeff_one_conformalVector := by
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_conformal_conformal N zero_le_one]
    have h := mode_neg 0 0 (X 0)
    rw [Nat.cast_zero, neg_zero, zero_sub] at h
    rw [show (1 : ℤ) - 2 = -1 by norm_num, mode_neg_one_one, h, ← two_smul ℂ (X 0 * X 0),
      Finsupp.smul_single, smul_comm, ← Finsupp.smul_single]
    rfl
  ncoeff_two_conformalVector := by
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_conformal_conformal N zero_le_two, sub_self, mode_zero, mode_zero,
      zero_smul, zero_smul, map_zero, add_zero, Finsupp.single_zero, smul_zero, Submodule.coe_zero]
  ncoeff_three_conformalVector := by
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_conformal_conformal N (by norm_num),
      mode_one_of_nonneg (by norm_num), map_zero, zero_add,
      show (3 : ℤ) - 2 = (0 : ℕ) + 1 by norm_num, mode_pos, pderiv_X_self, Nat.cast_zero, zero_add,
      one_smul, one_div]
    rfl
  ncoeff_conformalVector_of_four_le j hj := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 4 := ⟨(j - 4).toNat, by omega⟩
    refine Subtype.ext ?_
    rw [coe_ncoeff_action, ncoeff_conformal_conformal N (by omega),
      mode_one_of_nonneg (by omega), map_zero, zero_add,
      show (k : ℤ) + 4 - 2 = (k + 1 : ℕ) + 1 by push_cast; ring, mode_pos,
      pderiv_X_of_ne (by omega), smul_zero, Finsupp.single_zero, smul_zero, Submodule.coe_zero]
  translation a n := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [coe_ncoeff_action, coe_ncoeff_action, ncoeff_conformal_zero,
      ncoeff_stateField_translationSum, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul, coe_ncoeff_action, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg]
  iSup_eigenspace := iSup_eigenspace_action N

end ComplementaryLemmas.LatticeBoson
