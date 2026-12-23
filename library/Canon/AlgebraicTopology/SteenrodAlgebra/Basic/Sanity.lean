import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.NormNum

open SteenrodAlgebra FreeAlgebra TensorProduct

namespace SteenrodAlgebra.Sanity

/-- The images of the generators in the dual numbers `𝔽_p[ε]`. -/
noncomputable def bqGen (p : ℕ) : Generator → DualNumber (ZMod p)
  | .bockstein => DualNumber.eps
  | .power 0 => 1
  | .power 1 => if p = 2 then DualNumber.eps else 0
  | .power (_ + 2) => 0

theorem bqGen_zero (p : ℕ) : bqGen p (.power 0) = 1 := rfl

theorem bqGen_one (p : ℕ) : bqGen p (.power 1) = if p = 2 then DualNumber.eps else 0 := rfl

theorem bqGen_bockstein (p : ℕ) : bqGen p .bockstein = DualNumber.eps := rfl

theorem bqGen_big {p m : ℕ} (hm : 2 ≤ m) : bqGen p (.power m) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rfl

theorem bqGen_mul {p m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bqGen p (.power m) * bqGen p (.power n) = 0 := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : m = 1 := by omega
      obtain rfl : n = 1 := by omega
      rw [bqGen_one]
      split_ifs <;> simp [DualNumber.eps_mul_eps]
    · rw [bqGen_big hn2, mul_zero]
  · rw [bqGen_big hm2, zero_mul]

theorem bqGen_odd {p : ℕ} (hp : p ≠ 2) (m : ℕ) :
    bqGen p (.power m) = if m = 0 then 1 else 0 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [bqGen_zero]
    · simp [bqGen_one, hp]
  · rw [bqGen_big h, if_neg (by omega)]

/-- The algebra map `bq p : A → 𝔽_p[ε]` induced by `bqGen`. -/
noncomputable def bq (p : ℕ) [Fact p.Prime] : SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p) :=
  RingQuot.liftAlgHom (ZMod p) ⟨FreeAlgebra.lift (ZMod p) (bqGen p), fun x y h => by
    cases h with
    | power_zero => simp [bqGen_zero]
    | bockstein_two hp => simp [bqGen_one, bqGen_bockstein, hp]
    | adem_two a b _ ha hab =>
      simp only [map_mul, map_sum, map_smul, lift_ι_apply]
      rw [bqGen_mul ha (by omega), eq_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [bqGen_big (m := a + b - 0) (by omega), zero_mul, smul_zero]
      · rw [bqGen_mul (m := a + b - j) (by omega) hj0, smul_zero]
    | bockstein_sq _ => simp [bqGen_bockstein, DualNumber.eps_mul_eps]
    | adem_odd a b hp ha _ =>
      simp only [map_mul, map_sum, map_smul, lift_ι_apply, bqGen_odd hp]
      rw [if_neg ha.ne', zero_mul, eq_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs <;> first | omega | simp
    | adem_odd_bockstein a b hp ha _ =>
      simp only [map_mul, map_add, map_sum, map_smul, lift_ι_apply, bqGen_odd hp]
      rw [if_neg ha.ne', zero_mul, zero_mul, eq_comm]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
        (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero 0)
      all_goals split_ifs <;> first | omega | simp⟩

theorem bq_power (p : ℕ) [Fact p.Prime] (i : ℕ) : bq p (power p i) = bqGen p (.power i) := by
  simp [bq, power]

theorem bq_bockstein (p : ℕ) [Fact p.Prime] : bq p (bockstein p) = DualNumber.eps := by
  simp [bq, bockstein, bqGen_bockstein]

@[simp] theorem mk_power_zero (p : ℕ) [Fact p.Prime] :
    RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) (.power 0)) = 1 := by
  rw [RingQuot.mkAlgHom_rel (ZMod p) AdemRel.power_zero, map_one]

/-- `Sq⁰` is the unit of `A`. -/
theorem power_two_zero : power 2 0 = 1 := by
  rw [power, RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one]

/-- Adem relation `Sq¹Sq¹ = 0` (`a = b = 1`: the coefficient is `C(0, 1) = 0`). -/
theorem power_two_one_mul_self : power 2 1 * power 2 1 = 0 := by
  rw [power, ← map_mul,
    RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two 1 1 rfl one_pos (by norm_num))]
  simp

/-- Non-degeneracy: `Sq¹ ≠ 0` in `A`. -/
theorem power_two_one_ne_zero : power 2 1 ≠ 0 := by
  intro h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (bq 2 x)) h
  simp [bq_power, bqGen_one] at h'

/-- `A` acts on `H^*(pt; 𝔽₂) = 𝔽₂` (degree `0`) with `Sq⁰ = 1` and `Sqⁱ = 0`, `i > 0`. -/
theorem exists_trivial_action : ∃ φ : SteenrodAlgebra 2 →ₐ[ZMod 2] ZMod 2,
    ∀ i, φ (power 2 i) = if i = 0 then 1 else 0 := by
  refine ⟨(TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).comp (bq 2), fun i => ?_⟩
  rw [AlgHom.comp_apply, bq_power]
  rcases i with _ | _ | i
  · simp [bqGen_zero]
  · simp [bqGen_one]
  · rw [bqGen_big (m := i + 1 + 1) (by omega)]
    simp

/-- Adem relation at `p = 3`: `P¹P¹ = -P²` (`= 2P²`). -/
theorem power_three_one_mul_self : power 3 1 * power 3 1 = -power 3 2 := by
  simp only [power, ← map_mul]
  rw [RingQuot.mkAlgHom_rel (ZMod 3) (AdemRel.adem_odd 1 1 (by decide) one_pos (by norm_num))]
  norm_num [Finset.sum_range_one]

/-- Adem relation at `p = 3`: `P²βP¹ = βP³ - P³β`. -/
theorem power_three_two_bockstein_power_one :
    power 3 2 * bockstein 3 * power 3 1 = bockstein 3 * power 3 3 - power 3 3 * bockstein 3 := by
  simp only [power, bockstein, ← map_mul]
  rw [RingQuot.mkAlgHom_rel (ZMod 3)
    (AdemRel.adem_odd_bockstein 2 1 (by decide) two_pos (by norm_num))]
  norm_num [Finset.sum_range_one, sub_eq_add_neg]

/-- Non-degeneracy: `β ≠ 0` in the mod 3 Steenrod algebra. -/
theorem bockstein_three_ne_zero : bockstein 3 ≠ 0 := by
  intro h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (bq 3 x)) h
  simp [bq_bockstein] at h'

/-- Degree: `P¹` lies in `A⁴` at `p = 3` (`|Pⁱ| = 2i(p - 1)`). -/
theorem power_three_one_mem : power 3 1 ∈ homogeneous 3 4 :=
  Submodule.subset_span ⟨[.power 1], by simp [Generator.degree], by simp [power]⟩

theorem counit_xi (n : ℕ) : DualTwo.counit (DualTwo.xi n) = if n = 0 then 1 else 0 := by
  cases n <;> simp [DualTwo.counit, DualTwo.xi, milnorXi]

/-- Counit law on generators: `(ε ⊗ 1) ψ(ξₙ) = ξₙ`. -/
theorem counit_comul_xi (n : ℕ) :
    TensorProduct.lid (ZMod 2) DualTwo
      (DualTwo.counit.toLinearMap.rTensor DualTwo (DualTwo.comul (DualTwo.xi n))) =
      DualTwo.xi n := by
  cases n with
  | zero => simp [DualTwo.xi, milnorXi, Algebra.TensorProduct.one_def]
  | succ k =>
    conv_lhs => rw [DualTwo.xi, milnorXi, id, DualTwo.comul, MvPolynomial.aeval_X]
    simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
      map_pow, counit_xi]
    rw [Finset.sum_eq_single (k + 1)]
    · simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), zero_pow (pow_ne_zero _ two_ne_zero), zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Milnor's coproduct at `k = 2`: `ψ(ξ₂) = ξ₂ ⊗ 1 + ξ₁² ⊗ ξ₁ + 1 ⊗ ξ₂`. -/
theorem comul_xi_two : DualTwo.comul (DualTwo.xi 2) =
    DualTwo.xi 2 ⊗ₜ 1 + (DualTwo.xi 1 ^ 2) ⊗ₜ DualTwo.xi 1 + 1 ⊗ₜ DualTwo.xi 2 := by
  simp [DualTwo.comul, DualTwo.xi, milnorXi, Finset.sum_range_succ]

/-- Degree: `ξₙ` lies in degree `2ⁿ - 1` of `A_*` (`ξ₀ = 1` in degree `0`, `ξ₂` in degree `3`). -/
theorem xi_mem_homogeneous (n : ℕ) : DualTwo.xi n ∈ DualTwo.homogeneous (2 ^ n - 1) := by
  refine (MvPolynomial.mem_weightedHomogeneousSubmodule (R := ZMod 2) _ _ _).2 ?_
  cases n with
  | zero => exact MvPolynomial.isWeightedHomogeneous_one (R := ZMod 2) DualTwo.degree
  | succ k => exact MvPolynomial.isWeightedHomogeneous_X (R := ZMod 2) DualTwo.degree k

/-- May's graded dual is nonzero in degree `1`: `Sq¹` has a dual functional. -/
theorem gradedDual_one_ne_zero : ∃ φ : GradedDual 2, φ 1 ≠ 0 := by
  refine ⟨DirectSum.of _ 1 (((TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2)).comp
    (bq 2).toLinearMap).domRestrict (homogeneous 2 1)), ?_⟩
  rw [DirectSum.of_eq_same]
  intro h
  have h' := LinearMap.congr_fun h
    ⟨power 2 1, Submodule.subset_span ⟨[.power 1], by simp [Generator.degree], by simp [power]⟩⟩
  simp [bq_power, bqGen_one] at h'

/-- Grading of May's dual at `p = 3`: `(A_*)₁ ≠ 0`, dual to `A¹ = 𝔽₃β`. Catches a degree shift
`(A_*)ₙ = Hom(Aⁿ⁺¹, 𝔽_p)`, under which `(A_*)₁` is dual to `A² = 𝔽₃β² = 0`.
Catalogue: ht-def-dual-steenrod-algebra. -/
theorem gradedDual_three_one_ne_zero : ∃ φ : GradedDual 3, φ 1 ≠ 0 := by
  refine ⟨DirectSum.of _ 1 (((TrivSqZeroExt.sndHom (ZMod 3) (ZMod 3)).comp
    (bq 3).toLinearMap).domRestrict (homogeneous 3 1)), ?_⟩
  rw [DirectSum.of_eq_same]
  intro h
  have h' := LinearMap.congr_fun h
    ⟨bockstein 3, Submodule.subset_span
      ⟨[.bockstein], by simp [Generator.degree], by simp [bockstein]⟩⟩
  simp [bq_bockstein] at h'

/-- `τ₀` is primitive: `ψ(τ₀) = τ₀ ⊗ 1 + 1 ⊗ τ₀`. -/
theorem comul_tau_zero :
    DualOdd.comul 3 (DualOdd.tau 3 0) = DualOdd.tau 3 (Sum.inl 0) + DualOdd.tau 3 (Sum.inr 0) := by
  simp [DualOdd.comul, DualOdd.comulTau, DualOdd.tau, milnorXi]

/-- Bruner–Rognes' coproduct at `k = 1`: `ψ(τ₁) = τ₁ ⊗ 1 + ξ₁ ⊗ τ₀ + 1 ⊗ τ₁`. -/
theorem comul_tau_one : DualOdd.comul 3 (DualOdd.tau 3 1) = DualOdd.tau 3 (Sum.inl 1) +
    algebraMap _ _ (milnorXi 3 (Sum.inl : ℕ → ℕ ⊕ ℕ) 1) * DualOdd.tau 3 (Sum.inr 0) +
      DualOdd.tau 3 (Sum.inr 1) := by
  have h : algebraMap _ (DualOdd 3 (ℕ ⊕ ℕ)) (milnorXi 3 (Sum.inl : ℕ → ℕ ⊕ ℕ) 1) *
      DualOdd.tau 3 (Sum.inr 0) =
      ExteriorAlgebra.ι _ (Finsupp.single (Sum.inr 0) (milnorXi 3 (Sum.inl : ℕ → ℕ ⊕ ℕ) 1)) := by
    rw [← Algebra.smul_def, DualOdd.tau, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h]
  simp [DualOdd.comul, DualOdd.comulTau, DualOdd.tau, milnorXi, Finset.sum_range_succ]
  abel

/-- Graded commutativity: the odd generators anticommute, `τ₀τ₁ = -τ₁τ₀`. -/
theorem tau_anticomm : DualOdd.tau 3 (0 : ℕ) * DualOdd.tau 3 1 =
    -(DualOdd.tau 3 (1 : ℕ) * DualOdd.tau 3 0) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

end SteenrodAlgebra.Sanity
