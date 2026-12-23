/-
The R-matrix of the small quantum group of `SL₂` in terms of `E`, `F` and `K`.
-/
import Canon.ChainFactorization.RMatrix
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne
import Canon.Lemmas.StatementNotions.SmallHopf.PairRep
import Canon.ChainFactorization.CharacterVariety.BraidingData.Witnesses.SlTwo

/-!
# The R-matrix of the small quantum group of `SL₂`

## Main result

* `Supplements.SmallHopf.pairRep_rMatrix_smallSlTwo`: the explicit R-matrix of the small quantum
  group of `sl₂` acts on `V ⊗ W` as the R-matrix of `Rep_q(SL₂)`.
-/

open TensorProduct QuantumGroup ChainFactorization
open StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

open ReductiveDatum (sl2)

variable {q : ℂˣ}

/-- The coefficients of the quasi-R-matrix vanish from the order of `q` on. -/
private theorem quasiRTermCoeff_eq_zero (hq : 0 < orderOf q) {n : ℕ} (hn : orderOf q ≤ n) :
    (quasiRTermCoeff q n : ℂ) = 0 := by
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := orderOf q - 1)
    (Finset.mem_range.2 (by omega)) ?_)
  rw [Nat.sub_add_cancel hq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    inv_pow, pow_orderOf_eq_one, inv_one, sub_self]

/-- The quasi-R-matrix of `SL₂` at a root of unity. -/
private theorem quasiOperator_eq_sum (hq : 0 < orderOf q) (V W : FreeLusztigRep sl2 ℂ q) :
    quasiOperator V W = ∑ n ∈ Finset.range (orderOf q), (quasiRTermCoeff q n : ℂ) •
      TensorProduct.map (V.obj.ρ (RestrictedUq.F sl2.latticeDatum ℂ q 0 n))
        (W.obj.ρ (RestrictedUq.E sl2.latticeDatum ℂ q 0 n)) := by
  classical
  have hd : q ^ sl2.cartan.d default = q := pow_one q
  rw [quasiOperator_eq_conj, FreeLusztigRep.finsum_flipAction_eq_sum W V isQuasiRMatrix_quasiFamily,
    hd, finsum_eq_sum_of_support_subset _ (s := Finset.range (orderOf q)) fun n hn => ?_, map_sum]
  · refine Finset.sum_congr rfl fun n _ => (map_smul _ _ _).trans (congrArg _ ?_)
    exact TensorProduct.ext' fun v w => rfl
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hn ((congrArg (· • _) (quasiRTermCoeff_eq_zero hq (not_lt.1 h))).trans (zero_smul _ _))

/-- The products of the quantum factorials in the coefficients. -/
private theorem coeff_eq (hodd : Odd (orderOf q)) (hζ : IsPrimitiveRoot (q : ℂ) (orderOf q)) {n : ℕ}
    (hn : n < orderOf q) :
    (((q : ℂ)⁻¹ - q) ^ n / ((q : ℂ) ^ (n * (n - 1) / 2) * QuantumGroup.qFactorial q n)) *
      (QuantumGroup.qFactorial q n * QuantumGroup.qFactorial q n) = quasiRTermCoeff q n := by
  have h0 : (QuantumGroup.qFactorial q n : ℂ) ≠ 0 :=
    qFactorial_ne_zero_of_isPrimitiveRoot q hodd (IsPrimitiveRoot.coe_units_iff.1 hζ) hn
  have h1 : ∏ a ∈ Finset.range n, ((q : ℂ) ^ (a + 1) - ((q⁻¹ : ℂˣ) : ℂ) ^ (a + 1)) =
      ((q : ℂ) - (q : ℂ)⁻¹) ^ n * QuantumGroup.qFactorial q n := by
    rw [QuantumGroup.qFactorial, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Units.val_inv_eq_inv_val, sub_inv_mul_qInt, zpow_neg]
    norm_cast
  rw [quasiRTermCoeff, h1, ← neg_sub, neg_pow, Units.val_inv_eq_inv_val, inv_pow,
    Nat.choose_two_right]
  field_simp

/-- The diagonal part of the R-matrix. -/
private theorem diagonal_apply {r : ℂˣ} (hr : r ^ orderOf q = 1) (hrq : r ^ 2 = q)
    (hodd : Odd (orderOf q)) (x y : ℤ) :
    ((orderOf q : ℂ))⁻¹ * ∑ i ∈ Finset.range (orderOf q), ∑ j ∈ Finset.range (orderOf q),
      (q : ℂ) ^ (2 * i * j) * (((q ^ x : ℂˣ) : ℂ) ^ i * ((q ^ y : ℂˣ) : ℂ) ^ j) =
        ((r ^ (x * y))⁻¹ : ℂˣ) := by
  obtain ⟨i₀, hi₀, h0⟩ : ∃ i₀ ∈ Finset.range (orderOf q), (orderOf q : ℤ) ∣ 2 * i₀ + y := by
    have hℓ : 0 < (orderOf q : ℤ) := by exact_mod_cast hodd.pos
    obtain ⟨m, hm⟩ := hodd
    have h1 := Int.emod_nonneg (-y * (m + 1)) hℓ.ne'
    have h2 := Int.emod_lt_of_pos (-y * (m + 1)) hℓ
    refine ⟨(-y * (m + 1) % orderOf q).toNat, Finset.mem_range.2 (by omega),
      -y - 2 * (-y * (m + 1) / orderOf q), ?_⟩
    rw [Int.toNat_of_nonneg h1, Int.emod_def, hm]
    push_cast
    ring
  have key (i : ℕ) (hi : i ∈ Finset.range (orderOf q)) : ∑ j ∈ Finset.range (orderOf q),
      (q : ℂ) ^ (2 * i * j) * (((q ^ x : ℂˣ) : ℂ) ^ i * ((q ^ y : ℂˣ) : ℂ) ^ j) =
        if i = i₀ then ((q ^ x : ℂˣ) : ℂ) ^ i * orderOf q else 0 := by
    have h1 (j : ℕ) : (q : ℂ) ^ (2 * i * j) * (((q ^ x : ℂˣ) : ℂ) ^ i * ((q ^ y : ℂˣ) : ℂ) ^ j) =
        ((q ^ x : ℂˣ) : ℂ) ^ i * ((q ^ (2 * (i : ℤ) + y) : ℂˣ) : ℂ) ^ j := by
      rw [mul_left_comm, zpow_add, Units.val_mul, mul_pow, pow_mul]
      norm_cast
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum]
    split_ifs with h
    · rw [h, orderOf_dvd_iff_zpow_eq_one.1 h0]
      simp
    · refine mul_eq_zero_of_right _ ?_
      have h2 : ((q ^ (2 * (i : ℤ) + y) : ℂˣ) : ℂ) ≠ 1 := fun h2 => h ?_
      · rw [geom_sum_eq h2, ← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
          pow_orderOf_eq_one, one_zpow, Units.val_one, sub_self, zero_div]
      · have h3 := orderOf_dvd_iff_zpow_eq_one.2 (Units.ext h2)
        have h4 : (orderOf q : ℤ) ∣ 2 * ((i : ℤ) - i₀) := by
          have h5 := dvd_sub h3 h0
          rwa [show 2 * (i : ℤ) + y - (2 * i₀ + y) = 2 * ((i : ℤ) - i₀) by ring] at h5
        have h5 := (Nat.isCoprime_iff_coprime.2
          (Nat.coprime_two_right.2 hodd)).dvd_of_dvd_mul_left h4
        rw [Finset.mem_range] at hi hi₀
        have h6 := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; omega)
        omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq', if_pos hi₀, mul_comm, mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hodd.pos.ne'), mul_one, ← Units.val_pow_eq_pow_val]
  congr 1
  rw [eq_inv_iff_mul_eq_one, ← hrq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one]
  refine (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hr)).trans
    ((h0.mul_left x).trans (dvd_of_eq ?_))
  push_cast
  ring

variable {D : RibbonDatum sl2 ℂ q} [hodd : Fact (Odd (orderOf q))]
  [hζ : Fact (IsPrimitiveRoot (q : ℂ) (orderOf q))]

omit hodd hζ in
/-- The bicharacter of `SL₂` is determined by its value at the fundamental weight. -/
private theorem bicharacter_eq (x y : ℤ) : D.bicharacter x y = D.bicharacter 1 1 ^ (x * y) := by
  rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, ← zpow_mul]
  congr 1
  have hx : D.form x y = x * D.form 1 y := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_zsmul, AddMonoidHom.smul_apply]
    rw [smul_eq_mul]
  have hy : D.form 1 y = y * D.form 1 1 := by
    conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_zsmul]
    rw [smul_eq_mul]
  rw [hx, hy, ← mul_assoc, mul_comm]

omit hodd hζ in
/-- The value at the fundamental weight is a square root of `q`. -/
private theorem bicharacter_one_one_sq : D.bicharacter 1 1 ^ 2 = q := by
  have h : D.form 1 (1 + 1) = D.denom * 1 := D.form_root 1 0
  rw [map_add, mul_one] at h
  rw [RibbonDatum.bicharacter, sq, ← zpow_add, h, D.qRoot_zpow]

/-- **The R-matrix of `SL₂`.** -/
theorem pairRep_rMatrix_smallSlTwo (hr : D.qRoot ^ orderOf q = 1)
    (e : SmallSlTwo q (orderOf q) →ₐ[ℂ] SmallHopf sl2 q)
    (hE : e (SmallSlTwo.E _ _) = E sl2 _ 0) (hF : e (SmallSlTwo.F _ _) = F sl2 _ 0)
    (hK : e (SmallSlTwo.K _ _) = K sl2 _ (AddMonoidHom.id ℤ)) (V W : FreeLusztigRep sl2 ℂ q) :
    pairRep (rep V) (rep W) (Algebra.TensorProduct.map e e (SmallSlTwo.rMatrix q _)) =
      rMatrix D V W := by
  have hrF (n : ℕ) : rep V (e (SmallSlTwo.F q _ ^ n)) = (QuantumGroup.qFactorial q n : ℂ) •
      V.obj.ρ (RestrictedUq.F sl2.latticeDatum ℂ q 0 n) := by
    rw [map_pow, hF, map_pow]
    refine (map_pow V.obj.ρ (RestrictedUq.F sl2.latticeDatum ℂ q 0 1) n).symm.trans ?_
    rw [RestrictedUq.F_one_pow, map_smul]
    exact congrArg (fun v => (QuantumGroup.qFactorial v n : ℂ) • _) (pow_one q)
  have hrE (n : ℕ) : rep W (e (SmallSlTwo.E q _ ^ n)) = (QuantumGroup.qFactorial q n : ℂ) •
      W.obj.ρ (RestrictedUq.E sl2.latticeDatum ℂ q 0 n) := by
    rw [map_pow, hE, map_pow]
    refine (map_pow W.obj.ρ (RestrictedUq.E sl2.latticeDatum ℂ q 0 1) n).symm.trans ?_
    rw [RestrictedUq.E_one_pow, map_smul]
    exact congrArg (fun v => (QuantumGroup.qFactorial v n : ℂ) • _) (pow_one q)
  have hpair (a b : SmallSlTwo q (orderOf q)) :
      pairRep (rep V) (rep W) (Algebra.TensorProduct.map e e (a ⊗ₜ b)) =
        TensorProduct.map (rep V (e a)) (rep W (e b)) := rfl
  rw [SmallSlTwo.rMatrix, map_mul, map_mul, rMatrix]
  congr 1
  · rw [quasiOperator_eq_sum hodd.1.pos, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_smul, map_smul, hpair, hrF, hrE, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul, smul_smul,
      ← coeff_eq hodd.1 hζ.1 (Finset.mem_range.1 hn), mul_assoc]
  · refine tensor_ext_homogeneous fun x v hv y w hw => ?_
    have hrK (U : FreeLusztigRep sl2 ℂ q) {z : ℤ} {u : U.obj.V} (hu : u ∈ U.obj.weight z) (n : ℕ) :
        rep U (e (SmallSlTwo.K q _ ^ n)) u = ((q ^ z : ℂˣ) : ℂ) ^ n • u := by
      rw [map_pow, hK, map_pow]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ, mul_smul]
        exact congrArg _ (U.obj.K_apply (AddMonoidHom.id ℤ) z u hu)
    rw [diagonalOperator_tmul _ V W hv hw, bicharacter_eq, map_smul, map_smul, map_sum, map_sum,
      ← diagonal_apply (r := D.bicharacter 1 1) ?_ ?_ hodd.1, mul_smul, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.sum_smul]
    · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_sum, map_sum, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, hpair, LinearMap.smul_apply, TensorProduct.map_tmul, hrK V hv,
        hrK W hw, TensorProduct.smul_tmul_smul, smul_smul]
    · rw [RibbonDatum.bicharacter, ← zpow_natCast, zpow_comm, zpow_natCast, hr, one_zpow]
    · exact bicharacter_one_one_sq

end Supplements.SmallHopf
