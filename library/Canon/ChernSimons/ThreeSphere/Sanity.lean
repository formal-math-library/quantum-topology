import Canon.ChernSimons.ThreeSphere
import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.ChernSimons.PairProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for the partition function of `U(N)` Chern–Simons theory on the three-sphere
-/

noncomputable section

namespace ChernSimons.ThreeSphereSanity

open scoped Real Topology
open Filter

theorem continuation_ofReal (N : ℕ) {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSphereContinuation N gs =
      (((gs / (2 * π)) ^ ((N : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 (N - 1), (2 * Real.sinh (j * gs / 2)) ^ (N - j) : ℝ) : ℂ) := by
  rw [unitaryThreeSphereContinuation]
  have h2 : 0 ≤ gs / (2 * π) := by positivity
  push_cast [Complex.ofReal_cpow h2]
  ring_nf

/-- At positive coupling the continued expression is the real partition function. -/
theorem partition_eq_continuation (N : ℕ) {gs : ℝ} (h : 0 < gs) :
    (unitaryThreeSpherePartition N gs : ℂ) = unitaryThreeSphereContinuation N gs := by
  rw [unitaryThreeSpherePartition, continuation_ofReal N h, Complex.ofReal_re]

theorem partition_apply (N : ℕ) {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition N gs =
      (gs / (2 * π)) ^ ((N : ℝ) / 2) *
        ∏ j ∈ Finset.Icc 1 (N - 1), (2 * Real.sinh (j * gs / 2)) ^ (N - j) := by
  exact_mod_cast (partition_eq_continuation N h).trans (continuation_ofReal N h)

theorem partition_pos (N : ℕ) {gs : ℝ} (h : 0 < gs) : 0 < unitaryThreeSpherePartition N gs := by
  rw [partition_apply N h]
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Finset.prod_pos fun j hj => ?_)
  have hj' : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  exact pow_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (by positivity))) _

theorem partition_zero {gs : ℝ} (h : 0 < gs) : unitaryThreeSpherePartition 0 gs = 1 := by
  simp [partition_apply 0 h]

/-- For `U(1)` the product is empty and only the power of the coupling is left. -/
theorem partition_one {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition 1 gs = √(gs / (2 * π)) := by
  simp [partition_apply 1 h, Real.sqrt_eq_rpow]

theorem partition_one_value : unitaryThreeSpherePartition 1 (8 * π) = 2 := by
  have hπ := Real.pi_pos
  rw [partition_one (by positivity)]
  have : 8 * π / (2 * π) = (2 : ℝ) ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_sq (by norm_num)]

/-- For `U(2)` the value is `(gₛ / π) sinh (gₛ / 2)`. -/
theorem partition_two {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition 2 gs = gs / π * Real.sinh (gs / 2) := by
  rw [partition_apply 2 h]
  norm_num
  field_simp

/-- For `U(3)` the three positive roots give `sinh (gₛ / 2)` twice and `sinh gₛ` once. -/
theorem partition_three {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition 3 gs =
      (gs / (2 * π)) * √(gs / (2 * π)) * (8 * Real.sinh (gs / 2) ^ 2 * Real.sinh gs) := by
  rw [partition_apply 3 h]
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
  have hp : (gs / (2 * π)) ^ ((3 : ℝ) / 2) = gs / (2 * π) * √(gs / (2 * π)) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
  norm_num [hI, hp]
  left
  ring

/-- Passing from `U(N)` to `U(N + 1)` adds one root of each height from `1` to `N`. -/
theorem partition_succ (N : ℕ) {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition (N + 1) gs = unitaryThreeSpherePartition N gs *
      (√(gs / (2 * π)) * ∏ j ∈ Finset.Icc 1 N, 2 * Real.sinh (j * gs / 2)) := by
  rw [partition_apply _ h, partition_apply N h, Real.sqrt_eq_rpow]
  push_cast
  rw [add_div, Real.rpow_add (by positivity)]
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hs : ∏ j ∈ Finset.Icc 1 n, (2 * Real.sinh (j * gs / 2)) ^ (n + 1 + 1 - j) =
        (∏ j ∈ Finset.Icc 1 n, (2 * Real.sinh (j * gs / 2)) ^ (n + 1 - j)) *
          ∏ j ∈ Finset.Icc 1 n, 2 * Real.sinh (j * gs / 2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [← pow_succ]
      congr 1
      have := (Finset.mem_Icc.mp hj).2
      omega
    rw [hs]
    simp
    ring

/-- The product is the Weyl denominator of `U(N)`: one factor for each pair `a < b` of indices. -/
theorem partition_eq_weylDenominator (N : ℕ) {gs : ℝ} (h : 0 < gs) :
    unitaryThreeSpherePartition N gs = (gs / (2 * π)) ^ ((N : ℝ) / 2) *
      ∏ b ∈ Finset.range N, ∏ a ∈ Finset.range b,
        2 * Real.sinh (((b : ℝ) - a) * gs / 2) := by
  induction N with
  | zero => simp [partition_zero h]
  | succ N ih =>
    rw [partition_succ N h, ih, Finset.prod_range_succ _ N, Real.sqrt_eq_rpow]
    push_cast
    rw [add_div, Real.rpow_add (by positivity)]
    have hr : ∏ a ∈ Finset.range N, 2 * Real.sinh (((N : ℝ) - a) * gs / 2) =
        ∏ j ∈ Finset.Icc 1 N, 2 * Real.sinh (j * gs / 2) := by
      refine Finset.prod_nbij' (fun a => N - a) (fun j => N - j) ?_ ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc]; omega
      · intro a ha; simp only [Finset.mem_Icc] at ha
        simp only [Finset.mem_range]; omega
      · intro a ha; simp only [Finset.mem_range] at ha; omega
      · intro a ha; simp only [Finset.mem_Icc] at ha; omega
      · intro a ha
        rw [Nat.cast_sub (Finset.mem_range.mp ha).le]
    rw [hr]
    ring

/-- At weak coupling only the constant of the Gaussian integral is left:
`Z_N(gₛ) / gₛ ^ (N² / 2) → (2π) ^ (-N / 2) ∏_{j<N} j ^ (N - j)`. -/
theorem partition_weak_coupling (N : ℕ) :
    Tendsto (fun gs : ℝ => unitaryThreeSpherePartition N gs / gs ^ ((N : ℝ) ^ 2 / 2))
      (𝓝[>] 0)
      (𝓝 ((2 * π) ^ (-((N : ℝ) / 2)) * ∏ j ∈ Finset.Icc 1 (N - 1), (j : ℝ) ^ (N - j))) := by
  have key : ∀ j : ℕ, Tendsto (fun gs : ℝ => 2 * Real.sinh (j * gs / 2) / gs) (𝓝[>] 0)
      (𝓝 (j : ℝ)) := by
    intro j
    have hd : HasDerivAt (fun gs : ℝ => 2 * Real.sinh (j * gs / 2)) (j : ℝ) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (j : ℝ)).div_const 2).sinh.const_mul 2
      simpa [mul_div_assoc'] using this
    have h0 := (hd.tendsto_slope).mono_left (nhdsGT_le_nhdsNE 0)
    refine h0.congr' (Eventually.of_forall fun gs => ?_)
    simp [slope_def_field]
  have hsum : ((N : ℝ) ^ 2 / 2) =
      (N : ℝ) / 2 + ((∑ j ∈ Finset.Icc 1 (N - 1), (N - j) : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hs : ∑ j ∈ Finset.Icc 1 m, (m + 1 + 1 - j) =
            (∑ j ∈ Finset.Icc 1 m, (m + 1 - j)) + m := by
          have hc : (∑ _j ∈ Finset.Icc 1 m, 1) = m := by simp
          have ha := Finset.sum_add_distrib (s := Finset.Icc 1 m) (f := fun j => m + 1 - j)
            (g := fun _ => 1)
          rw [hc] at ha
          rw [← ha]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := (Finset.mem_Icc.mp hj).2
          omega
        rw [hs]
        push_cast [show m + 1 + 1 - (m + 1) = 1 by omega] at ih ⊢
        linarith
  have hlim := tendsto_finsetProd (Finset.Icc 1 (N - 1))
    (fun j _ => (key j).pow (N - j))
  refine ((hlim.const_mul ((2 * π) ^ (-((N : ℝ) / 2)))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with gs hgs
  have hgs : (0 : ℝ) < gs := hgs
  rw [partition_apply N hgs, hsum, Real.rpow_add hgs, Real.rpow_natCast,
    Real.div_rpow hgs.le (by positivity), Real.rpow_neg (by positivity)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  field_simp
  exact Finset.prod_congr rfl fun j _ => by ring_nf

/-- At the coupling `2πi / (k + N)` of level `k` the modulus is
`(k + N) ^ (-N / 2) ∏ (2 sin (πj / (k + N))) ^ (N - j)`. -/
theorem continuation_level (N k : ℕ) (hN : 1 ≤ N) :
    ‖unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N))‖ =
      ((k + N : ℕ) : ℝ) ^ (-((N : ℝ) / 2)) *
        ∏ j ∈ Finset.Icc 1 (N - 1), (2 * Real.sin (π * j / (k + N))) ^ (N - j) := by
  have hK : (0 : ℝ) < (k : ℝ) + N := by positivity
  rw [unitaryThreeSphereContinuation, norm_mul, norm_prod]
  congr 1
  · have hx : 2 * π * Complex.I / ((k : ℂ) + N) / (2 * π) = Complex.I / ((k : ℂ) + N) := by
      field_simp
    rw [hx, Complex.norm_cpow_of_ne_zero]
    · have him : ((N : ℂ) / 2).im = 0 := by simp
      have hre : ((N : ℂ) / 2).re = (N : ℝ) / 2 := by simp
      rw [him, hre, mul_zero, Real.exp_zero, div_one, norm_div, Complex.norm_I]
      have : ‖(k : ℂ) + N‖ = (k : ℝ) + N := by
        rw [← Nat.cast_add, Complex.norm_natCast]; simp
      rw [this, Real.div_rpow zero_le_one hK.le, Real.one_rpow, Real.rpow_neg (by positivity)]
      simp
    · refine div_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast (show k + N ≠ 0 by omega)
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [norm_pow]
    congr 1
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have harg : (j : ℂ) * (2 * π * Complex.I / ((k : ℂ) + N)) / 2 =
        ((π * j / ((k : ℝ) + N) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, mul_one]
    have : 0 ≤ Real.sin (π * j / ((k : ℝ) + N)) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ hK]
      have : (j : ℝ) ≤ (k : ℝ) + N := by exact_mod_cast (by omega : j ≤ k + N)
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg this, Complex.norm_two]

/-- At integer level the modulus is that of the partition function of the level, `S₀₀`. -/
theorem norm_continuation_eq_partitionFunctionS3 (N k : ℕ) (hN : 1 ≤ N) :
    ‖unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N))‖ =
      ‖unitaryPartitionFunctionS3 N k‖ := by
  rw [continuation_level N k hN, norm_unitaryPartitionFunctionS3_eq_prod_pow, neg_div]
  push_cast
  rfl

/-- For `U(2)` this is the vacuum entry of the `S` matrix of affine `sl₂` times the
`U(1)` factor `√(2 / (k + 2))`. -/
theorem continuation_two_sMatrix (k : ℕ) :
    ‖unitaryThreeSphereContinuation 2 (2 * π * Complex.I / (k + 2))‖ =
      √(2 / (k + 2)) * ‖AffineSl2.sMatrix k 0 0‖ := by
  have h := continuation_level 2 k (by norm_num)
  push_cast at h
  rw [h]
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hs : 0 ≤ Real.sin (π / ((k : ℝ) + 2)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    exact div_le_self Real.pi_pos.le (by linarith [k.cast_nonneg (α := ℝ)])
  simp only [AffineSl2.sMatrix, Matrix.of_apply, Complex.norm_real, Fin.val_zero]
  norm_num
  rw [Real.rpow_neg hK.le, Real.rpow_one, abs_of_nonneg hs,
    abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hK2 := Real.mul_self_sqrt hK.le
  field_simp
  norm_num [Finset.Icc_self, sq, h2, hK2]
  ring

/-- The square root in `U(1)` is taken on the principal branch. -/
theorem continuation_one_branch :
    0 < (unitaryThreeSphereContinuation 1 (2 * π * Complex.I)).re ∧
      0 < (unitaryThreeSphereContinuation 1 (2 * π * Complex.I)).im := by
  have h : unitaryThreeSphereContinuation 1 (2 * π * Complex.I) =
      Complex.I ^ ((1 : ℂ) / 2) := by
    simp [unitaryThreeSphereContinuation]
  rw [h, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, Complex.exp_re,
    Complex.exp_im]
  have e1 : (π / 2 * Complex.I * (1 / 2) : ℂ).re = 0 := by simp
  have e2 : (π / 2 * Complex.I * (1 / 2) : ℂ).im = π / 4 := by simp; ring
  rw [e1, e2]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- The continued expression is holomorphic off the half-line of the couplings `gₛ ≤ 0`. -/
theorem analyticOnNhd_continuation (N : ℕ) :
    AnalyticOnNhd ℂ (unitaryThreeSphereContinuation N) Complex.slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun gs hgs => DifferentiableAt.differentiableWithinAt ?_)
    Complex.isOpen_slitPlane
  refine ((differentiableAt_fun_id.div_const _).cpow_const ?_).mul (by fun_prop)
  rw [div_eq_inv_mul, show ((2 * π : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.mem_slitPlane_iff]
  simpa [Real.pi_pos, Real.pi_ne_zero] using Complex.mem_slitPlane_iff.1 hgs

/-- It is the only holomorphic continuation of the partition function there. -/
theorem eqOn_continuation (N : ℕ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (h : ∀ gs : ℝ, 0 < gs → f gs = unitaryThreeSpherePartition N gs) :
    Set.EqOn f (unitaryThreeSphereContinuation N) Complex.slitPlane := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  refine hf.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_continuation N)
    (Complex.starConvex_one_slitPlane.isPathConnected h1).isConnected.isPreconnected h1 ?_
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 1) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2
    ⟨(Complex.continuous_ofReal.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun r hr => by simpa using ne_of_gt hr⟩
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h r (one_pos.trans hr)).trans (partition_eq_continuation N (one_pos.trans hr))

end ChernSimons.ThreeSphereSanity

end
