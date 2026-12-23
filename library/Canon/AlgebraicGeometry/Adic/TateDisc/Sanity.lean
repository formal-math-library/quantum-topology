import Canon.AlgebraicGeometry.Adic.TateDisc.GaussPoint
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for the Tate algebra in one variable and its Gauss points

The ring `𝒪_K⟨T⟩` and the topology of `K⟨T⟩` have the expected elements and limits, and the Gauss
points of `ℂ₂⟨T⟩` and `ℚ₂⟨T⟩` the expected values. Over `ℚ₂` the value at the Gauss point is not
the supremum of the values at the points of the disc.
-/

noncomputable section

namespace TateDisc.Sanity

open Filter Topology MvPowerSeries TateDisc ComplementaryLemmas.GaussPoint
open scoped NNReal

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- `T ∈ 𝒪_K⟨T⟩`. -/
theorem X_mem_unitBall : (X : Disc K) ∈ unitBall K := (mem_unitBall_iff _).2 fun n => by
  rw [toPowerSeries_X, PowerSeries.coeff_X]
  split_ifs <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]

/-- `ϖ⁻¹ ∉ 𝒪_K⟨T⟩` for `0 < ‖ϖ‖ < 1`. -/
theorem C_inv_not_mem_unitBall {ϖ : K} (h0 : 0 < ‖ϖ‖) (h1 : ‖ϖ‖ < 1) :
    C ϖ⁻¹ ∉ unitBall K := fun h => by
  have h' := (mem_unitBall_iff _).1 h 0
  rw [coeff_toPowerSeries_C, if_pos rfl, norm_inv] at h'
  exact absurd h' (not_le.2 ((one_lt_inv₀ h0).2 h1))

/-- `ϖⁿ ≠ 0` in `K⟨T⟩` for `ϖ ≠ 0`; so, by `tendsto_C_pow`, its topology is not discrete. -/
theorem C_pow_ne_zero {ϖ : K} (h : ϖ ≠ 0) (n : ℕ) : C ϖ ^ n ≠ 0 := fun h0 => by
  have h' := congrArg (fun f : Disc K => PowerSeries.coeff 0 (toPowerSeries K f)) h0
  change PowerSeries.coeff 0 (toPowerSeries K (C ϖ ^ n)) =
    PowerSeries.coeff 0 (toPowerSeries K 0) at h'
  rw [C_pow, coeff_toPowerSeries_C, if_pos rfl, map_zero, map_zero] at h'
  exact pow_ne_zero n h h'

/-- `ϖⁿ → 0` in `K⟨T⟩` for `‖ϖ‖ < 1`. -/
theorem tendsto_C_pow {ϖ : K} (h1 : ‖ϖ‖ < 1) :
    Tendsto (fun n => C ϖ ^ n) atTop (𝓝 (0 : Disc K)) := by
  rw [nhds_induced, tendsto_comap_iff]
  refine (UniformFun.hasBasis_nhds_of_basis _ _ _
    Metric.uniformity_basis_dist_le).tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
  refine eventually_atTop.2 ⟨N, fun n hn t => ?_⟩
  change dist (coeff t ((0 : Disc K) : MvPowerSeries (Fin 1) K))
    (coeff t ((C ϖ ^ n : Disc K) : MvPowerSeries (Fin 1) K)) ≤ ε
  rw [coeff_eq_coeff_toPowerSeries, coeff_eq_coeff_toPowerSeries, map_zero (toPowerSeries K),
    map_zero (PowerSeries.coeff (t 0)),
    dist_zero_left, C_pow, coeff_toPowerSeries_C]
  split_ifs
  · rw [norm_pow]
    exact ((pow_le_pow_of_le_one (norm_nonneg _) h1.le hn)).trans hN.le
  · rw [norm_zero]
    exact hε.le

/-- `(T - x)(y) = y - x` for `‖y‖ ≤ 1`. -/
theorem eval_X_sub_C [CompleteSpace K] {y : K} (hy : ‖y‖ ≤ 1) (x : K) :
    eval y (X - TateDisc.C x) = y - x := by
  rw [← evalRingHom_apply y hy, map_sub, evalRingHom_apply, evalRingHom_apply, eval_X, eval_C]

/-- `|T(0_r)| = r`. -/
theorem gp_X (r : ℝ≥0) : gp K 0 r X = r := by
  have h := gp_X_sub_C (0 : K) r 0
  rwa [TateDisc.C, map_zero, sub_zero, sub_zero, nnnorm_zero, max_eq_left zero_le] at h

/-- Evaluation at `0` on `ℚ₂⟨T⟩`, a concrete inhabitant of `evalRingHom` (a ring map, not a point
of `Cont`). -/
def evalAtZero : Disc ℚ_[2] →+* ℚ_[2] :=
  evalRingHom ℚ_[2] 0 (by rw [norm_zero]; exact zero_le_one)

/-- `T(0) = 0` in `ℚ₂⟨T⟩`, through the inhabitant. -/
theorem evalAtZero_X : evalAtZero (X : Disc ℚ_[2]) = 0 := by
  rw [evalAtZero, evalRingHom_apply]
  exact eval_X 0

/-- Over `ℚ₂`, `‖y (y - 1)‖ ≤ 1/2` for `‖y‖ ≤ 1`: `y` or `y - 1` lies in `2ℤ₂`. -/
theorem nnnorm_mul_sub_one_le {y : ℚ_[2]} (hy : ‖y‖ ≤ 1) : ‖y * (y - 1)‖₊ ≤ 2⁻¹ := by
  obtain ⟨z, rfl⟩ : ∃ z : ℤ_[2], (z : ℚ_[2]) = y := ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (p := 2) (x := z)
  have hw : z * (z - 1) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    interval_cases n
    · rw [Nat.cast_zero, sub_zero] at hmem
      exact Ideal.mul_mem_right _ _ hmem
    · rw [Nat.cast_one] at hmem
      exact Ideal.mul_mem_left _ _ hmem
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hw
  have h2 := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2
    (by rw [neg_add_cancel, zpow_zero]; exact hw)
  have he : ‖(z : ℚ_[2]) * ((z : ℚ_[2]) - 1)‖ = ‖z * (z - 1)‖ := by
    rw [PadicInt.norm_def, PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one]
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_inv, NNReal.coe_ofNat, he]
  rw [zpow_neg_one, Nat.cast_ofNat] at h2
  exact h2

/-- Over `ℚ₂` the value of `T (T - 1)` at the Gauss point `0_1` is `1`, as `T` and `T - 1` have
the value `1`. -/
theorem gp_X_mul_X_sub_one : gp ℚ_[2] 0 1 (X * (X - TateDisc.C 1)) = 1 := by
  have hx : ‖(0 : ℚ_[2])‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  rw [← gaussValuation_apply 0 1 hx le_rfl, map_mul, gaussValuation_apply, gaussValuation_apply,
    gp_X, gp_X_sub_C, zero_sub, nnnorm_neg, nnnorm_one, max_self, mul_one]

/-- Over `ℚ₂` the values of `T (T - 1)` at the points of the unit disc are at most `1 / 2`; the
supremum over them is not the value at the Gauss point. -/
theorem iSup_nnnorm_eval_lt_gp :
    ⨆ y : Metric.closedBall (0 : ℚ_[2]) ((1 : ℝ≥0) : ℝ),
      ‖eval (y : ℚ_[2]) (X * (X - TateDisc.C 1))‖₊ < gp ℚ_[2] 0 1 (X * (X - TateDisc.C 1)) := by
  have hx : ‖(0 : ℚ_[2])‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have : Nonempty (Metric.closedBall (0 : ℚ_[2]) ((1 : ℝ≥0) : ℝ)) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  rw [gp_X_mul_X_sub_one]
  refine (ciSup_le fun y => ?_).trans_lt (b := 2⁻¹) (by rw [← NNReal.coe_lt_coe]; norm_num)
  have hy := norm_le_one_of_mem hx le_rfl y
  rw [eval_mul hy, eval_X, eval_X_sub_C hy]
  exact nnnorm_mul_sub_one_le hy

/-- `‖0‖ ≤ 1` in `ℂ_[2]`. -/
theorem norm_zero_le_one_padicComplex : ‖(0 : ℂ_[2])‖ ≤ 1 := by
  rw [norm_zero]
  exact zero_le_one

/-- The Gauss point `0_1` of the closed unit disc over `ℂ₂`. -/
def gaussPointPadicComplex : Spa (discPair ℂ_[2]) :=
  spaPoint 0 1 norm_zero_le_one_padicComplex le_rfl

/-- Over `ℂ₂` the Gauss points `0_{1/2}` and `0_1` differ. -/
theorem gaussPointPadicComplex_ne :
    spaPoint 0 (1 / 2) norm_zero_le_one_padicComplex (by norm_num) ≠ gaussPointPadicComplex :=
  spaPoint_ne norm_zero_le_one_padicComplex (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num)
    le_rfl

end TateDisc.Sanity
