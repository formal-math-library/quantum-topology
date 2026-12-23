/-
Smooth curves of maps through a rapidly decreasing sequence.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The special curve lemma

If the derivatives up to order `j` of the smooth maps `u j` are small enough, there is a smooth
family `σ t` which is zero at `t = 0` and passes through `u j` at `t = 2 ^ (-j)`.  This turns
smoothness on smooth families into boundedness.

## Main definitions

* `SpecialCurve.weight j t`: the factor with which the `j`-th map enters at the time `t`.

## Main results

* `SpecialCurve.contDiff_tsum_weight`: the family `∑ j, weight j t • u j` is smooth.
* `SpecialCurve.exists_contDiff_family`: the family.
-/

open Filter
open scoped ContDiff Topology

namespace SpecialCurve

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The smallness of the `j`-th map that lets a smooth family pass through it at `2 ^ (-j)`. -/
noncomputable def size (j : ℕ) : ℝ := (((2 : ℝ) ^ (j + 3)) ^ j * 2 ^ j)⁻¹

/-- The bounds are positive. -/
theorem size_pos (j : ℕ) : 0 < size j := by unfold size; positivity

/-- A smooth function that is `1` near `8` and vanishes at distance two from `8`. -/
noncomputable def profile : ContDiffBump (8 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩

/-- The factor with which the `j`-th map enters at the time `t`: it is `1` at `2 ^ (-j)`, and at
most one of the factors is not zero at a time. -/
noncomputable def weight (j : ℕ) (t : ℝ) : ℝ := profile (2 ^ (j + 3) * t)

theorem contDiff_weight (j : ℕ) : ContDiff ℝ ∞ (weight j) :=
  profile.contDiff.comp (contDiff_const.mul contDiff_id)

theorem weight_nonneg (j : ℕ) (t : ℝ) : 0 ≤ weight j t := profile.nonneg

theorem weight_le_one (j : ℕ) (t : ℝ) : weight j t ≤ 1 := profile.le_one

theorem mem_Ioo_of_weight_ne_zero {j : ℕ} {t : ℝ} (h : weight j t ≠ 0) :
    (2 : ℝ) ^ (j + 3) * t ∈ Set.Ioo (6 : ℝ) 10 := by
  by_contra h'
  refine h (profile.zero_of_le_dist ?_)
  rw [Real.dist_eq, show profile.rOut = 2 from rfl]
  by_contra hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
  exact h' ⟨by linarith, by linarith⟩

/-- At most one of the factors is not zero. -/
theorem eq_of_weight_ne_zero {i j : ℕ} {t : ℝ} (hi : weight i t ≠ 0) (hj : weight j t ≠ 0) :
    i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with h | h | h
    exacts [absurd h hij, h, (this hj hi h).symm]
  obtain ⟨h1, h2⟩ := mem_Ioo_of_weight_ne_zero hi
  obtain ⟨h3, h4⟩ := mem_Ioo_of_weight_ne_zero hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have e : (2 : ℝ) ^ (i + d + 1 + 3) * t = 2 * 2 ^ d * (2 ^ (i + 3) * t) := by ring
  have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  rw [e] at h4
  nlinarith

theorem weight_zero (j : ℕ) : weight j 0 = 0 := by
  by_contra h
  have := (mem_Ioo_of_weight_ne_zero h).1
  rw [mul_zero] at this
  linarith

theorem weight_self (j : ℕ) : weight j (2⁻¹ ^ j) = 1 := by
  have e : (2 : ℝ) ^ (j + 3) * 2⁻¹ ^ j = 8 := by
    rw [pow_add, inv_pow]; field_simp; norm_num
  rw [weight, e, profile.one_of_mem_closedBall (Metric.mem_closedBall_self profile.rIn_pos.le)]

/-- At each time the series has at most one term. -/
theorem tsum_weight_of_ne_zero {i : ℕ} {t : ℝ} (hi : weight i t ≠ 0) (u : ℕ → V) :
    ∑' j, weight j t • u j = weight i t • u i :=
  tsum_eq_single i fun j hj => by
    rw [not_not.1 fun h => hj (eq_of_weight_ne_zero h hi), zero_smul]

/-- **The special curve lemma**: the maps that become small fast enough form a smooth family. -/
theorem contDiff_tsum_weight [CompleteSpace V] {u : ℕ → X → V} (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (hb : ∀ j, ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (u j) x‖ ≤ size j) :
    ContDiff ℝ ∞ fun q : ℝ × X => ∑' j, weight j q.1 • u j q.2 := by
  have hB : ∀ l : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ l profile t‖ ≤ C := fun l =>
    (profile.hasCompactSupport.iteratedFDeriv l).exists_bound_of_continuous
      (profile.contDiff.continuous_iteratedFDeriv (m := l) (n := l) le_rfl)
  choose C hC using hB
  have hC0 : ∀ l, 0 ≤ C l := fun l => (norm_nonneg _).trans (hC l 0)
  let L : ℕ → ℝ × X →L[ℝ] ℝ := fun j => ((2 : ℝ) ^ (j + 3)) • ContinuousLinearMap.fst ℝ ℝ X
  have hL : ∀ j, ‖L j‖ ≤ 2 ^ (j + 3) := fun j => by
    refine (norm_smul_le ((2 : ℝ) ^ (j + 3)) (ContinuousLinearMap.fst ℝ ℝ X)).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def])
  refine contDiff_tsum_of_eventually
    (fun j => ((contDiff_weight j).comp contDiff_fst).smul ((hu j).comp contDiff_snd))
    (v := fun m j => (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i) * 2⁻¹ ^ j)
    (fun m _ => (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun m _ => ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m] with j hj q
  have e1 : ∀ i, ‖iteratedFDeriv ℝ i (fun q : ℝ × X => weight j q.1) q‖ ≤
      C i * ((2 : ℝ) ^ (j + 3)) ^ i := fun i => by
    rw [show (fun q : ℝ × X => weight j q.1) = profile ∘ L j from rfl,
      (L j).iteratedFDeriv_comp_right (n := ∞) profile.contDiff q (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hC i _) (pow_le_pow_left₀ (norm_nonneg _) (hL j) i) (by positivity) (hC0 i)
  have e2 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun q : ℝ × X => u j q.2) q‖ ≤ size j := fun i hi => by
    rw [show (fun q : ℝ × X => u j q.2) = u j ∘ ContinuousLinearMap.snd ℝ ℝ X from rfl,
      (ContinuousLinearMap.snd ℝ ℝ X).iteratedFDeriv_comp_right (n := ∞) (hu j) q
        (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
        simp [Prod.norm_def]))).trans (hb j i hi _)
  refine (norm_iteratedFDeriv_smul_le (N := ∞) ((contDiff_weight j).comp contDiff_fst)
    ((hu j).comp contDiff_snd) q (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
  calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : ℝ × X => weight j q.1) q‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun q : ℝ × X => u j q.2) q‖
      ≤ (m.choose i : ℝ) * (C i * ((2 : ℝ) ^ (j + 3)) ^ i) * size j :=
        mul_le_mul (mul_le_mul_of_nonneg_left (e1 i) (Nat.cast_nonneg _))
          (e2 _ (by omega)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC0 i) (by positivity)))
    _ ≤ (m.choose i : ℝ) * (C i * ((2 : ℝ) ^ (j + 3)) ^ j) * size j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hij) (hC0 i)) (Nat.cast_nonneg _))
          (size_pos j).le
    _ = (m.choose i : ℝ) * C i * 2⁻¹ ^ j := by
        rw [size, inv_pow]
        field_simp

/-- **The special curve lemma**, for maps between normed spaces. -/
theorem exists_contDiff_family [CompleteSpace V] {u : ℕ → X → V}
    (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (hb : ∀ j, ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (u j) x‖ ≤ size j) :
    ∃ σ : ℝ → X → V, ContDiff ℝ ∞ (fun q : ℝ × X => σ q.1 q.2) ∧ σ 0 = 0 ∧
      ∀ j : ℕ, σ (2⁻¹ ^ j) = u j := by
  refine ⟨fun t x => ∑' j, weight j t • u j x, contDiff_tsum_weight hu hb, ?_, fun l => ?_⟩
  · funext x
    simp [weight_zero]
  · funext x
    refine (tsum_weight_of_ne_zero (i := l) ((weight_self l).symm ▸ one_ne_zero) _).trans ?_
    rw [weight_self, one_smul]

end SpecialCurve
