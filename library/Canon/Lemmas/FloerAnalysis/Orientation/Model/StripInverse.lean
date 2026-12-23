/-
Solving a scalar Cauchy-Riemann equation on the strip mode by mode.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ModeSolution
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ModeTransform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# The scalar equation on the strip

For a smooth `a` with `|a| ≤ π/2` and bounded derivatives the equation `-i ∂ξ/∂s + ∂ξ/∂t + a ξ = h`,
with real values on both edges, is `cₙ' + (π n + a) cₙ = hₙ` in the modes.  All modes but the
constant one are invertible, so the equation is governed by that mode.

## Main definitions

* `FloerAnalysis.Orientation.Coefficient`: the coefficient, with a solution of the constant mode.
* `FloerAnalysis.Orientation.modeOperator`: the left hand side.

## Main results

* `FloerAnalysis.Orientation.Coefficient.exists_solution`: every decaying right hand side has a
  decaying solution.
* `FloerAnalysis.Orientation.Coefficient.exists_eq_zeroMode`: a solution of the homogeneous
  equation is a solution of the constant mode.
-/

open Set Filter MeasureTheory HeegaardFloer
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis.Orientation

/-- A smooth coefficient, bounded by `π/2` and with bounded derivatives, together with a bound
for decaying solutions of the constant mode. -/
structure Coefficient where
  /-- The coefficient. -/
  toFun : ℝ → ℝ
  /-- The bound of the solutions. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  smooth : ContDiff ℝ ∞ toFun
  abs_le_pi : ∀ t, |toFun t| ≤ π / 2
  bounded : ∀ i, ∃ C, ∀ t, |iteratedDeriv i toFun t| ≤ C
  exists_zeroMode : ∀ (g : ℝ → ℝ) (K δ : ℝ), Continuous g → 0 < δ → δ ≤ 1 / 4 →
    (∀ t, |g t| ≤ K * Real.exp (-δ * |t|)) →
      ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (g t - toFun t * c t) t) ∧
        ∀ t, |c t| ≤ bound * K * Real.exp (-δ * |t|)

/-- The scalar equation, divided by `i`. -/
def modeOperator (a : ℝ → ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * dsWithin f p + dtWithin f p + a p.2 * f p

/-- A smooth function of the time with bounded derivatives, on the strip. -/
theorem hasBoundedDeriv_comp_snd {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hB : ∀ i, ∃ C, ∀ t, |iteratedDeriv i b t| ≤ C) :
    HasBoundedDeriv (fun p : ℝ × ℝ => b p.2) HeegaardFloer.strip := by
  refine ⟨(hb.comp contDiff_snd).contDiffOn, fun n => ?_⟩
  choose c hc using hB
  set C := ∑ i ∈ Finset.range (n + 1), |c i|
  refine ⟨C * ∏ _i : Fin n, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖, fun p hp => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_strip
    ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 from hb.comp contDiff_snd).contDiffAt.of_le (by exact_mod_cast le_top)) hp,
    show (fun p : ℝ × ℝ => b p.2) = b ∘ ContinuousLinearMap.snd ℝ ℝ ℝ from rfl,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hb p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact ((hc n _).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
      (Finset.self_mem_range_succ n))

/-- The inverse squares of the modes are summable. -/
theorem summable_modeWeight : Summable fun n : ℤ => 1 / (|(n : ℝ)| + 1) ^ 2 := by
  have h := ((Real.summable_nat_pow_inv.2 one_lt_two).comp_injective (Nat.succ_injective))
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩ <;>
    simpa [Function.comp_def, one_div] using h

namespace Coefficient

variable (A : Coefficient) (n : ℤ)

theorem continuous_shift : Continuous fun t => π * n + A.toFun t :=
  continuous_const.add A.smooth.continuous

theorem shift_sign {n : ℤ} (hn : n ≠ 0) :
    (∀ t, π / 2 * |(n : ℝ)| ≤ π * n + A.toFun t) ∨
      ∀ t, π * n + A.toFun t ≤ -(π / 2 * |(n : ℝ)|) := by
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hn with h | h
  · right
    intro t
    have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]
    have := (abs_le.1 (A.abs_le_pi t)).2
    nlinarith
  · left
    intro t
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    have := (abs_le.1 (A.abs_le_pi t)).1
    nlinarith

/-- The gap of a mode. -/
theorem inv_gap_le {n : ℤ} (hn : n ≠ 0) {δ : ℝ} (hδ : δ ≤ 1 / 4) :
    δ < π / 2 * |(n : ℝ)| ∧ 1 / (π / 2 * |(n : ℝ)| - δ) ≤ 2 / (|(n : ℝ)| + 1) := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : 3 / 2 * |(n : ℝ)| ≤ π / 2 * |(n : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _)
  refine ⟨by linarith, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- In the modes the derivatives in time of the solutions are bounded like the right hand side,
with one power of the mode gained. -/
theorem exists_mode_bounds {g : ℤ → ℝ → ℝ} (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hb : ∀ k, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (t : ℝ),
      |iteratedDeriv k (g n) t| ≤ C / (|(n : ℝ)| + 1) ^ 2 * Real.exp (-δ * |t|)) :
    ∃ c : ℤ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (c n)) ∧
      (∀ n t, HasDerivAt (c n) (g n t - (π * n + A.toFun t) * c n t) t) ∧
      ∀ k, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (t : ℝ),
        |iteratedDeriv k (c n) t| ≤ C / (|(n : ℝ)| + 1) ^ 3 * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := hb 0
  set δ₀ := min δ (1 / 4)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  have hg0 : ∀ (n : ℤ) (t : ℝ), |g n t| ≤ C / (|(n : ℝ)| + 1) ^ 2 * Real.exp (-δ₀ * |t|) :=
    fun n t => by
      refine (exp_bound_mono (min_le_left δ (1 / 4)) t (by simpa using hC n t)).trans ?_
      rw [abs_of_nonneg (by positivity)]
  have hex : ∀ n : ℤ, ∃ c : ℝ → ℝ, (∀ t, HasDerivAt c (g n t - (π * n + A.toFun t) * c t) t) ∧
      ∀ t, |c t| ≤ max A.bound 2 * C / (|(n : ℝ)| + 1) ^ 3 * Real.exp (-δ₀ * |t|) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨c, hc, hcb⟩ := A.exists_zeroMode (g 0) _ δ₀ (hg 0).continuous hδ₀ (min_le_right _ _)
        (hg0 0)
      refine ⟨c, by simpa using hc, fun t => (hcb t).trans ?_⟩
      simp only [Int.cast_zero, abs_zero, zero_add, one_pow, div_one]
      gcongr
      exact le_max_left _ _
    · obtain ⟨hlt, hinv⟩ := inv_gap_le hn (δ := δ₀) (min_le_right _ _)
      obtain ⟨c, hc, hcb⟩ := exists_modeSolution (A.continuous_shift n) (A.shift_sign hn) hδ₀.le
        hlt (hg n).continuous (hg0 n)
      refine ⟨c, hc, fun t => (hcb t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))⟩
      calc C / (|(n : ℝ)| + 1) ^ 2 / (π / 2 * |(n : ℝ)| - δ₀)
          = C / (|(n : ℝ)| + 1) ^ 2 * (1 / (π / 2 * |(n : ℝ)| - δ₀)) := by ring
        _ ≤ C / (|(n : ℝ)| + 1) ^ 2 * (2 / (|(n : ℝ)| + 1)) := by gcongr
        _ = 2 * C / (|(n : ℝ)| + 1) ^ 3 := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  choose c hc hcb using hex
  have hsm : ∀ n, ContDiff ℝ ∞ (c n) := fun n => by
    have hd : Differentiable ℝ (c n) := fun t => (hc n t).differentiableAt
    refine contDiff_infty.2 fun m => ?_
    induction m with
    | zero => exact contDiff_zero.2 hd.continuous
    | succ m ih =>
      rw [Nat.cast_succ]
      refine contDiff_succ_iff_deriv.2 ⟨hd, by simp, ?_⟩
      rw [show deriv (c n) = fun t => g n t - (π * n + A.toFun t) * c n t from
        funext fun t => (hc n t).deriv]
      exact ((hg n).of_le (by exact_mod_cast le_top)).sub
        (((contDiff_const.add A.smooth).of_le (by exact_mod_cast le_top)).mul ih)
  refine ⟨c, hsm, hc, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨δ₀, hδ₀, max A.bound 2 * C, by positivity, fun n t => by simpa using hcb n t⟩
    -- the Leibniz rule for the `k`-th derivative of the equation
    have hrec : ∀ (n : ℤ) (m : ℕ) (t : ℝ), iteratedDeriv (m + 1) (c n) t =
        iteratedDeriv m (g n) t - ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * iteratedDeriv i A.toFun t * iteratedDeriv (m - i) (c n) t -
          π * n * iteratedDeriv m (c n) t := fun n m t => by
      have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
      have e1 : deriv (c n) = fun t => g n t - π * n * c n t - A.toFun t * c n t := by
        funext t
        rw [(hc n t).deriv]
        ring
      have s1 : ContDiffAt ℝ m (g n) t := (hg n).contDiffAt.of_le hm
      have s2 : ContDiffAt ℝ m (c n) t := (hsm n).contDiffAt.of_le hm
      have s3 : ContDiffAt ℝ m A.toFun t := A.smooth.contDiffAt.of_le hm
      rw [iteratedDeriv_succ', e1, iteratedDeriv_fun_sub (s1.sub (contDiffAt_const.mul s2))
        (s3.mul s2), iteratedDeriv_fun_sub s1 (contDiffAt_const.mul s2),
        iteratedDeriv_const_mul _ s2, iteratedDeriv_fun_mul s3 s2]
      ring
    choose B hB using A.bounded
    have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0)
    have hlow : ∀ j ≤ k, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (t : ℝ),
        |iteratedDeriv j (c n) t| ≤ C / (|(n : ℝ)| + 1) ^ 3 * Real.exp (-δ * |t|) := fun j hj =>
      ih j (Nat.lt_succ_of_le hj)
    -- a common rate for the orders up to `k`
    obtain ⟨δ₁, hδ₁, hδ₁', D, hD0, hD⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ ∃ D : ℝ, 0 ≤ D ∧
        ∀ j ≤ k, ∀ (n : ℤ) (t : ℝ),
          |iteratedDeriv j (c n) t| ≤ D / (|(n : ℝ)| + 1) ^ 3 * Real.exp (-δ * |t|) := by
      choose e he E hE0 hE using hlow
      classical
      set δ := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 k.succ_pos⟩
        fun j => if h : j ≤ k then e j h else 1
      refine ⟨min δ (1 / 4), lt_min ((Finset.lt_inf'_iff _).2 fun j hj => ?_) (by norm_num),
        min_le_right _ _, ∑ j ∈ (Finset.range (k + 1)).attach,
          E j.1 (Finset.mem_range_succ_iff.1 j.2), Finset.sum_nonneg fun j _ => hE0 _ _,
        fun j hj n t => ?_⟩
      · rw [dif_pos (Finset.mem_range_succ_iff.1 hj)]
        exact he _ _
      · have h1 : δ ≤ e j hj := by
          refine (Finset.inf'_le _ (Finset.mem_range_succ_iff.2 hj)).trans ?_
          rw [dif_pos hj]
        refine (exp_bound_mono ((min_le_left δ (1 / 4)).trans h1) t (hE j hj n t)).trans ?_
        rw [abs_of_nonneg (div_nonneg (hE0 _ _) (by positivity))]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        gcongr
        exact Finset.single_le_sum (f := fun j : {x // x ∈ Finset.range (k + 1)} =>
          E j.1 (Finset.mem_range_succ_iff.1 j.2)) (fun _ _ => hE0 _ _)
          (Finset.mem_attach _ ⟨j, Finset.mem_range_succ_iff.2 hj⟩)
    obtain ⟨δ₂, hδ₂, C₂, hC₂, hg₂⟩ := hb (k + 1)
    obtain ⟨δ₃, hδ₃, C₃, hC₃, hg₃⟩ := hb k
    set δ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    have hδ' : δ ≤ 1 / 4 := (min_le_left _ _).trans hδ₁'
    set N := fun n : ℤ => |(n : ℝ)| + 1
    have hN : ∀ n, 1 ≤ N n := fun n => by simp [N]
    have hD' : ∀ j ≤ k, ∀ (n : ℤ) (t : ℝ),
        |iteratedDeriv j (c n) t| ≤ D / N n ^ 3 * Real.exp (-δ * |t|) := fun j hj n t => by
      refine (exp_bound_mono (min_le_left δ₁ (min δ₂ δ₃)) t (hD j hj n t)).trans ?_
      rw [abs_of_nonneg (div_nonneg hD0 (by positivity))]
    have hg' : ∀ (j : ℕ) (δ' C' : ℝ), δ ≤ δ' → 0 ≤ C' →
        (∀ (n : ℤ) t, |iteratedDeriv j (g n) t| ≤ C' / N n ^ 2 * Real.exp (-δ' * |t|)) →
        ∀ n t, |iteratedDeriv j (g n) t| ≤ C' / N n ^ 2 * Real.exp (-δ * |t|) :=
      fun j δ' C' hd hC h n t => by
      refine (exp_bound_mono hd t (h n t)).trans ?_
      rw [abs_of_nonneg (div_nonneg hC (by positivity))]
    set S := ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * B i
    set S' := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hB0 i)
    have hS' : 0 ≤ S' := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hB0 i)
    have hcrude : ∀ (n : ℤ) t, |iteratedDeriv (k + 1) (c n) t| ≤
        (C₃ / N n ^ 2 + (S' + π * |(n : ℝ)|) * (D / N n ^ 3)) * Real.exp (-δ * |t|) := fun n t => by
      rw [hrec n k t]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
      rw [add_mul, add_mul, add_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, ← add_assoc]
      refine add_le_add (add_le_add (hg' k δ₃ C₃ ((min_le_right _ _).trans (min_le_right _ _)) hC₃
        hg₃ n t) ?_) ?_
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hB i t) (Nat.cast_nonneg _))
          (hD' (k - i) (Nat.sub_le _ _) n t) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
      · rw [mul_assoc (π * |(n : ℝ)|)]
        exact mul_le_mul_of_nonneg_left (hD' k le_rfl n t) (by positivity)
    set F := max (C₃ + S' * D) (2 * (C₂ + S * D))
    refine ⟨δ, hδ, F, le_max_of_le_left (by positivity), fun n t => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · refine (hcrude 0 t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      have h0 : (|((0 : ℤ) : ℝ)| + 1 : ℝ) = 1 := by simp
      simp [N]
      exact le_max_left _ _
    -- for the other modes the derivative is the bounded solution of the differentiated equation
    set κ := fun t => π * n + A.toFun t
    set G := fun t => iteratedDeriv (k + 2) (c n) t + κ t * iteratedDeriv (k + 1) (c n) t
    have hG : ∀ t, |G t| ≤ (C₂ + S * D) / N n ^ 2 * Real.exp (-δ * |t|) := fun t => by
      have e : G t = iteratedDeriv (k + 1) (g n) t - ∑ i ∈ Finset.range (k + 1),
          ((k + 1).choose (i + 1) : ℝ) * iteratedDeriv (i + 1) A.toFun t *
            iteratedDeriv (k + 1 - (i + 1)) (c n) t := by
        simp only [G, κ, hrec n (k + 1) t]
        rw [Finset.sum_range_succ' (n := k + 1)]
        simp only [iteratedDeriv_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        ring
      rw [e, add_div, add_mul]
      refine (abs_sub _ _).trans (add_le_add (hg' _ δ₂ C₂ ((min_le_right _ _).trans
        (min_le_left _ _)) hC₂ hg₂ n t) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h23 : S * D / N n ^ 3 ≤ S * D / N n ^ 2 := by
        gcongr
        · exact hN n
        · norm_num
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h23 (Real.exp_nonneg _))
      rw [mul_div_assoc, mul_assoc, show S = _ from rfl, Finset.sum_mul,
        Finset.sum_range_succ' (n := k + 1)]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => ?_)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 0)) (by positivity))
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB (i + 1) t) (Nat.cast_nonneg _))
        (hD' (k + 1 - (i + 1)) (by omega) n t) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hB0 _))
    have hle : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ ∞ := fun m => by exact_mod_cast le_top
    obtain ⟨hlt, hinv⟩ := inv_gap_le hn (δ := δ) hδ'
    obtain ⟨w, hw, hwb⟩ := exists_modeSolution (A.continuous_shift n) (A.shift_sign hn) hδ.le hlt
      (((hsm n).of_le (hle (k + 2))).continuous_iteratedDeriv' (k + 2) |>.add
        ((A.continuous_shift n).mul
          (((hsm n).of_le (hle (k + 1))).continuous_iteratedDeriv' (k + 1)))) hG
    have hu : ∀ t, HasDerivAt (iteratedDeriv (k + 1) (c n))
        (G t - κ t * iteratedDeriv (k + 1) (c n) t) t := fun t => by
      have h := ((hsm n).differentiable_iteratedDeriv (k + 1)
        (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt
      refine h.congr_deriv ?_
      simp only [G, ← iteratedDeriv_succ, add_sub_cancel_right]
    have hz : iteratedDeriv (k + 1) (c n) - w = 0 := by
      refine eq_zero_of_modeEquation (A.continuous_shift n) (A.shift_sign hn)
        (hδ.trans hlt) (C := (C₃ / N n ^ 2 + (S' + π * |(n : ℝ)|) * (D / N n ^ 3)) +
          (C₂ + S * D) / N n ^ 2 / (π / 2 * |(n : ℝ)| - δ))
        (fun t => ((hu t).sub (hw t)).congr_deriv ?_) fun t => ?_
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, G, κ]
        ring
      · have hexp : Real.exp (-δ * |t|) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
        refine (abs_sub _ _).trans (add_le_add ((hcrude n t).trans ?_) ((hwb t).trans ?_))
        · exact mul_le_of_le_one_right (by positivity) hexp
        · exact mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith)) hexp
    rw [sub_eq_zero.1 hz]
    refine (hwb t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    calc (C₂ + S * D) / N n ^ 2 / (π / 2 * |(n : ℝ)| - δ)
        = (C₂ + S * D) / N n ^ 2 * (1 / (π / 2 * |(n : ℝ)| - δ)) := by ring
      _ ≤ (C₂ + S * D) / N n ^ 2 * (2 / N n) := by gcongr
      _ = 2 * (C₂ + S * D) / N n ^ 3 := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Coefficient

/-- A series of modes with summable coefficients has these coefficients. -/
theorem modeCoeff_tsum {b : ℤ → ℝ} (hb : Summable fun n => |b n|) (m : ℤ) :
    modeCoeff m (fun s => ∑' n, (b n : ℂ) * stripMode n s) = b m := by
  have hnorm : ∀ n s, ‖(b n : ℂ) * stripMode n s‖ = |b n| := fun n s => by
    rw [norm_mul, norm_stripMode, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ∀ s, Summable fun n => (b n : ℂ) * stripMode n s := fun s =>
    Summable.of_norm (hb.congr fun n => (hnorm n s).symm)
  have h1 : ∀ n : ℤ,
      ∫ s in (0 : ℝ)..1, ((b n : ℂ) * stripMode n s * conj (stripMode m s)).re =
        if n = m then b n else 0 := fun n => by
    have e : ∀ s, ((b n : ℂ) * stripMode n s * conj (stripMode m s)).re =
        b n * (stripMode n s * conj (stripMode m s)).re := fun s => by
      rw [mul_assoc, Complex.re_ofReal_mul]
    simp only [e, intervalIntegral.integral_const_mul]
    have := modeCoeff_stripMode n m
    rw [modeCoeff] at this
    rw [this]
    split_ifs <;> simp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun n s => ((b n : ℂ) * stripMode n s * conj (stripMode m s)).re)
    (f := fun s => ((∑' n, (b n : ℂ) * stripMode n s) * conj (stripMode m s)).re)
    (fun n _ => |b n|) (fun n => by fun_prop) (fun n => Eventually.of_forall fun s _ => by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hnorm, Complex.norm_conj, norm_stripMode, mul_one])
    (Eventually.of_forall fun _ _ => hb) intervalIntegrable_const
    (Eventually.of_forall fun s _ =>
      Complex.hasSum_re ((hsum s).hasSum.mul_right (conj (stripMode m s))))
  simp only [h1] at h
  exact h.unique (hasSum_ite_eq m (b m) |>.congr_fun fun n => by
    by_cases hn : n = m <;> simp [hn])

/-- Multiplication by `-i` and the derivative across multiply the coefficient by `π n`. -/
theorem modeCoeff_ds {u u' : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hu' : ContinuousOn u' (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' s) (Icc 0 1) s)
    (h0 : (u 0).im = 0) (h1 : (u 1).im = 0) (n : ℤ) :
    modeCoeff n (fun s => -Complex.I * u' s) = π * n * modeCoeff n u := by
  set Φ : ℝ → ℝ := fun s => (-Complex.I * u s * conj (stripMode n s)).re with hΦ
  have hcs : ContinuousOn (fun s => conj (stripMode n s)) (Icc 0 1) :=
    (Complex.continuous_conj.comp (continuous_stripMode n)).continuousOn
  have hi1 : IntervalIntegrable (fun s => (-Complex.I * u' s * conj (stripMode n s)).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul hu').mul hcs)
      ).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun s => π * n * (u s * conj (stripMode n s)).re) volume 0 1 :=
    ((Complex.continuous_re.comp_continuousOn (hu.mul hcs)).const_smul (π * n : ℝ)
      ).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := Φ) (Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul hu).mul hcs))
    (fun s hs => ?_) (hi1.sub hi2)
  · rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have e0 : Φ 0 = 0 := by simp [hΦ, Complex.mul_re, h0, im_stripMode_left]
    have e1 : Φ 1 = 0 := by simp [hΦ, Complex.mul_re, h1, im_stripMode_right]
    simp only [modeCoeff]
    linarith
  · have he : HasDerivAt (fun x => conj (stripMode n x))
        (conj ((π * n : ℝ) * Complex.I * stripMode n s)) s :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_stripMode n s)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).const_mul
        (-Complex.I)).mul he)
    refine h.congr_deriv ?_
    rw [Complex.reCLM_apply, ← Complex.re_ofReal_mul, ← Complex.sub_re]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (u s * conj (stripMode n s) * ((π * n : ℝ) : ℂ)) * Complex.I_sq

end FloerAnalysis.Orientation
