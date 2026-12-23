/-
Embeddings of intervals that converge with finitely many derivatives only.
-/
import Canon.ConformalNet.Interval
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Embeddings that converge with finitely many derivatives

The embeddings `t ↦ t + sin ((n + 1) t) / (2 (n + 1) ^ (m + 1))` of `[0, 1]` into `[-1, 2]` converge
to the inclusion uniformly with all derivatives of order at most `m`, and not with that of order
`m + 1`.

## Main definitions

* `ConformalNet.Interval.Emb.slowWiggle`: these embeddings.

## Main results

* `ConformalNet.Interval.Emb.tendstoUniformlyOn_iteratedDeriv_slowWiggle`: derivatives of order at
  most `m` converge.
* `ConformalNet.Interval.Emb.not_tendstoUniformlyOn_iteratedDeriv_slowWiggle`: those of order
  `m + 1` do not, for any extensions to the line.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace ConformalNet.Interval.Emb

/-- The function `t ↦ t + sin ((n + 1) t) / (2 (n + 1) ^ (m + 1))`. -/
def slowWiggleFun (m n : ℕ) (t : ℝ) : ℝ :=
  t + (2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ * Real.sin (((n : ℝ) + 1) * t)

theorem contDiff_sin_mul (n : ℕ) : ContDiff ℝ ∞ fun t : ℝ => Real.sin (((n : ℝ) + 1) * t) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem contDiff_slowWiggleFun (m n : ℕ) : ContDiff ℝ ∞ (slowWiggleFun m n) :=
  contDiff_id.add (contDiff_const.mul (contDiff_sin_mul n))

/-- A derivative of the function, as that of the identity and a derivative of the sine. -/
theorem iteratedDeriv_slowWiggleFun (m n k : ℕ) (t : ℝ) :
    iteratedDeriv k (slowWiggleFun m n) t = iteratedDeriv k (fun t : ℝ => t) t +
      (2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ *
        (((n : ℝ) + 1) ^ k * iteratedDeriv k Real.sin (((n : ℝ) + 1) * t)) := by
  have h := iteratedDeriv_add (n := k) (x := t) (f := fun t : ℝ => t)
    (g := fun t => (2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ * Real.sin (((n : ℝ) + 1) * t))
    contDiff_id.contDiffAt (((contDiff_const.mul (contDiff_sin_mul n)).of_le
      (mod_cast le_top)).contDiffAt)
  refine h.trans (congrArg _ ?_)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul Real.contDiff_sin]

/-- The derivatives of order at most `m` converge uniformly to those of the identity. -/
theorem tendstoUniformlyOn_iteratedDeriv_slowWiggle {m k : ℕ} (hk : k ≤ m) (s : Set ℝ) :
    TendstoUniformlyOn (fun n => iteratedDeriv k (slowWiggleFun m n))
      (iteratedDeriv k fun t : ℝ => t) atTop s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hε)]
    with n hn t _
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left n.cast_nonneg
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := one_pos.trans_le h1
  rw [iteratedDeriv_slowWiggleFun, dist_self_add_right, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  refine lt_of_le_of_lt ?_ hn
  calc (2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ *
        (((n : ℝ) + 1) ^ k * |iteratedDeriv k Real.sin (((n : ℝ) + 1) * t)|)
      ≤ (((n : ℝ) + 1) ^ (m + 1))⁻¹ * (((n : ℝ) + 1) ^ m * 1) := by
        gcongr
        · linarith [pow_pos h0 (m + 1)]
        · exact Real.abs_iteratedDeriv_sin_le_one k _
    _ = 1 / ((n : ℝ) + 1) := by
        rw [pow_succ]
        field_simp

/-- The embedding `t ↦ t + sin ((n + 1) t) / (2 (n + 1) ^ (m + 1))` of `[0, 1]` into `[-1, 2]`. -/
def slowWiggle (m n : ℕ) : Emb ⟨0, 1, one_pos⟩ ⟨-1, 2, by norm_num⟩ :=
  ofFun (slowWiggleFun m n) (contDiff_slowWiggleFun m n)
    (fun x _ => by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left n.cast_nonneg
      have h0 : (0 : ℝ) < (n : ℝ) + 1 := one_pos.trans_le h1
      have h := iteratedDeriv_slowWiggleFun m n 1 x
      have hs := Real.abs_iteratedDeriv_sin_le_one 1 (((n : ℝ) + 1) * x)
      rw [iteratedDeriv_one, iteratedDeriv_one, deriv_id''] at h
      have hb : |(2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ *
          (((n : ℝ) + 1) ^ 1 * iteratedDeriv 1 Real.sin (((n : ℝ) + 1) * x))| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
        calc _ ≤ (2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ * (((n : ℝ) + 1) ^ (m + 1) * 1) := by
              gcongr
              omega
          _ = 1 / 2 := by field_simp
      rw [h]
      linarith [(abs_le.1 hb).1])
    fun x hx => by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (m + 1) :=
        one_le_pow₀ (le_add_of_nonneg_left n.cast_nonneg)
      have hb : |(2 * ((n : ℝ) + 1) ^ (m + 1))⁻¹ * Real.sin (((n : ℝ) + 1) * x)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ (by linarith)) (abs_nonneg _)
          (Real.abs_sin_le_one _)
      obtain ⟨ha, hb⟩ := abs_le.1 hb
      obtain ⟨hc, hd⟩ := hx
      exact ⟨by simp only [slowWiggleFun]; linarith, by simp only [slowWiggleFun]; linarith⟩

/-- The derivatives of order `m + 1` do not converge uniformly to that of the inclusion, whatever
the extensions to the line. -/
theorem not_tendstoUniformlyOn_iteratedDeriv_slowWiggle (m : ℕ) {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hG : ContDiff ℝ ∞ G)
    (hFx : ∀ n (x : (⟨0, 1, one_pos⟩ : Interval).carrier), F n x = slowWiggle m n x)
    (hGx : ∀ x : (⟨0, 1, one_pos⟩ : Interval).carrier, G x = x) :
    ¬ TendstoUniformlyOn (fun n => iteratedDeriv (m + 1) (F n)) (iteratedDeriv (m + 1) G) atTop
      (Icc 0 1) := fun hu => by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → EqOn f g (Icc 0 1) →
      ∀ x ∈ Icc (0 : ℝ) 1, iteratedDeriv (m + 1) f x = iteratedDeriv (m + 1) g x :=
    fun hf hg hfg x hx => by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hf.of_le (mod_cast le_top)).contDiffAt hx,
        ← iteratedDerivWithin_eq_iteratedDeriv hud (hg.of_le (mod_cast le_top)).contDiffAt hx]
      exact iteratedDerivWithin_congr hfg hx
  obtain ⟨c, hc0, hc2, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 2 ∧
      |iteratedDeriv (m + 1) Real.sin c| = 1 := by
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (m + 1)
    · exact ⟨Real.pi / 2, by positivity, by linarith [Real.pi_le_four], by
        simp [hj, Real.iteratedDeriv_even_sin]⟩
    · exact ⟨0, le_rfl, zero_le_two, by simp [hj]⟩
  obtain ⟨n, hn, hn1⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu (1 / 2) one_half_pos).and
    (eventually_ge_atTop 1)).exists
  have h1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := mod_cast hn1
    linarith
  have hx : c / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one₀ (by linarith)).2 (by linarith)⟩
  have h := hn _ hx
  rw [hd (hF n) (contDiff_slowWiggleFun m n) (fun t ht => hFx n ⟨t, ht⟩) _ hx,
    hd hG contDiff_id (fun t ht => hGx ⟨t, ht⟩) _ hx, iteratedDeriv_slowWiggleFun] at h
  rw [show (_root_.id : ℝ → ℝ) = fun t => t from rfl, dist_self_add_right, Real.norm_eq_abs,
    mul_div_cancel₀ c (by linarith), abs_mul, abs_mul, hc, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at h
  refine lt_irrefl _ (h.trans_eq ?_)
  have : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp

end ConformalNet.Interval.Emb
