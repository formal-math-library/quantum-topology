/-
Embeddings of intervals whose derivatives converge at every point, and not uniformly.
-/
import Canon.ConformalNet.Interval
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Embeddings that converge at every point

A smooth function `b` that vanishes off `(0, 1)` gives embeddings of `[0, 1]` into `[-1, 2]`, for a
small `c > 0`: `t ↦ t + c b ((n + 1) t) / (n + 1)`. Their bumps move to the end `0`, so all their
derivatives converge at every point to those of the inclusion. The first derivative does not
converge uniformly.

## Main definitions

* `ConformalNet.Interval.Emb.movingBump`: these embeddings.

## Main results

* `ConformalNet.Interval.Emb.tendsto_iteratedDeriv_movingBump`: all derivatives converge at every
  point.
* `ConformalNet.Interval.Emb.not_tendstoUniformlyOn_deriv_movingBump`: the first does not converge
  uniformly, for any extensions to the line.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ConformalNet.Interval.Emb

/-- A bump inside the unit interval. -/
def unitBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The bump is smooth. -/
theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump := unitBump.contDiff

/-- The bump vanishes near the points off the unit interval and near its ends. -/
theorem unitBump_eventuallyEq_zero {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    (unitBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
  have h : t ∉ tsupport unitBump := by
    rw [unitBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, not_le]
    show (1 / 4 : ℝ) < _
    rcases ht with ht | ht
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl (by linarith))
  exact notMem_tsupport_iff_eventuallyEq.1 h

/-- The slopes of the bump are bounded. -/
theorem exists_abs_deriv_unitBump_le : ∃ C : ℝ, 0 < C ∧ ∀ t, |deriv unitBump t| ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_unitBump.continuous_deriv (by simp)).bounded_above_of_compact_support
    unitBump.hasCompactSupport.deriv
  exact ⟨|C| + 1, by positivity, fun t => (hC t).trans ((le_abs_self C).trans (by linarith))⟩

/-- A bound for the slopes of the bump. -/
def bumpSlope : ℝ := exists_abs_deriv_unitBump_le.choose

/-- The bound is positive. -/
theorem bumpSlope_pos : 0 < bumpSlope := exists_abs_deriv_unitBump_le.choose_spec.1

/-- It bounds the slopes of the bump. -/
theorem abs_deriv_unitBump_le (t : ℝ) : |deriv unitBump t| ≤ bumpSlope :=
  exists_abs_deriv_unitBump_le.choose_spec.2 t

/-- The identity with a small bump near `0`. -/
def movingBumpFun (n : ℕ) (t : ℝ) : ℝ :=
  t + (2 * (bumpSlope + 1) * ((n : ℝ) + 1))⁻¹ * unitBump (((n : ℝ) + 1) * t)

/-- The narrow bump is smooth. -/
theorem contDiff_unitBump_mul (n : ℕ) : ContDiff ℝ ∞ fun t : ℝ => unitBump (((n : ℝ) + 1) * t) :=
  contDiff_unitBump.comp (contDiff_const.mul contDiff_id)

/-- The identity with a small bump is smooth. -/
theorem contDiff_movingBumpFun (n : ℕ) : ContDiff ℝ ∞ (movingBumpFun n) :=
  contDiff_id.add (contDiff_const.mul (contDiff_unitBump_mul n))

/-- The slope of the identity with a small bump. -/
theorem deriv_movingBumpFun (n : ℕ) (t : ℝ) :
    deriv (movingBumpFun n) t =
      1 + (2 * (bumpSlope + 1))⁻¹ * deriv unitBump (((n : ℝ) + 1) * t) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hs : bumpSlope + 1 ≠ 0 := by linarith [bumpSlope_pos]
  have hb := (contDiff_unitBump.differentiable (by simp) (((n : ℝ) + 1) * t)).hasDerivAt
  have h := (hasDerivAt_id t).add
    ((hb.comp t ((hasDerivAt_id t).const_mul ((n : ℝ) + 1))).const_mul
      (2 * (bumpSlope + 1) * ((n : ℝ) + 1))⁻¹)
  refine (h.deriv : deriv (movingBumpFun n) t = _).trans ?_
  field_simp

/-- The embedding `t ↦ t + c b ((n + 1) t) / (n + 1)` of `[0, 1]` into `[-1, 2]`. -/
def movingBump (n : ℕ) : Emb ⟨0, 1, one_pos⟩ ⟨-1, 2, by norm_num⟩ :=
  ofFun (movingBumpFun n) (contDiff_movingBumpFun n)
    (fun x _ => by
      have hs := bumpSlope_pos
      have hb : |(2 * (bumpSlope + 1))⁻¹ * deriv unitBump (((n : ℝ) + 1) * x)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith [abs_deriv_unitBump_le (((n : ℝ) + 1) * x)]
      rw [deriv_movingBumpFun]
      linarith [(abs_le.1 hb).1])
    fun x hx => by
      have hs := bumpSlope_pos
      have h0 := unitBump.nonneg (x := ((n : ℝ) + 1) * x)
      have h1 := unitBump.le_one (x := ((n : ℝ) + 1) * x)
      have hc : 0 ≤ (2 * (bumpSlope + 1) * ((n : ℝ) + 1))⁻¹ := by positivity
      have hc1 : (2 * (bumpSlope + 1) * ((n : ℝ) + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [n.cast_nonneg (α := ℝ)])
      have h2 := mul_nonneg hc h0
      have h3 := mul_le_one₀ hc1 h0 h1
      obtain ⟨ha, hb⟩ := hx
      exact ⟨by simp only [movingBumpFun]; linarith, by simp only [movingBumpFun]; linarith⟩

/-- All derivatives converge to those of the identity at every point of the unit interval. -/
theorem tendsto_iteratedDeriv_movingBump (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => iteratedDeriv k (movingBumpFun n) t) atTop
      (𝓝 (iteratedDeriv k (fun t : ℝ => t) t)) := by
  refine tendsto_const_nhds.congr' ?_
  have he : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * t ≤ 0 ∨ 1 ≤ ((n : ℝ) + 1) * t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact Eventually.of_forall fun n => Or.inl (mul_zero _).le
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t⁻¹)] with n hn
      exact Or.inr ((mul_inv_cancel₀ ht.ne').symm.le.trans (by rw [mul_comm]; gcongr; linarith))
  filter_upwards [he] with n hn
  refine (Filter.EventuallyEq.iteratedDeriv_eq k ?_).symm
  have hc : Tendsto (fun s : ℝ => ((n : ℝ) + 1) * s) (𝓝 t) (𝓝 (((n : ℝ) + 1) * t)) :=
    (continuous_const.mul continuous_id).tendsto t
  filter_upwards [hc.eventually (unitBump_eventuallyEq_zero hn)] with s hs
  rw [movingBumpFun, hs, mul_zero, add_zero]

/-- The first derivatives do not converge uniformly to that of the inclusion, whatever the
extensions to the line. -/
theorem not_tendstoUniformlyOn_deriv_movingBump {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hG : ContDiff ℝ ∞ G)
    (hFx : ∀ n (x : (⟨0, 1, one_pos⟩ : Interval).carrier), F n x = movingBump n x)
    (hGx : ∀ x : (⟨0, 1, one_pos⟩ : Interval).carrier, G x = x) :
    ¬ TendstoUniformlyOn (fun n => deriv (F n)) (deriv G) atTop (Icc 0 1) := fun hu => by
  have hud : ∀ x ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x := uniqueDiffOn_Icc one_pos
  have hd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → EqOn f g (Icc 0 1) →
      ∀ x ∈ Icc (0 : ℝ) 1, deriv f x = deriv g x := fun hf hg hfg x hx => by
    rw [← (hf.differentiable (by simp) x).derivWithin (hud x hx),
      ← (hg.differentiable (by simp) x).derivWithin (hud x hx), derivWithin_congr hfg (hfg hx)]
  obtain ⟨c, hc, h1⟩ : ∃ c ∈ Ioo (0 : ℝ) (1 / 2), deriv unitBump c = 2 := by
    obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope unitBump (by norm_num : (0 : ℝ) < 1 / 2)
      contDiff_unitBump.continuous.continuousOn
      (contDiff_unitBump.differentiable (by simp)).differentiableOn
    refine ⟨c, hc, h.trans ?_⟩
    rw [(unitBump_eventuallyEq_zero (Or.inl le_rfl)).eq_of_nhds, unitBump.one_of_mem_closedBall
      (Metric.mem_closedBall_self unitBump.rIn_pos.le)]
    norm_num
  have hs := bumpSlope_pos
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu (bumpSlope + 1)⁻¹ (by positivity)).exists
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx : c / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc.1.le hn0.le,
    (div_le_one₀ hn0).2 (by linarith [hc.2, n.cast_nonneg (α := ℝ)])⟩
  have h := hn _ hx
  rw [hd (hF n) (contDiff_movingBumpFun n) (fun t ht => hFx n ⟨t, ht⟩) _ hx,
    hd hG contDiff_id (fun t ht => hGx ⟨t, ht⟩) _ hx, deriv_movingBumpFun,
    mul_div_cancel₀ c hn0.ne', h1, deriv_id, dist_self_add_right, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h
  refine lt_irrefl _ (h.trans_eq ?_)
  field_simp

end ConformalNet.Interval.Emb
