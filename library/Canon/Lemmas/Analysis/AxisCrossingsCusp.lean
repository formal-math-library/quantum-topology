/-
The signed number of crossings of an axis by a family of paths which passes through the origin
at a cusp.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signed crossings of an axis across a cusp

Let `(D u s, L u s)` be a family of paths in the plane, with time `u` and parameter `s`.  While
the paths avoid the origin, the sum over the simple zeros of `D u` of `sign L * sign D'` does
not change (`AxisCrossings.sum_sign_eq_of_homotopy`).  Here the family passes through the origin
at one point `(c, s₀)` of a special kind, a cusp: near it `D = planeDet Th νh` and
`L = νz - ⟪νh, Th⟫ / ⟪Th, Th⟫ * Tz`, where the plane vector `Th` vanishes at `(c, s₀)` with
linearly independent partial derivatives.  (For a band in space whose core has the horizontal
velocity `Th` and the vertical velocity `Tz`, and whose transverse derivative has the horizontal
part `νh` and the vertical part `νz`, these are the twist function and the vertical component of
the transverse derivative modulo the velocity; the shadow of the core has a cusp.)  Then the sum
jumps by twice the sign of `Tz` times the determinant of the two partial derivatives of `Th`.

## Main statements

* `AxisCrossings.exists_cusp_window`: near the cusp the zeros of `D u` are simple, and at the
  zeros at a time `u ≠ c` the sign of `L` is the sign of `u - c` times a constant.
* `AxisCrossings.exists_log_rect`: a continuous family of paths avoiding the origin over a
  rectangle has a continuous logarithm.
* `AxisCrossings.sum_sign_eq_add_of_cusp`: the jump of the signed number of crossings across a
  cusp.
-/

open Set Filter Topology
open scoped Real ContDiff

namespace AxisCrossings

open Diagram Reidemeister Reidemeister.Smooth

/-- Two plane vectors with vanishing determinant, the second nonzero: the first is a multiple of
the second. -/
theorem exists_eq_smul_of_planeDet_eq_zero {T ν : EuclideanSpace ℝ (Fin 2)}
    (h0 : planeDet T ν = 0) (hν : ν ≠ 0) : ∃ μ : ℝ, T = μ • ν := by
  have h0' : T 0 * ν 1 - T 1 * ν 0 = 0 := h0
  by_cases h : ν 0 = 0
  · have h1 : ν 1 ≠ 0 := fun h1 => hν (by ext i; fin_cases i <;> simp [h, h1])
    refine ⟨T 1 / ν 1, ?_⟩
    ext i
    fin_cases i
    · have h2 : T 0 * ν 1 = 0 := by rw [h] at h0'; linarith
      have h3 : T 0 = 0 := (mul_eq_zero.1 h2).resolve_right h1
      simp [h, h3]
    · simp
      field_simp
  · refine ⟨T 0 / ν 0, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
      linarith

/-- The sign of the vertical component of the transverse derivative at a vertical point near a
cusp: the algebra. -/
theorem cusp_sign_aux {T ν b : EuclideanSpace ℝ (Fin 2)} {νz tz τ Δ dd x y K : ℝ}
    (h0 : planeDet T ν = 0) (h4 : 0 < planeDet b ν * dd) (hK : 0 ≤ K) (h5 : |y| ≤ K * |x|)
    (h6 : |planeDet b T + Δ * x| ≤ |Δ| / (2 * (1 + K)) * (|x| + |y|))
    (h7 : ‖T‖ * |νz| < |tz| * ‖ν‖) (h8 : 0 < tz * τ) (hΔ : Δ ≠ 0) (hx : x ≠ 0) :
    0 < (νz - inner ℝ ν T / inner ℝ T T * tz) * (x * (τ * Δ) * dd) := by
  have hK1 : 0 < 1 + K := by linarith
  have hΔx : 0 < |Δ * x| := abs_pos.2 (mul_ne_zero hΔ hx)
  -- the determinant with `b` has the sign of `-Δ x`
  have s1 : |planeDet b T + Δ * x| ≤ |Δ * x| / 2 := by
    refine h6.trans ?_
    have h9 : |x| + |y| ≤ (1 + K) * |x| := by linarith
    calc |Δ| / (2 * (1 + K)) * (|x| + |y|) ≤ |Δ| / (2 * (1 + K)) * ((1 + K) * |x|) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = |Δ * x| / 2 := by rw [abs_mul]; field_simp
  have s1' : planeDet b T * (Δ * x) < 0 := by
    have h10 := abs_le.1 s1
    have h11 : (Δ * x) ^ 2 = |Δ * x| ^ 2 := (sq_abs _).symm
    have h12 := le_abs_self (Δ * x)
    have h13 := neg_abs_le (Δ * x)
    nlinarith [h10.1, h10.2]
  -- `T` is a multiple of `ν`
  have hν : ν ≠ 0 := by
    rintro rfl
    rw [planeDet_zero_right] at h4
    simp at h4
  obtain ⟨μ, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 hν
  rw [planeDet_smul_right] at s1'
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at s1'
  have hνn : 0 < ‖ν‖ := norm_pos_iff.2 hν
  -- the sign of `μ`
  have s4 : μ * dd * (Δ * x) < 0 := by
    have h14 : 0 < (planeDet b ν) ^ 2 := by
      have : planeDet b ν ≠ 0 := fun h => by rw [h] at h4; simp at h4
      positivity
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg hcon h14.le, mul_pos h4 h14]
  -- the vertical component
  have s5 : inner ℝ ν (μ • ν) / inner ℝ (μ • ν) (μ • ν) = 1 / μ := by
    rw [inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  have s6 : |μ| * |νz| < |tz| := by
    rw [norm_smul, Real.norm_eq_abs] at h7
    have h15 : |μ| * |νz| * ‖ν‖ < |tz| * ‖ν‖ := by nlinarith
    exact lt_of_mul_lt_mul_right h15 hνn.le
  have htz : tz ≠ 0 := fun h => by rw [h] at h8; simp at h8
  have s7 : (νz - 1 / μ * tz) * tz * μ < 0 := by
    have h16 : (νz - 1 / μ * tz) * tz * μ = νz * tz * μ - tz ^ 2 := by
      field_simp
    rw [h16]
    have h17 : |νz * tz * μ| < tz ^ 2 := by
      rw [abs_mul, abs_mul, ← sq_abs tz]
      have : 0 < |tz| := abs_pos.2 htz
      nlinarith
    linarith [le_abs_self (νz * tz * μ)]
  rw [s5]
  -- combine the signs
  have h18 : 0 < (νz - 1 / μ * tz) * tz * μ * (μ * dd * (Δ * x)) := mul_pos_of_neg_of_neg s7 s4
  have h19 : 0 < μ ^ 2 := by positivity
  have h20 : 0 < (νz - 1 / μ * tz) * (x * (τ * Δ) * dd) * (tz * τ) * μ ^ 2 * tz ^ 2 := by
    have h21 : (νz - 1 / μ * tz) * (x * (τ * Δ) * dd) * (tz * τ) * μ ^ 2 * tz ^ 2 =
        (νz - 1 / μ * tz) * tz * μ * (μ * dd * (Δ * x)) * (tz * τ) ^ 2 := by ring
    rw [h21]
    positivity
  have h22 : 0 < (tz * τ) * μ ^ 2 * tz ^ 2 := by positivity
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hcon h22.le]

/-- **The window of a cusp.**  Near a cusp `(c, s₀)` the derivative of `D` in the parameter keeps
the sign it has at the cusp, and at the zeros of `D` at times `u ≠ c` the function `L` has the
sign of `(u - c)` times the sign of the cusp times this derivative. -/
theorem exists_cusp_window {D L : ℝ → ℝ → ℝ} {c s₀ : ℝ}
    {Th νh : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Tz νz : ℝ × ℝ → ℝ}
    (hTh : ContDiffAt ℝ 1 Th (c, s₀)) (hνh : ContDiffAt ℝ 1 νh (c, s₀))
    (hTz : ContinuousAt Tz (c, s₀)) (hνz : ContinuousAt νz (c, s₀))
    (hDeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₀), D q.1 q.2 = planeDet (Th q) (νh q))
    (hLeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₀), Th q ≠ 0 →
      L q.1 q.2 = νz q - inner ℝ (νh q) (Th q) / inner ℝ (Th q) (Th q) * Tz q)
    (hT0 : Th (c, s₀) = 0) (hTz0 : Tz (c, s₀) ≠ 0)
    (hdet : planeDet (fderiv ℝ Th (c, s₀) (1, 0)) (fderiv ℝ Th (c, s₀) (0, 1)) ≠ 0)
    (htw : deriv (D c) s₀ ≠ 0) :
    D c s₀ = 0 ∧ ∃ r > 0, ∀ q : ℝ × ℝ, |q.1 - c| < r → |q.2 - s₀| < r →
      0 < deriv (D q.1) q.2 * deriv (D c) s₀ ∧
      (q.1 ≠ c → D q.1 q.2 = 0 → 0 < L q.1 q.2 * ((q.1 - c) *
        (Tz (c, s₀) * planeDet (fderiv ℝ Th (c, s₀) (1, 0)) (fderiv ℝ Th (c, s₀) (0, 1))) *
        deriv (D c) s₀)) := by
  set q₀ : ℝ × ℝ := (c, s₀) with hq₀
  set a := fderiv ℝ Th q₀ (1, 0) with ha
  set b := fderiv ℝ Th q₀ (0, 1) with hb
  set Δ := planeDet a b with hΔ
  set D₀ : ℝ × ℝ → ℝ := fun q => planeDet (Th q) (νh q) with hD₀
  -- `D₀` is of class `C¹` near the cusp
  have hD₀c : ContDiffAt ℝ 1 D₀ q₀ := by
    have h1 : ContDiffAt ℝ 1 (fun q => planeDetL (Th q) (νh q)) q₀ :=
      (planeDetL.contDiff.contDiffAt.comp q₀ hTh).clm_apply hνh
    simpa only [planeDetL_apply] using h1
  have hD₀ev : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 1 D₀ q := hD₀c.eventually (by simp)
  have hThd : HasFDerivAt Th (fderiv ℝ Th q₀) q₀ := (hTh.differentiableAt (by simp)).hasFDerivAt
  have hνd : HasFDerivAt νh (fderiv ℝ νh q₀) q₀ := (hνh.differentiableAt (by simp)).hasFDerivAt
  -- the derivative of `D₀` at the cusp
  have hD₀d : ∀ v : ℝ × ℝ, fderiv ℝ D₀ q₀ v = planeDet (fderiv ℝ Th q₀ v) (νh q₀) := by
    intro v
    have h1 : HasFDerivAt (fun q => planeDetL (Th q)) (planeDetL.comp (fderiv ℝ Th q₀)) q₀ :=
      planeDetL.hasFDerivAt.comp q₀ hThd
    have h2 := h1.clm_apply hνd
    have h3 : (fun q => planeDetL (Th q) (νh q)) = D₀ := by
      funext q
      simp only [planeDetL_apply, hD₀]
    rw [h3] at h2
    rw [h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, planeDetL_apply, hT0, planeDet_zero_left, zero_add]
  -- the derivative of `D u` in the parameter
  have hderiv : ∀ᶠ q in 𝓝 q₀, deriv (D q.1) q.2 = fderiv ℝ D₀ q (0, 1) := by
    filter_upwards [hDeq.eventually_nhds, hD₀ev] with q hq hqc
    have h1 : D q.1 =ᶠ[𝓝 q.2] fun s => D₀ (q.1, s) := by
      have hcont : ContinuousAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) q.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact hcont.eventually hq
    have h2 : HasDerivAt (fun s => D₀ (q.1, s)) (fderiv ℝ D₀ q (0, 1)) q.2 := by
      have h3 : HasFDerivAt D₀ (fderiv ℝ D₀ q) (q.1, q.2) :=
        (hqc.differentiableAt (by simp)).hasFDerivAt
      have h4 : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact h3.comp_hasDerivAt q.2 h4
    rw [h1.deriv_eq, h2.deriv]
  have hdd : deriv (D c) s₀ = planeDet b (νh q₀) := by
    have h1 := hderiv.self_of_nhds
    rw [h1, hD₀d]
  set dd := deriv (D c) s₀ with hdd'
  have hcontd : ContinuousAt (fun q => fderiv ℝ D₀ q (0, 1)) q₀ :=
    ((hD₀c.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
  have hddne : dd ≠ 0 := htw
  have E2 : ∀ᶠ q in 𝓝 q₀, 0 < fderiv ℝ D₀ q (0, 1) * dd := by
    have h1 : ContinuousAt (fun q => fderiv ℝ D₀ q (0, 1) * dd) q₀ := hcontd.mul continuousAt_const
    refine continuousAt_const.eventually_lt h1 ?_
    have h2 : fderiv ℝ D₀ q₀ (0, 1) = dd := by rw [hD₀d, hdd]
    rw [h2]
    exact mul_self_pos.2 hddne
  -- the normal stays on one side of `b`
  have hνc : ContinuousAt νh q₀ := hνh.continuousAt
  have E4 : ∀ᶠ q in 𝓝 q₀, 0 < planeDet b (νh q) * dd := by
    have h1 : ContinuousAt (fun q => planeDetL b (νh q) * dd) q₀ :=
      ((planeDetL b).continuous.continuousAt.comp hνc).mul continuousAt_const
    have h2 := continuousAt_const.eventually_lt h1
      (show (0 : ℝ) < planeDetL b (νh q₀) * dd by
        rw [planeDetL_apply, ← hdd]
        exact mul_self_pos.2 hddne)
    simpa only [planeDetL_apply] using h2
  -- the zeros of `D₀` near the cusp lie in a cone about the time axis
  set A := fderiv ℝ D₀ q₀ (1, 0) with hA
  set K := 2 * |A| / |dd| + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hD₀0 : D₀ q₀ = 0 := by simp only [hD₀, hT0, planeDet_zero_left]
  have hlin : ∀ (G : ℝ × ℝ →L[ℝ] ℝ) (q : ℝ × ℝ),
      G (q - q₀) = (q.1 - c) * G (1, 0) + (q.2 - s₀) * G (0, 1) := by
    intro G q
    have h1 : q - q₀ = (q.1 - c) • ((1 : ℝ), (0 : ℝ)) + (q.2 - s₀) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [hq₀]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hnorm : ∀ q : ℝ × ℝ, ‖q - q₀‖ ≤ |q.1 - c| + |q.2 - s₀| := by
    intro q
    rw [Prod.norm_def]
    simp only [hq₀, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have E5 : ∀ᶠ q in 𝓝 q₀, D₀ q = 0 → |q.2 - s₀| ≤ K * |q.1 - c| := by
    have hd : HasFDerivAt D₀ (fderiv ℝ D₀ q₀) q₀ := (hD₀c.differentiableAt (by simp)).hasFDerivAt
    have ho := hd.isLittleO.def (half_pos (abs_pos.2 hddne))
    filter_upwards [ho] with q hq h0
    rw [h0, hD₀0, hlin, Real.norm_eq_abs] at hq
    have h2 : fderiv ℝ D₀ q₀ (0, 1) = dd := by rw [hD₀d, hdd]
    rw [h2, ← hA] at hq
    have h3 := hq.trans (mul_le_mul_of_nonneg_left (hnorm q) (half_pos (abs_pos.2 hddne)).le)
    have h4 : |(q.2 - s₀) * dd| ≤ |(q.1 - c) * A| + |dd| / 2 * (|q.1 - c| + |q.2 - s₀|) := by
      have h5 : (q.2 - s₀) * dd = -(0 - 0 - ((q.1 - c) * A + (q.2 - s₀) * dd)) - (q.1 - c) * A := by
        ring
      rw [h5]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith
    rw [abs_mul, abs_mul] at h4
    have hdpos : 0 < |dd| := abs_pos.2 hddne
    have h6 : |q.2 - s₀| * |dd| ≤ (2 * |A| + |dd|) * |q.1 - c| := by
      nlinarith [abs_nonneg (q.2 - s₀), abs_nonneg (q.1 - c), abs_nonneg A]
    have h7 : K * |q.1 - c| = (2 * |A| + |dd|) * |q.1 - c| / |dd| := by
      rw [hK]
      field_simp
    rw [h7, le_div_iff₀ hdpos]
    exact h6
  -- the determinant of `b` and the velocity of the shadow
  have hΔne : Δ ≠ 0 := hdet
  have hK1 : 0 < 1 + K := by linarith
  have E6 : ∀ᶠ q in 𝓝 q₀, |planeDet b (Th q) + Δ * (q.1 - c)| ≤
      |Δ| / (2 * (1 + K)) * (|q.1 - c| + |q.2 - s₀|) := by
    have hd : HasFDerivAt (fun q => planeDetL b (Th q)) ((planeDetL b).comp (fderiv ℝ Th q₀)) q₀ :=
      (planeDetL b).hasFDerivAt.comp q₀ hThd
    have hθ : 0 < |Δ| / (2 * (1 + K)) := by
      have := abs_pos.2 hΔne
      positivity
    have ho := hd.isLittleO.def hθ
    filter_upwards [ho] with q hq
    rw [hlin] at hq
    simp only [ContinuousLinearMap.comp_apply, planeDetL_apply, hT0, planeDet_zero_right,
      sub_zero, Real.norm_eq_abs] at hq
    rw [← ha, ← hb, planeDet_self, mul_zero, add_zero] at hq
    have h1 : planeDet b a = -Δ := by rw [hΔ, planeDet_swap]
    rw [h1] at hq
    have h2 : planeDet b (Th q) - (q.1 - c) * -Δ = planeDet b (Th q) + Δ * (q.1 - c) := by ring
    rw [h2] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left (hnorm q) hθ.le)
  -- the velocity of the shadow is small
  have hThc : ContinuousAt Th q₀ := hTh.continuousAt
  have hν0 : νh q₀ ≠ 0 := by
    intro h
    rw [hdd, h, planeDet_zero_right] at hddne
    exact hddne rfl
  have E7 : ∀ᶠ q in 𝓝 q₀, ‖Th q‖ * |νz q| < |Tz q| * ‖νh q‖ := by
    have hl : ContinuousAt (fun q => ‖Th q‖ * |νz q|) q₀ := hThc.norm.mul hνz.abs
    have hr : ContinuousAt (fun q => |Tz q| * ‖νh q‖) q₀ := hTz.abs.mul hνc.norm
    refine hl.eventually_lt hr ?_
    change ‖Th q₀‖ * |νz q₀| < |Tz q₀| * ‖νh q₀‖
    rw [hT0, norm_zero, zero_mul]
    exact mul_pos (abs_pos.2 hTz0) (norm_pos_iff.2 hν0)
  have E8 : ∀ᶠ q in 𝓝 q₀, 0 < Tz q * Tz q₀ := by
    refine continuousAt_const.eventually_lt (hTz.mul continuousAt_const) ?_
    exact mul_self_pos.2 hTz0
  -- the window
  refine ⟨by rw [hDeq.self_of_nhds]; exact hD₀0, ?_⟩
  have hall := hderiv.and (E2.and (E4.and (E5.and (E6.and (E7.and (E8.and (hDeq.and hLeq)))))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨r, hr, fun q hq1 hq2 => ?_⟩
  have hq : dist q q₀ < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hq1 hq2
  obtain ⟨e1, e2, e4, e5, e6, e7, e8, eD, eL⟩ := hball hq
  refine ⟨by rw [e1]; exact e2, fun hne h0 => ?_⟩
  rw [eD] at h0
  have hx : q.1 - c ≠ 0 := sub_ne_zero.2 hne
  have hTq : Th q ≠ 0 := by
    intro hT
    have h1 := e6
    rw [hT, planeDet_zero_right, zero_add] at h1
    have h2 := e5 h0
    have h3 : |Δ| / (2 * (1 + K)) * (|q.1 - c| + |q.2 - s₀|) ≤ |Δ * (q.1 - c)| / 2 := by
      have h9 : |q.1 - c| + |q.2 - s₀| ≤ (1 + K) * |q.1 - c| := by linarith
      calc |Δ| / (2 * (1 + K)) * (|q.1 - c| + |q.2 - s₀|)
          ≤ |Δ| / (2 * (1 + K)) * ((1 + K) * |q.1 - c|) :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = |Δ * (q.1 - c)| / 2 := by rw [abs_mul]; field_simp
    have h4 : 0 < |Δ * (q.1 - c)| := abs_pos.2 (mul_ne_zero hΔne hx)
    linarith
  rw [eL hTq]
  exact cusp_sign_aux h0 e4 hK0 (e5 h0) e6 e7 e8 hΔne hx

/-! ### Continuous logarithms on rectangles -/

/-- A continuous family of paths in the plane avoiding the origin, over a rectangle of times and
parameters, has a continuous logarithm. -/
theorem exists_log_rect {D L : ℝ → ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hL : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hne : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, D u s = 0 → L u s ≠ 0) :
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
      Complex.exp (F (u, s)) = (D u s : ℂ) + (L u s : ℂ) * Complex.I := by
  set cl : ℝ × ℝ → ℝ × ℝ := fun q => (max a (min b q.1), max x (min y q.2)) with hcl
  have hclc : Continuous cl :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hclmem : ∀ q, cl q ∈ Icc a b ×ˢ Icc x y := fun q =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hxy (min_le_left _ _)⟩⟩
  have hcleq : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, cl (u, s) = (u, s) := fun u hu s hs => by
    simp only [hcl, min_eq_right hu.2, max_eq_right hu.1, min_eq_right hs.2, max_eq_right hs.1]
  set w : ℝ × ℝ → ℂ := fun q =>
    (D (cl q).1 (cl q).2 : ℂ) + (L (cl q).1 (cl q).2 : ℂ) * Complex.I with hw
  have hwc : Continuous w :=
    (Complex.continuous_ofReal.comp (hD.comp_continuous hclc hclmem)).add
      ((Complex.continuous_ofReal.comp (hL.comp_continuous hclc hclmem)).mul continuous_const)
  have hwne : ∀ q, w q ≠ 0 := by
    intro q h0
    have hre : D (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.re h0
    have him : L (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.im h0
    exact hne _ (hclmem q).1 _ (hclmem q).2 hre him
  obtain ⟨F, hFc, hF⟩ := Complex.exists_continuous_log_of_simplyConnected hwc hwne
  exact ⟨F, hFc, fun u hu s hs => by rw [hF]; simp only [hw, hcleq u hu s hs]⟩

/-- The polar form of a point of the plane with a logarithm. -/
theorem eq_exp_mul_of_exp_eq {F : ℂ} {d l : ℝ}
    (h : Complex.exp F = (d : ℂ) + (l : ℂ) * Complex.I) :
    d = Real.exp F.re * Real.cos F.im ∧ l = Real.exp F.re * Real.sin F.im := by
  constructor
  · have h1 := congrArg Complex.re h
    rw [Complex.exp_re] at h1
    simpa using h1.symm
  · have h1 := congrArg Complex.im h
    rw [Complex.exp_im] at h1
    simpa using h1.symm

/-- The integer part of the polar angle moves by `2 n` when the angle moves by `2 π n`. -/
theorem floor_add_two_pi_mul (φ : ℝ) (n : ℤ) :
    ⌊(φ + 2 * π * n) / π - 1 / 2⌋ = ⌊φ / π - 1 / 2⌋ + 2 * n := by
  have hπ := Real.pi_pos
  have e : (φ + 2 * π * n) / π - 1 / 2 = φ / π - 1 / 2 + ((2 * n : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [e, Int.floor_add_intCast]

section Log

variable {D L : ℝ → ℝ → ℝ} {F F₁ F₂ : ℝ × ℝ → ℂ}

/-- The signed number of crossings at one time through a continuous logarithm. -/
theorem sum_sign_eq_floor_sub_of_log (hF : Continuous F) {u x y : ℝ} (hxy : x ≤ y)
    (hlog : ∀ s ∈ Icc x y, Complex.exp (F (u, s)) = (D u s : ℂ) + (L u s : ℂ) * Complex.I)
    (hs : ∀ s ∈ Icc x y, D u s = 0 → deriv (D u) s ≠ 0) (hx : D u x ≠ 0) (hy : D u y ≠ 0)
    {Z : Finset ℝ} (hZ : ∀ s, s ∈ Z ↔ s ∈ Icc x y ∧ D u s = 0) :
    ∑ s ∈ Z, (SignType.sign (L u s) : ℤ) * (SignType.sign (deriv (D u) s) : ℤ) =
      ⌊(F (u, x)).im / π - 1 / 2⌋ - ⌊(F (u, y)).im / π - 1 / 2⌋ :=
  sum_sign_eq_floor_sub (D := D u) (L := L u) (ρ := fun s => Real.exp (F (u, s)).re)
    (φ := fun s => (F (u, s)).im) hxy
    (Complex.continuous_im.comp (hF.comp (continuous_const.prodMk continuous_id))).continuousOn
    (fun _ _ => Real.exp_pos _) (fun s hs' => (eq_exp_mul_of_exp_eq (hlog s hs')).1)
    (fun s hs' => (eq_exp_mul_of_exp_eq (hlog s hs')).2) hs hx hy hZ

/-- One crossing at one time through a continuous logarithm. -/
theorem floor_sub_floor_eq_of_log (hF : Continuous F) {u x y z : ℝ} (hxz : x < z) (hzy : z < y)
    (hlog : ∀ s ∈ Icc x y, Complex.exp (F (u, s)) = (D u s : ℂ) + (L u s : ℂ) * Complex.I)
    (hz : D u z = 0) (hz' : deriv (D u) z ≠ 0) (huniq : ∀ s ∈ Icc x y, D u s = 0 → s = z) :
    ⌊(F (u, x)).im / π - 1 / 2⌋ - ⌊(F (u, y)).im / π - 1 / 2⌋ =
      (SignType.sign (L u z) : ℤ) * (SignType.sign (deriv (D u) z) : ℤ) :=
  floor_sub_floor_eq_of_unique_zero (D := D u) (L := L u)
    (ρ := fun s => Real.exp (F (u, s)).re) (φ := fun s => (F (u, s)).im) hxz hzy
    (Complex.continuous_im.comp (hF.comp (continuous_const.prodMk continuous_id))).continuousOn
    (fun _ _ => Real.exp_pos _) (fun s hs' => (eq_exp_mul_of_exp_eq (hlog s hs')).1)
    (fun s hs' => (eq_exp_mul_of_exp_eq (hlog s hs')).2) hz hz' huniq

/-- Two continuous logarithms of the same path give the same difference of integer parts. -/
theorem floor_sub_floor_eq_of_exp_eq (h₁ : Continuous F₁) (h₂ : Continuous F₂) {u x y : ℝ}
    (hxy : x ≤ y) (h : ∀ s ∈ Icc x y, Complex.exp (F₁ (u, s)) = Complex.exp (F₂ (u, s))) :
    ⌊(F₁ (u, x)).im / π - 1 / 2⌋ - ⌊(F₁ (u, y)).im / π - 1 / 2⌋ =
      ⌊(F₂ (u, x)).im / π - 1 / 2⌋ - ⌊(F₂ (u, y)).im / π - 1 / 2⌋ := by
  have : PreconnectedSpace (Icc x y) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hyI : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hone : ∀ s ∈ Icc x y, Complex.exp (F₁ (u, s) - F₂ (u, s)) = 1 := fun s hs => by
    rw [Complex.exp_sub, h s hs, div_self (Complex.exp_ne_zero _)]
  have h1 := Complex.eq_of_forall_exp_eq_exp (X := Icc x y)
    (f := fun s => F₁ (u, (s : ℝ)) - F₂ (u, (s : ℝ))) (g := fun _ => F₁ (u, x) - F₂ (u, x))
    ((h₁.comp (continuous_const.prodMk continuous_subtype_val)).sub
      (h₂.comp (continuous_const.prodMk continuous_subtype_val)))
    continuous_const (fun s => by rw [hone s s.2, hone x hxI]) (x₀ := ⟨x, hxI⟩) rfl
  have hy' : F₁ (u, y) - F₂ (u, y) = F₁ (u, x) - F₂ (u, x) := congrFun h1 ⟨y, hyI⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hone x hxI)
  have himx : (F₁ (u, x)).im = (F₂ (u, x)).im + 2 * π * n := by
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  have himy : (F₁ (u, y)).im = (F₂ (u, y)).im + 2 * π * n := by
    have h2 := congrArg Complex.im (hy'.trans hn)
    simp at h2
    linarith
  rw [himx, himy, floor_add_two_pi_mul, floor_add_two_pi_mul]
  ring

/-- Along a time interval on which `D` does not vanish at a parameter, the integer part of the
polar angle at this parameter does not change. -/
theorem floor_eq_of_log_of_forall_ne_zero (hF : Continuous F) {u₁ u₂ s : ℝ} (h12 : u₁ ≤ u₂)
    (hlog : ∀ u ∈ Icc u₁ u₂, Complex.exp (F (u, s)) = (D u s : ℂ) + (L u s : ℂ) * Complex.I)
    (hne : ∀ u ∈ Icc u₁ u₂, D u s ≠ 0) :
    ⌊(F (u₁, s)).im / π - 1 / 2⌋ = ⌊(F (u₂, s)).im / π - 1 / 2⌋ :=
  floor_eq_of_forall_ne_zero (D := fun u => D u s) (ρ := fun u => Real.exp (F (u, s)).re)
    (φ := fun u => (F (u, s)).im) h12
    (Complex.continuous_im.comp (hF.comp (continuous_id.prodMk continuous_const))).continuousOn
    (fun u hu => (eq_exp_mul_of_exp_eq (hlog u hu)).1) hne

/-- Along a time interval on which the two ends of the paths do not move, or the paths are
closed, the difference of the integer parts of the polar angles at the two ends does not
change; the angles at the two ends may be taken from two logarithms. -/
theorem floor_sub_floor_eq_of_ends (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    {a b u₁ u₂ x y : ℝ} (h12 : u₁ ≤ u₂) (hsub : Icc u₁ u₂ ⊆ Icc a b)
    (hlog₁ : ∀ u ∈ Icc u₁ u₂, Complex.exp (F₁ (u, x)) = (D u x : ℂ) + (L u x : ℂ) * Complex.I)
    (hlog₂ : ∀ u ∈ Icc u₁ u₂, Complex.exp (F₂ (u, y)) = (D u y : ℂ) + (L u y : ℂ) * Complex.I)
    (hends : (∀ u ∈ Icc a b, (D u x = D a x ∧ L u x = L a x) ∧ D u y = D a y ∧ L u y = L a y) ∨
      ∀ u ∈ Icc a b, D u y = D u x ∧ L u y = L u x) :
    ⌊(F₁ (u₁, x)).im / π - 1 / 2⌋ - ⌊(F₂ (u₁, y)).im / π - 1 / 2⌋ =
      ⌊(F₁ (u₂, x)).im / π - 1 / 2⌋ - ⌊(F₂ (u₂, y)).im / π - 1 / 2⌋ := by
  have : PreconnectedSpace (Icc u₁ u₂) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h1I : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, h12⟩
  have h2I : u₂ ∈ Icc u₁ u₂ := ⟨h12, le_rfl⟩
  rcases hends with h | h
  · -- the ends do not move
    have hfix₁ : F₁ (u₂, x) = F₁ (u₁, x) := by
      have h3 := Complex.eq_of_forall_exp_eq_exp (X := Icc u₁ u₂)
        (f := fun u => F₁ ((u : ℝ), x)) (g := fun _ => F₁ (u₁, x))
        (h₁.comp (continuous_subtype_val.prodMk continuous_const)) continuous_const
        (fun u => by
          rw [hlog₁ u u.2, hlog₁ u₁ h1I, (h u (hsub u.2)).1.1, (h u (hsub u.2)).1.2,
            (h u₁ (hsub h1I)).1.1, (h u₁ (hsub h1I)).1.2]) (x₀ := ⟨u₁, h1I⟩) rfl
      exact congrFun h3 ⟨u₂, h2I⟩
    have hfix₂ : F₂ (u₂, y) = F₂ (u₁, y) := by
      have h3 := Complex.eq_of_forall_exp_eq_exp (X := Icc u₁ u₂)
        (f := fun u => F₂ ((u : ℝ), y)) (g := fun _ => F₂ (u₁, y))
        (h₂.comp (continuous_subtype_val.prodMk continuous_const)) continuous_const
        (fun u => by
          rw [hlog₂ u u.2, hlog₂ u₁ h1I, (h u (hsub u.2)).2.1, (h u (hsub u.2)).2.2,
            (h u₁ (hsub h1I)).2.1, (h u₁ (hsub h1I)).2.2]) (x₀ := ⟨u₁, h1I⟩) rfl
      exact congrFun h3 ⟨u₂, h2I⟩
    rw [hfix₁, hfix₂]
  · -- the paths are closed
    have hone : ∀ u ∈ Icc u₁ u₂, Complex.exp (F₂ (u, y) - F₁ (u, x)) = 1 := fun u hu => by
      rw [Complex.exp_sub, hlog₂ u hu, hlog₁ u hu, (h u (hsub hu)).1, (h u (hsub hu)).2,
        div_self]
      rw [← hlog₁ u hu]
      exact Complex.exp_ne_zero _
    have h3 := Complex.eq_of_forall_exp_eq_exp (X := Icc u₁ u₂)
      (f := fun u => F₂ ((u : ℝ), y) - F₁ ((u : ℝ), x)) (g := fun _ => F₂ (u₁, y) - F₁ (u₁, x))
      ((h₂.comp (continuous_subtype_val.prodMk continuous_const)).sub
        (h₁.comp (continuous_subtype_val.prodMk continuous_const)))
      continuous_const (fun u => by rw [hone u u.2, hone u₁ h1I]) (x₀ := ⟨u₁, h1I⟩) rfl
    have hper : F₂ (u₂, y) - F₁ (u₂, x) = F₂ (u₁, y) - F₁ (u₁, x) := congrFun h3 ⟨u₂, h2I⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hone u₁ h1I)
    have him1 : (F₂ (u₁, y)).im = (F₁ (u₁, x)).im + 2 * π * n := by
      have h4 := congrArg Complex.im hn
      simp at h4
      linarith
    have him2 : (F₂ (u₂, y)).im = (F₁ (u₂, x)).im + 2 * π * n := by
      have h4 := congrArg Complex.im (hper.trans hn)
      simp at h4
      linarith
    rw [him1, him2, floor_add_two_pi_mul, floor_add_two_pi_mul]
    ring

end Log

/-- **The signed number of crossings across a cusp.**  Let `(D u s, L u s)`, for times
`a ≤ u ≤ b` and parameters `x ≤ s ≤ y`, be a family of paths in the plane, continuous and
avoiding the origin except at one point `(c, s₀)` in the interior, such that either the two ends
of the paths do not move, or every path is closed.  Near `(c, s₀)` let `D = planeDet Th νh` and
`L = νz - ⟪νh, Th⟫ / ⟪Th, Th⟫ * Tz` for plane vectors `Th`, `νh` and numbers `Tz`, `νz`
depending on `(u, s)`, where `Th` vanishes at `(c, s₀)` with linearly independent partial
derivatives, `Tz` does not vanish there, and `s₀` is a simple zero of `D c`.  If at the two
times `a` and `b` the zeros of `D` in `[x, y]` are simple and different from `x` and `y`, then
the sum over these zeros of `sign L * sign D'` at the time `b` is the sum at the time `a` plus
twice the sign of `Tz` times the determinant of the two partial derivatives of `Th`. -/
theorem sum_sign_eq_add_of_cusp {D L : ℝ → ℝ → ℝ} {a b c x y s₀ : ℝ} (hac : a < c) (hcb : c < b)
    (hxs : x < s₀) (hsy : s₀ < y)
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hL : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) ((Icc a b ×ˢ Icc x y) \ {(c, s₀)}))
    (hne : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, (u, s) ≠ (c, s₀) → D u s = 0 → L u s ≠ 0)
    (hends : (∀ u ∈ Icc a b, (D u x = D a x ∧ L u x = L a x) ∧ D u y = D a y ∧ L u y = L a y) ∨
      ∀ u ∈ Icc a b, D u y = D u x ∧ L u y = L u x)
    (hsa : ∀ s ∈ Icc x y, D a s = 0 → deriv (D a) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, D b s = 0 → deriv (D b) s ≠ 0)
    (hxa : D a x ≠ 0) (hya : D a y ≠ 0) (hxb : D b x ≠ 0) (hyb : D b y ≠ 0)
    {Za Zb : Finset ℝ} (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ D a s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ D b s = 0)
    {Th νh : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Tz νz : ℝ × ℝ → ℝ}
    (hTh : ContDiffAt ℝ 1 Th (c, s₀)) (hνh : ContDiffAt ℝ 1 νh (c, s₀))
    (hTz : ContinuousAt Tz (c, s₀)) (hνz : ContinuousAt νz (c, s₀))
    (hDeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₀), D q.1 q.2 = planeDet (Th q) (νh q))
    (hLeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₀), Th q ≠ 0 →
      L q.1 q.2 = νz q - inner ℝ (νh q) (Th q) / inner ℝ (Th q) (Th q) * Tz q)
    (hT0 : Th (c, s₀) = 0) (hTz0 : Tz (c, s₀) ≠ 0)
    (hdet : planeDet (fderiv ℝ Th (c, s₀) (1, 0)) (fderiv ℝ Th (c, s₀) (0, 1)) ≠ 0)
    (htw : deriv (D c) s₀ ≠ 0) :
    ∑ s ∈ Zb, (SignType.sign (L b s) : ℤ) * (SignType.sign (deriv (D b) s) : ℤ) =
      ∑ s ∈ Za, (SignType.sign (L a s) : ℤ) * (SignType.sign (deriv (D a) s) : ℤ) +
        2 * (SignType.sign (Tz (c, s₀) *
          planeDet (fderiv ℝ Th (c, s₀) (1, 0)) (fderiv ℝ Th (c, s₀) (0, 1))) : ℤ) := by
  obtain ⟨hDc0, r, hr, hwin⟩ :=
    exists_cusp_window hTh hνh hTz hνz hDeq hLeq hT0 hTz0 hdet htw
  set dd := deriv (D c) s₀ with hdd
  set cs := Tz (c, s₀) *
    planeDet (fderiv ℝ Th (c, s₀) (1, 0)) (fderiv ℝ Th (c, s₀) (0, 1)) with hcs
  have hddne : dd ≠ 0 := htw
  have hxy : x ≤ y := (hxs.trans hsy).le
  -- the window in the parameter
  obtain ⟨ε, hε, hεr, hεx, hεy⟩ : ∃ ε > 0, ε < r ∧ x < s₀ - ε ∧ s₀ + ε < y := by
    refine ⟨min (r / 2) (min ((s₀ - x) / 2) ((y - s₀) / 2)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (half_pos hr) (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · have := (min_le_right (r / 2) _).trans (min_le_left ((s₀ - x) / 2) ((y - s₀) / 2))
      linarith
    · have := (min_le_right (r / 2) _).trans (min_le_right ((s₀ - x) / 2) ((y - s₀) / 2))
      linarith
  set x₂ := s₀ - ε with hx₂
  set x₃ := s₀ + ε with hx₃
  have hx₂₃ : x₂ < x₃ := by linarith
  have hI : Icc x₂ x₃ ⊆ Icc x y := Icc_subset_Icc hεx.le hεy.le
  have hwinS : ∀ s ∈ Icc x₂ x₃, |s - s₀| < r := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hslice : ∀ u ∈ Icc a b, ContinuousOn (fun s => D u s) (Icc x y) := fun u hu =>
    hD.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hu, hs⟩
  have htime : ∀ s ∈ Icc x y, ContinuousOn (fun u => D u s) (Icc a b) := fun s hs =>
    hD.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, hs⟩
  -- in the window `D` is strictly monotone in the parameter
  have hmono : ∀ u ∈ Icc a b, |u - c| < r → StrictMonoOn (fun s => D u s * dd) (Icc x₂ x₃) := by
    intro u hu hur
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (((hslice u hu).mono hI).mul continuousOn_const) fun s hs => ?_
    rw [interior_Icc] at hs
    have h1 := (hwin (u, s) hur (hwinS s (Ioo_subset_Icc_self hs))).1
    have h2 : DifferentiableAt ℝ (D u) s := differentiableAt_of_deriv_ne_zero fun h => by
      simp only [h, zero_mul, lt_self_iff_false] at h1
    have h3 : deriv (fun s => D u s * dd) s = deriv (D u) s * dd := deriv_mul_const h2 dd
    rw [h3]
    exact h1
  -- the signs at the ends of the window at the time of the cusp
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have hcm := hmono c hcI (by simpa using hr)
  have hs₀I : s₀ ∈ Icc x₂ x₃ := ⟨by linarith, by linarith⟩
  have hc₂ : D c x₂ * dd < 0 := by
    have h1 := hcm ⟨le_rfl, hx₂₃.le⟩ hs₀I (show x₂ < s₀ by linarith)
    simpa only [hDc0, zero_mul] using h1
  have hc₃ : 0 < D c x₃ * dd := by
    have h1 := hcm hs₀I ⟨hx₂₃.le, le_rfl⟩ (show s₀ < x₃ by linarith)
    simpa only [hDc0, zero_mul] using h1
  -- and at the times near it
  have hcnhds : Icc a b ∈ 𝓝 c := Icc_mem_nhds hac hcb
  have hev₂ : ∀ᶠ u in 𝓝 c, D u x₂ * dd < 0 := by
    have h1 : ContinuousAt (fun u => D u x₂ * dd) c :=
      ((htime x₂ (hI ⟨le_rfl, hx₂₃.le⟩)).continuousAt hcnhds).mul continuousAt_const
    exact h1.eventually_lt continuousAt_const hc₂
  have hev₃ : ∀ᶠ u in 𝓝 c, 0 < D u x₃ * dd := by
    have h1 : ContinuousAt (fun u => D u x₃ * dd) c :=
      ((htime x₃ (hI ⟨hx₂₃.le, le_rfl⟩)).continuousAt hcnhds).mul continuousAt_const
    exact continuousAt_const.eventually_lt h1 hc₃
  obtain ⟨η₀, hη₀, hη₀'⟩ := Metric.eventually_nhds_iff.1 (hev₂.and hev₃)
  obtain ⟨η, hη, hηr, hηη, hηa, hηb⟩ : ∃ η > 0, η < r ∧ η < η₀ ∧ a < c - η ∧ c + η < b := by
    refine ⟨min (min (r / 2) (η₀ / 2)) (min ((c - a) / 2) ((b - c) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (half_pos hr) (half_pos hη₀)) (lt_min (by linarith) (by linarith))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₀)
    · have := (min_le_right (min (r / 2) (η₀ / 2)) _).trans
        (min_le_left ((c - a) / 2) ((b - c) / 2))
      linarith
    · have := (min_le_right (min (r / 2) (η₀ / 2)) _).trans
        (min_le_right ((c - a) / 2) ((b - c) / 2))
      linarith
  set um := c - η with hum
  set up := c + η with hup
  have hump : um ≤ up := by linarith
  have hmid : ∀ u ∈ Icc um up, |u - c| < r ∧ D u x₂ * dd < 0 ∧ 0 < D u x₃ * dd ∧ u ∈ Icc a b := by
    intro u hu
    have h1 : |u - c| ≤ η := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := hη₀' (show dist u c < η₀ by rw [Real.dist_eq]; linarith)
    exact ⟨by linarith, h2.1, h2.2, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  -- the crossing in the window at a time different from the time of the cusp
  have hcross : ∀ u ∈ Icc um up, u ≠ c → ∃ z, x₂ < z ∧ z < x₃ ∧ D u z = 0 ∧ deriv (D u) z ≠ 0 ∧
      (∀ s ∈ Icc x₂ x₃, D u s = 0 → s = z) ∧
      (SignType.sign (L u z) : ℤ) * (SignType.sign (deriv (D u) z) : ℤ) =
        (SignType.sign ((u - c) * cs) : ℤ) := by
    intro u hu hne'
    obtain ⟨hur, h2, h3, huI⟩ := hmid u hu
    have hm := hmono u huI hur
    have hcont : ContinuousOn (fun s => D u s * dd) (Icc x₂ x₃) :=
      ((hslice u huI).mono hI).mul continuousOn_const
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioo x₂ x₃, D u z * dd = 0 :=
      intermediate_value_Ioo hx₂₃.le hcont ⟨h2, h3⟩
    have hz0' : D u z = 0 := (mul_eq_zero.1 hz0).resolve_right hddne
    have hzI : z ∈ Icc x₂ x₃ := Ioo_subset_Icc_self hz
    have hw := hwin (u, z) hur (hwinS z hzI)
    have hd : deriv (D u) z ≠ 0 := fun h => by
      have h4 := hw.1
      simp only [h, zero_mul, lt_self_iff_false] at h4
    refine ⟨z, hz.1, hz.2, hz0', hd, fun s hs h0 => hm.injOn hs hzI ?_, ?_⟩
    · simp only [h0, hz0']
    · have hL := hw.2 hne' hz0'
      have h4 : 0 < (L u z * deriv (D u) z) * ((u - c) * cs) := by
        have h5 := mul_pos hL hw.1
        have h6 : L u z * ((u - c) * cs * dd) * (deriv (D u) z * dd) =
            (L u z * deriv (D u) z) * ((u - c) * cs) * dd ^ 2 := by ring
        rw [h6] at h5
        by_contra hcon
        rw [not_lt] at hcon
        have h7 := mul_nonpos_of_nonpos_of_nonneg hcon (sq_nonneg dd)
        exact absurd h5 (not_lt.2 h7)
      rw [← SignType.coe_mul, ← sign_mul]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [sign_pos hp, sign_pos hq]
      · rw [sign_neg hp, sign_neg hq]
  -- the four rectangles without the cusp, and their logarithms
  have haI : a ∈ Icc a b := ⟨le_rfl, (hac.trans hcb).le⟩
  have hbI : b ∈ Icc a b := ⟨(hac.trans hcb).le, le_rfl⟩
  have hxI : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hyI : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hrect : ∀ {u₁ u₂ x₁ y₁ : ℝ}, u₁ ≤ u₂ → x₁ ≤ y₁ → Icc u₁ u₂ ⊆ Icc a b → Icc x₁ y₁ ⊆ Icc x y →
      (∀ u ∈ Icc u₁ u₂, ∀ s ∈ Icc x₁ y₁, (u, s) ≠ (c, s₀)) →
      ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ ∀ u ∈ Icc u₁ u₂, ∀ s ∈ Icc x₁ y₁,
        Complex.exp (F (u, s)) = (D u s : ℂ) + (L u s : ℂ) * Complex.I := by
    intro u₁ u₂ x₁ y₁ h12 hxy₁ hsu hss hoff
    refine exists_log_rect h12 hxy₁ (hD.mono (prod_mono hsu hss))
      (hL.mono fun q hq => ⟨prod_mono hsu hss hq, fun h => hoff q.1 hq.1 q.2 hq.2 h⟩)
      fun u hu s hs => hne u (hsu hu) s (hss hs) (hoff u hu s hs)
  have hsub₁ : Icc a um ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have hsub₃ : Icc up b ⊆ Icc a b := Icc_subset_Icc (by linarith) le_rfl
  have hsubm : Icc um up ⊆ Icc a b := Icc_subset_Icc hηa.le hηb.le
  have hsubL : Icc x x₂ ⊆ Icc x y := Icc_subset_Icc le_rfl (by linarith)
  have hsubR : Icc x₃ y ⊆ Icc x y := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨F₁, hF₁c, hF₁⟩ := hrect hηa.le hxy hsub₁ Subset.rfl fun u hu s _ h => by
    have h1 : u = c := congrArg Prod.fst h
    have h2 := hu.2
    rw [h1] at h2
    linarith
  obtain ⟨F₃, hF₃c, hF₃⟩ := hrect hηb.le hxy hsub₃ Subset.rfl fun u hu s _ h => by
    have h1 : u = c := congrArg Prod.fst h
    have h2 := hu.1
    rw [h1] at h2
    linarith
  obtain ⟨FL, hFLc, hFL⟩ := hrect hump hεx.le hsubm hsubL fun u _ s hs h => by
    have h1 : s = s₀ := congrArg Prod.snd h
    have h2 := hs.2
    rw [h1] at h2
    linarith
  obtain ⟨FR, hFRc, hFR⟩ := hrect hump hεy.le hsubm hsubR fun u _ s hs h => by
    have h1 : s = s₀ := congrArg Prod.snd h
    have h2 := hs.1
    rw [h1] at h2
    linarith
  have humI₁ : um ∈ Icc a um := ⟨hηa.le, le_rfl⟩
  have hupI₃ : up ∈ Icc up b := ⟨le_rfl, hηb.le⟩
  have humIm : um ∈ Icc um up := ⟨le_rfl, hump⟩
  have hupIm : up ∈ Icc um up := ⟨hump, le_rfl⟩
  -- the time `a`, and from the time `a` to the time before the cusp
  have e1 := sum_sign_eq_floor_sub_of_log hF₁c hxy (hF₁ a ⟨le_rfl, hηa.le⟩) hsa hxa hya hZa
  have e2 := floor_sub_floor_eq_of_ends hF₁c hF₁c hηa.le hsub₁ (fun u hu => hF₁ u hu x hxI)
    (fun u hu => hF₁ u hu y hyI) hends
  -- the time before the cusp: outside the window and inside
  have e3L := floor_sub_floor_eq_of_exp_eq hF₁c hFLc (u := um) hεx.le fun s hs => by
    rw [hF₁ um humI₁ s (hsubL hs), hFL um humIm s hs]
  have e3R := floor_sub_floor_eq_of_exp_eq hF₁c hFRc (u := um) hεy.le fun s hs => by
    rw [hF₁ um humI₁ s (hsubR hs), hFR um humIm s hs]
  have e3W : ⌊(F₁ (um, x₂)).im / π - 1 / 2⌋ - ⌊(F₁ (um, x₃)).im / π - 1 / 2⌋ =
      (SignType.sign ((um - c) * cs) : ℤ) := by
    obtain ⟨z, hz1, hz2, hz0, hd, huniq, hsign⟩ := hcross um humIm (by linarith)
    rw [← hsign]
    exact floor_sub_floor_eq_of_log hF₁c hz1 hz2 (fun s hs => hF₁ um humI₁ s (hI hs)) hz0 hd huniq
  -- the time `b`, and from the time after the cusp to the time `b`
  have f1 := sum_sign_eq_floor_sub_of_log hF₃c hxy (hF₃ b ⟨hηb.le, le_rfl⟩) hsb hxb hyb hZb
  have f2 := floor_sub_floor_eq_of_ends hF₃c hF₃c hηb.le hsub₃ (fun u hu => hF₃ u hu x hxI)
    (fun u hu => hF₃ u hu y hyI) hends
  have f3L := floor_sub_floor_eq_of_exp_eq hF₃c hFLc (u := up) hεx.le fun s hs => by
    rw [hF₃ up hupI₃ s (hsubL hs), hFL up hupIm s hs]
  have f3R := floor_sub_floor_eq_of_exp_eq hF₃c hFRc (u := up) hεy.le fun s hs => by
    rw [hF₃ up hupI₃ s (hsubR hs), hFR up hupIm s hs]
  have f3W : ⌊(F₃ (up, x₂)).im / π - 1 / 2⌋ - ⌊(F₃ (up, x₃)).im / π - 1 / 2⌋ =
      (SignType.sign ((up - c) * cs) : ℤ) := by
    obtain ⟨z, hz1, hz2, hz0, hd, huniq, hsign⟩ := hcross up hupIm (by linarith)
    rw [← hsign]
    exact floor_sub_floor_eq_of_log hF₃c hz1 hz2 (fun s hs => hF₃ up hupI₃ s (hI hs)) hz0 hd huniq
  -- across the cusp, outside the window
  have m2 := floor_eq_of_log_of_forall_ne_zero hFLc hump
    (fun u hu => hFL u hu x₂ ⟨hεx.le, le_rfl⟩) fun u hu h => by
      have h1 := (hmid u hu).2.1
      simp only [h, zero_mul, lt_self_iff_false] at h1
  have m3 := floor_eq_of_log_of_forall_ne_zero hFRc hump
    (fun u hu => hFR u hu x₃ ⟨le_rfl, hεy.le⟩) fun u hu h => by
      have h1 := (hmid u hu).2.2.1
      simp only [h, zero_mul, lt_self_iff_false] at h1
  have mE := floor_sub_floor_eq_of_ends hFLc hFRc hump hsubm
    (fun u hu => hFL u hu x ⟨le_rfl, hεx.le⟩) (fun u hu => hFR u hu y ⟨hεy.le, le_rfl⟩) hends
  -- the two signs
  have sgm : (SignType.sign ((um - c) * cs) : ℤ) = -(SignType.sign cs : ℤ) := by
    have h1 : (um - c) * cs = -(η * cs) := by rw [hum]; ring
    rw [h1, Left.sign_neg, sign_mul, sign_pos hη, one_mul]
    simp
  have sgp : (SignType.sign ((up - c) * cs) : ℤ) = (SignType.sign cs : ℤ) := by
    have h1 : (up - c) * cs = η * cs := by rw [hup]; ring
    rw [h1, sign_mul, sign_pos hη, one_mul]
  rw [e1, f1]
  rw [sgm] at e3W
  rw [sgp] at f3W
  linarith

end AxisCrossings
