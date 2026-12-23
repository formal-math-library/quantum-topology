/-
The Dirichlet problem on a disc.
-/
import Mathlib.Analysis.Complex.Harmonic.Poisson

/-!
# The Dirichlet problem on a disc

The Poisson integral of a continuous function on a circle is harmonic in the disc and continuous up
to the circle.

## Main definition

* `BareCurves.Sheets.poisson φ r`: the harmonic function in the disc of radius `r` round `0` with
  the boundary values `φ`.

## Main results

* `BareCurves.Sheets.continuousOn_poisson`: continuity up to the circle.
* `BareCurves.Sheets.exists_analyticOnNhd_poisson`: it is the real part of a holomorphic function.
* `BareCurves.Sheets.abs_poisson_sub_le`: its oscillation near the centre.
-/

open Filter Metric Real Set Topology

noncomputable section

namespace BareCurves.Sheets

/-- The harmonic function in the disc of radius `r` round `0` with the boundary values `φ`. -/
def poisson (φ : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < r then circleAverage (poissonKernel 0 z • φ) 0 r else φ z

variable {φ φ' : ℂ → ℝ} {r : ℝ} {z : ℂ}

theorem poisson_of_mem_ball (hz : z ∈ ball 0 r) :
    poisson φ r z = circleAverage (poissonKernel 0 z • φ) 0 r :=
  if_pos (by simpa using hz)

theorem poisson_of_mem_sphere (hz : z ∈ sphere 0 r) : poisson φ r z = φ z :=
  if_neg (by simp [mem_sphere_zero_iff_norm.1 hz])

theorem continuousOn_poissonKernel (hz : z ∈ ball 0 r) :
    ContinuousOn (poissonKernel 0 z) (sphere 0 r) := by
  have hr : 0 < r := pos_of_mem_ball hz
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  have := continuousOn_herglotzRieszKernel_sphere hz
  rw [abs_of_pos hr] at this
  exact Complex.continuous_re.comp_continuousOn this

theorem circleIntegrable_poissonKernel (hz : z ∈ ball 0 r) (hφ : ContinuousOn φ (sphere 0 r)) :
    CircleIntegrable (poissonKernel 0 z • φ) 0 r :=
  ((continuousOn_poissonKernel hz).smul hφ).circleIntegrable (pos_of_mem_ball hz).le

theorem poissonKernel_nonneg {ζ : ℂ} (hz : z ∈ ball 0 r) (hζ : ζ ∈ sphere 0 r) :
    0 ≤ poissonKernel 0 z ζ := by
  have h1 : ‖z‖ < r := by simpa using hz
  have h2 : ‖ζ‖ = r := by simpa using hζ
  rw [poissonKernel_def, sub_zero, sub_zero, h2]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)

theorem circleAverage_poissonKernel (hz : z ∈ ball 0 r) :
    circleAverage (poissonKernel 0 z) 0 r = 1 := by
  have h : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (closedBall 0 r) :=
    fun x _ => InnerProductSpace.harmonicAt_const 1
  have := h.circleAverage_poissonKernel_smul hz
  rwa [show poissonKernel 0 z • (fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 z from
    funext fun x => by simp] at this

/-- The harmonic function is monotone in its boundary values. -/
theorem poisson_mono (hφ : ContinuousOn φ (sphere 0 r)) (hφ' : ContinuousOn φ' (sphere 0 r))
    (h : ∀ ζ ∈ sphere 0 r, φ ζ ≤ φ' ζ) (hz : z ∈ closedBall 0 r) :
    poisson φ r z ≤ poisson φ' r z := by
  rcases (mem_closedBall.1 hz).lt_or_eq with h1 | h1
  · have hz' : z ∈ ball 0 r := h1
    rw [poisson_of_mem_ball hz', poisson_of_mem_ball hz']
    refine circleAverage_mono (circleIntegrable_poissonKernel hz' hφ)
      (circleIntegrable_poissonKernel hz' hφ') fun ζ hζ => ?_
    rw [abs_of_pos (pos_of_mem_ball hz')] at hζ
    exact mul_le_mul_of_nonneg_left (h ζ hζ) (poissonKernel_nonneg hz' hζ)
  · rw [poisson_of_mem_sphere h1, poisson_of_mem_sphere h1]
    exact h z h1

theorem poisson_const (a : ℝ) : poisson (fun _ => a) r z = a := by
  by_cases h : ‖z‖ < r
  · have hz : z ∈ ball 0 r := by simpa using h
    have h1 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => a) (closedBall 0 r) :=
      fun x _ => InnerProductSpace.harmonicAt_const a
    rw [poisson_of_mem_ball hz, h1.circleAverage_poissonKernel_smul hz]
  · rw [poisson, if_neg h]

theorem poisson_add (hφ : ContinuousOn φ (sphere 0 r)) (hφ' : ContinuousOn φ' (sphere 0 r)) :
    poisson (φ + φ') r z = poisson φ r z + poisson φ' r z := by
  by_cases h : ‖z‖ < r
  · have hz : z ∈ ball 0 r := by simpa using h
    rw [poisson_of_mem_ball hz, poisson_of_mem_ball hz, poisson_of_mem_ball hz, smul_add,
      circleAverage_add (circleIntegrable_poissonKernel hz hφ)
        (circleIntegrable_poissonKernel hz hφ')]
  · rw [poisson, if_neg h, poisson, if_neg h, poisson, if_neg h, Pi.add_apply]

/-- The value at the centre is the mean of the boundary values. -/
theorem poisson_zero (hr : 0 < r) : poisson φ r 0 = circleAverage φ 0 r := by
  rw [poisson_of_mem_ball (mem_ball_self hr)]
  refine circleAverage_congr_sphere fun ζ hζ => ?_
  rw [abs_of_pos hr, mem_sphere_zero_iff_norm] at hζ
  have : poissonKernel 0 0 ζ = 1 := by
    rw [poissonKernel_def]
    simp [hζ, hr.ne']
  simp [this]

/-- The Poisson integral is the real part of a holomorphic function. -/
theorem exists_analyticOnNhd_poisson (hφ : ContinuousOn φ (sphere 0 r)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 r) ∧ ∀ z ∈ ball 0 r, poisson φ r z = (F z).re := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.2 hr, AnalyticOnNhd], by simp [ball_eq_empty.2 hr]⟩
  have h1 : CircleIntegrable φ 0 r := hφ.circleIntegrable hr.le
  have h2 : CircleIntegrable (fun ζ => (φ ζ : ℂ)) 0 r :=
    (Complex.continuous_ofReal.comp_continuousOn hφ).circleIntegrable hr.le
  refine ⟨_, analyticOnNhd_circleAverage_herglotzRieszKernel_smul h2, fun z hz => ?_⟩
  rw [re_circleAverage_herglotzRieszKernel_smul h1 hz, poisson_of_mem_ball hz,
    poissonKernel_eq_re_herglotzRieszKernel]

theorem abs_poissonKernel_sub_one_le {ζ : ℂ} (hz : z ∈ ball 0 r) (hζ : ζ ∈ sphere 0 r) :
    |poissonKernel 0 z ζ - 1| ≤ 2 * ‖z‖ / (r - ‖z‖) := by
  have h1 : ‖z‖ < r := by simpa using hz
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h2 := re_herglotzRieszKernel_le hζ hz
  have h3 := le_re_herglotzRieszKernel hζ hz
  have h4 : poissonKernel 0 z ζ = ((ζ - 0 + (z - 0)) / (ζ - 0 - (z - 0))).re := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
  rw [← h4, sub_zero] at h2 h3
  have h5 : (r + ‖z‖) / (r - ‖z‖) = 1 + 2 * ‖z‖ / (r - ‖z‖) := by
    field_simp [(sub_pos.2 h1).ne']
    ring
  have h6 : 1 - 2 * ‖z‖ / (r - ‖z‖) ≤ (r - ‖z‖) / (r + ‖z‖) := by
    have h7 : (r - ‖z‖) / (r + ‖z‖) = 1 - 2 * ‖z‖ / (r + ‖z‖) := by
      field_simp [(by linarith : r + ‖z‖ ≠ 0)]
      ring
    rw [h7]
    gcongr
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The oscillation of a bounded harmonic function near the centre of the disc. -/
theorem abs_poisson_sub_le (hφ : ContinuousOn φ (sphere 0 r)) {M : ℝ}
    (hM : ∀ ζ ∈ sphere 0 r, |φ ζ| ≤ M) (hz : z ∈ ball 0 r) :
    |poisson φ r z - poisson φ r 0| ≤ 2 * ‖z‖ / (r - ‖z‖) * M := by
  have hr := pos_of_mem_ball hz
  have h0 : CircleIntegrable φ 0 r := hφ.circleIntegrable hr.le
  have h1 : ‖z‖ < r := by simpa using hz
  rw [poisson_of_mem_ball hz, poisson_zero hr,
    ← circleAverage_sub (circleIntegrable_poissonKernel hz hφ) h0]
  have h2 : ∀ ζ ∈ sphere (0 : ℂ) |r|,
      |(poissonKernel 0 z • φ - φ) ζ| ≤ 2 * ‖z‖ / (r - ‖z‖) * M := by
    intro ζ hζ
    rw [abs_of_pos hr] at hζ
    have h3 : (poissonKernel 0 z • φ - φ) ζ = (poissonKernel 0 z ζ - 1) * φ ζ := by
      simp [sub_mul]
    rw [h3, abs_mul]
    exact mul_le_mul (abs_poissonKernel_sub_one_le hz hζ) (hM ζ hζ) (abs_nonneg _)
      (div_nonneg (by positivity) (by linarith))
  have h4 : CircleIntegrable (poissonKernel 0 z • φ - φ) 0 r :=
    (circleIntegrable_poissonKernel hz hφ).sub h0
  rw [abs_le]
  constructor
  · have := circleAverage_mono_on_of_le_circle h4.neg fun ζ hζ => (neg_le_abs _).trans (h2 ζ hζ)
    have h5 : circleAverage (-(poissonKernel 0 z • φ - φ)) 0 r =
        -circleAverage (poissonKernel 0 z • φ - φ) 0 r := by
      have := circleAverage_smul (a := (-1 : ℝ)) (f := poissonKernel 0 z • φ - φ) (c := 0) (R := r)
      simpa using this
    linarith
  · exact circleAverage_mono_on_of_le_circle h4 fun ζ hζ => (le_abs_self _).trans (h2 ζ hζ)

/-- The Poisson integral is continuous up to the circle. -/
theorem continuousOn_poisson (hφ : ContinuousOn φ (sphere 0 r)) :
    ContinuousOn (poisson φ r) (closedBall 0 r) := by
  intro ζ₀ hζ₀
  rcases (mem_closedBall.1 hζ₀).lt_or_eq with h1 | h1
  · obtain ⟨F, hF, hF'⟩ := exists_analyticOnNhd_poisson hφ
    have h2 : ball (0 : ℂ) r ∈ 𝓝 ζ₀ := isOpen_ball.mem_nhds h1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr (Complex.continuous_re.continuousAt.comp
      (hF ζ₀ h1).continuousAt) ?_
    filter_upwards [h2] with z hz using (hF' z hz).symm
  have hζ₀' : ζ₀ ∈ sphere 0 r := h1
  have hr : 0 ≤ r := by rw [← h1]; exact dist_nonneg
  rcases hr.eq_or_lt with rfl | hr
  · rw [closedBall_zero]
    rw [closedBall_zero, mem_singleton_iff] at hζ₀
    exact hζ₀ ▸ continuousWithinAt_singleton
  have hn : ‖ζ₀‖ = r := by simpa using h1
  rw [ContinuousWithinAt, Metric.tendsto_nhds, poisson_of_mem_sphere hζ₀']
  intro ε hε
  -- the boundary values near the point, and their bound
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hφ ζ₀ hζ₀') (ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hφ.sub continuousOn_const : ContinuousOn (fun ζ => φ ζ - φ ζ₀) (sphere 0 r))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ₀ hζ₀')
  have h3 : ∀ᶠ z in 𝓝 ζ₀, 4 * |r ^ 2 - ‖z‖ ^ 2| / δ ^ 2 * M < ε / 4 := by
    have : ContinuousAt (fun z : ℂ => 4 * |r ^ 2 - ‖z‖ ^ 2| / δ ^ 2 * M) ζ₀ := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp [hn]; positivity)
  have h4 : ∀ᶠ z in 𝓝 ζ₀, dist z ζ₀ < min (δ / 2) δ :=
    Metric.ball_mem_nhds _ (lt_min (by positivity) hδ)
  filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with z h5 h6 h7
  have h6' := h6.trans_le (min_le_left _ _)
  rcases (mem_closedBall.1 h7).lt_or_eq with h8 | h8
  · have hz : z ∈ ball 0 r := h8
    have hz' : ‖z‖ < r := by simpa using h8
    have hsub : poisson φ r z - φ ζ₀ = poisson (fun ζ => φ ζ - φ ζ₀) r z := by
      have := poisson_add (z := z) (φ' := fun _ => -φ ζ₀) hφ continuousOn_const
      rw [poisson_const] at this
      exact this.symm
    have hc : ContinuousOn (fun ζ => φ ζ - φ ζ₀) (sphere 0 r) := hφ.sub continuousOn_const
    have key : ∀ ψ : ℂ → ℝ, ContinuousOn ψ (sphere 0 r) →
        (∀ ζ ∈ sphere 0 r, ψ ζ ≤ |φ ζ - φ ζ₀|) → poisson ψ r z ≤ ε / 2 := by
      intro ψ hψ hψ'
      rw [poisson_of_mem_ball hz]
      have h9 : CircleIntegrable (fun ζ => ε / 4 * poissonKernel 0 z ζ + ε / 4) 0 r :=
        ((continuousOn_const.mul (continuousOn_poissonKernel hz)).add
          continuousOn_const).circleIntegrable hr.le
      have h10 : circleAverage (fun ζ => ε / 4 * poissonKernel 0 z ζ + ε / 4) 0 r = ε / 2 := by
        have h11 : ContinuousOn (fun ζ => ε / 4 * poissonKernel 0 z ζ) (sphere 0 r) :=
          continuousOn_const.mul (continuousOn_poissonKernel hz)
        rw [circleAverage_fun_add (h11.circleIntegrable hr.le)
          (continuousOn_const.circleIntegrable hr.le), circleAverage_const]
        have := circleAverage_smul (a := (ε / 4 : ℝ)) (f := poissonKernel 0 z) (c := 0) (R := r)
        rw [circleAverage_poissonKernel hz] at this
        have h11 : circleAverage (fun ζ => ε / 4 * poissonKernel 0 z ζ) 0 r = ε / 4 := by
          simpa [Pi.smul_def] using this
        rw [h11]
        ring
      rw [← h10]
      refine circleAverage_mono (circleIntegrable_poissonKernel hz hψ) h9 fun ζ hζ => ?_
      rw [abs_of_pos hr] at hζ
      have hP := poissonKernel_nonneg hz hζ
      have h12 : (poissonKernel 0 z • ψ) ζ ≤ poissonKernel 0 z ζ * |φ ζ - φ ζ₀| :=
        mul_le_mul_of_nonneg_left (hψ' ζ hζ) hP
      refine h12.trans ?_
      by_cases h13 : dist ζ ζ₀ < δ
      · have h14 := (hδ' hζ h13).le
        rw [Real.dist_eq] at h14
        nlinarith
      · have h14 : δ / 2 ≤ ‖ζ - z‖ := by
          have := dist_triangle ζ z ζ₀
          rw [dist_eq_norm ζ z] at this
          linarith [not_lt.1 h13]
        have h15 : poissonKernel 0 z ζ ≤ 4 * |r ^ 2 - ‖z‖ ^ 2| / δ ^ 2 := by
          rw [poissonKernel_def, sub_zero, sub_zero, mem_sphere_zero_iff_norm.1 hζ]
          calc (r ^ 2 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 ≤ |r ^ 2 - ‖z‖ ^ 2| / (δ / 2) ^ 2 := by
                gcongr
                exact le_abs_self _
            _ = 4 * |r ^ 2 - ‖z‖ ^ 2| / δ ^ 2 := by field_simp; ring
        have h16 : |φ ζ - φ ζ₀| ≤ M := hM ζ hζ
        calc poissonKernel 0 z ζ * |φ ζ - φ ζ₀| ≤ 4 * |r ^ 2 - ‖z‖ ^ 2| / δ ^ 2 * M :=
              mul_le_mul h15 h16 (abs_nonneg _) (by positivity)
          _ ≤ ε / 4 * poissonKernel 0 z ζ + ε / 4 := by nlinarith
    rw [Real.dist_eq, hsub, abs_lt]
    have h17 := key _ hc fun ζ _ => le_abs_self _
    have h18 := key (fun ζ => -(φ ζ - φ ζ₀)) hc.neg fun ζ _ => neg_le_abs _
    have h19 : poisson (fun ζ => -(φ ζ - φ ζ₀)) r z = -poisson (fun ζ => φ ζ - φ ζ₀) r z := by
      have h20 := poisson_add (z := z) hc hc.neg
      have h21 : ((fun ζ => φ ζ - φ ζ₀) + fun ζ => -(φ ζ - φ ζ₀)) = fun _ : ℂ => (0 : ℝ) :=
        funext fun ζ => by simp
      have h22 : (-fun ζ => φ ζ - φ ζ₀) = fun ζ => -(φ ζ - φ ζ₀) := rfl
      rw [h22, h21, poisson_const] at h20
      linarith
    constructor <;> linarith
  · rw [poisson_of_mem_sphere h8]
    have := hδ' h8 (h6.trans_le (min_le_right _ _))
    linarith

end BareCurves.Sheets
