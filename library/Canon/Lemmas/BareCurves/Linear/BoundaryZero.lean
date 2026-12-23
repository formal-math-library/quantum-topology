/-
Functions on a Riemann surface with one zero near a boundary point.
-/
import Canon.Lemmas.BareCurves.Linear.AntiPart
import Canon.Lemmas.BareCurves.Linear.LocalDensity

/-!
# Functions with one zero near a boundary point

Near each point of the boundary of a Riemann surface there is a smooth function with values in the
plane that is one away from the point, has a simple zero in the interior and no others, and turns
once round the origin along the boundary.

## Main result

* `BareCurves.exists_boundaryZero`.
-/

open Manifold Metric SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

namespace BareCurves

/-- The function in the plane: it is zero at one point of the half plane only. -/
private theorem eq_of_one_sub_eq_zero {r c : ℝ} (hr : 0 < r) (h1 : c ≤ 1) {z : ℂ} (hz : 0 ≤ z.im)
    (hc : c ≠ 1 → r < ‖z - r * Complex.I‖)
    (h : 1 - c * (2 * r * Complex.I / (z + r * Complex.I)) = 0) : z = r * Complex.I := by
  have h2 : z + r * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h3 : z = (r * (2 * c - 1) : ℝ) * Complex.I := by
    field_simp at h
    push_cast
    linear_combination h
  by_cases hc1 : c = 1
  · rw [h3, hc1]
    push_cast
    ring
  · have h4 := hc hc1
    have h5 : z - r * Complex.I = (r * (2 * (c - 1)) : ℝ) * Complex.I := by
      rw [h3]
      push_cast
      ring
    rw [h5, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith))] at h4
    have h6 : z.im = r * (2 * c - 1) := by
      rw [h3]
      simp
    nlinarith

/-- On the real line the function turns once round the origin. -/
private theorem one_sub_eq_or {r c : ℝ} (hr : 0 < r) (h0 : 0 ≤ c) {x : ℝ} (hc : x = 0 → c = 1) :
    let w : ℂ := 1 - c * (2 * r * Complex.I / (x + r * Complex.I))
    w = 1 ∨ x = 0 ∧ w = -1 ∨ x * w.im < 0 := by
  intro w
  have h2 : (x + r * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  rcases h0.eq_or_lt with h | h
  · left
    simp [w, ← h]
  by_cases hx : x = 0
  · right; left
    refine ⟨hx, ?_⟩
    have h3 : (r * Complex.I : ℂ) ≠ 0 := by simpa [hx] using h2
    simp only [w, hx, hc hx, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    rw [mul_assoc, mul_div_assoc, div_self h3]
    norm_num
  · right; right
    have h3 : (x ^ 2 + r ^ 2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.2 (by positivity)
    have h4 : (2 * r * Complex.I / (x + r * Complex.I) : ℂ) =
        (2 * r ^ 2 / (x ^ 2 + r ^ 2) : ℝ) + (2 * r * x / (x ^ 2 + r ^ 2) : ℝ) * Complex.I := by
      rw [div_eq_iff h2]
      push_cast
      field_simp
      linear_combination -r ^ 2 * x * Complex.I_mul_I
    have h5 : w = (1 - c * (2 * r ^ 2 / (x ^ 2 + r ^ 2)) : ℝ) +
        (-(c * (2 * r * x / (x ^ 2 + r ^ 2))) : ℝ) * Complex.I := by
      simp only [w, h4]
      push_cast
      ring
    rw [h5, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add,
      mul_one]
    have h6 : 0 < c * (2 * r / (x ^ 2 + r ^ 2)) * x ^ 2 := by positivity
    linear_combination h6

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- Holomorphic functions of the coordinate. -/
private theorem hasMFDerivAt_comp_chartCoord {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    {G : ℂ → ℂ} {c : ℂ} (h : HasDerivAt G c (chartCoord q p)) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => G (chartCoord q p)) p (c • chartDeriv q p) := by
  refine (h.hasFDerivAt.restrictScalars ℝ |>.hasMFDerivAt.comp p
    (hasMFDerivAt_chartCoord hp)).congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
  change chartDeriv q p v * c = c * chartDeriv q p v
  exact mul_comm _ _

/-- **Functions with one zero near a boundary point.** -/
theorem exists_boundaryZero {q : S} (hq : q ∈ (𝓡∂ 2).boundary S) {N : Set S} (hN : N ∈ 𝓝 q) :
    ∃ (g : S → ℂ) (p₀ : S), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ p, g p ≠ 1 → p ∈ N) ∧
      (∀ p, g p = 0 ↔ p = p₀) ∧ p₀ ∈ (𝓡∂ 2).interior S ∧
      (∀ᶠ p in 𝓝 p₀, antiPart g p = 0) ∧ partialDeriv g 1 p₀ ≠ 0 ∧ g q = -1 ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, g p = 1 ∨ p = q ∨ p ∈ (extChartAt (𝓡∂ 2) q).source ∧
        ((chartCoord q p).re - (chartCoord q q).re) * (g p).im < 0 := by
  obtain ⟨r₁, hr₁, hr₁c, hr₁N⟩ := exists_closedBall_subset_chartRegion q hN
  set x₀ := chartCoord q q with hx₀
  have hx₀i : x₀.im = 0 := chartCoord_im_eq_zero (mem_extChartAt_source q) hq
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, r₁ = 3 * r := ⟨r₁ / 3, by positivity, by ring⟩
  have hIr : ‖(r * Complex.I : ℂ)‖ = r := by simp [abs_of_pos hr]
  let χ : ContDiffBump (x₀ + r * Complex.I) :=
    ⟨6 / 5 * r, 3 / 2 * r, by positivity, by linarith⟩
  let ξ (z : ℂ) : ℂ := χ z * (2 * r * Complex.I / (z - x₀ + r * Complex.I))
  have hχ (z) (hz : z ∈ tsupport χ) : z - x₀ + r * Complex.I ≠ 0 ∧ z ∈ closedBall x₀ (3 * r) := by
    rw [χ.tsupport_eq, mem_closedBall, dist_eq_norm] at hz
    change ‖z - (x₀ + r * Complex.I)‖ ≤ 3 / 2 * r at hz
    constructor
    · intro h
      have h1 : z - (x₀ + r * Complex.I) = -2 * (r * Complex.I) := by linear_combination h
      rw [h1, norm_mul, hIr] at hz
      norm_num at hz
      linarith
    · rw [mem_closedBall, dist_eq_norm,
        show z - x₀ = (z - (x₀ + r * Complex.I)) + r * Complex.I by ring]
      refine (norm_add_le _ _).trans ?_
      linarith
  have hξχ : tsupport ξ ⊆ tsupport χ := closure_mono fun z hz h => hz (by simp [ξ, h])
  have hξ : ξ ∈ smoothTests ℂ (chartRegion q) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_,
      χ.hasCompactSupport.mono' (subset_closure.trans hξχ), fun z hz => hr₁c (hχ z (hξχ hz)).2⟩
    by_cases hz : z ∈ tsupport χ
    · have h1 : ContDiffAt ℂ ∞ (fun z => 2 * r * Complex.I / (z - x₀ + r * Complex.I)) z :=
        contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const) (hχ z hz).1
      exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt).mul (h1.restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [ξ, hw]
  -- the function
  let g (p : S) : ℂ := 1 - ofChart q ξ p
  have hg (p) (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) : g p = 1 - χ (chartCoord q p) *
      (2 * r * Complex.I / (chartCoord q p - x₀ + r * Complex.I)) :=
    congrArg (1 - ·) (ofChart_apply hp ξ)
  have hg1 (p) (hp : p ∉ (extChartAt (𝓡∂ 2) q).source) : g p = 1 := by
    simp [g, ofChart_of_notMem hp]
  have hgN (p) (hp : g p ≠ 1) : p ∈ N := by
    have h1 : ofChart q ξ p ≠ 0 := fun h => hp (by simp [g, h])
    obtain ⟨h2, h3⟩ := support_ofChart_subset q ξ h1
    exact hr₁N ⟨h2, (hχ _ (hξχ h3)).2⟩
  -- the zero
  have hz₀ : x₀ + r * Complex.I ∈
      BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q) := by
    refine ⟨by simp [hx₀i, hr], hr₁c ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hIr]
    linarith
  have hp₀ := chartCoord_chartPoint hz₀
  have hp₀s : chartPoint q (x₀ + r * Complex.I) ∈ (extChartAt (𝓡∂ 2) q).source :=
    (extChartAt (𝓡∂ 2) q).map_target (interior_subset (chartPoint_mem hz₀))
  have hχ1 (z : ℂ) (h : χ z ≠ 1) : r < ‖z - x₀ - r * Complex.I‖ := by
    by_contra! h1
    refine h (χ.one_of_mem_closedBall ?_)
    rw [mem_closedBall, dist_eq_norm, ← sub_sub]
    exact h1.trans (by change r ≤ 6 / 5 * r; linarith)
  have hrI : (r * Complex.I : ℂ) ≠ 0 := by simp [hr.ne']
  have hg0 (p) : g p = 0 ↔ p = chartPoint q (x₀ + r * Complex.I) := by
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
      · rw [hg p hp] at h
        have h1 := eq_of_one_sub_eq_zero hr χ.le_one (z := chartCoord q p - x₀)
          (by rw [Complex.sub_im, hx₀i, sub_zero]; exact (chartAt (EuclideanHalfSpace 2) q p).2)
          (hχ1 _) h
        rw [← h1, add_sub_cancel, chartPoint_chartCoord hp]
      · exact absurd ((hg1 p hp).symm.trans h) one_ne_zero
    · rintro rfl
      rw [hg _ hp₀s, hp₀, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
        add_sub_cancel_left, ← two_mul, mul_assoc, div_self (mul_ne_zero two_ne_zero hrI)]
      simp
  -- the derivative near the zero
  have hder : ∀ᶠ p in 𝓝 (chartPoint q (x₀ + r * Complex.I)), p ∈ (extChartAt (𝓡∂ 2) q).source ∧
      ∃ c : ℂ, c ≠ 0 ∧ HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g p (c • chartDeriv q p) := by
    have h1 : ∀ᶠ p in 𝓝 (chartPoint q (x₀ + r * Complex.I)), p ∈ (extChartAt (𝓡∂ 2) q).source ∧
        chartCoord q p ∈ ball (x₀ + r * Complex.I) (6 / 5 * r) :=
      Filter.Eventually.and ((isOpen_extChartAt_source q).mem_nhds hp₀s)
        ((contMDiffAt_chartCoord hp₀s).continuousAt.preimage_mem_nhds (by
          rw [hp₀]
          exact ball_mem_nhds _ (by positivity)))
    filter_upwards [h1.eventually_nhds] with p hp
    obtain ⟨hps, hpb⟩ := hp.self_of_nhds
    have h2 : chartCoord q p - x₀ + r * Complex.I ≠ 0 :=
      (hχ _ (subset_tsupport χ (by
        change χ (chartCoord q p) ≠ 0
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hpb)]
        exact one_ne_zero))).1
    have h3 : HasDerivAt (fun z : ℂ => 1 - 2 * r * Complex.I / (z - x₀ + r * Complex.I))
        (2 * (r * Complex.I) / (chartCoord q p - x₀ + r * Complex.I) ^ 2) (chartCoord q p) := by
      have h4 := (((hasDerivAt_id (chartCoord q p)).sub_const x₀).add_const (r * Complex.I)).inv h2
      refine ((h4.const_mul (2 * r * Complex.I)).const_sub 1).congr_deriv ?_
      simp only [id]
      ring
    refine ⟨hps, _, div_ne_zero (mul_ne_zero two_ne_zero hrI) (pow_ne_zero 2 h2),
      (hasMFDerivAt_comp_chartCoord hps h3).congr_of_eventuallyEq ?_⟩
    filter_upwards [hp] with p' ⟨h4, h5⟩
    rw [hg p' h4, χ.one_of_mem_closedBall (ball_subset_closedBall h5), Complex.ofReal_one, one_mul]
  refine ⟨g, chartPoint q (x₀ + r * Complex.I), contMDiff_const.sub (contMDiff_ofChart hξ), hgN,
    hg0, ?_, ?_, ?_, ?_, fun p hpb => ?_⟩
  · refine (BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas _ q)
      (by rwa [← extChartAt_source (𝓡∂ 2)])).2 ?_
    rw [toComplex_eq_chartCoord, hp₀]
    exact hz₀.1
  · filter_upwards [hder] with p ⟨hp, c, _, hc⟩
    ext v
    rw [antiPart_eq hc]
    change c * chartDeriv q p v + Complex.I * (c * chartDeriv q p (turn v)) = 0
    rw [chartDeriv_turn hp]
    linear_combination c * chartDeriv q p v * Complex.I_mul_I
  · obtain ⟨hp, c, hc0, hc⟩ := hder.self_of_nhds
    have h1 : partialDeriv g 1 (chartPoint q (x₀ + r * Complex.I)) =
        c * chartDeriv q (chartPoint q (x₀ + r * Complex.I)) (EuclideanSpace.single 1 1) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L (EuclideanSpace.single 1 1))
        hc.mfderiv
    rw [h1]
    refine mul_ne_zero hc0 fun h => ?_
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
      (chartDeriv_injective hp (h.trans (map_zero _).symm))
    simp at h2
  · rw [hg q (mem_extChartAt_source q), ← hx₀, sub_self, zero_add, mul_assoc,
      mul_div_assoc, div_self hrI]
    have h1 : χ x₀ = 1 := by
      by_contra h
      have h1 := hχ1 _ h
      rw [sub_self, zero_sub, norm_neg, hIr] at h1
      exact lt_irrefl _ h1
    rw [h1]
    norm_num
  · by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
    · have h1 : chartCoord q p - x₀ = ((chartCoord q p).re - x₀.re : ℝ) := by
        refine Complex.ext (by simp) ?_
        rw [Complex.sub_im, chartCoord_im_eq_zero hp hpb, hx₀i]
        simp
      have h2 := one_sub_eq_or hr (c := χ (chartCoord q p)) χ.nonneg
        (x := (chartCoord q p).re - x₀.re) fun h => by
          by_contra h3
          have h4 := hχ1 _ h3
          rw [h1, h, Complex.ofReal_zero, zero_sub, norm_neg, hIr] at h4
          exact lt_irrefl _ h4
      rw [← h1] at h2
      rw [← hg p hp] at h2
      refine h2.imp_right fun h => h.imp (fun h => ?_) fun h => ⟨hp, h⟩
      rw [h.1, Complex.ofReal_zero, sub_eq_zero] at h1
      rw [← chartPoint_chartCoord hp, h1, hx₀, chartPoint_chartCoord (mem_extChartAt_source q)]
    · exact .inl (hg1 p hp)

end BareCurves
