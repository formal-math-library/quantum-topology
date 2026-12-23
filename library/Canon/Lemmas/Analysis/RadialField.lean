import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Radial coordinates for a vector field

Let a vector field `ε` on `P × F` vanish on `P` and be the identity of `F` across `P`, to first
order.  In suitable coordinates it is the radial field `(t, y) ↦ (0, y)`.

Write `ε (σ, τ • ζ) = (τ • a, τ • ζ + τ ^ 2 • b)` with smooth functions `a` and `b` of `τ`, `σ` and
`ζ`.  The solutions of `σ' = a`, `ζ' = b` give curves `(σ, τ • ζ)` along which `ε` is `τ` times the
velocity, and a curve at another speed is again one of them.

## Main results

* `RadialField.exists_coordinates`: the coordinates.
-/

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal

noncomputable section

namespace RadialField

section Hadamard

variable {P F V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Hadamard's lemma with parameters.** -/
theorem exists_linear {G : P × F → V} (hG : ContDiff ℝ ∞ G) :
    ∃ N : P × F → F →L[ℝ] V, ContDiff ℝ ∞ N ∧ (∀ t y, G (t, y) = G (t, 0) + N (t, y) y) ∧
      ∀ t, N (t, 0) = (fderiv ℝ G (t, 0)).comp (inr ℝ P F) := by
  have hl : ∀ t y (r : ℝ), HasDerivAt (fun r : ℝ => ((t, r • y) : P × F)) (0, y) r := fun t y r =>
    (hasDerivAt_const r t).prodMk (((hasDerivAt_id r).smul_const y).congr_deriv (one_smul ℝ y))
  have hψ : ContDiff ℝ ∞ (Function.uncurry fun (z : P × F) (r : ℝ) =>
      (fderiv ℝ G (z.1, r • z.2)).comp (inr ℝ P F)) :=
    ((hG.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd))).clm_comp contDiff_const
  refine ⟨_, contDiff_intervalIntegral_of_contDiff hψ, fun t y => ?_, fun t => by simp⟩
  have hc : Continuous fun r : ℝ => (fderiv ℝ G (t, r • y)).comp (inr ℝ P F) :=
    hψ.continuous.comp ((continuous_const (y := ((t, y) : P × F))).prodMk continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ => ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hl t y r)))
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _), add_comm]
  simp only [Function.comp_apply, zero_smul, one_smul] at h
  exact sub_eq_iff_eq_add.1 h.symm

end Hadamard

section Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The solutions of a smooth equation near a point at small times, as a smooth map, and a
Lipschitz constant for the equation. -/
theorem exists_solution {v : ℝ × E → E} (hv : ContDiff ℝ ∞ v) (x₀ : E) :
    ∃ φ : ℝ × E → E, ContDiff ℝ ∞ φ ∧ (∀ x, φ (0, x) = x) ∧
      (∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ δ, ∀ τ ∈ Icc (-δ) δ, φ (τ, x) ∈ ball x₀ (1 / 2) ∧
        HasDerivAt (fun τ => φ (τ, x)) (v (τ, φ (τ, x))) τ) ∧
      ∃ K : ℝ≥0, ∀ τ ∈ Icc (-1 : ℝ) 1, LipschitzOnWith K (fun x => v (τ, x)) (closedBall x₀ 1) := by
  let χ : ContDiffBump ((0, x₀) : ℝ × E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hw : ContDiff ℝ ∞ fun u => χ u • v u := χ.contDiff.smul hv
  have hone {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) {x : E} (hx : x ∈ closedBall x₀ 1) :
      χ (τ, x) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero]
    exact ⟨abs_le.2 hτ, hx⟩)
  have hs : HasCompactSupport fun u => χ u • v u := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hw.lipschitzWith_of_hasCompactSupport hs (by simp)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hw.continuous
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -⟩ := SmoothFlow.exists_contDiff_flow_of_bounded
    (v := fun u : ℝ × E => ((1 : ℝ), χ u • v u)) (contDiff_const.prodMk hw)
    ((LipschitzWith.const (1 : ℝ)).prodMk hK) (C := ⟨max 1 C, by positivity⟩)
    (fun u => norm_prod_le_iff.2 ⟨norm_one.trans_le (le_max_left _ _),
      (hC u).trans (le_max_right _ _)⟩)
  have h1 (τ : ℝ) (x : E) : (Θ τ (0, x)).1 = τ := by
    have h (τ : ℝ) : HasDerivAt (fun τ => (Θ τ (0, x)).1 - τ) 0 τ :=
      (((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ (hΘd τ (0, x))).sub
        (hasDerivAt_id τ)).congr_deriv (by simp)
    have := is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) τ 0
    simpa [hΘ0, sub_eq_zero] using this
  have hφ : ContDiff ℝ ∞ fun p : ℝ × E => (Θ p.1 (0, p.2)).2 :=
    (hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd
  refine ⟨_, hφ, fun x => by simp [hΘ0], ?_, K, fun τ hτ =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hφ.continuous.tendsto' (0, x₀) x₀
      (by simp [hΘ0])).eventually (ball_mem_nhds _ one_half_pos))
    refine ⟨min 1 (δ / 2), ⟨by positivity, min_le_left _ _⟩, fun x hx τ hτ => ?_⟩
    have hτ1 : |τ| ≤ 1 ∧ |τ| ≤ δ / 2 := le_min_iff.1 (abs_le.2 hτ)
    have hx1 : dist x x₀ < δ / 2 := (mem_ball.1 hx).trans_le (min_le_right _ _)
    have h2 := hball (τ, x) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      constructor <;> linarith)
    refine ⟨h2, ?_⟩
    have h3 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ (hΘd τ (0, x))
    refine h3.congr_deriv ?_
    have h4 : Θ τ (0, x) = (τ, (Θ τ (0, x)).2) := Prod.ext (h1 τ x) rfl
    change χ (Θ τ (0, x)) • v (Θ τ (0, x)) = v (τ, (Θ τ (0, x)).2)
    rw [h4, hone (abs_le.1 hτ1.1) (mem_closedBall.2 (by linarith [mem_ball.1 h2])), one_smul]
  · have := hK.dist_le_mul (τ, x) (τ, y)
    simpa [hone hτ hx, hone hτ hy, Prod.dist_eq] using this

end Solution

section Coordinates

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Radial coordinates.** A vector field which vanishes on a subspace and is the identity across
it, to first order, is the radial field in suitable coordinates. -/
theorem exists_coordinates {ε : P × F → P × F} {s : P}
    (hε : ∀ᶠ x in 𝓝 (s, 0), ContDiffAt ℝ ∞ ε x) (h0 : ∀ᶠ t in 𝓝 s, ε (t, 0) = 0)
    (h1 : ∀ᶠ t in 𝓝 s, ∀ y, (fderiv ℝ ε (t, 0) (0, y)).2 = y) :
    ∃ Ψ : P × F → P × F, ContDiff ℝ ∞ Ψ ∧ (∀ᶠ t in 𝓝 s, Ψ (t, 0) = (t, 0)) ∧
      (∀ᶠ t in 𝓝 s, ∀ y, fderiv ℝ Ψ (t, 0) (0, y) = fderiv ℝ ε (t, 0) (0, y)) ∧
        ∀ᶠ x in 𝓝 (s, 0), fderiv ℝ Ψ x (0, x.2) = ε (Ψ x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  obtain ⟨ε', hε', heq⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hε
  obtain ⟨N, hN, hN1, hN0⟩ := exists_linear hε'
  obtain ⟨M, hM, hM1, -⟩ := exists_linear (contDiff_const.clm_comp hN :
    ContDiff ℝ ∞ fun x => (ContinuousLinearMap.snd ℝ P F).comp (N x))
  let v : ℝ × P × F → P × F := fun u =>
    ((N (u.2.1, u.1 • u.2.2) u.2.2).1, M (u.2.1, u.1 • u.2.2) u.2.2 u.2.2)
  have hv : ContDiff ℝ ∞ v := by
    have hu : ContDiff ℝ ∞ fun u : ℝ × P × F => (u.2.1, u.1 • u.2.2) :=
      contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)
    exact ((hN.comp hu).clm_apply contDiff_snd.snd).fst.prodMk
      (((hM.comp hu).clm_apply contDiff_snd.snd).clm_apply contDiff_snd.snd)
  obtain ⟨φ, hφ, hφ0, ⟨δ, hδ, hsol⟩, K, hK⟩ := exists_solution hv (s, 0)
  have hδ0 : 0 < δ := hδ.1
  set η : ℝ := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  -- solutions at the speed `r`
  have key {t : P} {w : F} (hw : (t, w) ∈ ball (s, (0 : F)) η) {r : ℝ} (hr : r ∈ Icc (-2 : ℝ) 2) :
      φ (η, (t, r • w)) = ((φ (r * η, (t, w))).1, r • (φ (r * η, (t, w))).2) := by
    have hw' : dist t s < η ∧ ‖w‖ < η := by
      simpa [Prod.dist_eq, dist_zero_right] using hw
    have hr' : |r| ≤ 2 := abs_le.2 hr
    have hmem : (t, w) ∈ ball (s, (0 : F)) δ := ball_subset_ball (by linarith) hw
    have hmem' : (t, r • w) ∈ ball (s, (0 : F)) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact ⟨by linarith [hw'.1], by nlinarith [hw'.2, norm_nonneg w, abs_nonneg r]⟩
    have hI {τ : ℝ} (hτ : τ ∈ Icc 0 η) : τ ∈ Icc (-δ) δ ∧ r * τ ∈ Icc (-δ) δ :=
      ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, abs_le.1 (by
        rw [abs_mul, abs_of_nonneg hτ.1]
        nlinarith [hτ.1, hτ.2, abs_nonneg r])⟩
    have hf {τ : ℝ} (hτ : τ ∈ Icc 0 η) := hsol _ hmem' τ (hI hτ).1
    have hg {τ : ℝ} (hτ : τ ∈ Icc 0 η) := hsol _ hmem (r * τ) (hI hτ).2
    have hc := hφ.continuous
    refine ODE_solution_unique_of_mem_Icc_right (v := fun τ x => v (τ, x))
      (s := fun _ => closedBall (s, 0) 1) (K := K) (a := 0) (b := η)
      (f := fun τ => φ (τ, (t, r • w)))
      (g := fun τ => ((φ (r * τ, (t, w))).1, r • (φ (r * τ, (t, w))).2))
      (fun τ hτ => hK τ ⟨by linarith [hτ.1], by linarith [hτ.2, hδ.2]⟩) (by fun_prop)
      (fun τ hτ => (hf (Ico_subset_Icc_self hτ)).2.hasDerivWithinAt)
      (fun τ hτ => ball_subset_closedBall (ball_subset_ball (by norm_num)
        (hf (Ico_subset_Icc_self hτ)).1)) (by fun_prop) (fun τ hτ => ?_) (fun τ hτ => ?_)
      (by simp [hφ0]) ⟨hη0.le, le_rfl⟩
    · have h := ((ContinuousLinearMap.fst ℝ P F).prod
        (r • ContinuousLinearMap.snd ℝ P F)).hasFDerivAt.comp_hasDerivAt τ
        ((hg (Ico_subset_Icc_self hτ)).2.scomp τ ((hasDerivAt_id τ).const_mul r))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp [v, smul_smul, mul_comm]
    · have h := (hg (Ico_subset_Icc_self hτ)).1
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at h
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact ⟨by linarith [h.1], by nlinarith [h.2, norm_nonneg (φ (r * τ, (t, w))).2]⟩
  let Ψ : P × F → P × F := fun x =>
    ((φ (η, (x.1, η⁻¹ • x.2))).1, η • (φ (η, (x.1, η⁻¹ • x.2))).2)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    have h : ContDiff ℝ ∞ fun x : P × F => φ (η, (x.1, η⁻¹ • x.2)) :=
      hφ.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.const_smul η⁻¹)))
    exact h.fst.prodMk (h.snd.const_smul η)
  have hray {t : P} {w : F} (hw : (t, w) ∈ ball (s, (0 : F)) η) {r : ℝ} (hr : r ∈ Icc (-2 : ℝ) 2) :
      Ψ (t, r • η • w) = ((φ (r * η, (t, w))).1, (r * η) • (φ (r * η, (t, w))).2) := by
    have h : η⁻¹ • r • η • w = r • w := by rw [smul_comm r, inv_smul_smul₀ hη0.ne']
    change ((φ (η, (t, η⁻¹ • r • η • w))).1, η • (φ (η, (t, η⁻¹ • r • η • w))).2) = _
    rw [h, key hw hr, smul_smul, mul_comm η]
  have hder {t : P} {w : F} (hw : (t, w) ∈ ball (s, (0 : F)) η) {r : ℝ} (hr : r ∈ Ioo (-2 : ℝ) 2) :
      fderiv ℝ Ψ (t, r • η • w) (0, η • w) = η • ((v (r * η, φ (r * η, (t, w)))).1,
        (φ (r * η, (t, w))).2 + (r * η) • (v (r * η, φ (r * η, (t, w)))).2) := by
    have hr2 : |r| ≤ 2 := abs_le.2 (Ioo_subset_Icc_self hr)
    have hmem : r * η ∈ Icc (-δ) δ := abs_le.1 (by
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [abs_nonneg r])
    have hs := (hsol _ (ball_subset_ball (by linarith) hw) _ hmem).2.scomp r
      ((hasDerivAt_id r).mul_const η)
    have h₁ : HasDerivAt (fun r : ℝ => Ψ (t, r • η • w)) (fderiv ℝ Ψ (t, r • η • w) (0, η • w)) r :=
      (hΨ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk
        (((hasDerivAt_id r).smul_const (η • w)).congr_deriv (one_smul ℝ _)))
    have h₂ : HasDerivAt (fun r : ℝ => Ψ (t, r • η • w)) _ r :=
      (((ContinuousLinearMap.fst ℝ P F).hasFDerivAt.comp_hasDerivAt r hs).prodMk
        (((hasDerivAt_id r).mul_const η).smul
          ((ContinuousLinearMap.snd ℝ P F).hasFDerivAt.comp_hasDerivAt r hs))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun r hr => hray hw (Ioo_subset_Icc_self hr))
    rw [h₁.unique h₂]
    simp [add_comm, smul_comm (r * η) η]
  have hgood : ∀ᶠ t in 𝓝 s, ε' (t, 0) = 0 ∧ fderiv ℝ ε' (t, 0) = fderiv ℝ ε (t, 0) ∧
      ∀ y, (fderiv ℝ ε' (t, 0) (0, y)).2 = y := by
    have h : Tendsto (fun t : P => (t, (0 : F))) (𝓝 s) (𝓝 (s, 0)) :=
      (Continuous.prodMk_left (0 : F)).tendsto s
    filter_upwards [h0, h1, h.eventually heq.eventuallyEq_nhds] with t h0 h1 h2
    exact ⟨h2.eq_of_nhds.trans h0, h2.fderiv_eq, by rwa [h2.fderiv_eq]⟩
  have hzero {t : P} (ht : t ∈ ball s η) : Ψ (t, 0) = (t, 0) := by
    simpa [hφ0] using hray (t := t) (w := 0) (by simpa [Prod.dist_eq, hη0] using ht) (r := 0)
      (by simp)
  refine ⟨Ψ, hΨ, eventually_of_mem (ball_mem_nhds s hη0) fun t => hzero, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds s hη0, hgood] with t ht ⟨_, h3, h4⟩ y
    have hy : 0 < ‖y‖ + 1 := by positivity
    set c := η / (‖y‖ + 1) with hc
    have hc0 : 0 < c := by positivity
    have hw : (t, c • y) ∈ ball (s, (0 : F)) η := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc0, hc, div_mul_eq_mul_div, div_lt_iff₀ hy]
      exact ⟨ht, by nlinarith⟩
    have h := hder hw (r := 0) (by simp)
    have h5 : ((v (0, (t, c • y))).1, c • y) = c • fderiv ℝ ε' (t, 0) (0, y) := by
      refine Prod.ext ?_ (congrArg (c • ·) (h4 y).symm)
      simp [v, hN0]
    rw [zero_mul, hφ0, zero_smul, zero_smul, add_zero, h5, h3] at h
    have h6 : ((0 : P), η • c • y) = η • c • ((0 : P), y) := by simp
    rw [h6, map_smul, map_smul] at h
    exact smul_right_injective _ hc0.ne' (smul_right_injective _ hη0.ne' h)
  · have hlim : Tendsto Ψ (𝓝 (s, 0)) (𝓝 (s, 0)) :=
      hΨ.continuous.tendsto' _ _ (hzero (mem_ball_self hη0))
    have hlim' : Tendsto (fun x : P × F => (x.1, η⁻¹ • x.2)) (𝓝 (s, 0)) (𝓝 (s, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hlim.eventually heq, hlim'.eventually (ball_mem_nhds _ hη0),
      hlim.eventually ((continuous_fst.tendsto _).eventually hgood)] with x h2 hw ⟨h3, _, h4⟩
    have h := hder hw (r := 1) (by norm_num)
    have hx : (x.1, (1 : ℝ) • η • η⁻¹ • x.2) = x := by rw [smul_inv_smul₀ hη0.ne', one_smul]
    rw [hx, smul_inv_smul₀ hη0.ne', one_mul] at h
    set X := φ (η, (x.1, η⁻¹ • x.2))
    have h5 : (N (X.1, η • X.2) X.2).2 = X.2 + η • (v (η, X)).2 := by
      have h6 := congrArg (fun A : F →L[ℝ] F => A X.2) (hM1 X.1 (η • X.2))
      rw [hN0] at h6
      refine h6.trans ?_
      change (fderiv ℝ ε' ((Ψ x).1, 0) (0, X.2)).2 + M (X.1, η • X.2) (η • X.2) X.2 = _
      rw [h4, map_smul]
      rfl
    rw [h, ← h2]
    change _ = ε' (X.1, η • X.2)
    rw [hN1, h3, zero_add, map_smul, ← h5]

end Coordinates

end RadialField

end
