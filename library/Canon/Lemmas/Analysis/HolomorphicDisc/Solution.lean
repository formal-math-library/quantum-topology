/-
The discs of solutions are holomorphic.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Family
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The discs of solutions

A solution `f` of the equation of small discs with the point `p` and the velocity `v` gives the
disc `p + t v + w(t)`, where `w` is the potential of `f`. It is enough to know that the translates
of `f` depend smoothly on the time: then the disc is smooth and it is holomorphic.

## Main results

* `HolomorphicDisc.fderiv_I_of_translate`: the equation of holomorphic discs.
-/

open MeasureTheory Set Metric ContinuousLinearMap Complex FloerAnalysis
open scoped ENNReal Topology ContDiff

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {J : W → W →L[ℝ] W} {r R ρ : ℝ} {p v : W}
  {φ : ℂ → Lp W 4 (volume : Measure ℂ)}

/-- **The discs of solutions are holomorphic.** -/
theorem fderiv_I_of_translate (hg : IsSmoothFibreFamily (fun z => coefficient J (retract z)) r)
    (hR : R ≤ 1 / 2) (hφ : ContDiffOn ℝ ∞ φ (ball 0 R))
    (harg : ‖argument W ((ρ, 0, p, v), φ 0)‖ < r) (he : discMap J ((ρ, 0, p, v), φ 0) = φ 0)
    (htr : ∀ t ∈ ball (0 : ℂ) R, φ t = translate t (φ 0))
    (hJ : ContinuousOn (fun t => J (ρ • (p + t • v + potential (φ t) 0))) (ball 0 R)) {t₀ : ℂ}
    (ht₀ : t₀ ∈ ball (0 : ℂ) R) :
    fderiv ℝ (fun t => p + t • v + potential (φ t) 0) t₀ I =
      J (ρ • (p + t₀ • v + potential (φ t₀) 0))
        (fderiv ℝ (fun t => p + t • v + potential (φ t) 0) t₀ 1) := by
  set u : ℂ → W := fun t => p + t • v + potential (φ t) 0 with hu
  set f := φ 0
  have hJu : ContinuousOn (fun t => J (ρ • u t)) (ball 0 R) := hJ
  have hus : ContDiffOn ℝ ∞ u (ball 0 R) := by
    refine ContDiffOn.add (ContDiff.contDiffOn (by fun_prop)) ?_
    exact (BoundedContinuousFunction.evalCLM ℝ (0 : ℂ) ∘L potential).contDiff.comp_contDiffOn hφ
  have hpot : EqOn (potential f) (fun t => u t - (p + t • v)) (ball 0 R) := fun t ht => by
    simp only [hu, htr t ht, potential_translate, zero_add, add_sub_cancel_left]
  have hP : ContDiffOn ℝ ∞ (potential f) (ball 0 R) :=
    (hus.sub (ContDiff.contDiffOn (by fun_prop))).congr hpot
  -- the solution vanishes off the unit disc
  have hfe := coeFn_discMap hg harg
  rw [he] at hfe
  have hf1 : ∀ᵐ z, 1 < ‖z‖ → f z = 0 := hfe.mono fun z h1 hz => by
    have h2 : 1 ≤ ‖retract z + 0‖ := by
      rw [add_zero]
      rcases le_total ‖z‖ 3 with h | h
      · rw [retract_of_norm_le h]
        exact hz.le
      · rw [norm_retract_of_le h]
        norm_num
    rw [h1, coefficient_of_one_le (x := ((ρ, 0, p, v), potential f z)) h2]
    rfl
  have hae := ae_eq_fderiv_potential hf1 isOpen_ball (ball_subset_ball
      (hR.trans (by norm_num) : R ≤ 1))
    (hP.of_le (by simp))
  have hdu : ∀ t ∈ ball (0 : ℂ) R, ∀ a, fderiv ℝ u t a = a • v + fderiv ℝ (potential f) t a := by
    intro t ht a
    have h1 : HasFDerivAt (fun t : ℂ => p + t • v + potential f t)
        ((lsmul ℝ ℂ).flip v + fderiv ℝ (potential f) t) t :=
      (((lsmul ℝ ℂ).flip v).hasFDerivAt.const_add p).add ((hP.contDiffAt
        (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have h2 : u =ᶠ[𝓝 t] fun t => p + t • v + potential f t := by
      filter_upwards [isOpen_ball.mem_nhds ht] with t' ht'
      rw [hpot ht', add_sub_cancel]
    rw [(h1.congr_of_eventuallyEq h2).fderiv]
    rfl
  have hdc : ∀ a, ContinuousOn (fun t => fderiv ℝ u t a) (ball 0 R) := fun a =>
    (hus.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply continuousOn_const
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball (hdc I) (hJu.clm_apply (hdc 1)) ht₀
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae, hfe] with t h1 h2 ht
  obtain ⟨h3, h4⟩ := h1 ht
  have ht' : ‖t‖ < R := mem_ball_zero_iff.1 ht
  rw [retract_of_norm_le (ht'.le.trans (hR.trans (by norm_num))), indicator_of_mem
      (mem_closedBall_zero_iff.2
      (ht'.le.trans (hR.trans (by norm_num)))),
    coefficient] at h2
  simp only [add_zero] at h2
  rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (ht'.le.trans hR)), one_smul, ← h3,
    ← h4, show p + t • v + potential f t = u t by rw [hpot ht, add_sub_cancel]] at h2
  rw [hdu t ht, hdu t ht, one_smul]
  refine smul_right_injective W I_ne_zero ?_
  simp only [smul_add, smul_smul, I_mul_I, neg_one_smul]
  rw [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, lsmul_apply,
    add_comm v, add_assoc, add_right_inj] at h2
  rw [h2, neg_add_cancel_left, add_comm v]

end HolomorphicDisc
