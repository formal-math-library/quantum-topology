/-
The Gauss integral of a closed-up arc and an arc as a sum of Gauss double integrals of arcs.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcClosure
import Canon.Lemmas.Analysis.GaussLinking.Chains

/-!
# The Gauss integral of a closed-up arc

The closed-up curve of an arc runs along the arc, moves sideways, runs back along the translate of
the arc and moves back. So its Gauss integral with another arc is a sum of four Gauss double
integrals.

## Main results

* `GaussLinking.integral_gaussIntegrand_closeUp`: the sum of the four Gauss double integrals.
-/

open MeasureTheory Set

namespace GaussLinking

variable {α γ : ℝ → ℝ × ℝ × ℝ}

/-- The Gauss integral over an arc depends continuously on a moving point off the arc and a vector
at this point. -/
theorem continuous_integral_gaussIntegrand (hα : ContDiff ℝ 1 α) {x ξ : ℝ → ℝ × ℝ × ℝ}
    (hx : Continuous x) (hξ : Continuous ξ) (hne : ∀ s, ∀ v ∈ Icc (0:ℝ) 1, x s ≠ α v) :
    Continuous fun s => ∫ v in (0:ℝ)..1, gaussIntegrand (ξ s) (deriv α v) (x s - α v) := by
  set ρ : ℝ → ℝ := fun x => max 0 (min 1 x) with hρ
  have hρc : Continuous ρ := continuous_const.max (continuous_const.min continuous_id)
  have hρm : ∀ x, ρ x ∈ Icc (0:ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc : Continuous fun q : ℝ × ℝ =>
      gaussIntegrand (ξ q.1) (deriv α (ρ q.2)) (x q.1 - α (ρ q.2)) := by
    have h1 := hα.continuous_deriv le_rfl
    have h2 := hα.continuous
    have h3 : Continuous fun q : ℝ × ℝ => (ξ q.1, deriv α (ρ q.2), x q.1 - α (ρ q.2)) := by
      fun_prop
    exact continuousOn_gaussIntegrand.comp_continuous h3 fun q => sub_ne_zero.2 (hne _ _ (hρm _))
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun s v => gaussIntegrand (ξ s) (deriv α (ρ v)) (x s - α (ρ v))) hc 0 1).congr fun s =>
    intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  simp only [hρ, min_eq_right hv.2, max_eq_right hv.1]

theorem continuousOn_integral_gaussIntegrand (hα : ContDiff ℝ 1 α) {x ξ : ℝ → ℝ × ℝ × ℝ}
    (hx : Continuous x) (hξ : Continuous ξ)
    (hne : ∀ s ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, x s ≠ α v) :
    ContinuousOn (fun s => ∫ v in (0:ℝ)..1, gaussIntegrand (ξ s) (deriv α v) (x s - α v))
      (Icc 0 1) := by
  have hρc : Continuous fun x : ℝ => max 0 (min 1 x) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine (continuous_integral_gaussIntegrand hα (hx.comp hρc) (hξ.comp hρc) fun s =>
    hne _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).continuousOn.congr fun s hs => ?_
  simp only [Function.comp_apply, min_eq_right hs.2, max_eq_right hs.1]

/-- The Gauss integral over a piece of a curve that runs along an arc. -/
theorem integral_gaussIntegrand_piece (hα : ContDiff ℝ 1 α) (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ s ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, γ s ≠ α v) {c : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφm : ∀ u, φ u ∈ Icc (0:ℝ) 1) {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (hc : ∀ u ∈ Icc u₀ u₁, c u = γ (φ u)) :
    ∫ u in u₀..u₁, ∫ v in (0:ℝ)..1, gaussIntegrand (deriv c u) (deriv α v) (c u - α v) =
      ∫ s in φ u₀..φ u₁, ∫ v in (0:ℝ)..1, gaussIntegrand (deriv γ s) (deriv α v) (γ s - α v) := by
  have hg := continuousOn_integral_gaussIntegrand hα hγ.continuous (hγ.continuous_deriv le_rfl) hne
  have h1 : ∫ u in u₀..u₁, ∫ v in (0:ℝ)..1, gaussIntegrand (deriv c u) (deriv α v) (c u - α v) =
      ∫ u in u₀..u₁, ((fun s => ∫ v in (0:ℝ)..1,
        gaussIntegrand (deriv γ s) (deriv α v) (γ s - α v)) ∘ φ) u * deriv φ u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume u₁] with u hu' hmem
    rw [uIoc_of_le hu] at hmem
    have hnhds : Icc u₀ u₁ ∈ nhds u := Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hu')
    have hd : deriv c u = deriv φ u • deriv γ (φ u) := by
      have h2 : c =ᶠ[nhds u] fun u => γ (φ u) := Filter.mem_of_superset hnhds hc
      rw [h2.deriv_eq]
      exact ((hγ.differentiable one_ne_zero (φ u)).hasDerivAt.scomp u
        (hφ.differentiable one_ne_zero u).hasDerivAt).deriv
    rw [hd, hc u ⟨hmem.1.le, hmem.2⟩]
    simp only [gaussIntegrand_smul_left, intervalIntegral.integral_const_mul, Function.comp_apply]
    ring
  rw [h1]
  refine intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn (hg.mono ?_)
  rintro _ ⟨u, -, rfl⟩
  exact hφm u

/-- Near the middle of a half-period the cosine is at least one half. -/
theorem half_le_cos {x : ℝ} (hx : |x| ≤ Real.pi / 4) : 1 / 2 ≤ Real.cos x := by
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos x := by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx
  rw [Real.cos_pi_div_four] at h1
  have h2 : (1:ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  linarith

theorem closeParam_eq_one {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (3 / 8)) : closeParam t = 1 := by
  have hpi := Real.pi_pos
  have h := half_le_cos (x := Real.pi / 2 - 2 * Real.pi * t)
    (by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2])
  rw [Real.cos_pi_div_two_sub] at h
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem closeOffset_eq_one {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) : closeOffset t = 1 := by
  have hpi := Real.pi_pos
  have h := half_le_cos (x := Real.pi - 2 * Real.pi * t)
    (by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2])
  rw [Real.cos_pi_sub] at h
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem closeParam_eq_zero {t : ℝ} (ht : t ∈ Icc (5 / 8 : ℝ) (7 / 8)) : closeParam t = 0 := by
  have hpi := Real.pi_pos
  have h := half_le_cos (x := 2 * Real.pi * t - Real.pi - Real.pi / 2)
    (by rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2])
  rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi] at h
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- **The Gauss integral of a closed-up arc** with an arc is the sum of the Gauss double integrals
of its four pieces. -/
theorem integral_gaussIntegrand_closeUp (hα : ContDiff ℝ 1 α) (hγ : ContDiff ℝ 1 γ) (d : ℝ)
    (hne : ∀ u, ∀ v ∈ Icc (0:ℝ) 1, closeUp d γ u ≠ α v) :
    ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        gaussIntegrand (deriv (closeUp d γ) u) (deriv α v) (closeUp d γ u - α v) =
      arcPairing γ α - arcPairing (fun s => γ s + (0, d, 0)) α +
        (arcPairing (fun s => γ 1 + (0, d * s, 0)) α -
          arcPairing (fun s => γ 0 + (0, d * s, 0)) α) := by
  set K : ℝ → ℝ := fun u => ∫ v in (0:ℝ)..1,
    gaussIntegrand (deriv (closeUp d γ) u) (deriv α v) (closeUp d γ u - α v) with hK
  have hcu : ContDiff ℝ 1 (closeUp d γ) := contDiff_closeUp d hγ
  have hKc : Continuous K := continuous_integral_gaussIntegrand hα hcu.continuous
    (hcu.continuous_deriv le_rfl) hne
  have hp := closeUp_periodic d γ
  have hKp : Function.Periodic K 1 := fun u => by simp only [hK, hp u, periodic_deriv hp u]
  have hcP : ContDiff ℝ 1 closeParam := contDiff_infty.1 contDiff_closeParam 1
  have hcO : ContDiff ℝ 1 closeOffset := contDiff_infty.1 contDiff_closeOffset 1
  have hP0 : closeParam (-(1 / 8)) = 0 := by
    rw [← closeParam_periodic, closeParam_eq_zero]
    norm_num
  have hP1 : closeParam (1 / 8) = 1 := closeParam_eq_one (by norm_num)
  have hP3 : closeParam (3 / 8) = 1 := closeParam_eq_one (by norm_num)
  have hP5 : closeParam (5 / 8) = 0 := closeParam_eq_zero (by norm_num)
  have hO1 : closeOffset (1 / 8) = 0 := closeOffset_eq_zero_of_abs_le (by norm_num)
  have hO3 : closeOffset (3 / 8) = 1 := closeOffset_eq_one (by norm_num)
  have hO5 : closeOffset (5 / 8) = 1 := closeOffset_eq_one (by norm_num)
  have hO7 : closeOffset (7 / 8) = 0 := by
    rw [show (7 / 8 : ℝ) = -(1 / 8) + 1 by norm_num, closeOffset_periodic]
    exact closeOffset_eq_zero_of_abs_le (by norm_num)
  have hvd : ContDiff ℝ 1 fun s : ℝ => ((0, d * s, 0) : ℝ × ℝ × ℝ) := by fun_prop
  -- the four pieces
  have c1 : ∀ u ∈ Icc (-(1 / 8) : ℝ) (1 / 8), closeUp d γ u = γ (closeParam u) := fun u hu => by
    rw [closeUp, closeOffset_eq_zero_of_abs_le (abs_le.2 hu)]
    simp
  have c2 : ∀ u ∈ Icc (1 / 8 : ℝ) (3 / 8), closeUp d γ u = γ 1 + (0, d * closeOffset u, 0) :=
    fun u hu => by rw [closeUp, closeParam_eq_one hu]
  have c3 : ∀ u ∈ Icc (3 / 8 : ℝ) (5 / 8), closeUp d γ u = γ (closeParam u) + (0, d, 0) :=
    fun u hu => by rw [closeUp, closeOffset_eq_one hu, mul_one]
  have c4 : ∀ u ∈ Icc (5 / 8 : ℝ) (7 / 8), closeUp d γ u = γ 0 + (0, d * closeOffset u, 0) :=
    fun u hu => by rw [closeUp, closeParam_eq_zero hu]
  have e1 : ∫ u in (-(1 / 8) : ℝ)..(1 / 8), K u = arcPairing γ α := by
    refine (integral_gaussIntegrand_piece hα hγ (fun s hs v hv => ?_) hcP closeParam_mem_Icc
      (by norm_num) c1).trans (by rw [hP0, hP1]; rfl)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (a := -(1 / 8)) (b := 1 / 8) (by norm_num)
      hcP.continuous.continuousOn
      (show s ∈ Icc (closeParam (-(1 / 8))) (closeParam (1 / 8)) by rwa [hP0, hP1])
    exact c1 u hu ▸ hne u v hv
  have e2 : ∫ u in (1 / 8 : ℝ)..(3 / 8), K u = arcPairing (fun s => γ 1 + (0, d * s, 0)) α := by
    refine (integral_gaussIntegrand_piece hα (contDiff_const.add hvd) (fun s hs v hv => ?_) hcO
      closeOffset_mem_Icc (by norm_num) c2).trans (by rw [hO1, hO3]; rfl)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (a := 1 / 8) (b := 3 / 8) (by norm_num)
      hcO.continuous.continuousOn
      (show s ∈ Icc (closeOffset (1 / 8)) (closeOffset (3 / 8)) by rwa [hO1, hO3])
    exact c2 u hu ▸ hne u v hv
  have e3 : ∫ u in (3 / 8 : ℝ)..(5 / 8), K u = -arcPairing (fun s => γ s + (0, d, 0)) α := by
    refine (integral_gaussIntegrand_piece hα (hγ.add contDiff_const) (fun s hs v hv => ?_) hcP
      closeParam_mem_Icc (by norm_num) c3).trans
      (by rw [hP3, hP5, intervalIntegral.integral_symm]; rfl)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (a := 3 / 8) (b := 5 / 8) (by norm_num)
      hcP.continuous.continuousOn
      (show s ∈ Icc (closeParam (5 / 8)) (closeParam (3 / 8)) by rwa [hP3, hP5])
    exact c3 u hu ▸ hne u v hv
  have e4 : ∫ u in (5 / 8 : ℝ)..(7 / 8), K u = -arcPairing (fun s => γ 0 + (0, d * s, 0)) α := by
    refine (integral_gaussIntegrand_piece hα (contDiff_const.add hvd) (fun s hs v hv => ?_) hcO
      closeOffset_mem_Icc (by norm_num) c4).trans
      (by rw [hO5, hO7, intervalIntegral.integral_symm]; rfl)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (a := 5 / 8) (b := 7 / 8) (by norm_num)
      hcO.continuous.continuousOn
      (show s ∈ Icc (closeOffset (7 / 8)) (closeOffset (5 / 8)) by rwa [hO5, hO7])
    exact c4 u hu ▸ hne u v hv
  have hi : ∀ x y, IntervalIntegrable K volume x y := fun x y => hKc.intervalIntegrable x y
  have h1 := hKp.intervalIntegral_add_eq 0 (-(1 / 8))
  rw [zero_add, show (-(1 / 8) : ℝ) + 1 = 7 / 8 by norm_num] at h1
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (5 / 8)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (3 / 8)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (1 / 8)) (hi _ _), e1, e2, e3, e4]
  ring

end GaussLinking
