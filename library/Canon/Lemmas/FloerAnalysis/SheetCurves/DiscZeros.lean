/-
Holomorphic curves in the product of a part of the plane and a disc as zeros of polynomials.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Curves in the product with a disc

If a holomorphic curve in the product of a connected part of the plane and a disc does not come near
the boundary of the disc, it consists of the zeros of monic polynomials whose coefficients are
holomorphic functions on this part of the plane.

## Main result

* `FloerAnalysis.exists_coefficients_of_zeros`
-/

open Canon.Models.RiemannSphereOnePoint Filter Metric OnePoint SymmetricProductSpace Topology
open scoped Manifold

noncomputable section

namespace FloerAnalysis

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {N : ℂ → ℂ → ℕ∞} {Ω : Set ℂ} {r r' : ℝ}

/-- The curve in the product with the sphere. -/
theorem isSheetCurveAt_elim (hΩ : IsOpen Ω) (hr : r' < r)
    (hN : ∀ ζ ∈ Ω, ∀ w ∈ ball 0 r, ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (ζ, w) ∧
      (∃ᶠ x in 𝓝 (ζ, w), f x ≠ 0) ∧
        ∀ᶠ x in 𝓝 (ζ, w), N x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2)
    (h0 : ∀ ζ ∈ Ω, ∀ w ∈ ball 0 r, r' < ‖w‖ → N ζ w = 0) {ζ : ℂ} (hζ : ζ ∈ Ω) (p : OnePoint ℂ) :
    IsSheetCurveAt (fun ζ p => p.elim 0 fun w => if ‖w‖ < r then N ζ w else 0) (ζ, p) := by
  have h1 (w : ℂ) : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) w = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero
  have h2 (x : ℂ × ℂ) : ∃ᶠ _ in 𝓝 x, (1 : ℂ) ≠ 0 :=
    (Eventually.of_forall fun _ => one_ne_zero).frequently
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨chartInfty, IsManifold.subset_maximalAtlas chartInfty_mem_atlas,
      by simp [chartInfty_source], fun _ => 1, analyticAt_const, h2 _, ?_⟩
    have h3 : chartInfty ∞ = 0 := by rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
    have h4 : ∀ᶠ x : ℂ × ℂ in 𝓝 (ζ, chartInfty ∞), r * ‖x.2‖ < 1 := by
      rw [h3]
      exact (by fun_prop : Continuous fun x : ℂ × ℂ => r * ‖x.2‖).continuousAt.eventually_lt_const
        (by simp)
    filter_upwards [h4] with x hx
    rw [h1, chartInfty_symm_apply]
    rcases eq_or_ne x.2 0 with h5 | h5
    · rw [h5, sphereInv_zero]
      rfl
    · rw [sphereInv_coe_of_ne h5]
      refine if_neg fun h6 => ?_
      rw [norm_inv, inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 h5)] at h6
      linarith
  | coe w =>
    by_cases hw : ‖w‖ < r
    · obtain ⟨f, hf, hf0, hfN⟩ := hN ζ hζ w (mem_ball_zero_iff.2 hw)
      refine ⟨chartZero, IsManifold.subset_maximalAtlas chartZero_mem_atlas,
        by simp [chartZero_source], f, by simpa using hf, by simpa using hf0, ?_⟩
      rw [chartZero_coe]
      filter_upwards [hfN, continuous_snd.norm.continuousAt.eventually_lt_const hw] with x h3 h4
      exact (if_pos h4).trans h3
    · refine ⟨chartZero, IsManifold.subset_maximalAtlas chartZero_mem_atlas,
        by simp [chartZero_source], fun _ => 1, analyticAt_const, h2 _, ?_⟩
      rw [chartZero_coe]
      filter_upwards [continuous_fst.continuousAt.eventually_mem (hΩ.mem_nhds hζ),
        continuous_snd.norm.continuousAt.eventually_const_lt (hr.trans_le (not_lt.1 hw))]
        with x h3 h4
      rw [h1]
      exact ite_eq_right_iff.2 fun h5 => h0 _ h3 _ (mem_ball_zero_iff.2 h5) h4

/-- **Curves in the product with a disc** are zeros of monic polynomials with holomorphic
coefficients. -/
theorem exists_coefficients_of_zeros (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hr : r' < r)
    (hN : ∀ ζ ∈ Ω, ∀ w ∈ ball 0 r, ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (ζ, w) ∧
      (∃ᶠ x in 𝓝 (ζ, w), f x ≠ 0) ∧
        ∀ᶠ x in 𝓝 (ζ, w), N x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2)
    (h0 : ∀ ζ ∈ Ω, ∀ w ∈ ball 0 r, r' < ‖w‖ → N ζ w = 0) :
    ∃ (k : ℕ) (e : ℂ → Fin k → ℂ), DifferentiableOn ℂ e Ω ∧ ∀ ζ ∈ Ω,
      (∀ w ∈ (monicPolynomial (e ζ)).roots, ‖w‖ ≤ r') ∧
        ∀ w ∈ ball 0 r, N ζ w = (monicPolynomial (e ζ)).roots.count w := by
  classical
  obtain rfl | ⟨ζ₁, h1⟩ := Ω.eq_empty_or_nonempty
  · exact ⟨0, 0, differentiableOn_empty, by simp⟩
  set N' : ℂ → OnePoint ℂ → ℕ∞ := fun ζ p => p.elim 0 fun w => if ‖w‖ < r then N ζ w else 0
  have hN' (ζ : ℂ) (hζ : ζ ∈ Ω) (p : OnePoint ℂ) : IsSheetCurveAt N' (ζ, p) :=
    isSheetCurveAt_elim hΩ hr hN h0 hζ p
  have hinf (ζ : ℂ) : N' ζ ∞ = 0 := rfl
  have hcoe (ζ w : ℂ) : N' ζ w = if ‖w‖ < r then N ζ w else 0 := rfl
  have htop (p : OnePoint ℂ) : N' ζ₁ p ≠ ⊤ := by
    obtain ⟨d, u, -, -, hu⟩ := exists_tuple_of_isSheetCurveAt (hN' ζ₁ h1)
    rw [← hu ⟨∞, by simp [hinf]⟩ p]
    exact ENat.natCast_ne_top _
  obtain ⟨h2, -, u, hu, huN⟩ := exists_mdifferentiableOn_of_isSheetCurveAt hΩ hc hN' h1 htop rfl
  have hcount (ζ : ℂ) (hζ : ζ ∈ Ω) (p : OnePoint ℂ) : ((points (u ζ)).count p : ℕ∞) = N' ζ p :=
    huN ζ hζ (h2 ζ hζ ⟨∞, by simp [hinf]⟩) p
  have hmem (ζ : ℂ) (hζ : ζ ∈ Ω) (p : OnePoint ℂ) (hp : p ∈ points (u ζ)) :
      ∃ w : ℂ, p = w ∧ ‖w‖ < r ∧ N ζ w ≠ 0 := by
    have h3 : N' ζ p ≠ 0 := by
      rw [← hcount ζ hζ p]
      exact_mod_cast (Multiset.count_pos.2 hp).ne'
    induction p using OnePoint.rec with
    | infty => exact (h3 rfl).elim
    | coe w =>
      rw [hcoe] at h3
      exact ⟨w, rfl, by_contra fun h4 => h3 (if_neg h4), fun h4 => h3 (by rw [h4, ite_self])⟩
  refine ⟨_, fun ζ => coefficients chartZero (u ζ), fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have h3 : u ζ ∈ (chart chartZero).source := fun p hp => by
      obtain ⟨w, rfl, -⟩ := hmem ζ hζ p hp
      simp [chartZero_source]
    have h4 := (mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin _ → ℂ)) (chart_mem_atlas_symmetricProduct
      (IsManifold.subset_maximalAtlas chartZero_mem_atlas)) h3).comp ζ
        (hu.mdifferentiableAt (hΩ.mem_nhds hζ))
    exact (mdifferentiableAt_iff_differentiableAt.1 h4).differentiableWithinAt
  · rw [roots_monicPolynomial_coefficients]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hw
      obtain ⟨w, rfl, h3, h4⟩ := hmem ζ hζ p hp
      rw [chartZero_coe]
      exact not_lt.1 fun h5 => h4 (h0 ζ hζ w (mem_ball_zero_iff.2 h3) h5)
    · have h3 : ((points (u ζ)).map chartZero).map (↑) = points (u ζ) := by
        rw [Multiset.map_map]
        refine (Multiset.map_congr rfl fun p hp => ?_).trans (Multiset.map_id _)
        obtain ⟨w, rfl, -⟩ := hmem ζ hζ p hp
        simp
      rw [← Multiset.count_map_eq_count' _ _ OnePoint.coe_injective, h3, hcount ζ hζ, hcoe,
        if_pos (mem_ball_zero_iff.1 hw)]

end FloerAnalysis
