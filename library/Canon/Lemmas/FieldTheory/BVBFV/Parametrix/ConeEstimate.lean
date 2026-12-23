/-
Differences of an immersion near a point against a narrow cone of shifted fibres.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differences of an immersion near a point

An immersion of a manifold with boundary read in a chart extends smoothly across the wall.  Near a
point its differences are close to the differential applied to the difference of the coordinates,
so they are not normal to the image, and one which lies close to a multiple of a shifted normal
space keeps the sign of the first coordinate of the shift.

## Main results

* `BVBFV.eq_zero_of_orthogonal`: such a difference normal to the image is zero.
* `BVBFV.mul_apply_pos_of_near_cone`: the sign of the first coordinate.
* `BVBFV.exists_chartExtension`: the extended reading with its estimates.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F) {κ η : ℝ}
  {h ξ : EuclideanSpace ℝ (Fin (n + 1))} {u : F}

/-- A vector closer to `D h` than `κ ‖h‖` and normal to the range of `D` belongs to `h = 0`. -/
theorem eq_zero_of_orthogonal (hD : ∀ v, κ * ‖v‖ ≤ ‖D v‖) (hη : η < κ)
    (hu : ‖u - D h‖ ≤ η * ‖h‖) (horth : ∀ v, inner ℝ (D v) u = 0) : h = 0 := by
  have h1 : inner ℝ (D h) (D h) = inner ℝ (D h) (-(u - D h)) := by
    rw [neg_sub, inner_sub_right, horth h, sub_zero]
  have h2 := real_inner_le_norm (D h) (-(u - D h))
  rw [← h1, real_inner_self_eq_norm_sq, norm_neg] at h2
  have h3 : ‖D h‖ ≤ η * ‖h‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (D h)) with h0 | h0
    · rw [← h0]
      exact le_trans (norm_nonneg _) hu
    · exact le_trans (le_of_mul_le_mul_left (by nlinarith) h0) hu
  have h4 := hD h
  have : ‖h‖ ≤ 0 := by nlinarith [norm_nonneg h]
  exact norm_le_zero_iff.1 this

/-- If `u` is close to `D h` and some multiple `ρ u`, `ρ ≥ 0`, is close modulo the normal space to
`D ξ`, then `h` has the same sign of the first coordinate as `ξ`. -/
theorem mul_apply_pos_of_near_cone (hD : ∀ v, κ * ‖v‖ ≤ ‖D v‖) (hη0 : 0 ≤ η) (hη : η ≤ κ / 2)
    (hu : ‖u - D h‖ ≤ η * ‖h‖) {c s : F} {ρ ε δ : ℝ} (hρ : 0 ≤ ρ)
    (horth : ∀ v, inner ℝ (D v) c = 0) (hnear : ‖ρ • u + c - s‖ ≤ ε) (hs : ‖s - D ξ‖ ≤ δ)
    (hsmall : 2 * (ε + δ + η * ‖ξ‖) < κ * |ξ 0|) : 0 < ξ 0 * h 0 := by
  set v := ρ • h - ξ with hv
  have hsplit : D v = (ρ • u + c - s) - c + (s - D ξ) - ρ • (u - D h) := by
    rw [hv, map_sub, map_smul, smul_sub]
    abel
  have h1 : ‖D v‖ ^ 2 ≤ ‖D v‖ * (ε + δ + ρ * (η * ‖h‖)) := by
    calc ‖D v‖ ^ 2 = inner ℝ (D v) (D v) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (D v) ((ρ • u + c - s) + (s - D ξ) - ρ • (u - D h)) := by
          conv_lhs => arg 3; rw [hsplit]
          simp only [inner_add_right, inner_sub_right, horth v]
          ring
      _ ≤ ‖D v‖ * ‖(ρ • u + c - s) + (s - D ξ) - ρ • (u - D h)‖ := real_inner_le_norm _ _
      _ ≤ ‖D v‖ * (ε + δ + ρ * (η * ‖h‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans (add_le_add hnear hs)) ?_
          rw [norm_smul, Real.norm_of_nonneg hρ]
          exact mul_le_mul_of_nonneg_left hu hρ
  have h2 : ‖D v‖ ≤ ε + δ + ρ * (η * ‖h‖) := by
    rcases eq_or_lt_of_le (norm_nonneg (D v)) with h0 | h0
    · rw [← h0]
      have := (norm_nonneg (ρ • u + c - s)).trans hnear
      have := (norm_nonneg (s - D ξ)).trans hs
      positivity
    · exact le_of_mul_le_mul_left (by nlinarith) h0
  have h3 : ρ * ‖h‖ ≤ ‖v‖ + ‖ξ‖ := by
    calc ρ * ‖h‖ = ‖v + ξ‖ := by
          rw [hv, sub_add_cancel, norm_smul, Real.norm_of_nonneg hρ]
      _ ≤ ‖v‖ + ‖ξ‖ := norm_add_le _ _
  have h4 : κ / 2 * ‖v‖ ≤ ε + δ + η * ‖ξ‖ := by
    have := hD v
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_left h3 hη0]
  have h5 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hκ : 0 < κ := by
    have h0 : 0 ≤ ε + δ + η * ‖ξ‖ := by
      have := (norm_nonneg (ρ • u + c - s)).trans hnear
      have := (norm_nonneg (s - D ξ)).trans hs
      positivity
    by_contra hle
    nlinarith [abs_nonneg (ξ 0), not_lt.1 hle]
  have h6 : |v 0| < |ξ 0| := by nlinarith
  have hv0 : v 0 = ρ * h 0 - ξ 0 := by simp [hv]
  rw [hv0] at h6
  by_contra hle
  have h7 : ξ 0 * (ρ * h 0) ≤ 0 := by
    rw [← mul_assoc, mul_comm (ξ 0) ρ, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hρ (not_lt.1 hle)
  nlinarith [sq_lt_sq.2 h6, sq_nonneg (ρ * h 0)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **The extended reading.**  Near a point, an immersion read in the chart extends to a smooth
map of the whole space, injective in the derivative with a bound below, whose differences are as
close as wished to the derivative applied to the differences. -/
theorem exists_chartExtension [FiniteDimensional ℝ F] {e : M → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) (x₀ : M) {p : M}
    (hp : p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hinj : Function.Injective (mvfderiv (𝓡∂ (n + 1)) e p)) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → F) (κ : ℝ), 0 < κ ∧ ContDiff ℝ ∞ G ∧
      ∀ η > 0, ∃ r > 0,
        (∀ a ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ p) r ∩ range (𝓡∂ (n + 1)),
          a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
          G a = e ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) ∧
          ∀ v, fderiv ℝ G a v = mvfderiv (𝓡∂ (n + 1)) e ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)
            (tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)
              ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) v)) ∧
        ∀ a ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ p) r,
          (∀ v, κ * ‖v‖ ≤ ‖fderiv ℝ G a v‖) ∧
          ∀ b ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ p) r,
            ‖G b - G a - fderiv ℝ G a (b - a)‖ ≤ η * ‖b - a‖ := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  set g₀ := e ∘ φ.symm with hg₀
  have hrange : range I = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  obtain ⟨U, hU, hqU, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin' (I := I) hp)
  have hg : ContDiffOn ℝ ∞ g₀ (U ∩ range I) := by
    have h := ((he.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := I) x₀)
      fun _ _ => mem_univ _).mono hUt
    exact h.contDiffOn
  rw [hrange] at hg
  obtain ⟨g, O, hO, hqO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := g₀) (x := φ p)
    hg (hU.mem_nhds hqU)
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 (hO.inter hU) (φ p) ⟨hqO, hqU⟩
  let χ : ContDiffBump (φ p) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  set G : EuclideanSpace ℝ (Fin (n + 1)) → F := fun a => χ a • g a with hGdef
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun a => by
    by_cases ha : a ∈ Metric.ball (φ p) R
    · exact χ.contDiffAt.smul (hgc.contDiffAt (hO.mem_nhds (hRO ha).1))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ y in 𝓝 a, R / 2 ≤ dist y (φ p) := by
        have ha' : R / 2 < dist a (φ p) := by
          have := not_lt.1 (show ¬dist a (φ p) < R from ha)
          linarith
        exact ((continuous_id.dist continuous_const).continuousAt.eventually
          (lt_mem_nhds ha')).mono fun y hy => le_of_lt hy
      filter_upwards [hev] with y hy
      show χ y • g y = 0
      rw [χ.zero_of_le_dist hy, zero_smul]
  -- the values and derivatives on the half-space near the point
  have hval : ∀ a ∈ Metric.ball (φ p) (R / 4) ∩ range I,
      a ∈ φ.target ∧ G a = e (φ.symm a) ∧
        ∀ v, fderiv ℝ G a v = mvfderiv I e (φ.symm a)
          (tangentCoordChange I x₀ (φ.symm a) (φ.symm a) v) := by
    intro a ha
    have haR : a ∈ Metric.ball (φ p) R := Metric.ball_subset_ball (by linarith) ha.1
    have hat : a ∈ φ.target := hUt ⟨(hRO haR).2, ha.2⟩
    have hev : G =ᶠ[𝓝[range I] a] g₀ := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ha.1)] with y hy hy'
      show χ y • g y = g₀ y
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy'), one_smul]
      refine hgeq y (hRO (Metric.ball_subset_ball (by linarith) hy')).1 ?_
      rw [hrange] at hy
      exact hy
    refine ⟨hat, hev.self_of_nhdsWithin ha.2, fun v => ?_⟩
    have hq : φ.symm a ∈ φ.source := φ.map_target hat
    have hq' : φ.symm a ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
      rwa [← extChartAt_source (I := I)]
    have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (I' := I) (I'' := 𝓘(ℝ, F)) (f := φ.symm) (g := e) (s := range I) a
      (he.mdifferentiableAt (by simp)) (mdifferentiableWithinAt_extChartAt_symm hat)
      (I.uniqueMDiffOn _ ha.2)
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hq'
    rw [show φ (φ.symm a) = a from φ.right_inv hat] at h2
    rw [mfderivWithin_eq_fderivWithin, h2] at h1
    have h3 : fderiv ℝ G a = fderivWithin ℝ g₀ (range I) a := by
      rw [← hev.fderivWithin_eq_of_mem ha.2,
        ((hG.differentiable (by simp)) a).fderivWithin (I.uniqueDiffOn a ha.2)]
    rw [h3, hg₀]
    simp only [h1]
    rfl
  have hq0 : φ p ∈ Metric.ball (φ p) (R / 4) ∩ range I :=
    ⟨Metric.mem_ball_self (by positivity), mem_range_self _⟩
  have hinjG : Function.Injective (fderiv ℝ G (φ p)) := by
    intro v w hvw
    rw [(hval _ hq0).2.2, (hval _ hq0).2.2,
      φ.left_inv hp] at hvw
    have h := congrArg (tangentCoordChange I p x₀ p) (hinj hvw)
    rwa [tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩,
      tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩, tangentCoordChange_self hp,
      tangentCoordChange_self hp] at h
  obtain ⟨K, hK, hKlip⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ G (φ p)).toLinearMap (LinearMap.ker_eq_bot.2 hinjG)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : ∀ v, (K : ℝ)⁻¹ * ‖v‖ ≤ ‖fderiv ℝ G (φ p) v‖ := fun v => by
    have h := hKlip.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at h
    rw [inv_mul_le_iff₀ hK']
    exact h
  refine ⟨G, (K : ℝ)⁻¹ / 2, by positivity, hG, fun η hη => ?_⟩
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (fderiv ℝ G (φ p))
      (show 0 < min (η / 2) ((K : ℝ)⁻¹ / 2) by positivity)))
  refine ⟨min r (R / 4), by positivity, fun a ha =>
    hval a ⟨Metric.ball_subset_ball (min_le_right _ _) ha.1, ha.2⟩, fun a ha => ?_⟩
  have hclose : ∀ y ∈ Metric.ball (φ p) (min r (R / 4)),
      ‖fderiv ℝ G y - fderiv ℝ G (φ p)‖ ≤ min (η / 2) ((K : ℝ)⁻¹ / 2) := fun y hy => by
    have := hrsub (Metric.ball_subset_ball (min_le_left _ _) hy)
    rw [mem_preimage, mem_ball_iff_norm] at this
    exact this.le
  refine ⟨fun v => ?_, fun b hb => ?_⟩
  · have h1 := hlow v
    have h2 : ‖(fderiv ℝ G a - fderiv ℝ G (φ p)) v‖ ≤ (K : ℝ)⁻¹ / 2 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hclose a ha).trans (min_le_right _ _)) (norm_nonneg _))
    have h3 := norm_sub_norm_le (fderiv ℝ G (φ p) v) (fderiv ℝ G a v)
    rw [sub_apply, norm_sub_rev] at h2
    linarith
  · refine Convex.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ G a)
      (fun y _ => (hG.differentiable (by simp)) y) (fun y hy => ?_) (convex_ball _ _) ha hb
    have h1 := (hclose y hy).trans (min_le_left _ _)
    have h2 := (hclose a ha).trans (min_le_left _ _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ G y) (fderiv ℝ G (φ p))
      (fderiv ℝ G a)
    rw [norm_sub_rev (fderiv ℝ G (φ p)) (fderiv ℝ G a)] at h3
    linarith

end BVBFV
