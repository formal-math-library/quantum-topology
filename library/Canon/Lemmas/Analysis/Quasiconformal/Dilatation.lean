import Canon.Lemmas.Analysis.Quasiconformal.BallHomeomorph
import Mathlib.Order.LiminfLimsup

/-!
# The linear dilatation and bounded eccentricity

The upper limit, as the radius tends to zero, of the ratio of the outer to the inner radius of the
image of a sphere is below `H` only if the eccentricity is eventually at most `H`, and is at most
`H` if it is.
-/

open Set Metric Filter
open scoped Topology ENNReal

namespace Quasiconformal

variable {X : Type*} [PseudoMetricSpace X] {φ : X → X} {x : X} {H : ℝ}

/-- An upper limit of the ratio of outer and inner radius below `H` bounds the eccentricity. -/
theorem sphereDistortionAt_of_limsup_lt (hH : 0 ≤ H)
    (h : limsup (fun s => (⨆ y ∈ sphere x s, edist (φ y) (φ x)) /
      ⨅ y ∈ sphere x s, edist (φ y) (φ x)) (𝓝[>] (0 : ℝ)) < ENNReal.ofReal H) :
    SphereDistortionAt φ H x := by
  filter_upwards [eventually_lt_of_limsup_lt h] with s hs y z hy hz
  set a := ⨆ y ∈ sphere x s, edist (φ y) (φ x)
  set b := ⨅ y ∈ sphere x s, edist (φ y) (φ x)
  have hb : b ≠ ∞ := ((iInf₂_le z (mem_sphere.2 hz)).trans_lt (edist_lt_top _ _)).ne
  have hab : a ≤ ENNReal.ofReal H * b := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · rcases eq_or_ne a 0 with ha | ha
      · simp [ha]
      · rw [hb0, ENNReal.div_zero ha] at hs; exact absurd hs not_top_lt
    · exact (ENNReal.div_le_iff hb0 hb).1 hs.le
  have key : edist (φ y) (φ x) ≤ ENNReal.ofReal H * edist (φ z) (φ x) :=
    (le_iSup₂ (f := fun w _ => edist (φ w) (φ x)) y (mem_sphere.2 hy)).trans
      (hab.trans (mul_le_mul_right (iInf₂_le z (mem_sphere.2 hz)) _))
  rwa [edist_dist, edist_dist, ← ENNReal.ofReal_mul hH,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hH dist_nonneg)] at key

/-- Bounded eccentricity bounds the upper limit of the ratio of outer and inner radius. -/
theorem limsup_le_of_sphereDistortionAt (hH : 0 ≤ H) (h : SphereDistortionAt φ H x) :
    limsup (fun s => (⨆ y ∈ sphere x s, edist (φ y) (φ x)) /
      ⨅ y ∈ sphere x s, edist (φ y) (φ x)) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal H := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with s hs
  rcases (sphere x s).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · simp [he]
  refine ENNReal.div_le_of_le_mul (iSup₂_le fun y hy => ?_)
  by_cases hH0 : H = 0
  · have := hs y z (mem_sphere.1 hy) (mem_sphere.1 hz)
    rw [hH0, zero_mul] at this
    simp [edist_dist, le_antisymm this dist_nonneg]
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (hH.lt_of_ne' hH0)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun w => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (hH.lt_of_ne' hH0)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hw => ?_
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hH]
  exact ENNReal.ofReal_le_ofReal (hs y w (mem_sphere.1 hy) (mem_sphere.1 hw))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A linear dilatation bound in the ball gives one on the sphere**, in the form with upper
limits and with the measure of the space restricted to the ball. -/
theorem exists_limsup_bound_sphere (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (hn : 2 ≤ Module.finrank ℝ E) (K : ℝ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (c : E) (r : ℝ) (φ : ball c r ≃ₜ ball c r)
      (Φ : closedBall c r ≃ₜ closedBall c r) (ψ : sphere c r ≃ₜ sphere c r),
      (∀ x : ball c r, (Φ ⟨x, ball_subset_closedBall x.2⟩ : E) = φ x) →
      (∀ x : sphere c r, (Φ ⟨x, sphere_subset_closedBall x.2⟩ : E) = ψ x) →
      (∃ M : ℝ, ∀ x, limsup (fun s => (⨆ y ∈ sphere x s, edist (φ y) (φ x)) /
        ⨅ y ∈ sphere x s, edist (φ y) (φ x)) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal M) →
      (∀ᵐ x ∂μ.comap ((↑) : ball c r → E),
        limsup (fun s => (⨆ y ∈ sphere x s, edist (φ y) (φ x)) /
          ⨅ y ∈ sphere x s, edist (φ y) (φ x)) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal K) →
      ∀ x, limsup (fun s => (⨆ y ∈ sphere x s, edist (ψ y) (ψ x)) /
        ⨅ y ∈ sphere x s, edist (ψ y) (ψ x)) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal K' := by
  obtain ⟨H, hH, hs⟩ := exists_sphere_distortion μ hn (max K 0 + 1)
  have h0 : 0 ≤ max K 0 + 1 := add_nonneg (le_max_right _ _) zero_le_one
  refine ⟨H, zero_le_one.trans hH, fun c r φ Φ ψ hΦφ hΦψ ⟨M, hM⟩ hK x => ?_⟩
  refine limsup_le_of_sphereDistortionAt (zero_le_one.trans hH)
    (hs c r φ Φ ψ hΦφ hΦψ ⟨max M 0 + 1, fun y => ?_⟩ ?_ x)
  · refine sphereDistortionAt_of_limsup_lt (add_nonneg (le_max_right _ _) zero_le_one)
      ((hM y).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_))
    · linarith [le_max_right M 0]
    · linarith [le_max_left M 0]
  · have he := MeasurableEmbedding.subtype_coe (measurableSet_ball (x := c) (ε := r))
    have hK' : ∀ᵐ y ∂μ.restrict (ball c r), ∀ hy : y ∈ ball c r,
        limsup (fun s => (⨆ z ∈ sphere (⟨y, hy⟩ : ball c r) s, edist (φ z) (φ ⟨y, hy⟩)) /
          ⨅ z ∈ sphere (⟨y, hy⟩ : ball c r) s, edist (φ z) (φ ⟨y, hy⟩)) (𝓝[>] (0 : ℝ)) ≤
            ENNReal.ofReal K := by
      rw [← map_comap_subtype_coe measurableSet_ball μ, he.ae_map_iff]
      exact hK.mono fun y hy _ => hy
    filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_ball).1 hK'] with y hy hyb
    refine sphereDistortionAt_of_limsup_lt h0 ((hy hyb hyb).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_))
    · linarith [le_max_right K 0]
    · linarith [le_max_left K 0]

end Quasiconformal
