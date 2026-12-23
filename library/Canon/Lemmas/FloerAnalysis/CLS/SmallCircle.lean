/-
The jump of the indicator of the outside of a coordinate disc.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CirclePosition
import Canon.Lemmas.FloerAnalysis.CLS.Sides

/-!
# The outside of a coordinate disc

A coordinate circle runs anticlockwise round its centre, so the indicator of the outside of its
disc jumps by minus one across it.

## Main results

* `FloerAnalysis.hasJump_outside`: the jump of the indicator of the outside.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {o : S} {ε : ℝ}
  (hε : 0 < ε) (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target)

include hε hball in
/-- The velocity of a coordinate circle read in the chart at the centre. -/
theorem coordVelocity_coordCircle (θ : ℝ) :
    coordVelocity (coordCircle o ε) o (Circle.exp θ) =
      ε * (Complex.exp (θ * Complex.I) * Complex.I) := by
  refine (hasDerivAt_coordVelocity (contMDiff_coordCircle hε.le hball)
    (coordCircle_spec hε.le hball _).1).unique ?_
  simp only [(coordCircle_spec hε.le hball _).2, Circle.coe_exp]
  exact ((((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp.const_mul
    (ε : ℂ)).const_add _).congr_deriv (by simp)

open Classical in
/-- The indicator of the outside of the closed coordinate disc. -/
def outside (o : S) (ε : ℝ) : S → ℤ := fun p =>
  if p ∈ (chartAt ℂ o).symm '' closedBall (chartAt ℂ o o) ε then 0 else 1

include hε hball in
/-- The indicator of the outside jumps by minus one across the circle. -/
theorem hasJump_outside (θ : ℝ) : HasJump (outside o ε) (coordCircle o ε) θ (-1) := by
  set c := coordCircle o ε
  set z₀ := chartAt ℂ o o
  set e : ℂ := Complex.exp (θ * Complex.I)
  obtain ⟨hsrc, hval⟩ := coordCircle_spec hε.le hball (Circle.exp θ)
  rw [Circle.coe_exp] at hval
  have hval0 : chartAt ℂ o (sidePoint c θ 0) - z₀ = ε * e := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    rw [(chartAt ℂ (c (Circle.exp θ))).left_inv (mem_chart_source ℂ _)]
    simp [c, hval, z₀, e]
  have hd : HasDerivAt (fun η => chartAt ℂ o (sidePoint c θ η) - z₀) (-(ε * e)) 0 := by
    refine ((hasDerivAt_chartAt_sidePoint (c := c) hsrc).sub_const z₀).congr_deriv ?_
    rw [coordVelocity_coordCircle hε hball]
    linear_combination ((ε : ℂ) * e) * Complex.I_mul_I
  have hd2 := hd.norm_sq
  rw [hval0] at hd2
  have hee : inner ℝ ((ε : ℂ) * e) (-(ε * e)) = -ε ^ 2 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hee] at hd2
  have hnorm : ∀ᶠ η in 𝓝[≠] (0 : ℝ),
      η * (‖chartAt ℂ o (sidePoint c θ η) - z₀‖ ^ 2 - ε ^ 2) < 0 := by
    have hneg : 2 * -ε ^ 2 < 0 := by nlinarith [hε]
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd2).eventually (eventually_lt_nhds hneg),
      self_mem_nhdsWithin] with η hη (hne : η ≠ 0)
    rw [slope_def_field, hval0, sub_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hη
    have h : η * (‖chartAt ℂ o (sidePoint c θ η) - z₀‖ ^ 2 - ε ^ 2) =
        (‖chartAt ℂ o (sidePoint c θ η) - z₀‖ ^ 2 - ε ^ 2) / η * (η * η) := by field_simp
    rw [h]
    exact mul_neg_of_neg_of_pos hη (mul_self_pos.2 hne)
  have hs : ∀ᶠ η in 𝓝 (0 : ℝ), sidePoint c θ η ∈ (chartAt ℂ o).source :=
    (tendsto_sidePoint c θ).eventually ((chartAt ℂ o).open_source.mem_nhds hsrc)
  have hmem : ∀ p ∈ (chartAt ℂ o).source,
      p ∈ (chartAt ℂ o).symm '' closedBall z₀ ε ↔ ‖chartAt ℂ o p - z₀‖ ^ 2 ≤ ε ^ 2 :=
    fun p hp => by
    rw [sq_le_sq₀ (norm_nonneg _) hε.le, ← dist_eq_norm, ← mem_closedBall]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [(chartAt ℂ o).right_inv (hball hw)]
    · exact fun h => ⟨_, h, (chartAt ℂ o).left_inv hp⟩
  have hn0 : Tendsto (fun η : ℝ => -η) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun η (h : (0 : ℝ) < η) => neg_ne_zero.2 h.ne'⟩
  filter_upwards [hnorm.filter_mono (nhdsWithin_mono _ fun η hη => ne_of_gt hη),
    hn0.eventually hnorm, hs.filter_mono nhdsWithin_le_nhds,
    hn0.eventually (hs.filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin]
    with η h1 h2 h3 h4 (hη : (0 : ℝ) < η)
  have h5 : ‖chartAt ℂ o (sidePoint c θ η) - z₀‖ ^ 2 ≤ ε ^ 2 := by nlinarith
  have h6 : ¬‖chartAt ℂ o (sidePoint c θ (-η)) - z₀‖ ^ 2 ≤ ε ^ 2 := fun h => by nlinarith
  rw [outside, outside, if_pos ((hmem _ h3).2 h5), if_neg (mt (hmem _ h4).1 h6)]
  norm_num

end FloerAnalysis
