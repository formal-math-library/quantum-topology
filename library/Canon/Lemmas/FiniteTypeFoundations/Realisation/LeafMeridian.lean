import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.Topology.WindingZeros

/-!
# A meridian of a new leaf of fission

In the ball in which fission cuts an edge there is a closed curve around the annulus of the first
new leaf that meets neither the band of the edge nor the places of the new leaves.

## Main results

* `FiniteTypeFoundations.exists_leafMeridian`: the curve.
-/

open Set Topology Filter Clasper
open scoped Real

noncomputable section

namespace FiniteTypeFoundations

/-- The function whose zeros are the ellipse in the plane `y = 1/10` through the points with
`x = 1/4` and `x = 7/4` at height zero. -/
private def meridianFun (K : ℝ) (p : Space) : ℂ :=
  ⟨((p 0 - 1 / 4) * (p 0 - 7 / 4) + K * p 2 ^ 2 + (p 1 - 1 / 10) ^ 2) /
    (p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1),
    2 * (p 1 - 1 / 10) / (p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1)⟩

variable {K : ℝ}

private theorem denom_pos (hK : 0 ≤ K) (p : Space) :
    0 < p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1 := by positivity

private theorem continuous_meridianFun (hK : 0 ≤ K) : Continuous (meridianFun K) := by
  have h := fun p => (denom_pos hK p).ne'
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) h)
      (Continuous.div (by fun_prop) (by fun_prop) h))

private theorem meridianFun_eq_zero (hK : 0 ≤ K) {p : Space} (h : meridianFun K p = 0) :
    p 1 = 1 / 10 ∧ K * p 2 ^ 2 = (p 0 - 1 / 4) * (7 / 4 - p 0) := by
  have h0 := (denom_pos hK p).ne'
  have h1 := (div_eq_zero_iff.1 (congrArg Complex.im h)).resolve_right h0
  have h2 := (div_eq_zero_iff.1 (congrArg Complex.re h)).resolve_right h0
  have h3 : p 1 = 1 / 10 := by linarith
  rw [h3] at h2
  exact ⟨h3, by linarith⟩

private theorem tendsto_meridianFun (hK : 1 ≤ K) :
    Tendsto (meridianFun K) (cocompact _) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Tendsto (fun p : Space => 20 / (‖p‖ + 1)) (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h4
  have h0 := denom_pos (zero_le_one.trans hK) p
  have hn : ‖p‖ ^ 2 + 1 ≤ p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (p 2)]
  have hp : ∀ i, |p i| ≤ ‖p‖ := fun i => PiLp.norm_apply_le p i
  have e1 : (meridianFun K p - 1).re =
      (-(2 * p 0) - p 1 / 5 + (7 / 16 + 1 / 100 - 1)) / (p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1) := by
    simp only [meridianFun, Complex.sub_re, Complex.one_re]
    field_simp
    ring
  have e2 : (meridianFun K p - 1).im =
      2 * (p 1 - 1 / 10) / (p 0 ^ 2 + p 1 ^ 2 + K * p 2 ^ 2 + 1) := by
    simp only [meridianFun, Complex.sub_im, Complex.one_im, sub_zero]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [e1, e2, abs_div, abs_div, abs_of_pos h0, ← add_div, div_le_div_iff₀ h0 (by positivity)]
  have b1 : |-(2 * p 0) - p 1 / 5 + (7 / 16 + 1 / 100 - 1)| ≤ 3 * ‖p‖ + 1 := by
    have h1 := abs_le.1 (hp 0)
    have h2 := abs_le.1 (hp 1)
    exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have b2 : |2 * (p 1 - 1 / 10)| ≤ 2 * ‖p‖ + 1 := by
    have h2 := abs_le.1 (hp 1)
    exact abs_le.2 ⟨by linarith [h2.1, h2.2], by linarith [h2.1, h2.2]⟩
  nlinarith [norm_nonneg p, sq_nonneg (‖p‖ - 1), mul_le_mul_of_nonneg_right (add_le_add b1 b2)
    (add_nonneg (norm_nonneg p) zero_le_one)]

/-- The band of the edge is turned by a positive angle over the range of the curve. -/
private theorem exists_le_sin :
    ∃ δ > 0, ∀ x ≥ (1 / 4 : ℝ), δ ≤ Real.sin (π / 2 * Real.smoothTransition x) := by
  have h1 := Real.smoothTransition.pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨Real.sin (π / 2 * Real.smoothTransition (1 / 4)), Real.sin_pos_of_pos_of_lt_pi
    (by positivity) ?_, fun x hx => Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_⟩
  · nlinarith [Real.pi_pos, Real.smoothTransition.le_one (1 / 4)]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos, Real.smoothTransition.le_one x]
  · exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hx) (by positivity)

/-- **A meridian of a new leaf.** In the ball in which an edge is cut there is a compact set away
from the band of the edge and from the places of the new leaves that every simply connected set
with the core of the first leaf meets. -/
theorem exists_leafMeridian : ∃ Z : Set Space, IsCompact Z ∧ Disjoint Z fissionBand ∧
    (∀ b, Disjoint Z (fissionLoop b)) ∧
    ∀ {W : Type} [TopologicalSpace W] [T2Space W] {φ : Space → W}, IsOpenEmbedding φ →
      ∀ (U : Set W) [SimplyConnectedSpace U], (∀ t, φ (hopfCircle false 1 t) ∈ U) →
        ∃ p ∈ Z, φ p ∈ U := by
  obtain ⟨δ, hδ, hsin⟩ := exists_le_sin
  obtain ⟨K, hK, hKδ⟩ : ∃ K : ℝ, 1 ≤ K ∧ 100 ≤ K * δ ^ 2 :=
    ⟨max 1 (100 / δ ^ 2), le_max_left _ _, by
      have := le_max_right 1 (100 / δ ^ 2)
      rwa [div_le_iff₀ (by positivity)] at this⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  -- the range of the first coordinate
  have hx : ∀ p : Space, meridianFun K p = 0 → p 0 ∈ Icc (1 / 4 : ℝ) (7 / 4) := fun p hp => by
    have h := (meridianFun_eq_zero hK0 hp).2
    have h1 : 0 ≤ (p 0 - 1 / 4) * (7 / 4 - p 0) := h ▸ by positivity
    constructor <;> nlinarith
  have hband : Disjoint {p | meridianFun K p = 0} fissionBand := by
    rw [disjoint_left]
    rintro p hp ⟨u, -, h1, h2⟩
    obtain ⟨h3, h4⟩ := meridianFun_eq_zero hK0 hp
    have h5 := hsin _ (hx p hp).1
    rw [h3] at h1
    have h6 : (1 / 10) ^ 2 ≤ u ^ 2 := by
      rw [h1, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg u) (Real.cos_sq_le_one _)
    have h7 : 1 ≤ K * p 2 ^ 2 := by
      rw [h2, neg_sq, mul_pow]
      have h8 : δ ^ 2 ≤ Real.sin (π / 2 * Real.smoothTransition (p 0)) ^ 2 := by gcongr
      calc 1 ≤ K * δ ^ 2 * (1 / 10) ^ 2 := by linarith
        _ ≤ K * Real.sin (π / 2 * Real.smoothTransition (p 0)) ^ 2 * u ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg (p 0 - 1)]
  refine ⟨{p | meridianFun K p = 0}, ?_, hband, fun b => ?_, fun {W} _ _ φ hφ U _ hU => ?_⟩
  · obtain ⟨C, hC, hCs⟩ := mem_cocompact.1 ((tendsto_meridianFun hK).eventually_ne one_ne_zero)
    exact hC.of_isClosed_subset (isClosed_singleton.preimage (continuous_meridianFun hK0))
      fun p hp => not_not.1 fun h => hCs h hp
  · refine disjoint_union_right.2 ⟨?_, hband.mono_right fun p hp => hp.1⟩
    rw [disjoint_left]
    rintro p hp ⟨r, hr, t, rfl⟩
    obtain ⟨h3, h4⟩ := meridianFun_eq_zero hK0 hp
    cases b
    · simp [hopfCircle] at h3 h4
      have h5 : r ^ 2 = (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
        linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq t
      rcases h4 with h4 | h4
      · rw [h3, sub_eq_zero.1 h4] at h5
        nlinarith [hr.1]
      · rw [h3, ← sub_eq_zero.1 h4] at h5
        nlinarith [hr.1, hr.2]
    · simp [hopfCircle] at h3
  · let P : ℝ → ℝ := fun t => 1 + 7 / 16 + 1 / 100 + Real.sin t / 5
    let w : ℝ → ℂ := fun t =>
      ⟨2 + Real.cos t * P t + Real.sin t / 5, Real.sin t * P t - Real.cos t / 5⟩
    have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))
    have hc : Continuous fun t : ℝ => hopfCircle false 1 (t + π) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    refine TorusWinding.exists_eq_zero_mem hφ (continuous_meridianFun hK0) (tendsto_meridianFun hK)
      (A := fun t => hopfCircle false 1 (t + π)) (w := w) hc ?_ (fun t => hU _) hw ?_
      (fun t => ?_) fun t => ⟨1 / 2, by norm_num, ?_⟩
    · simp [hopfCircle]
    · simp [w, P]
    · show 0 < 2 + Real.cos t * P t + Real.sin t / 5
      simp only [P]
      nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t, Real.neg_one_le_sin t,
        Real.sin_le_one t]
    · have h1 := Real.sin_sq_add_cos_sq t
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        simp [meridianFun, hopfCircle, w, P]
        linear_combination (-(7 / 16 + 1 / 100 + Real.sin t / 5) / 2) * h1
      · rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]
        simp [meridianFun, hopfCircle, w, P]
        linear_combination (1 / 10) * h1

end FiniteTypeFoundations

end
