/-
A holomorphic map near a disc does not differ from it mainly at the ends.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.NearbyStrips.CrossingLines
import Canon.Lemmas.FloerAnalysis.NearbyStrips.EndCoordinates
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Tube

/-!
# No escape to the ends

We compare a holomorphic disc with a holomorphic map of a slightly narrower strip that is near it.
At an end of the disc there are holomorphic coordinates in which the two tori are products of lines
with different directions. In them the difference of the two maps is holomorphic, and nearly real on
the two edges, up to different turns. So its mean square over a long part of the strip is controlled
by the imaginary parts on the edges, up to a small part of the mean square over a longer part.

## Main results

* `FloerAnalysis.NearbyStrips.exists_end_le`
-/

open Complex Filter FloerAnalysis.TR FloerAnalysis.GenericCurves HeegaardFloer MeasureTheory Metric
open Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- Cut-offs of long intervals, with small slopes. -/
private theorem exists_slow_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ L ≥ 1, ∀ T : ℝ, ∃ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Icc (T - 2 * L) (T + 2 * L) ∧
    (∀ t ∈ Icc (T - L) (T + L), χ t = 1) ∧ (∀ t, χ t ^ 2 ≤ 1) ∧
    ∀ t, |χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t| ≤ C * L⁻¹ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hf2 : ContDiff ℝ ∞ (deriv fun t => f t ^ 2) := (contDiff_infty_iff_deriv.1 (hf.pow 2)).2
  have h1 : Continuous fun t => |f t * deriv f t| + |deriv (deriv fun t => f t ^ 2) t| :=
    (hf.continuous.mul (hf.continuous_deriv (by simp))).abs.add (hf2.continuous_deriv (by simp)).abs
  have h2 : HasCompactSupport fun t => f t ^ 2 :=
    f.hasCompactSupport.comp_left (g := fun x => x ^ 2) (by simp)
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support
    (f.hasCompactSupport.mul_right.norm.add h2.deriv.deriv.norm)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun L hL T => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have h3 {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
      deriv (fun t => φ ((t - T) / L)) = fun t => deriv φ ((t - T) / L) / L := funext fun t => by
    have h4 := (hφ ((t - T) / L)).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const T).div_const L)
    exact h4.deriv.trans (by ring)
  refine ⟨fun t => f ((t - T) / L), by fun_prop, closure_minimal (fun t ht => ?_) isClosed_Icc,
    fun t ht => f.one_of_mem_closedBall ?_, fun t => pow_le_one₀ f.nonneg f.le_one, fun t => ?_⟩
  · have h4 : (t - T) / L ∈ ball (0 : ℝ) 2 := f.support_eq ▸ ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hL0, div_lt_iff₀ hL0, abs_lt] at h4
    constructor <;> linarith
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hL0]
    exact (div_le_one hL0).2 (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have h4 : deriv (deriv fun t => f ((t - T) / L) ^ 2) t =
        deriv (deriv fun t => f t ^ 2) ((t - T) / L) / L / L := by
      rw [h3 (φ := fun t => f t ^ 2) ((hf.pow 2).differentiable (by simp)), deriv_div_const,
        h3 (hf2.differentiable (by simp))]
    rw [h3 (hf.differentiable (by simp)), h4, abs_div, ← mul_div_assoc, abs_div, abs_div,
      abs_of_pos hL0, ← add_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ ((le_abs_self _).trans (hC ((t - T) / L))))
      (inv_nonneg.2 hL0.le)
    exact add_le_add_right (div_le_self (abs_nonneg _) hL) _

/-- Near a line the imaginary part of a coordinate is small. -/
private theorem abs_im_le {g : ℕ} {M M₀ : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {c : ℂ} (hc : ‖c‖ = 1)
    {k : Fin g} (hM₀ : ∀ v ∈ realVectors g, (c * M₀ v k).im = 0) {K ε : ℝ} (hK : ‖M₀‖ ≤ K)
    (hM : ‖M - M₀‖ ≤ ε) {D h : Fin g → ℂ} (hD : ‖h - M D‖ ≤ ε * ‖D‖) :
    |(c * h k).im| ≤ K * ‖TorusChart.coordIm g D‖ + 2 * ε * ‖D‖ := by
  set w : Fin g → ℂ := fun k => ((D k).im : ℂ) * I with hw
  have h1 : D - w ∈ realVectors g := fun k => by simp [hw]
  have h2 : ‖w‖ ≤ ‖TorusChart.coordIm g D‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
      have h3 := norm_le_pi_norm (TorusChart.coordIm g D) k
      simpa [hw, TorusChart.coordIm] using h3
  have h3 : ‖h - M₀ D‖ ≤ 2 * ε * ‖D‖ := by
    have h4 : h - M₀ D = (h - M D) + (M - M₀) D := by simp
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    linarith [(M - M₀).le_of_opNorm_le hM D]
  have h4 : (c * h k).im = (c * M₀ w k).im + (c * (h - M₀ D) k).im := by
    have h5 := hM₀ _ h1
    rw [map_sub, Pi.sub_apply, mul_sub, sub_im] at h5
    rw [Pi.sub_apply, mul_sub, sub_im]
    linarith
  rw [h4]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, hc, one_mul]
    exact (norm_le_pi_norm _ k).trans ((M₀.le_of_opNorm_le hK w).trans
      (mul_le_mul_of_nonneg_left h2 ((norm_nonneg _).trans hK)))
  · refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, hc, one_mul]
    exact (norm_le_pi_norm _ k).trans h3

private theorem integral_mul_le {w f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hw : Continuous w)
    (hw0 : ∀ t ∉ Icc a b, w t = 0) (hwc : ∀ t, w t ≤ c) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) :
    ∫ t, w t * f t ≤ c * ∫ t in a..b, f t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) fun t ht => by
    rw [hw0 t ht, zero_mul], integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab ((hw.mul hf).intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) fun t _ =>
      mul_le_mul_of_nonneg_right (hwc t) (hf0 t)

/-- **Long parts of a strip**: a function `D` on it is nearly a linear function of a holomorphic
one, in which the real values on the edges lie on lines with different directions. Then its mean
square is controlled by its imaginary part on the edges, up to a small part of the mean square over
a longer part of the strip. -/
theorem exists_integral_le {g : ℕ} {θ : Fin g → ℝ} {M : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {K : ℝ}
    (hθ : ∀ k, Real.sin (θ k) ≠ 0) (hM : ContinuousOn M (Icc 0 1))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ K * ‖M s v‖)
    (hreal : ∀ v ∈ realVectors g, ∀ k, (M 0 v k).im = 0 ∧ (exp (-θ k * I) * M 1 v k).im = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε > 0, ∃ ℓ > 0, ∀ μ ∈ Ioc 0 ℓ, ∀ D h : ℂ → Fin g → ℂ, ∀ L ≥ 1, ∀ T : ℝ,
      (∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) → ContinuousAt D ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) → ζ.im ∈ Icc (T - 2 * L) (T + 2 * L) →
        (∀ k, AnalyticAt ℂ (h · k) ζ) ∧ ‖h ζ - M ζ.re (D ζ)‖ ≤ ε * ‖D ζ‖) → ∀ s ∈ Icc μ (1 - μ),
      ∫ t in (T - L)..(T + L), ‖D ⟨s, t⟩‖ ^ 2 ≤ C * ((∫ t in (T - 2 * L)..(T + 2 * L),
        (‖TorusChart.coordIm g (D ⟨μ, t⟩)‖ ^ 2 + ‖TorusChart.coordIm g (D ⟨1 - μ, t⟩)‖ ^ 2)) +
          L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), ‖D ⟨s, t⟩‖ ^ 2) := by
  obtain ⟨C₀, hC₀, δ, hδ, hmain⟩ := exists_integral_norm_sq_le hθ
  obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  obtain ⟨C₁, hC₁, hcut⟩ := exists_slow_cutoff
  have hK₁ : 0 < |K| + 1 := by positivity
  set K₁ := |K| + 1
  have hε : 0 < min (1 / (2 * K₁)) (δ / (4 * K₁)) := by positivity
  set ε := min (1 / (2 * K₁)) (δ / (4 * K₁))
  have hε1 : K₁ * ε ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hK₁.le).trans_eq ?_
    field_simp
  have hε2 : 4 * K₁ * ε ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨ℓ, hℓ, hℓM⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hM) ε hε
  have hK'0 : 0 ≤ K' := (norm_nonneg _).trans (hK' 0 (by simp))
  refine ⟨4 * K₁ ^ 2 * C₀ * (K' ^ 2 + C₁ * (K' + 1) ^ 2), by positivity, ε, hε,
    min (ℓ / 2) (1 / 2), by positivity, fun μ hμ D h L hL T hD hh s hs => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hμℓ : μ ≤ ℓ / 2 := hμ.2.trans (min_le_left _ _)
  have hμ1 : μ ≤ 1 / 2 := hμ.2.trans (min_le_right _ _)
  have hμ0 := hμ.1
  have hunit {x : ℝ} (hx : x ∈ Icc μ (1 - μ)) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hμ0.le.trans hx.1, hx.2.trans (by linarith)⟩
  have hAB : T - 2 * L ≤ T + 2 * L := by linarith
  have hμm : μ ≤ 1 - μ := by linarith
  obtain ⟨χ, hχ, hχs, hχ1, hχle, hχd⟩ := hcut L hL T
  have hχc : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχs
  have hsize (ζ : ℂ) (h1 : ζ.re ∈ Icc μ (1 - μ)) (h2 : ζ.im ∈ Icc (T - 2 * L) (T + 2 * L)) :
      ‖D ζ‖ ≤ 2 * K₁ * ‖h ζ‖ ∧ ‖h ζ‖ ≤ (K' + 1) * ‖D ζ‖ := by
    have h3 := (hh ζ h1 h2).2
    have h4 := (hK ζ.re (hunit h1) (D ζ)).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))
    have h5 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h3)
    have h6 := (M ζ.re).le_of_opNorm_le (hK' _ (hunit h1)) (D ζ)
    have h7 := (norm_sub_norm_le _ _).trans h3
    have h8 : ε ≤ 1 := by nlinarith [abs_nonneg K]
    have h9 := norm_nonneg (D ζ)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h5 hK₁.le, mul_le_mul_of_nonneg_right hε1 h9]
    · nlinarith [mul_le_mul_of_nonneg_right h8 h9]
  have hside (t : ℝ) (ht : t ∈ tsupport χ) (k : Fin g) :
      |(h ⟨μ, t⟩ k).im| ≤ K' * ‖TorusChart.coordIm g (D ⟨μ, t⟩)‖ + δ * ‖h ⟨μ, t⟩‖ ∧
      |(exp (-θ k * I) * h ⟨1 - μ, t⟩ k).im| ≤
        K' * ‖TorusChart.coordIm g (D ⟨1 - μ, t⟩)‖ + δ * ‖h ⟨1 - μ, t⟩‖ := by
    have h1 {x x₀ : ℝ} (hx : x ∈ Icc μ (1 - μ)) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hxx₀ : dist x x₀ < ℓ)
        {c : ℂ} (hc : ‖c‖ = 1) (hr : ∀ v ∈ realVectors g, (c * M x₀ v k).im = 0) :
        |(c * h ⟨x, t⟩ k).im| ≤
          K' * ‖TorusChart.coordIm g (D ⟨x, t⟩)‖ + δ * ‖h ⟨x, t⟩‖ := by
      have h2 := hℓM x (hunit hx) x₀ hx₀ hxx₀
      rw [dist_eq_norm] at h2
      refine (abs_im_le hc hr (hK' _ hx₀) h2.le (hh ⟨x, t⟩ hx (hχs ht)).2).trans
        (add_le_add_right ?_ _)
      have h3 := (hsize ⟨x, t⟩ hx (hχs ht)).1
      nlinarith [mul_le_mul_of_nonneg_right hε2 (norm_nonneg (h ⟨x, t⟩))]
    constructor
    · simpa only [one_mul] using h1 (left_mem_Icc.2 hμm) (left_mem_Icc.2 zero_le_one) (c := 1) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hμ0]
        linarith) norm_one fun v hv => by rw [one_mul, (hreal v hv k).1]
    · exact h1 (right_mem_Icc.2 hμm) (right_mem_Icc.2 zero_le_one) (by
        rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hμ0]
        linarith) (by rw [← ofReal_neg, norm_exp_ofReal_mul_I]) fun v hv => (hreal v hv k).2
  have hm := hmain μ (1 - μ) χ h (fun ζ => K' * ‖TorusChart.coordIm g (D ζ)‖) hμm (by linarith) hχ
    hχc (fun ζ h1 h2 => ⟨continuousAt_const.mul
      ((TorusChart.coordIm g).continuous.continuousAt.comp (hD ζ h1)).norm, (hh ζ h1 (hχs h2)).1⟩)
    hside s hs
  have hline {x : ℝ} (hx : x ∈ Icc μ (1 - μ)) : Continuous fun t => D ⟨x, t⟩ :=
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℝ => (⟨x, t⟩ : ℂ))
      (hD ⟨x, t⟩ hx) (continuous_line x).continuousAt
  have hχ0 (t : ℝ) (ht : t ∉ Icc (T - 2 * L) (T + 2 * L)) : χ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hχs h)
  have hhc {x : ℝ} (hx : x ∈ Icc μ (1 - μ)) (t : ℝ) (ht : t ∈ tsupport χ) : ContinuousAt h ⟨x, t⟩ :=
    continuousAt_pi.2 fun k => ((hh ⟨x, t⟩ hx (hχs ht)).1 k).continuousAt
  have h1 : ∫ t in (T - L)..(T + L), ‖D ⟨s, t⟩‖ ^ 2 ≤
      4 * K₁ ^ 2 * ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩‖ ^ 2 := by
    have h2 (t) (_ : t ∈ tsupport χ) : ContinuousAt (fun z => ‖D z‖ ^ 2) ⟨s, t⟩ :=
      (hD ⟨s, t⟩ hs).norm.pow 2
    have h3 (t) (ht : t ∈ tsupport χ) :
        ContinuousAt (fun z => 4 * K₁ ^ 2 * ‖h z‖ ^ 2) ⟨s, t⟩ :=
      continuousAt_const.mul ((hhc hs t ht).norm.pow 2)
    have h4 : ∫ t in (T - L)..(T + L), ‖D ⟨s, t⟩‖ ^ 2 =
        ∫ t in Ioc (T - L) (T + L), χ t ^ 2 * ‖D ⟨s, t⟩‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp [hχ1 t (Ioc_subset_Icc_self ht)]
    rw [h4, ← integral_const_mul]
    refine (setIntegral_le_integral (integrable_sq_smul_line hχ.continuous hχc h2)
      (.of_forall fun t => by positivity)).trans ((integral_sq_mul_mono hχ.continuous hχc h2 h3
        fun t ht => ?_).trans_eq (integral_congr_ae (.of_forall fun t => by ring)))
    refine (pow_le_pow_left₀ (norm_nonneg _) (hsize ⟨s, t⟩ hs (hχs ht)).1 2).trans_eq ?_
    ring
  have h2 {x : ℝ} (hx : x ∈ Icc μ (1 - μ)) :
      ∫ t, χ t ^ 2 * (K' * ‖TorusChart.coordIm g (D ⟨x, t⟩)‖) ^ 2 ≤
        K' ^ 2 * ∫ t in (T - 2 * L)..(T + 2 * L), ‖TorusChart.coordIm g (D ⟨x, t⟩)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (integral_mul_le hAB (hχ.continuous.pow 2) (fun t ht => by simp [hχ0 t ht]) hχle
      ((continuous_const.mul ((TorusChart.coordIm g).continuous.comp (hline hx)).norm).pow 2)
      fun t => sq_nonneg _).trans_eq ?_
    rw [one_mul]
    exact intervalIntegral.integral_congr fun t _ => mul_pow _ _ _
  have h3 : ∫ s in μ..(1 - μ), ∫ t,
      (|χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t|) * ‖h ⟨s, t⟩‖ ^ 2 ≤
        C₁ * (K' + 1) ^ 2 * (L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L),
          ‖D ⟨s, t⟩‖ ^ 2) := by
    obtain ⟨hw1, hw2, hw3⟩ := continuous_slopes hχ
    have hw := hw1.add hw2
    set w : ℝ → ℝ := fun t => |χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t| with hwdef
    have hw0 (t : ℝ) (ht : t ∉ Icc (T - 2 * L) (T + 2 * L)) : w t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht (hχs (hw3 h))
    have h4 : Continuous (Function.uncurry fun (x : Icc μ (1 - μ)) t => ‖D ⟨x, t⟩‖ ^ 2) :=
      continuous_iff_continuousAt.2 fun p => (ContinuousAt.comp
        (f := fun p : Icc μ (1 - μ) × ℝ => (⟨p.1, p.2⟩ : ℂ)) (hD ⟨p.1, p.2⟩ p.1.2)
          (equivRealProdCLM.symm.continuous.comp
            (continuous_subtype_val.prodMap continuous_id)).continuousAt).norm.pow 2
    have h5 : ContinuousOn (fun x => ∫ t in (T - 2 * L)..(T + 2 * L), ‖D ⟨x, t⟩‖ ^ 2)
        (Icc μ (1 - μ)) := continuousOn_iff_continuous_domRestrict.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h4 _ _)
    obtain ⟨h6, h7⟩ := continuousOn_integral_line (isCompact_Icc (a := T - 2 * L) (b := T + 2 * L))
      (s := Icc μ (1 - μ)) (f := fun z => w z.im * ‖h z‖ ^ 2) (fun x hx t =>
        continuousAt_smul_im hw fun ht => (hhc hx t (hw3 ht)).norm.pow 2)
        fun z hz => mul_eq_zero_of_left (hw0 _ hz) _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hμm (h6.intervalIntegrable_of_Icc hμm)
      ((continuousOn_const.mul (continuousOn_const.mul h5)).intervalIntegrable_of_Icc hμm)
      fun x hx => ?_
    have h8 : Continuous fun t => (K' + 1) ^ 2 * ‖D ⟨x, t⟩‖ ^ 2 :=
      continuous_const.mul ((hline hx).norm.pow 2)
    refine (integral_mono (h7 x hx) ((hw.mul h8).integrable_of_hasCompactSupport
      (.intro isCompact_Icc fun t ht => mul_eq_zero_of_left (hw0 t ht) _)) fun t => ?_).trans
        ((integral_mul_le hAB hw hw0 hχd h8 fun t => by positivity).trans_eq ?_)
    · by_cases ht : t ∈ Icc (T - 2 * L) (T + 2 * L)
      · refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) (hsize ⟨x, t⟩ hx ht).2 2).trans_eq (mul_pow _ _ _)
      · exact ((mul_eq_zero_of_left (hw0 t ht) _).trans
          (mul_eq_zero_of_left (hw0 t ht) _).symm).le
    · rw [intervalIntegral.integral_const_mul]
      ring
  have h4 {x : ℝ} (hx : x ∈ Icc μ (1 - μ)) : IntervalIntegrable
      (fun t => ‖TorusChart.coordIm g (D ⟨x, t⟩)‖ ^ 2) volume (T - 2 * L) (T + 2 * L) :=
    (((TorusChart.coordIm g).continuous.comp (hline hx)).norm.pow 2).intervalIntegrable _ _
  have h5 (x : ℝ) : 0 ≤ ∫ t in (T - 2 * L)..(T + 2 * L), ‖TorusChart.coordIm g (D ⟨x, t⟩)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hAB fun t _ => sq_nonneg _
  have h6 : 0 ≤ L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), ‖D ⟨s, t⟩‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 hL0.le) (intervalIntegral.integral_nonneg hμm fun s _ =>
      intervalIntegral.integral_nonneg hAB fun t _ => sq_nonneg _)
  have h7 := h2 (left_mem_Icc.2 hμm)
  have h8 := h2 (right_mem_Icc.2 hμm)
  rw [intervalIntegral.integral_add (h4 (left_mem_Icc.2 hμm)) (h4 (right_mem_Icc.2 hμm)), mul_assoc]
  refine h1.trans ((mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h7 h8) h3) hC₀)) (by positivity)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg K') h6, mul_nonneg (mul_nonneg hC₁ (sq_nonneg (K' + 1)))
    (add_nonneg (h5 μ) (h5 (1 - μ)))]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : StripSections g p} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **No escape to the ends**: far away the difference is controlled by its imaginary part at the
edges, up to a small part of its mean square. -/
theorem exists_end_le (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hab : Crosses a b) : ∃ C T₀ ℓ : ℝ, 0 < ℓ ∧
    ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ μ ∈ Ioc 0 ℓ,
      ∀ U : ℂ → SymmetricProductSpace S g,
      IsNearbyStrip g (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U → ∀ L ≥ 1, ∀ T : ℝ,
        T₀ + 2 * L ≤ |T| → ∀ s ∈ Icc μ (1 - μ),
          ∫ t in (T - L)..(T + L), ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2 ≤
            C * ((∫ t in (T - 2 * L)..(T + 2 * L), edgeGap Ψ (CR.rep ξ) U μ t) +
              L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L),
                ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2) := by
  choose! K θ N F M hN hF hθ hM hK hreal hcoord using
    fun ς hς => exists_end_coordinates ha hb hu h hξ hab (ς := ς) hς
  choose! C hC ε hε ℓ hℓ hmain using
    fun ς hς => exists_integral_le (hθ ς hς) (hM ς hς) (hK ς hς) (hreal ς hς)
  choose! T₀ O hO hT₀ using fun ς hς => hcoord ς hς (ε ς) (hε ς hς)
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace isOpenQuotientMap_mk.continuous
  obtain ⟨O', hO', hOW⟩ := exists_norm_inverse_sub_le h hu hξ one_pos
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  refine ⟨C 1 + C (-1), max (T₀ 1) (T₀ (-1)), min (ℓ 1) (ℓ (-1)), lt_min (hℓ 1 h1) (hℓ (-1) h2),
    O 1 ∩ O (-1) ∩ O', inter_mem (inter_mem (hO 1 h1) (hO (-1) h2)) hO',
      fun μ hμ U hU L hL T hT s hs => ?_⟩
  obtain ⟨ς, hς, hςT⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ |T| = ς * T := by
    rcases abs_choice T with h3 | h3
    · exact ⟨1, h1, by rw [h3, one_mul]⟩
    · exact ⟨-1, h2, by rw [h3, neg_one_mul]⟩
  have h3 : μ ∈ Ioc 0 (ℓ ς) ∧ O 1 ∩ O (-1) ∩ O' ⊆ O ς ∧ C ς ≤ C 1 + C (-1) ∧
      T₀ ς + 2 * L ≤ ς * T := by
    rw [← hςT]
    obtain rfl | rfl := hς
    · exact ⟨⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩, fun q hq => hq.1.1,
        le_add_of_nonneg_right (hC _ h2), (add_le_add_left (le_max_left _ _) _).trans hT⟩
    · exact ⟨⟨hμ.1, hμ.2.trans (min_le_right _ _)⟩, fun q hq => hq.1.2,
        le_add_of_nonneg_left (hC _ h1), (add_le_add_left (le_max_right _ _) _).trans hT⟩
  have hre (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : 0 < ζ.re ∧ ζ.re < 1 :=
    ⟨hμ.1.trans_le hζ.1, hζ.2.trans_lt (sub_lt_self 1 hμ.1)⟩
  have hstrip (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : (ζ.re, ζ.im) ∈ strip :=
    ⟨⟨(hre ζ hζ).1.le, (hre ζ hζ).2.le⟩, mem_univ _⟩
  have h4 (ζ : ℂ) (hζ : ζ.re ∈ Icc μ (1 - μ)) : ContinuousAt (gap Ψ (CR.rep ξ) U) ζ := by
    have h5 : ContinuousAt (fun ζ : ℂ => (ζ.re, ζ.im)) ζ := by fun_prop
    have h6 := h.isOpen_target.mem_nhds (hOW _ (hstrip ζ hζ) _ (hU.mem ζ hζ).2).1
    exact ((h.contMDiffOn_inverse.continuousOn.continuousAt h6).comp
      (f := fun ζ => ((ζ.re, ζ.im), U ζ)) (h5.prodMk (hU.contMDiffAt ζ hζ).continuousAt)).sub
        (((CR.continuousOn_rep ξ).continuousAt (prod_mem_nhds (Icc_mem_nhds (hre ζ hζ).1
          (hre ζ hζ).2) univ_mem)).comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) h5)
  have h5 := hmain ς hς μ h3.1 (gap Ψ (CR.rep ξ) U)
    (fun ζ => F ς (U ζ) - F ς (stripForm u (ζ.re, ζ.im))) L hL T h4 (fun ζ hζ hζ' => ?_) s hs
  · have h6 : T - 2 * L ≤ T + 2 * L := by linarith
    exact h5.trans (mul_le_mul_of_nonneg_right h3.2.2.1 (add_nonneg
      (intervalIntegral.integral_nonneg h6 fun t _ => by positivity) (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (hs.1.trans hs.2) fun s _ =>
          intervalIntegral.integral_nonneg h6 fun t _ => by positivity))))
  · have h6 : T₀ ς ≤ ς * ζ.im := by
      have h7 := h3.2.2.2
      obtain rfl | rfl := hς <;> linarith [hζ'.1, hζ'.2]
    obtain ⟨h7, h8, -, h9⟩ := hT₀ ς hς _ (hstrip ζ hζ) h6 (U ζ) (h3.2.1 (hU.mem ζ hζ))
    refine ⟨analyticAt_pi_iff.1 (.sub ?_ ?_), h9⟩
    · exact (contMDiffAt_iff_contDiffAt.1 (((hF ς hς).contMDiffAt ((hN ς hς).mem_nhds h8)).comp ζ
        (hU.contMDiffAt ζ hζ))).analyticAt
    · exact (contMDiffAt_iff_contDiffAt.1 (((hF ς hς).contMDiffAt ((hN ς hς).mem_nhds h7)).comp ζ
        (contMDiffAt_stripForm hhol (hre ζ hζ)))).analyticAt

end FloerAnalysis.NearbyStrips
