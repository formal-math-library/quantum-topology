/-
The inequality between the first moments behind the sense of the barycentric extension.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Extension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The four-sine lemma

For increasing `φ`, seen from `z` the centred values `(φ x - w) / (φ x - w̄)` correlate more with
the centred coordinate of the line than with its conjugate.  The difference of the squares of the
two moments is twice the mean of `sin (τ x - τ y) sin (θ x - θ y)` over pairs, for the two angular
coordinates, and averaged over replacing either point by its antipode seen from `z` the integrand
is positive: the sum of the sines of four positive angles of total `2π` is positive.

## Main definitions

* `BarycentricExtension.firstMoment`, `BarycentricExtension.mixedMoment`,
  `BarycentricExtension.secondMoment`: the moments.

## Main results

* `BarycentricExtension.norm_mixedMoment_lt`: the inequality.
* `BarycentricExtension.norm_secondMoment_lt_one`: the bound on the second moment.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate Real

noncomputable section

namespace BarycentricExtension

variable {z w : ℂ}

/-- The mean of the centred values against the conjugate coordinate centred at `z`. -/
def firstMoment (φ : ℝ → ℝ) (z w : ℂ) : ℂ :=
  ∫ x, centredCoord w (φ x) * conj (centredCoord z x) ∂harmonic z

/-- The mean of the centred values against the coordinate centred at `z`. -/
def mixedMoment (φ : ℝ → ℝ) (z w : ℂ) : ℂ :=
  ∫ x, centredCoord w (φ x) * centredCoord z x ∂harmonic z

/-- The mean of the squares of the centred values. -/
def secondMoment (φ : ℝ → ℝ) (z w : ℂ) : ℂ :=
  ∫ x, centredCoord w (φ x) ^ 2 ∂harmonic z

/-- The angular coordinate of the line seen from `w`. -/
private def angle (w : ℂ) (x : ℝ) : ℝ :=
  π + 2 * Real.arctan ((x - w.re) / w.im)

private theorem exp_angle (hw : 0 < w.im) (x : ℝ) : exp (angle w x * I) = centredCoord w x := by
  set s := (x - w.re) / w.im with hs
  have hx : centredCoord w x = ((s : ℂ) - I) / (s + I) := by
    have h1 : (x : ℂ) - w = (w.im : ℂ) * ((s : ℂ) - I) := by
      apply Complex.ext <;> simp [hs, mul_div_cancel₀ _ hw.ne']
    have h2 : (x : ℂ) - conj w = (w.im : ℂ) * ((s : ℂ) + I) := by
      apply Complex.ext <;> simp [hs, mul_div_cancel₀ _ hw.ne']
    rw [centredCoord, h1, h2, mul_div_mul_left _ _ (ofReal_ne_zero.2 hw.ne')]
  have hq : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have he : exp (Real.arctan s * I) = (1 + s * I) * ((Real.sqrt (1 + s ^ 2))⁻¹ : ℝ) := by
    apply Complex.ext <;>
      simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_arctan, Real.sin_arctan,
        div_eq_mul_inv] <;> field_simp <;> simp
  rw [hx, angle, ← hs,
    show ((π + 2 * Real.arctan s : ℝ) : ℂ) * I = π * I + (2 : ℕ) * (Real.arctan s * I) by
      push_cast; ring, exp_add, exp_pi_mul_I, exp_nat_mul, he, mul_pow, ← ofReal_pow, inv_pow,
    Real.sq_sqrt hq.le]
  have hsI : (s : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  rw [eq_div_iff hsI]
  push_cast
  have hq' : (1 : ℂ) + (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  linear_combination (-(s : ℂ) ^ 3 - 2 * (s : ℂ) - (s : ℂ) ^ 2 * I) * I_mul_I

private theorem angle_mem (w : ℂ) (x : ℝ) : angle w x ∈ Ioo 0 (2 * π) := by
  constructor <;> simp only [angle] <;>
    linarith [Real.neg_pi_div_two_lt_arctan ((x - w.re) / w.im),
      Real.arctan_lt_pi_div_two ((x - w.re) / w.im)]

private theorem strictMono_angle (hw : 0 < w.im) : StrictMono (angle w) := fun x y h => by
  have : Real.arctan ((x - w.re) / w.im) < Real.arctan ((y - w.re) / w.im) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hw)
  simp only [angle]
  linarith

private theorem continuous_angle (w : ℂ) : Continuous (angle w) := by
  unfold angle
  fun_prop

/-- The antipode of a point of the line seen from `z`. -/
private def antipode (z : ℂ) (x : ℝ) : ℝ :=
  (z.re * x + -normSq z) / (1 * x + -z.re)

private theorem antipode_eq {x : ℝ} (hx : x ≠ z.re) :
    antipode z x = z.re - z.im ^ 2 / (x - z.re) := by
  have : x - z.re ≠ 0 := sub_ne_zero.2 hx
  rw [antipode, one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, normSq_apply, eq_sub_iff_add_eq,
    ← add_div, div_eq_iff this]
  ring

private theorem antipode_antipode (hz : 0 < z.im) {x : ℝ} (hx : x ≠ z.re) :
    antipode z x ≠ z.re ∧ antipode z (antipode z x) = x := by
  have hx' : x - z.re ≠ 0 := sub_ne_zero.2 hx
  have h1 : antipode z x - z.re = -(z.im ^ 2 / (x - z.re)) := by
    rw [antipode_eq hx]; ring
  have h2 : antipode z x ≠ z.re := fun h => by
    rw [h, sub_self, eq_comm, neg_eq_zero, div_eq_zero_iff] at h1
    simp [hx', hz.ne'] at h1
  refine ⟨h2, ?_⟩
  rw [antipode_eq h2, h1, div_neg, sub_neg_eq_add, div_div_cancel₀ (pow_ne_zero 2 hz.ne')]
  ring

private theorem angle_antipode (hz : 0 < z.im) {x : ℝ} (hx : x < z.re) :
    z.re < antipode z x ∧ angle z (antipode z x) = angle z x + π := by
  have hneg : (x - z.re) / z.im < 0 := div_neg_of_neg_of_pos (by linarith) hz
  have h1 : (antipode z x - z.re) / z.im = -((x - z.re) / z.im)⁻¹ := by
    rw [antipode_eq hx.ne]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [antipode_eq hx.ne]
    have : z.im ^ 2 / (x - z.re) < 0 := div_neg_of_pos_of_neg (pow_pos hz 2) (by linarith)
    linarith
  · rw [angle, angle, h1, Real.arctan_neg, Real.arctan_inv_of_neg hneg]
    ring

private theorem strictMonoOn_antipode (hz : 0 < z.im) :
    StrictMonoOn (antipode z) (Iio z.re) := fun x hx y hy h => by
  rw [antipode_eq (ne_of_lt hx), antipode_eq (ne_of_lt hy)]
  have hx' : x - z.re < 0 := sub_neg.2 hx
  have hy' : y - z.re < 0 := sub_neg.2 hy
  have h2 : z.im ^ 2 / (x - z.re) - z.im ^ 2 / (y - z.re) =
      z.im ^ 2 * (y - x) / ((x - z.re) * (y - z.re)) := by
    rw [div_sub_div _ _ hx'.ne hy'.ne]
    ring
  have h3 : 0 < z.im ^ 2 * (y - x) / ((x - z.re) * (y - z.re)) :=
    div_pos (mul_pos (pow_pos hz 2) (sub_pos.2 h)) (mul_pos_of_neg_of_neg hx' hy')
  linarith

/-- The sum of the sines of four positive angles of total `2π` is positive. -/
theorem sum_four_sin_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsum : α + β + γ + δ = 2 * π) :
    0 < Real.sin α + Real.sin β + Real.sin γ + Real.sin δ := by
  set S := (α + β) / 2 with hS
  have hS0 : 0 < S := by linarith
  have hSπ : S < π := by linarith
  have h1 : Real.sin α + Real.sin β = 2 * Real.sin S * Real.cos ((α - β) / 2) := by
    have e1 := Real.sin_add S ((α - β) / 2)
    have e2 := Real.sin_sub S ((α - β) / 2)
    rw [show S + (α - β) / 2 = α by linarith] at e1
    rw [show S - (α - β) / 2 = β by linarith] at e2
    linarith
  have h2 : Real.sin γ + Real.sin δ = 2 * Real.sin S * Real.cos ((γ - δ) / 2) := by
    have e1 := Real.sin_add (π - S) ((γ - δ) / 2)
    have e2 := Real.sin_sub (π - S) ((γ - δ) / 2)
    rw [show π - S + (γ - δ) / 2 = γ by linarith, Real.sin_pi_sub] at e1
    rw [show π - S - (γ - δ) / 2 = δ by linarith, Real.sin_pi_sub] at e2
    linarith
  have h3 : Real.cos S < Real.cos ((α - β) / 2) := by
    rw [← Real.cos_abs ((α - β) / 2)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hSπ.le
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h4 : Real.cos (π - S) < Real.cos ((γ - δ) / 2) := by
    rw [← Real.cos_abs ((γ - δ) / 2)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [Real.cos_pi_sub] at h4
  nlinarith [Real.sin_pos_of_pos_of_lt_pi hS0 hSπ]

variable (φ : ℝ ≃o ℝ)

/-- The integrand for pairs of points. -/
private def pairTerm (z w : ℂ) (x y : ℝ) : ℝ :=
  Real.sin (angle z x - angle z y) * Real.sin (angle w (φ x) - angle w (φ y))

/-- The integrand summed over the antipodes. -/
private def pairSum (z w : ℂ) (x y : ℝ) : ℝ :=
  pairTerm φ z w x y + pairTerm φ z w (antipode z x) y + pairTerm φ z w x (antipode z y) +
    pairTerm φ z w (antipode z x) (antipode z y)

private theorem pairTerm_comm (z w : ℂ) (x y : ℝ) :
    pairTerm φ z w x y = pairTerm φ z w y x := by
  rw [pairTerm, pairTerm, ← neg_sub (angle z y), Real.sin_neg, ← neg_sub (angle w (φ y)),
    Real.sin_neg, neg_mul_neg]

private theorem pairSum_comm (z w : ℂ) (x y : ℝ) : pairSum φ z w x y = pairSum φ z w y x := by
  simp only [pairSum, pairTerm_comm φ z w y, pairTerm_comm φ z w (antipode z y)]
  ring

private theorem pairSum_antipode (hz : 0 < z.im) (w : ℂ) {x : ℝ} (hx : x ≠ z.re) (y : ℝ) :
    pairSum φ z w (antipode z x) y = pairSum φ z w x y := by
  simp only [pairSum, (antipode_antipode hz hx).2]
  ring

private theorem pairSum_pos_of_lt (hz : 0 < z.im) (hw : 0 < w.im) {x y : ℝ} (hyx : y < x)
    (hx : x < z.re) : 0 < pairSum φ z w x y := by
  obtain ⟨hux, hax⟩ := angle_antipode hz hx
  obtain ⟨huy, hay⟩ := angle_antipode hz (hyx.trans hx)
  have hσ : antipode z y < antipode z x :=
    strictMonoOn_antipode hz (hyx.trans hx) hx hyx
  set θ : ℝ → ℝ := fun t => angle w (φ t)
  have hθ : StrictMono θ := (strictMono_angle hw).comp φ.strictMono
  have hs : 0 < Real.sin (angle z x - angle z y) := by
    refine Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (strictMono_angle hz hyx)) ?_
    have := (angle_mem z (antipode z x)).2
    linarith [(angle_mem z y).1]
  have key := sum_four_sin_pos (sub_pos.2 (hθ hyx)) (sub_pos.2 (hθ (hx.trans huy)))
    (sub_pos.2 (hθ hσ)) (δ := θ y - θ (antipode z x) + 2 * π)
    (by have := (angle_mem w (φ (antipode z x))).2; have := (angle_mem w (φ y)).1
        simp only [θ]; linarith) (by ring)
  have e : pairSum φ z w x y = Real.sin (angle z x - angle z y) *
      (Real.sin (θ x - θ y) + Real.sin (θ (antipode z y) - θ x) +
        Real.sin (θ (antipode z x) - θ (antipode z y)) +
        Real.sin (θ y - θ (antipode z x) + 2 * π)) := by
    simp only [pairSum, pairTerm, hax, hay, θ]
    rw [show angle z x + π - angle z y = angle z x - angle z y + π by ring,
      show angle z x - (angle z y + π) = angle z x - angle z y - π by ring,
      show angle z x + π - (angle z y + π) = angle z x - angle z y by ring,
      Real.sin_add_pi, Real.sin_sub_pi, Real.sin_add_two_pi,
      ← neg_sub (angle w (φ y)) (angle w (φ (antipode z x))), Real.sin_neg,
      ← neg_sub (angle w (φ (antipode z y))) (angle w (φ x)), Real.sin_neg]
    ring
  rw [e]
  exact mul_pos hs key

private theorem pairSum_pos (hz : 0 < z.im) (hw : 0 < w.im) {x y : ℝ} (hx : x ≠ z.re)
    (hy : y ≠ z.re) (hne : y ≠ x) (hne' : y ≠ antipode z x) : 0 < pairSum φ z w x y := by
  have reduce : ∀ t, t ≠ z.re → ∃ t', t' < z.re ∧ (∀ s, pairSum φ z w t' s = pairSum φ z w t s) ∧
      (t' = t ∨ t' = antipode z t) := fun t ht => by
    rcases ht.lt_or_gt with h | h
    · exact ⟨t, h, fun _ => rfl, Or.inl rfl⟩
    · refine ⟨antipode z t, ?_, pairSum_antipode φ hz w ht, Or.inr rfl⟩
      rw [antipode_eq ht]
      have : 0 < z.im ^ 2 / (t - z.re) := div_pos (pow_pos hz 2) (sub_pos.2 h)
      linarith
  obtain ⟨x', hx', ex, hxx⟩ := reduce x hx
  obtain ⟨y', hy', ey, hyy⟩ := reduce y hy
  have e : pairSum φ z w x y = pairSum φ z w x' y' := by
    rw [ex, pairSum_comm φ z w x y', ey, pairSum_comm]
  rw [e]
  have hd : x' ≠ y' := by
    intro hd
    rcases hxx with rfl | rfl <;> rcases hyy with rfl | rfl
    · exact hne hd.symm
    · exact hne' (by rw [hd, (antipode_antipode hz hy).2])
    · exact hne' hd.symm
    · have := congrArg (antipode z) hd
      rw [(antipode_antipode hz hx).2, (antipode_antipode hz hy).2] at this
      exact hne this.symm
  rcases hd.lt_or_gt with h | h
  · rw [pairSum_comm]
    exact pairSum_pos_of_lt φ hz hw h hy'
  · exact pairSum_pos_of_lt φ hz hw h hx'

private theorem measurePreserving_antipode (hz : 0 < z.im) :
    MeasurePreserving (antipode z) (harmonic z) (harmonic z) := by
  refine ⟨((measurable_const.mul measurable_id).add_const _).div
    ((measurable_const.mul measurable_id).add_const _), ?_⟩
  have hdet : 0 < z.re * -z.re - -normSq z * 1 := by
    rw [normSq_apply]; nlinarith
  have h := map_moebius_harmonic (a := z.re) (b := -normSq z) (c := 1) (d := -z.re) hdet hz
  rw [show realMoebius z.re (-normSq z) 1 (-z.re) z = z by
    rw [realMoebius, div_eq_iff (denom_ne_zero hdet hz.ne')]
    push_cast
    rw [normSq_eq_conj_mul_self]
    apply Complex.ext <;> simp <;> ring] at h
  exact h

/-- The difference of the squared means of two circle-valued functions as a double integral. -/
private theorem normSq_integral_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    normSq (∫ x, exp ((α x - β x : ℝ) * I) ∂μ) - normSq (∫ x, exp ((α x + β x : ℝ) * I) ∂μ) =
      2 * ∫ p, Real.sin (β p.1 - β p.2) * Real.sin (α p.1 - α p.2) ∂μ.prod μ := by
  have hi : ∀ γ : ℝ → ℝ, Continuous γ → Integrable
      (fun p : ℝ × ℝ => exp ((γ p.1 : ℝ) * I) * conj (exp ((γ p.2 : ℝ) * I))) (μ.prod μ) :=
    fun γ hγ => (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => by simp [norm_exp_ofReal_mul_I])
  have hsq : ∀ γ : ℝ → ℝ, Continuous γ → normSq (∫ x, exp ((γ x : ℝ) * I) ∂μ) =
      ∫ p, Real.cos (γ p.1 - γ p.2) ∂μ.prod μ := fun γ hγ => by
    have h := integral_prod_mul (μ := μ) (ν := μ) (fun x => exp ((γ x : ℝ) * I))
      (fun x => conj (exp ((γ x : ℝ) * I)))
    rw [integral_conj, mul_conj] at h
    have h' := congrArg reCLM h
    rw [← reCLM.integral_comp_comm (hi γ hγ)] at h'
    simp only [reCLM_apply, ofReal_re] at h'
    rw [← h']
    congr 1
    funext p
    simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub]
  have hc : ∀ γ : ℝ → ℝ, Continuous γ →
      Integrable (fun p : ℝ × ℝ => Real.cos (γ p.1 - γ p.2)) (μ.prod μ) := fun γ hγ =>
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => Real.abs_cos_le_one _)
  rw [hsq (fun x => α x - β x) (hα.sub hβ), hsq (fun x => α x + β x) (hα.add hβ),
    ← integral_sub (hc (fun x => α x - β x) (hα.sub hβ)) (hc (fun x => α x + β x) (hα.add hβ)),
    ← integral_const_mul]
  congr 1
  funext p
  rw [show α p.1 - β p.1 - (α p.2 - β p.2) = (α p.1 - α p.2) - (β p.1 - β p.2) by ring,
    show α p.1 + β p.1 - (α p.2 + β p.2) = (α p.1 - α p.2) + (β p.1 - β p.2) by ring,
    Real.cos_sub, Real.cos_add]
  ring

/-- **The moments of an increasing map show its sense.** -/
theorem norm_mixedMoment_lt (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖mixedMoment φ z w‖ < ‖firstMoment φ z w‖ := by
  have := isProbabilityMeasure_harmonic hz
  set μ := harmonic z
  set F : ℝ × ℝ → ℝ := fun p => pairTerm φ z w p.1 p.2 with hF
  have hFc : Continuous F := by
    have hτ := continuous_angle z
    have hθ : Continuous fun x => angle w (φ x) := (continuous_angle w).comp φ.continuous
    exact (Real.continuous_sin.comp ((hτ.comp continuous_fst).sub (hτ.comp continuous_snd))).mul
      (Real.continuous_sin.comp ((hθ.comp continuous_fst).sub (hθ.comp continuous_snd)))
  have hFb : ∀ p, ‖F p‖ ≤ 1 := fun p => by
    simp only [hF, pairTerm, norm_mul, Real.norm_eq_abs]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hσ := measurePreserving_antipode hz
  have hint : ∀ T : ℝ × ℝ → ℝ × ℝ, MeasurePreserving T (μ.prod μ) (μ.prod μ) →
      Integrable (F ∘ T) (μ.prod μ) ∧ ∫ p, F (T p) ∂μ.prod μ = ∫ p, F p ∂μ.prod μ := fun T hT => by
    refine ⟨(integrable_const (1 : ℝ)).mono' (hFc.measurable.comp hT.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => hFb _), ?_⟩
    rw [← integral_map hT.measurable.aemeasurable hFc.aestronglyMeasurable, hT.map_eq]
  obtain ⟨i0, -⟩ := hint id (MeasurePreserving.id _)
  obtain ⟨i1, e1⟩ := hint _ (hσ.prod (MeasurePreserving.id μ))
  obtain ⟨i2, e2⟩ := hint _ ((MeasurePreserving.id μ).prod hσ)
  obtain ⟨i3, e3⟩ := hint _ (hσ.prod hσ)
  set G : ℝ × ℝ → ℝ := fun p => pairSum φ z w p.1 p.2
  have hGi : Integrable G (μ.prod μ) :=
    (((i0.add i1).add i2).add i3).congr (ae_of_all _ fun p => by
      simp only [G, hF, pairSum, Pi.add_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd,
        id_eq])
  have hG : ∫ p, G p ∂μ.prod μ = 4 * ∫ p, F p ∂μ.prod μ := by
    calc ∫ p, G p ∂μ.prod μ
        = ∫ p, F p + F (Prod.map (antipode z) id p) + F (Prod.map id (antipode z) p) +
            F (Prod.map (antipode z) (antipode z) p) ∂μ.prod μ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          simp only [G, hF, pairSum, Prod.map_fst, Prod.map_snd, id_eq]
      _ = _ := by
        have j0 : Integrable (fun p => F p) (μ.prod μ) := i0
        have j1 : Integrable (fun p => F (Prod.map (antipode z) id p)) (μ.prod μ) := i1
        have j2 : Integrable (fun p => F (Prod.map id (antipode z) p)) (μ.prod μ) := i2
        have j3 : Integrable (fun p => F (Prod.map (antipode z) (antipode z) p)) (μ.prod μ) := i3
        rw [integral_add (by exact (j0.add j1).add j2) j3, integral_add (by exact j0.add j1) j2,
          integral_add j0 j1, e1, e2, e3]
        ring
  have hpos : ∀ᵐ p ∂μ.prod μ, 0 < G p := by
    have hs : MeasurableSet {p : ℝ × ℝ | 0 < G p} := by
      have hm : Measurable G := by
        have eG : G = fun p => F p + F (Prod.map (antipode z) id p) +
            F (Prod.map id (antipode z) p) + F (Prod.map (antipode z) (antipode z) p) := by
          funext p
          simp only [G, hF, pairSum, Prod.map_fst, Prod.map_snd, id_eq]
        rw [eG]
        refine ((hFc.measurable.add ?_).add ?_).add ?_
        · exact hFc.measurable.comp (hσ.measurable.prodMap measurable_id)
        · exact hFc.measurable.comp (measurable_id.prodMap hσ.measurable)
        · exact hFc.measurable.comp (hσ.measurable.prodMap hσ.measurable)
      exact measurableSet_lt measurable_const hm
    refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
    have hne : ∀ a : ℝ, ∀ᵐ x ∂μ, x ≠ a := fun a => by
      rw [ae_iff]
      simpa using harmonic_countable (z := z) (countable_singleton a)
    filter_upwards [hne z.re] with x hx
    filter_upwards [hne z.re, hne x, hne (antipode z x)] with y hy hyx hyσ
    exact pairSum_pos φ hz hw hx hy hyx hyσ
  have hGpos : 0 < ∫ p, G p ∂μ.prod μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun p hp => hp.le) hGi]
    have : Function.support G =ᵐ[μ.prod μ] (univ : Set (ℝ × ℝ)) :=
      ae_eq_univ.2 (measure_mono_null (fun p hp h => hp (ne_of_gt h)) (ae_iff.1 hpos))
    rw [measure_congr this]
    exact (measure_univ (μ := μ.prod μ)).symm ▸ zero_lt_one
  have hA : firstMoment φ z w = ∫ x, exp ((angle w (φ x) - angle z x : ℝ) * I) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ofReal_sub, sub_mul, exp_sub, exp_angle hw, exp_angle hz, div_eq_mul_inv,
      inv_eq_conj (norm_centredCoord hz.ne' x)]
  have hB : mixedMoment φ z w = ∫ x, exp ((angle w (φ x) + angle z x : ℝ) * I) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ofReal_add, add_mul, exp_add, exp_angle hw, exp_angle hz]
  have key := normSq_integral_sub (μ := μ) ((continuous_angle w).comp φ.continuous)
    (continuous_angle z)
  simp only [Function.comp_apply, ← hA, ← hB] at key
  have hlt : normSq (mixedMoment φ z w) < normSq (firstMoment φ z w) := by
    have : 0 < ∫ p, F p ∂μ.prod μ := by linarith
    simp only [hF, pairTerm] at this
    linarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hlt
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt

/-- **The second moment is inside the disc.** -/
theorem norm_secondMoment_lt_one (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖secondMoment φ z w‖ < 1 :=
  have := isProbabilityMeasure_harmonic hz
  (isSpread_centredCoord φ hw.ne' z).norm_integral_sq_lt_one

end BarycentricExtension
