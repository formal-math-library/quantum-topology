/-
The quartic section of a height function that is a product of squares of defining functions.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.IND.RegionFields
import Canon.Lemmas.FloerAnalysis.IND.RegionLocalForm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The section of a height function

Off the curves the section is the fourth power of the gradient of the height divided by the
square of the height.  Where the height is the square of a defining function `T` times `H` this
is the fourth power of `2 H ∇T + T ∇H` divided by the square of `H`, so it extends over the
curves, and along a curve it is a positive multiple of the fourth power of the velocity.

## Main results

* `FloerAnalysis.RegionIndex.square_formula`: the section near a curve.
* `FloerAnalysis.RegionIndex.gradient_quadratic`: the gradient near a quadratic critical point.
* `FloerAnalysis.RegionIndex.four_mul_arg`: the phase at a crossing.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

open scoped Classical in
/-- The section of the height `h`, with its values on the curves `Ka` and `Kb` of the defining
functions `Ta` and `Tb`, whose squares are `Ha` and `Hb`. -/
def heightSection (k h Ta Tb Ha Hb : S → ℝ) (Ka Kb : Set S) (p : S) : ℂ :=
  if p ∈ Ka then ((16 * Hb p ^ 2 : ℝ) : ℂ) * gradient k Ta p ^ 4
  else if p ∈ Kb then ((16 * Ha p ^ 2 : ℝ) : ℂ) * gradient k Tb p ^ 4
  else (((h p ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h p ^ 4

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- Gradients depend only on germs. -/
theorem gradient_congr {k f g : S → ℝ} {p : S} (h : f =ᶠ[𝓝 p] g) :
    gradient k f p = gradient k g p := by
  rw [gradient, gradient, chartGradient_congr h]

/-- The gradient of a square times a function. -/
theorem gradient_sq_mul {k h T H : S → ℝ} {p : S} (hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T p)
    (hH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 H p) (he : ∀ᶠ q in 𝓝 p, h q = T q ^ 2 * H q) :
    gradient k h p = (T p : ℂ) *
      (((2 * H p : ℝ) : ℂ) * gradient k T p + (T p : ℂ) * gradient k H p) := by
  have he' : h =ᶠ[𝓝 p] fun q => T q * (T q * H q) :=
    he.mono fun q hq => hq.trans (by ring)
  rw [gradient_congr he', gradient_mul (g := fun q => T q * H q) hT (hT.mul hH),
    gradient_mul hT hH]
  push_cast
  ring

/-- **The section near a curve**, written with `2 H ∇T + T ∇H`. -/
theorem square_formula {k h T H : S → ℝ} {p : S} (hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 T p)
    (hH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 H p) (he : ∀ᶠ q in 𝓝 p, h q = T q ^ 2 * H q)
    (h0 : H p ≠ 0) :
    ((T p = 0 → ((16 * H p ^ 2 : ℝ) : ℂ) * gradient k T p ^ 4 =
        (((H p ^ 2)⁻¹ : ℝ) : ℂ) *
          (((2 * H p : ℝ) : ℂ) * gradient k T p + (T p : ℂ) * gradient k H p) ^ 4)) ∧
      (T p ≠ 0 → (((h p ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h p ^ 4 =
        (((H p ^ 2)⁻¹ : ℝ) : ℂ) *
          (((2 * H p : ℝ) : ℂ) * gradient k T p + (T p : ℂ) * gradient k H p) ^ 4) := by
  have hH' : (H p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  refine ⟨fun hT0 => ?_, fun hT0 => ?_⟩
  · rw [hT0]
    push_cast
    field_simp
    ring
  · have hT' : (T p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0
    rw [gradient_sq_mul hT hH he, he.self_of_nhds]
    push_cast
    field_simp

/-- The gradient of a function that is a constant plus or minus two squares in a chart. -/
theorem gradient_quadratic {k h : S → ℝ} {w : OpenPartialHomeomorph S ℂ}
    (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S} (hp : p ∈ w.source) {c e₁ e₂ : ℝ}
    (he : ∀ q ∈ w.source, h q = c + e₁ * (w q).re ^ 2 + e₂ * (w q).im ^ 2) :
    gradient k h p = ((w p).re : ℂ) * (((2 * e₁ : ℝ) : ℂ) * gradient k (fun q => (w q).re) p) +
      ((w p).im : ℂ) * (((2 * e₂ : ℝ) : ℂ) * gradient k (fun q => (w q).im) p) := by
  obtain ⟨hsx, hsy⟩ := contMDiffOn_coordinates hw
  have hdx := differentiableAt_comp_symm
    ((hsx.contMDiffAt (w.open_source.mem_nhds hp)).of_le (by simp)) (chartAt_mem p)
    (mem_chart_source ℂ p)
  have hdy := differentiableAt_comp_symm
    ((hsy.contMDiffAt (w.open_source.mem_nhds hp)).of_le (by simp)) (chartAt_mem p)
    (mem_chart_source ℂ p)
  have hg : chartGradient h p = (((w p).re * (2 * e₁) : ℝ) : ℂ) *
      chartGradient (fun q => (w q).re) p +
        (((w p).im * (2 * e₂) : ℝ) : ℂ) * chartGradient (fun q => (w q).im) p := by
    rw [chartGradient_congr (g := fun q => c + e₁ * (w q).re ^ 2 + e₂ * (w q).im ^ 2)
      (by filter_upwards [w.open_source.mem_nhds hp] with q hq using he q hq)]
    refine eq_dualVector fun v => ?_
    have hd := ((((hdx.hasFDerivAt.pow 2).const_mul e₁).const_add c).fun_add
      ((hdy.hasFDerivAt.pow 2).const_mul e₂))
    rw [show (fun q => c + e₁ * (w q).re ^ 2 + e₂ * (w q).im ^ 2) ∘ (chartAt ℂ p).symm =
      fun z => c + e₁ * ((fun q => (w q).re) ∘ (chartAt ℂ p).symm) z ^ 2 +
        e₂ * ((fun q => (w q).im) ∘ (chartAt ℂ p).symm) z ^ 2 from rfl, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, chartGradient, Function.comp_apply,
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p), apply_eq_re, map_add, map_mul,
      Complex.conj_ofReal, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul,
      nsmul_eq_mul]
    push_cast
    ring
  rw [gradient, hg, gradient, gradient]
  push_cast
  ring

/-- A field that is not zero at a point is not zero near it. -/
theorem IsField.eventually_ne_zero {v : S → ℂ} {O : Set S} (h : IsField v O) (hO : IsOpen O)
    {p : S} (hp : p ∈ O) (h0 : v p ≠ 0) : ∀ᶠ q in 𝓝 p, v q ≠ 0 := by
  have hmem : (chartAt ℂ p).source ∩ O ∈ 𝓝 p :=
    ((chartAt ℂ p).open_source.inter hO).mem_nhds ⟨mem_chart_source ℂ p, hp⟩
  have h1 := ((h _ (chartAt_mem p)).continuousAt hmem).eventually_ne
    (mul_ne_zero (toChart_ne_zero (chartAt_mem p) (mem_chart_source ℂ p)) h0)
  exact h1.mono fun q hq h2 => hq (by rw [h2, mul_zero])

/-- The quotient of two fields is a continuous function. -/
theorem IsField.continuousOn_div {v v' : S → ℂ} {O : Set S} (h : IsField v O)
    (h' : IsField v' O) (hO : IsOpen O) (h0 : ∀ p ∈ O, v' p ≠ 0) :
    ContinuousOn (fun p => v p / v' p) O := fun p hp => by
  set φ := chartAt ℂ p with hφ
  have hmem : φ.source ∩ O ∈ 𝓝 p :=
    (φ.open_source.inter hO).mem_nhds ⟨mem_chart_source ℂ p, hp⟩
  refine ((((h φ (chartAt_mem p)).continuousAt hmem).div
    ((h' φ (chartAt_mem p)).continuousAt hmem) (mul_ne_zero
      (toChart_ne_zero (chartAt_mem p) (mem_chart_source ℂ p)) (h0 p hp))).congr
        ?_).continuousWithinAt
  filter_upwards [hmem] with q hq
  exact mul_div_mul_left _ _ (toChart_ne_zero (chartAt_mem p) hq.1)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A vector orthogonal to `v` is a real multiple of `i v`. -/
theorem exists_eq_mul_I {g v : ℂ} (hv : v ≠ 0) (h : (conj g * v).re = 0) :
    ∃ c : ℝ, g = c * (Complex.I * v) := by
  refine ⟨(conj v * g).im / Complex.normSq v, ?_⟩
  have hn : Complex.normSq v ≠ 0 := fun h0 => hv (Complex.normSq_eq_zero.1 h0)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> field_simp <;> rw [Complex.normSq_apply]
  · linear_combination v.re * h
  · linear_combination v.im * h

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Four times the argument of a number `c i (a / b)` of the right half plane. -/
theorem four_mul_arg {a b z : ℂ} (hab : (conj a * b).im ≠ 0) {c : ℝ}
    (hz : z = (c : ℂ) * Complex.I * (a / b)) (hre : 0 < z.re) :
    4 * Complex.arg z = 2 * π - 4 * HeegaardFloer.lineAngle a b := by
  have ha : a ≠ 0 := fun h => by simp [h] at hab
  have him : (b / a).im = (conj a * b).im / Complex.normSq a := by
    simp [Complex.div_im, Complex.mul_im]
    ring
  have him0 : (b / a).im ≠ 0 := by
    rw [him]
    exact div_ne_zero hab fun h => ha (Complex.normSq_eq_zero.1 h)
  obtain ⟨q, c', hq, hang, hzq⟩ : ∃ (q : ℂ) (c' : ℝ), 0 < q.im ∧
      HeegaardFloer.lineAngle a b = q.arg ∧ z = (c' : ℂ) * (Complex.I * q⁻¹) := by
    rw [HeegaardFloer.lineAngle]
    by_cases h : 0 < (b / a).im
    · exact ⟨b / a, c, h, if_pos h, by rw [hz, inv_div]; ring⟩
    · refine ⟨-(b / a), -c, ?_, if_neg h, by rw [hz, inv_neg, inv_div]; push_cast; ring⟩
      rw [Complex.neg_im]
      linarith [lt_of_le_of_ne (not_lt.1 h) him0]
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hc' : 0 < c' := by
    have : z.re = c' * (q.im / Complex.normSq q) := by
      rw [hzq]
      simp [Complex.inv_im, Complex.mul_re, neg_div]
    rw [this] at hre
    exact pos_of_mul_pos_left hre (div_nonneg hq.le (Complex.normSq_nonneg q))
  have hlt : q.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hq.ne')
  have h0 : 0 ≤ q.arg := Complex.arg_nonneg_iff.2 hq.le
  have hinv : q⁻¹.arg = -q.arg := by rw [Complex.arg_inv, if_neg hlt.ne]
  rw [hang, hzq, Complex.arg_real_mul _ hc', Complex.arg_mul Complex.I_ne_zero (inv_ne_zero hq0),
    Complex.arg_I, hinv]
  · ring
  · rw [Complex.arg_I, hinv]
    constructor <;> linarith [Real.pi_pos]

end RegionIndex

end FloerAnalysis

end
