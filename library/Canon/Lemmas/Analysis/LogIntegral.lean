/-
The integral of the logarithmic derivative along an arc in the punctured plane.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The integral of `dw / (w - q)` along an arc

For a continuously differentiable curve `γ : ℝ → ℂ` and a point `q` off the arc `γ [a, b]`, the
integral `∫ t in a..b, γ' t / (γ t - q)` measures the change of the logarithm of `γ t - q` along
the arc.

## Main results

* `LogIntegral.exp_integral_mul`: the exponential of the integral is the quotient
  `(γ b - q) / (γ a - q)` of the endpoints.
* `LogIntegral.integral_eq_log_sub_log`: if the arc, seen from `q` and multiplied by a constant
  `c`, stays in the slit plane, the integral is the difference of the values of the principal
  logarithm at the endpoints.
* `LogIntegral.continuousOn_integral`: the integral is a continuous function of `q` off the arc.
-/

open MeasureTheory intervalIntegral Set

open scoped Topology

namespace LogIntegral

variable {γ γ' : ℝ → ℂ}

/-- The integrand `γ' / (γ - q)` is continuous on the open set of parameters where the curve
avoids `q`. -/
theorem continuousOn_integrand (hγ : Continuous γ) (hγ' : Continuous γ') (q : ℂ) :
    ContinuousOn (fun t => γ' t / (γ t - q)) {t | γ t ≠ q} :=
  hγ'.continuousOn.div (hγ.sub continuous_const).continuousOn fun _ ht => sub_ne_zero.2 ht

/-- The integrand `γ' / (γ - q)` is integrable over an interval on which the curve avoids `q`. -/
theorem intervalIntegrable_integrand (hγ : Continuous γ) (hγ' : Continuous γ') {a b : ℝ} {q : ℂ}
    (hq : ∀ t ∈ uIcc a b, γ t ≠ q) :
    IntervalIntegrable (fun t => γ' t / (γ t - q)) volume a b :=
  ((continuousOn_integrand hγ hγ' q).mono hq).intervalIntegrable

/-- The primitive of the integrand `γ' / (γ - q)` has the integrand as its derivative at every
parameter `x` such that the curve avoids `q` between `a` and `x`. -/
theorem hasDerivAt_integral (hγ : Continuous γ) (hγ' : Continuous γ') {a x : ℝ} {q : ℂ}
    (hq : ∀ t ∈ uIcc a x, γ t ≠ q) :
    HasDerivAt (fun u => ∫ t in a..u, γ' t / (γ t - q)) (γ' x / (γ x - q)) x := by
  have hopen : IsOpen {t | γ t ≠ q} := isOpen_ne_fun hγ continuous_const
  have hx : x ∈ {t | γ t ≠ q} := hq x right_mem_uIcc
  exact integral_hasDerivAt_right (intervalIntegrable_integrand hγ hγ' hq)
    ((continuousOn_integrand hγ hγ' q).stronglyMeasurableAtFilter hopen x hx)
    ((continuousOn_integrand hγ hγ' q).continuousAt (hopen.mem_nhds hx))

/-- **The exponential of the integral of `dw / (w - q)` along an arc** is the quotient of the
endpoints seen from `q`: `exp (∫ γ' / (γ - q)) * (γ a - q) = γ b - q`. -/
theorem exp_integral_mul (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') {a b : ℝ} {q : ℂ}
    (hq : ∀ t ∈ uIcc a b, γ t ≠ q) :
    Complex.exp (∫ t in a..b, γ' t / (γ t - q)) * (γ a - q) = γ b - q := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- the case `a ≤ b`
  have main : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, γ t ≠ q) →
      Complex.exp (∫ t in a..b, γ' t / (γ t - q)) * (γ a - q) = γ b - q := by
    intro a b hab hq
    have hF : ∀ x ∈ Icc a b,
        HasDerivAt (fun u => ∫ t in a..u, γ' t / (γ t - q)) (γ' x / (γ x - q)) x := by
      intro x hx
      refine hasDerivAt_integral hγc hγ' fun t ht => hq t ?_
      rw [uIcc_of_le hx.1] at ht
      exact ⟨ht.1, ht.2.trans hx.2⟩
    have hg : ∀ x ∈ Icc a b, HasDerivAt
        (fun u => (γ u - q) * Complex.exp (-∫ t in a..u, γ' t / (γ t - q))) 0 x := by
      intro x hx
      have h1 := ((hγ x).sub_const q).mul ((hF x hx).neg.cexp)
      refine h1.congr_deriv ?_
      have hne : γ x - q ≠ 0 := sub_ne_zero.2 (hq x hx)
      field_simp
      ring
    have hconst := constant_of_has_deriv_right_zero
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hab, le_refl b⟩
    simp only [integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
    rw [← hconst, Complex.exp_neg]
    have hexp := Complex.exp_ne_zero (∫ t in a..b, γ' t / (γ t - q))
    field_simp
  rcases le_total a b with hab | hab
  · exact main a b hab (by rwa [uIcc_of_le hab] at hq)
  · have h1 := main b a hab (by rwa [uIcc_of_ge hab] at hq)
    rw [integral_symm, Complex.exp_neg, ← h1]
    have hexp := Complex.exp_ne_zero (∫ t in b..a, γ' t / (γ t - q))
    field_simp

/-- **The integral of `dw / (w - q)` along an arc that stays in a slit plane.** If, for a
constant `c`, the points `c * (γ t - q)` of the arc avoid the closed negative real half-line, the
integral is the difference of the principal logarithms of the endpoints. -/
theorem integral_eq_log_sub_log (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') {a b : ℝ}
    {q c : ℂ} (hq : ∀ t ∈ uIcc a b, c * (γ t - q) ∈ Complex.slitPlane) :
    ∫ t in a..b, γ' t / (γ t - q) =
      Complex.log (c * (γ b - q)) - Complex.log (c * (γ a - q)) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hc : c ≠ 0 := by
    rintro rfl
    have := hq a left_mem_uIcc
    rw [zero_mul] at this
    exact Complex.slitPlane_ne_zero this rfl
  have hne : ∀ t ∈ uIcc a b, γ t ≠ q := by
    intro t ht h
    have := hq t ht
    rw [h, sub_self, mul_zero] at this
    exact Complex.slitPlane_ne_zero this rfl
  refine integral_eq_sub_of_hasDerivAt (f := fun t => Complex.log (c * (γ t - q))) ?_
    (intervalIntegrable_integrand hγc hγ' hne)
  intro x hx
  have h1 := (((hγ x).sub_const q).const_mul c).clog_real (hq x hx)
  refine h1.congr_deriv ?_
  have hne' : γ x - q ≠ 0 := sub_ne_zero.2 (hne x hx)
  field_simp

/-- **The integral of `dw / (w - q)` along an arc depends continuously on `q`** off the arc. -/
theorem continuousOn_integral (hγ : Continuous γ) (hγ' : Continuous γ') (a b : ℝ) :
    ContinuousOn (fun q => ∫ t in a..b, γ' t / (γ t - q)) (γ '' uIcc a b)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  -- clamp the parameter to the interval, so that the integrand is continuous everywhere
  have hab : min a b ≤ max a b := min_le_max
  let P : ℝ → ℝ := fun t => (projIcc (min a b) (max a b) hab t : ℝ)
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPmem : ∀ t, P t ∈ uIcc a b := fun t => (projIcc (min a b) (max a b) hab t).2
  have hPeq : ∀ t ∈ uIcc a b, P t = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem hab ht)
  let f : ↥(γ '' uIcc a b)ᶜ → ℝ → ℂ := fun q t => γ' (P t) / (γ (P t) - q)
  have hf : Continuous f.uncurry := by
    refine ((hγ'.comp hP).comp continuous_snd).div
      (((hγ.comp hP).comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)) ?_
    rintro ⟨q, t⟩
    refine sub_ne_zero.2 fun h => q.2 ?_
    exact ⟨P t, hPmem t, h⟩
  have h1 := continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf a b
  refine h1.congr fun q => ?_
  refine integral_congr fun t ht => ?_
  simp only [f, hPeq t ht]

end LogIntegral
