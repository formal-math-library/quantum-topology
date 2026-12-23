/-
Coefficients of the equation on the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.TRI.FibreBounds

/-!
# Coefficients on the punctured strip

The equation of a section of the punctured strip is `v_s + a (x, c, v) v_t + b (x, c, v) = 0` in
the coordinates of the strip; multiplied by the scale `σ` it is an expression in the stored jets
`(v, σ v_s, σ v_t)`.  If `T` is a holomorphic change of coordinates with derivative `α + iγ` and
`a'`, `b'` are the coefficients in the new coordinate, then `a = a'` and `b = (α - γ a) b'`.
Coefficients of a chart family with bounded geometry in the three kinds of ends are thus bounded
with all their derivatives in the parameter and the value away from the punctures, and so are
their transforms to the coordinate at a puncture near it.

## Main definitions

* `FloerAnalysis.Punctured.cornerFactor`, `FloerAnalysis.Punctured.cornerZero`: the change of the
  term of order zero.
* `FloerAnalysis.Punctured.IsPuncturedCoeff C U ρ R a b`: the hypotheses on coefficients.
* `FloerAnalysis.Punctured.puncturedMap`, `FloerAnalysis.Punctured.puncturedDomain`: the equation
  as a map into `L^p` of the punctured measure, and its domain.

## Main results

* `FloerAnalysis.Punctured.cornerFactor_cornerFactor`: the factors multiply.
* `FloerAnalysis.Punctured.IsPuncturedCoeff.cornerFactor_cornerZero`: the original coefficient
  from the transformed one.
* `FloerAnalysis.Punctured.IsPuncturedCoeff.mono`: the ends may be shortened.
-/

open MeasureTheory Set Metric HeegaardFloer
open scoped Real ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The endomorphism `Re κ - Im κ a`. -/
def cornerFactor (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  κ.re • ContinuousLinearMap.id ℝ (Fin d → ℂ) - κ.im • a

/-- The value of the factor. -/
theorem cornerFactor_apply (a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ) (v : Fin d → ℂ) :
    cornerFactor a κ v = κ.re • v - κ.im • a v :=
  rfl

/-- For `a` squaring to `-1` the factors multiply as the numbers do. -/
theorem cornerFactor_cornerFactor {a : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (ha : ∀ w, a (a w) = -w) (κ κ' : ℂ) (v : Fin d → ℂ) :
    cornerFactor a κ (cornerFactor a κ' v) = cornerFactor a (κ * κ') v := by
  simp only [cornerFactor_apply, map_sub, map_smul, ha, Complex.mul_re, Complex.mul_im]
  module

/-- The term of order zero in the coordinate at the puncture `c i`, at a point of the strip. -/
def cornerZero (a : TR.LeadCoeff d P) (b : TR.ZeroCoeff d P) (c : ℝ) (x : ℝ × ℝ)
    (z : P × (Fin d → ℂ)) : Fin d → ℂ :=
  cornerFactor (a x z) (cornerDeriv c (Complex.equivRealProdCLM.symm x))⁻¹ (b x z)

/-- The hypotheses on coefficients on the strip without the punctures, with parameters in `U` and
values in the ball of radius `ρ`: smooth up to the edges; `a`, the term `b` away from the
punctures and near each of them its transform to the coordinate there have derivatives in the
parameter and the value bounded uniformly in the point; `b` vanishes at the zero section beyond
`R` and, in the coordinate at a puncture, below `-R`; `a` squares to `-1` and leaves no real
vector real on the edges. -/
structure IsPuncturedCoeff (C : Finset ℝ) (U : Set P) (ρ R : ℝ) (a : TR.LeadCoeff d P)
    (b : TR.ZeroCoeff d P) : Prop where
  isOpen : IsOpen U
  radius_pos : 0 < ρ
  contDiffOn_lead : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2)
    (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ)
  contDiffOn_zero : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2)
    (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ)
  bounded_lead : HasFibreBounds C U ρ a
  bounded_main : HasFibreBounds C U ρ fun x z => mainCut hole C x • b x z
  bounded_corner : ∀ c ∈ C,
    HasFibreBounds C U ρ fun x z => punctureCut hole c x • cornerZero a b c x z
  end_zero : ∀ x ∈ puncturedStrip C, R ≤ |x.2| → ∀ q ∈ U, b x (q, 0) = 0
  corner_zero : ∀ c ∈ C, ∀ x ∈ puncturedStrip C,
    cornerSize c (Complex.equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * R)) →
      ∀ q ∈ U, b x (q, 0) = 0
  sq_lead : ∀ x ∈ puncturedStrip C, ∀ z ∈ U ×ˢ ball 0 ρ, ∀ w, a x z (a x z w) = -w
  totallyReal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ z ∈ U ×ˢ ball 0 ρ,
    z.2 ∈ realVectors d → ∀ w ∈ realVectors d, a x z w ∈ realVectors d → w = 0

variable {C : Finset ℝ} {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- The coefficient of order zero from its transform at a puncture. -/
theorem IsPuncturedCoeff.cornerFactor_cornerZero (h : IsPuncturedCoeff C U ρ R a b) {c : ℝ}
    (hc : c ∈ C) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) {z : P × (Fin d → ℂ)}
    (hz : z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ) :
    cornerFactor (a x z) (cornerDeriv c (Complex.equivRealProdCLM.symm x))
      (cornerZero a b c x z) = b x z := by
  have hne : cornerDeriv c (Complex.equivRealProdCLM.symm x) ≠ 0 := by
    refine div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e => hx.2 c hc ?_)
    simp [cornerSize, ← e]
  rw [cornerZero, cornerFactor_cornerFactor (h.sq_lead x hx z hz), mul_inv_cancel₀ hne]
  simp [cornerFactor_apply]

/-- The ends may be shortened. -/
theorem IsPuncturedCoeff.mono (h : IsPuncturedCoeff C U ρ R a b) {R' : ℝ} (hR : R ≤ R') :
    IsPuncturedCoeff C U ρ R' a b :=
  { h with
    end_zero := fun x hx ht => h.end_zero x hx (hR.trans ht)
    corner_zero := fun c hc x hx hxs => h.corner_zero c hc x hx
      (hxs.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))) }

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The term of order zero multiplied by the scale. -/
def scaledZero (C : Finset ℝ) (b : TR.ZeroCoeff d P) : TR.ZeroCoeff d P :=
  fun x z => scale C x • b x z

open Classical in
/-- The equation as a map into `L^p` of the punctured measure, on the stored jets; zero where
the expression is not in `L^p`. -/
def puncturedMap (a : TR.LeadCoeff d P) (b : TR.ZeroCoeff d P)
    (z : P × PuncturedSections d hC p) : Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  if h : MemLp (fun x => TR.jetExpr a (scaledZero C b) x (z.1,
      (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) p (puncturedMeasure C) then
    h.toLp _
  else 0

/-- The parameters in `U` together with the sections whose values stay in a closed ball of
radius less than `ρ`. -/
def puncturedDomain (U : Set P) (ρ : ℝ) : Set (P × PuncturedSections d hC p) :=
  {z | z.1 ∈ U ∧ ∃ r < ρ, ∀ x, ‖rep z.2 x‖ ≤ r}

end FloerAnalysis.Punctured
