/-
The derivative in the parameters of the equation of a triangle depends only on that of the
families.
-/
import Canon.Lemmas.FloerAnalysis.TR.CoveringFamily
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative

/-!
# Comparing families over the triangle

At a point of the strip a family over the triangle enters the equation in a chart through its
value at the point of the disc there, as a path enters that of a strip through its value at the
abscissa.  So if along a map of parameters `S` two families through one family have the same
derivative at every point of the punctured triangle, the derivative of the equation of the first
at any section is that of the second composed with `S`, and ontoness passes to every family whose
directions cover those of another.

## Main results

* `FloerAnalysis.fderiv_puncturedMap_comparison`: the comparison.
* `FloerAnalysis.surjective_fderiv_puncturedMap_of_covering`: so ontoness is inherited.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain scaledZero IsPuncturedCoeff)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ}
  {hC : IsSpaced C}

/-- The points of the open strip go to the open disc. -/
theorem trianglePoint_mem_of_openStrip {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    trianglePoint x ∈ ball (0 : ℂ) 1 := by
  have hre : ((x.1 : ℂ) + x.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := by simpa using hx.1
  exact mem_ball_zero_iff.2 (norm_stripMap_lt hre.1 hre.2)

/-- **Comparison of two families over the triangle.**  Let `F` and `G` pass through one family
and let the values of `G` along `S a` have at `0` the derivative of those of `F` along `a`.  Then
the derivative of the equation of `G` at a section is, along `S`, that of `F`. -/
theorem fderiv_puncturedMap_comparison [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (hp : 2 < p) (hp' : p ≠ ⊤) {F : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {G : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {U : Set P} {U' : Set Q} {ρ R R' : ℝ}
    (hF : IsPuncturedCoeff C U ρ R (triangleLead Φ F) (triangleZero Φ F))
    (hG : IsPuncturedCoeff C U' ρ R' (triangleLead Φ G) (triangleZero Φ G))
    (hU : (0 : P) ∈ U) (hU' : (0 : Q) ∈ U') (h₀ : G 0 = F 0) (S : P → Q)
    (hder : ∀ (a : P), ∀ z ∈ ball (0 : ℂ) 1, ∀ y : X,
      ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivAt (fun r : ℝ => GLUB.flatPath (fun _ => F (r • a) z) 0 y) A 0 ∧
          HasDerivAt (fun r : ℝ => GLUB.flatPath (fun _ => G (r • S a) z) 0 y) A 0)
    {ξ : PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ x, ‖Punctured.rep ξ x‖ ≤ r)
    (h : P × PuncturedSections d hC p) :
    fderiv ℝ (puncturedMap (triangleLead Φ G) (triangleZero Φ G)) (0, ξ) (S h.1, h.2) =
      fderiv ℝ (puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (0, ξ) h := by
  obtain ⟨r, hr, hle⟩ := hξ
  have hξG : ((0 : Q), ξ) ∈ puncturedDomain (p := p) U' ρ := ⟨hU', r, hr, hle⟩
  have hξF : ((0 : P), ξ) ∈ puncturedDomain (p := p) U ρ := ⟨hU, r, hr, hle⟩
  have hG' := Punctured.fderiv_puncturedMap_ae (p := p) hp hp' hG hξG (S h.1, h.2)
  have hF' := Punctured.fderiv_puncturedMap_ae (p := p) hp hp' hF hξF h
  refine Lp.ext ?_
  refine hG'.trans (EventuallyEq.trans ?_ hF'.symm)
  filter_upwards [Punctured.rep_ae_eq ξ, Punctured.ae_mem_interior C]
    with x hrep hxi
  have hx : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hxi
  obtain ⟨hσ, -, -⟩ := Punctured.scale_spec C x
  set σ := Punctured.scale C x with hσdef
  have hscale : ∀ w : Fin d → ℂ, σ • σ⁻¹ • w = w := fun w => by
    rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  set z : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  set v : TR.Jet d := (h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hrep ▸ hle x : ‖z.1‖ ≤ r).trans_lt hr)
  set z' : TR.Jet d := (z.1, σ⁻¹ • z.2.1, σ⁻¹ • z.2.2) with hz'def
  have hdF : DifferentiableAt ℝ (TR.jetExpr (triangleLead Φ F) (triangleZero Φ F) x) (0, z') :=
    hF.differentiableAt_jetExpr hx hU hz
  have hdG : DifferentiableAt ℝ (TR.jetExpr (triangleLead Φ G) (triangleZero Φ G) x) (0, z') :=
    hG.differentiableAt_jetExpr hx hU' hz
  have ez : z = (z.1, σ • z'.2.1, σ • z'.2.2) := by simp [hz'def, hscale]
  have ev : v = (v.1, σ • σ⁻¹ • v.2.1, σ • σ⁻¹ • v.2.2) := by simp [hscale]
  show fderiv ℝ (TR.jetExpr (triangleLead Φ G) (scaledZero _ (triangleZero Φ G)) x) (0, z)
      (S h.1, v) =
    fderiv ℝ (TR.jetExpr (triangleLead Φ F) (scaledZero _ (triangleZero Φ F)) x) (0, z) (h.1, v)
  rw [ez, ev, hσdef, Punctured.fderiv_jetExpr_scaled hdG,
    Punctured.fderiv_jetExpr_scaled hdF]
  refine congrArg (Punctured.scale _ x • ·) ?_
  obtain ⟨A, hA, hA'⟩ := hder h.1 _ (trianglePoint_mem_of_openStrip hx) (Φ (x, z'.1))
  exact TR.fderiv_jetExpr_comparison (Φ := Φ) (F := fun c _ => F c (trianglePoint x))
    (G := fun c _ => G c (trianglePoint x)) (by rw [h₀]) hdF hdG hA hA' _

/-- So where the equation of `F` has an onto derivative, so does that of `G`. -/
theorem surjective_fderiv_puncturedMap_of_covering [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (hp : 2 < p) (hp' : p ≠ ⊤) {F : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {G : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {U : Set P} {U' : Set Q} {ρ R R' : ℝ}
    (hF : IsPuncturedCoeff C U ρ R (triangleLead Φ F) (triangleZero Φ F))
    (hG : IsPuncturedCoeff C U' ρ R' (triangleLead Φ G) (triangleZero Φ G))
    (hU : (0 : P) ∈ U) (hU' : (0 : Q) ∈ U') (h₀ : G 0 = F 0) (S : P → Q)
    (hder : ∀ (a : P), ∀ z ∈ ball (0 : ℂ) 1, ∀ y : X,
      ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivAt (fun r : ℝ => GLUB.flatPath (fun _ => F (r • a) z) 0 y) A 0 ∧
          HasDerivAt (fun r : ℝ => GLUB.flatPath (fun _ => G (r • S a) z) 0 y) A 0)
    {ξ : PuncturedSections d hC p} (hξ : ∃ r < ρ, ∀ x, ‖Punctured.rep ξ x‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ F) (triangleZero Φ F)) (0, ξ))) :
    Function.Surjective (fderiv ℝ
      (puncturedMap (triangleLead Φ G) (triangleZero Φ G)) (0, ξ)) := fun y => by
  obtain ⟨h, rfl⟩ := hsurj y
  exact ⟨(S h.1, h.2), fderiv_puncturedMap_comparison hp hp' hF hG hU hU' h₀ S hder hξ h⟩

end FloerAnalysis
