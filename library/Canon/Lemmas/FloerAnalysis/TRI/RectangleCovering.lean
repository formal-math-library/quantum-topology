/-
The derivative in the parameters of the equation of rectangles depends only on that of the
families.
-/
import Canon.Lemmas.FloerAnalysis.TR.CoveringFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEquationDerivative
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative

/-!
# Comparing families over rectangles

At a point of the strip and a translation `δ` a family over rectangles enters the equation
through its value at the height `h + δ` and the moved point only; the term that `δ` adds does
not see the family.  So if along a map `S` of parameters two families through one family have the
same derivative on the rectangles, the derivative of the equation of the first at any height and
section is that of the second composed with `S`, and ontoness passes to every family whose
directions cover those of another.

## Main results

* `FloerAnalysis.surjective_fderiv_rectangleEquation_of_covering`: ontoness is inherited.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain scaledZero IsPuncturedCoeff)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {h : ℝ} {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ}
  {hC : IsSpaced C}
  {F : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : Q → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- At a point of the strip two families through one family whose values there have along `a`
and `b` the same derivative give the expression of the equation of rectangles the same derivative
along `((a, t), v)` and `((b, t), v)`. -/
theorem fderiv_jetExpr_rectangle_comparison (h₀ : G 0 = F 0) {x : ℝ × ℝ} {z : TR.Jet d} {δ : ℝ}
    (hF : DifferentiableAt ℝ (TR.jetExpr (rectangleLead h Φ F) (rectangleZero h Φ F) x)
      ((0, δ), z))
    (hG : DifferentiableAt ℝ (TR.jetExpr (rectangleLead h Φ G) (rectangleZero h Φ G) x)
      ((0, δ), z))
    {a : P} {b : Q} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasDerivAt
      (fun r : ℝ => GLUB.flatPath (fun _ => F (r • a) (rectanglePoint h δ x)) x.1 (Φ (x, z.1))) A 0)
    (hA' : HasDerivAt
      (fun r : ℝ => GLUB.flatPath (fun _ => G (r • b) (rectanglePoint h δ x)) x.1 (Φ (x, z.1))) A 0)
    (t : ℝ) (v : TR.Jet d) :
    fderiv ℝ (TR.jetExpr (rectangleLead h Φ G) (rectangleZero h Φ G) x) ((0, δ), z) ((b, t), v) =
      fderiv ℝ (TR.jetExpr (rectangleLead h Φ F) (rectangleZero h Φ F) x) ((0, δ), z)
        ((a, t), v) := by
  set f := TR.jetExpr (rectangleLead h Φ F) (rectangleZero h Φ F) x
  set g := TR.jetExpr (rectangleLead h Φ G) (rectangleZero h Φ G) x
  set k : Fin d → ℂ := (δ * deriv (rectangleBandWeight h) x.2) • GLUB.chartB Φ (fun _ _ => 0) (x, z.1)
  -- along the parameters
  have hlF : HasDerivAt (fun r : ℝ => ((r • a, δ), z)) ((a, (0 : ℝ)), (0 : TR.Jet d)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk
      (hasDerivAt_const (0 : ℝ) δ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hlG : HasDerivAt (fun r : ℝ => ((r • b, δ), z)) ((b, (0 : ℝ)), (0 : TR.Jet d)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const b).prodMk
      (hasDerivAt_const (0 : ℝ) δ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hfF : (fun r : ℝ => f ((r • a, δ), z)) = fun r =>
      TR.jetExpr (TR.chartLead Φ fun c _ => F c (rectanglePoint h δ x))
        (TR.chartZero Φ fun c _ => F c (rectanglePoint h δ x)) x (r • a, z) + k := by
    funext r
    simp only [f, k, TR.jetExpr, rectangleLead, rectangleZero, TR.chartLead, TR.chartZero]
    abel
  have hfG : (fun r : ℝ => g ((r • b, δ), z)) = fun r =>
      TR.jetExpr (TR.chartLead Φ fun c _ => G c (rectanglePoint h δ x))
        (TR.chartZero Φ fun c _ => G c (rectanglePoint h δ x)) x (r • b, z) + k := by
    funext r
    simp only [g, k, TR.jetExpr, rectangleLead, rectangleZero, TR.chartLead, TR.chartZero]
    abel
  have e₁ := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlF (by simp)).unique
    (hfF ▸ (TR.hasDerivAt_jetExpr_param
      (J := fun c _ => F c (rectanglePoint h δ x)) hA).add_const k)
  have e₂ := (hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlG (by simp)).unique
    (hfG ▸ (TR.hasDerivAt_jetExpr_param
      (J := fun c _ => G c (rectanglePoint h δ x)) hA').add_const k)
  -- along the translation and the jet
  set ιF : ℝ × TR.Jet d →L[ℝ] (P × ℝ) × TR.Jet d :=
    (ContinuousLinearMap.inr ℝ P ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  set ιG : ℝ × TR.Jet d →L[ℝ] (Q × ℝ) × TR.Jet d :=
    (ContinuousLinearMap.inr ℝ Q ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  have hfun : (fun w : ℝ × TR.Jet d => g (ιG w)) = fun w => f (ιF w) := by
    funext ⟨t', w'⟩
    show g ((0, t'), w') = f ((0, t'), w')
    simp only [f, g, TR.jetExpr, rectangleLead, rectangleZero, h₀]
  have hG' : HasFDerivAt g (fderiv ℝ g ((0, δ), z)) (ιG (δ, z)) := hG.hasFDerivAt
  have hF' : HasFDerivAt f (fderiv ℝ f ((0, δ), z)) (ιF (δ, z)) := hF.hasFDerivAt
  have h₁ : HasFDerivAt (fun w : ℝ × TR.Jet d => g (ιG w))
      ((fderiv ℝ g ((0, δ), z)).comp ιG) (δ, z) := hG'.comp (δ, z) ιG.hasFDerivAt
  rw [hfun] at h₁
  have e₃ := h₁.unique (hF'.comp (δ, z) ιF.hasFDerivAt)
  have hv : fderiv ℝ g ((0, δ), z) ((0, t), v) = fderiv ℝ f ((0, δ), z) ((0, t), v) :=
    DFunLike.congr_fun e₃ (t, v)
  rw [show ((b, t), v) = ((b, (0 : ℝ)), (0 : TR.Jet d)) + (((0 : Q), t), v) by simp,
    show ((a, t), v) = ((a, (0 : ℝ)), (0 : TR.Jet d)) + (((0 : P), t), v) by simp, map_add,
    map_add, e₂.trans e₁.symm, hv]

/-- **Ontoness is inherited.**  Where the equation of `F` has an onto derivative, so does that
of a family `G` through the same family that has along `S` the same derivative. -/
theorem surjective_fderiv_rectangleEquation_of_covering [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Q] (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set (P × ℝ)} {U' : Set (Q × ℝ)}
    {ρ R R' : ℝ} (hF : IsPuncturedCoeff C U ρ R (rectangleLead h Φ F) (rectangleZero h Φ F))
    (hG : IsPuncturedCoeff C U' ρ R' (rectangleLead h Φ G) (rectangleZero h Φ G))
    {δ : ℝ} (hU : ((0 : P), δ) ∈ U) (hU' : ((0 : Q), δ) ∈ U') (h₀ : G 0 = F 0) (S : P → Q)
    (hder : ∀ (a : P) (x : ℝ × ℝ), x ∈ openStrip → ∀ y : X,
      ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        HasDerivAt (fun r : ℝ => GLUB.flatPath (fun _ => F (r • a) (rectanglePoint h δ x)) x.1 y)
            A 0 ∧
          HasDerivAt
            (fun r : ℝ => GLUB.flatPath (fun _ => G (r • S a) (rectanglePoint h δ x)) x.1 y) A 0)
    {ξ : PuncturedSections d hC p} (hξ : ∃ r < ρ, ∀ x, ‖Punctured.rep ξ x‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ (rectangleEquation h Φ F) ((0, δ), ξ))) :
    Function.Surjective (fderiv ℝ (rectangleEquation h Φ G) ((0, δ), ξ)) := fun y => by
  obtain ⟨⟨⟨a, t⟩, η⟩, rfl⟩ := hsurj y
  refine ⟨((S a, t), η), ?_⟩
  obtain ⟨r, hr, hle⟩ := hξ
  have hξG : (((0 : Q), δ), ξ) ∈ puncturedDomain (p := p) U' ρ := ⟨hU', r, hr, hle⟩
  have hξF : (((0 : P), δ), ξ) ∈ puncturedDomain (p := p) U ρ := ⟨hU, r, hr, hle⟩
  have hdP : DifferentiableAt ℝ (puncturedMap (hC := hC) (p := p) (rectangleLead h Φ F)
      (rectangleZero h Φ F)) ((0, δ), ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hF).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' hF.isOpen ρ).mem_nhds hξF)).differentiableAt
        (by simp)
  have hdQ : DifferentiableAt ℝ (puncturedMap (hC := hC) (p := p) (rectangleLead h Φ G)
      (rectangleZero h Φ G)) ((0, δ), ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hG).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' hG.isOpen ρ).mem_nhds hξG)).differentiableAt
        (by simp)
  rw [fderiv_rectangleEquation_apply hdQ, fderiv_rectangleEquation_apply hdP]
  refine congrArg (· + (t • bandTerm (deriv (rectangleBandWeight h)) ξ +
    δ • bandTerm (deriv (rectangleBandWeight h)) η)) ?_
  refine Lp.ext ((Punctured.fderiv_puncturedMap_ae (p := p) hp hp' hG hξG ((S a, t), η)).trans
    (EventuallyEq.trans ?_
      (Punctured.fderiv_puncturedMap_ae (p := p) hp hp' hF hξF ((a, t), η)).symm))
  filter_upwards [Punctured.rep_ae_eq ξ, Punctured.ae_mem_interior C] with x hrep hxi
  have hx : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hxi
  obtain ⟨hσ, -, -⟩ := Punctured.scale_spec C x
  set σ := Punctured.scale C x with hσdef
  have hscale : ∀ w : Fin d → ℂ, σ • σ⁻¹ • w = w := fun w => by
    rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  set z : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  set v : TR.Jet d := (η : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hrep ▸ hle x : ‖z.1‖ ≤ r).trans_lt hr)
  set z' : TR.Jet d := (z.1, σ⁻¹ • z.2.1, σ⁻¹ • z.2.2) with hz'def
  have hdF : DifferentiableAt ℝ (TR.jetExpr (rectangleLead h Φ F) (rectangleZero h Φ F) x)
      (((0 : P), δ), z') := hF.differentiableAt_jetExpr hx hU hz
  have hdG : DifferentiableAt ℝ (TR.jetExpr (rectangleLead h Φ G) (rectangleZero h Φ G) x)
      (((0 : Q), δ), z') := hG.differentiableAt_jetExpr hx hU' hz
  have ez : z = (z.1, σ • z'.2.1, σ • z'.2.2) := by simp [hz'def, hscale]
  have ev : v = (v.1, σ • σ⁻¹ • v.2.1, σ • σ⁻¹ • v.2.2) := by simp [hscale]
  show fderiv ℝ (TR.jetExpr (rectangleLead h Φ G) (scaledZero _ (rectangleZero h Φ G)) x)
      ((0, δ), z) ((S a, t), v) =
    fderiv ℝ (TR.jetExpr (rectangleLead h Φ F) (scaledZero _ (rectangleZero h Φ F)) x)
      ((0, δ), z) ((a, t), v)
  rw [ez, ev, hσdef, Punctured.fderiv_jetExpr_scaled hdG, Punctured.fderiv_jetExpr_scaled hdF]
  refine congrArg (Punctured.scale _ x • ·) ?_
  obtain ⟨A, hA, hA'⟩ := hder a x hx (Φ (x, z'.1))
  exact fderiv_jetExpr_rectangle_comparison h₀ hdF hdG hA hA' t _

end FloerAnalysis
