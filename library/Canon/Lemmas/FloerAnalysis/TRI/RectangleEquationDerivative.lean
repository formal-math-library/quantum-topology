/-
Smoothness of the equation of the rectangles of nearby heights and its derivative at the height of
the chart family.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation

/-!
# The derivative of the equation of rectangles

The equation of the rectangles of the heights `h + δ` is smooth in the parameters, the height and
the section where its coefficients have uniform fibre bounds.  At `δ = 0` its derivative with `δ`
held fixed is that of the equation at the height `h`, so it is onto when that one is, and at small
`δ` its part in the section stays Fredholm of the same index.

## Main results

* `FloerAnalysis.contDiffOn_rectangleEquation`: smoothness.
* `FloerAnalysis.fderiv_rectangleEquation_fixed`: the derivative with the height held fixed.
* `FloerAnalysis.surjective_fderiv_rectangleEquation`: ontoness from a fixed height.
* `FloerAnalysis.fderiv_rectangleEquation_slice_const`: the derivative in height and section is
  that of the constant family at the parameter.
* `FloerAnalysis.eventually_isFredholm_slice`: the index near a Fredholm point.
-/

open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {h ρ R : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {U : Set (P × ℝ)}

/-- **The equation is smooth** in the parameters, the height and the section. -/
theorem contDiffOn_rectangleEquation [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J)) :
    ContDiffOn ℝ ∞ (rectangleEquation (hC := hC) (p := p) h Φ J)
      (puncturedDomain (d := d) (hC := hC) (p := p) U ρ) := by
  have h₁ := Punctured.contDiffOn_puncturedMap (hC := hC) (p := p) hp hp' hab
  set L := bandTerm (hC := hC) (p := p) (d := d) (deriv (rectangleBandWeight h)) with hL
  have h₂ : ContDiff ℝ ∞ fun z : (P × ℝ) × PuncturedSections d hC p => z.1.2 • L z.2 :=
    ContDiff.smul (contDiff_snd.comp contDiff_fst) (L.contDiff.comp contDiff_snd)
  exact h₁.add h₂.contDiffOn

/-- At a point of the domain the equation is smooth. -/
theorem contDiffAt_rectangleEquation [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    {z : (P × ℝ) × PuncturedSections d hC p} (hz : z ∈ puncturedDomain U ρ) :
    ContDiffAt ℝ ∞ (rectangleEquation h Φ J) z :=
  (contDiffOn_rectangleEquation hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)

/-- The derivative with the height held at that of the chart family is the derivative of the
equation there. -/
theorem fderiv_rectangleEquation_fixed {c : P} {ξ : PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (rectangleEquation h Φ J) ((c, 0), ξ)) (r : P)
    (η : PuncturedSections d hC p) :
    fderiv ℝ (puncturedMap (triangleLead Φ fun c z => J c (h, z))
        (triangleZero Φ fun c z => J c (h, z))) (c, ξ) (r, η) =
      fderiv ℝ (rectangleEquation h Φ J) ((c, 0), ξ) ((r, 0), η) := by
  set ι : P × PuncturedSections d hC p →L[ℝ] (P × ℝ) × PuncturedSections d hC p :=
    (ContinuousLinearMap.inl ℝ P ℝ).prodMap (ContinuousLinearMap.id ℝ _) with hι
  have he : puncturedMap (hC := hC) (p := p) (triangleLead Φ fun c z => J c (h, z))
      (triangleZero Φ fun c z => J c (h, z)) = rectangleEquation h Φ J ∘ ι :=
    funext fun z => (rectangleEquation_zero h Φ J z.1 z.2).symm
  have hd' : HasFDerivAt (rectangleEquation h Φ J)
      (fderiv ℝ (rectangleEquation h Φ J) ((c, 0), ξ)) (ι (c, ξ)) := hd.hasFDerivAt
  rw [he, (hd'.comp (c, ξ) ι.hasFDerivAt).fderiv]
  rfl

/-- Where the derivative at a fixed height is onto, so is that with the height free. -/
theorem surjective_fderiv_rectangleEquation {c : P} {ξ : PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (rectangleEquation h Φ J) ((c, 0), ξ))
    (hs : Function.Surjective (fderiv ℝ (puncturedMap (triangleLead Φ fun c z => J c (h, z))
      (triangleZero Φ fun c z => J c (h, z))) (c, ξ))) :
    Function.Surjective (fderiv ℝ (rectangleEquation h Φ J) ((c, 0), ξ)) := fun η => by
  obtain ⟨⟨r, η'⟩, hη⟩ := hs η
  exact ⟨((r, 0), η'), by rw [← fderiv_rectangleEquation_fixed hd, hη]⟩

/-- The linearisation in the section at the height of the chart family is that at a fixed
height. -/
theorem fderiv_rectangleEquation_section {c : P} {ξ : PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (rectangleEquation h Φ J) ((c, 0), ξ)) :
    (fderiv ℝ (rectangleEquation h Φ J) ((c, 0), ξ)).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p)) =
      (fderiv ℝ (puncturedMap (triangleLead Φ fun c z => J c (h, z))
        (triangleZero Φ fun c z => J c (h, z))) (c, ξ)).comp
          (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)) :=
  ContinuousLinearMap.ext fun η =>
    (fderiv_rectangleEquation_fixed hd 0 η).symm

/-- The derivative of the equation: that of the equation of the punctured strip and the two terms
of the product `δ ξ`. -/
theorem fderiv_rectangleEquation_apply {c : P} {δ : ℝ} {ξ : PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (puncturedMap (hC := hC) (p := p) (rectangleLead h Φ J)
      (rectangleZero h Φ J)) ((c, δ), ξ)) (r : P) (t : ℝ) (η : PuncturedSections d hC p) :
    fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ) ((r, t), η) =
      fderiv ℝ (puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J)) ((c, δ), ξ) ((r, t), η) +
        (t • bandTerm (deriv (rectangleBandWeight h)) ξ + δ • bandTerm (deriv (rectangleBandWeight h)) η) := by
  set L := bandTerm (hC := hC) (p := p) (d := d) (deriv (rectangleBandWeight h))
  set π : (P × ℝ) × PuncturedSections d hC p →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      (ContinuousLinearMap.fst ℝ (P × ℝ) (PuncturedSections d hC p))
  set M := L.comp (ContinuousLinearMap.snd ℝ (P × ℝ) (PuncturedSections d hC p))
  have h₂ : HasFDerivAt (fun q : (P × ℝ) × PuncturedSections d hC p => π q • M q)
      (π ((c, δ), ξ) • M + π.smulRight (M ((c, δ), ξ))) ((c, δ), ξ) :=
    π.hasFDerivAt.smul M.hasFDerivAt
  have hfun : rectangleEquation (hC := hC) (p := p) h Φ J = fun q =>
      puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J) q + π q • M q := rfl
  have h₃ := hd.hasFDerivAt.fun_add h₂
  rw [hfun, h₃.fderiv]
  show fderiv ℝ (puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J)) ((c, δ), ξ) ((r, t), η) +
    (δ • L η + t • L ξ) = _
  rw [add_comm (δ • L η)]

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- At a parameter the equation is that of the constant family there. -/
theorem rectangleEquation_const (c : P) (c' : Q) (δ : ℝ) (ξ : PuncturedSections d hC p) :
    rectangleEquation h Φ (fun _ : Q => J c) ((c', δ), ξ) =
      rectangleEquation h Φ J ((c, δ), ξ) :=
  rfl

/-- So is the derivative in the height and the section. -/
theorem fderiv_rectangleEquation_slice_const {c : P} {c' : Q} {δ : ℝ}
    {ξ : PuncturedSections d hC p}
    (hd : DifferentiableAt ℝ (rectangleEquation h Φ J) ((c, δ), ξ))
    (hd' : DifferentiableAt ℝ (rectangleEquation h Φ fun _ : Q => J c) ((c', δ), ξ))
    (w : ℝ × PuncturedSections d hC p) :
    fderiv ℝ (rectangleEquation h Φ fun _ : Q => J c) ((c', δ), ξ) ((0, w.1), w.2) =
      fderiv ℝ (rectangleEquation h Φ J) ((c, δ), ξ) ((0, w.1), w.2) := by
  set ι : ℝ × PuncturedSections d hC p →L[ℝ] (P × ℝ) × PuncturedSections d hC p :=
    (ContinuousLinearMap.inr ℝ P ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  set ι' : ℝ × PuncturedSections d hC p →L[ℝ] (Q × ℝ) × PuncturedSections d hC p :=
    (ContinuousLinearMap.inr ℝ Q ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  have hg : HasFDerivAt (fun q : ℝ × PuncturedSections d hC p => ((c, q.1), q.2)) ι (δ, ξ) := by
    refine ((hasFDerivAt_prodMk_right c δ).comp (δ, ξ) hasFDerivAt_fst).prodMk hasFDerivAt_snd
      |>.congr_fderiv ?_
    ext <;> simp [ι]
  have hg' : HasFDerivAt (fun q : ℝ × PuncturedSections d hC p => ((c', q.1), q.2)) ι' (δ, ξ) := by
    refine ((hasFDerivAt_prodMk_right c' δ).comp (δ, ξ) hasFDerivAt_fst).prodMk hasFDerivAt_snd
      |>.congr_fderiv ?_
    ext <;> simp [ι']
  exact DFunLike.congr_fun ((hd'.hasFDerivAt.comp (δ, ξ) hg').unique
    ((hd.hasFDerivAt.comp (δ, ξ) hg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl))) w

/-- The same for a map with parameters of dimension zero: there the derivative is onto exactly
when its part in the height and the section is. -/
theorem surjective_iff_height_section [Subsingleton Q] {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] (L : (Q × ℝ) × PuncturedSections d hC p →L[ℝ] G) :
    Function.Surjective L ↔
      Function.Surjective fun w : ℝ × PuncturedSections d hC p => L ((0, w.1), w.2) := by
  refine ⟨fun hs η => ?_, fun hs η => ?_⟩
  · obtain ⟨⟨⟨r, t⟩, ξ⟩, hη⟩ := hs η
    exact ⟨(t, ξ), by rwa [Subsingleton.elim r 0] at hη⟩
  · obtain ⟨w, hw⟩ := hs η
    exact ⟨_, hw⟩

/-- **Near a point at which the linearisation in the section is Fredholm it stays Fredholm of
the same index.** -/
theorem eventually_isFredholm_slice [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    [CompleteSpace (PuncturedSections d hC p)]
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    {z : (P × ℝ) × PuncturedSections d hC p} (hz : z ∈ puncturedDomain U ρ)
    (hF : ((fderiv ℝ (rectangleEquation h Φ J) z).comp
      (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).IsFredholm) :
    ∀ᶠ w in 𝓝 z, ((fderiv ℝ (rectangleEquation h Φ J) w).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).IsFredholm ∧
      ((fderiv ℝ (rectangleEquation h Φ J) w).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).toLinearMap.index =
      ((fderiv ℝ (rectangleEquation h Φ J) z).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).toLinearMap.index := by
  have hc := ((contDiffOn_rectangleEquation (hC := hC) hp hp' hab).continuousOn_fderiv_of_isOpen
    (Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ) (by simp)).continuousAt
      ((Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)
  have ht : ContinuousAt (fun w => (fderiv ℝ (rectangleEquation (hC := hC) (p := p) h Φ J) w).comp
      (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))) z :=
    hc.clm_comp continuousAt_const
  exact ht.eventually (eventually_isFredholm_index_eq hF)

end FloerAnalysis
