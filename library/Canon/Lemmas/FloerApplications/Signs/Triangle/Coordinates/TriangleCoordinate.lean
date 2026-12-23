/-
The value of a form at a point of the section as a coordinate of the nearby triangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerApplications.Signs.Triangle.SectionDirection
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport

/-!
# The coordinate of a triangle

In a space of triangles of one class read in chart families as good zeros of the equation, let the
equation completed by a form at a point have bijective derivative at the section of a triangle.
Then bijectivity persists and the sections of the nearby triangles are a function, with a
derivative at the triangle, of the value of the form.  At a good zero the operator of the
representative is the linearised equation.

## Main definitions

* `FarFloer.Signs.IsTriangleSpace`: a space of triangles of one class read as good zeros.
* `FarFloer.Signs.triangleCoordinate`: the value of the form at the point, in a chart family.

## Main results

* `FarFloer.Signs.eventually_bijective_eval`: persistence.
* `FarFloer.Signs.exists_triangle_section_inverse`: the sections as a function of the value.
* `FarFloer.Signs.isTriangleLinearization_of_zero`: the linearisation at a good zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections IsTriangleLinearization)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The value of the form `ℓ` at the point `p₀`, in the inverse `Ψ` of a chart family, of a map. -/
def triangleCoordinate (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (w : C(closedBall (0 : ℂ) 1, X)) : ℝ :=
  ℓ (Ψ (p₀, stripForm w p₀))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The space `A` consists of triangles of the class `ψ`.  In each chart family a section of one of
them is a good unknown that solves the equation, and the triangles near one with a section have
sections near it. -/
structure IsTriangleSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] {Tα Tβ Tγ : Set X} {x y v : X}
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (ψ : TriangleClass Tα Tβ Tγ x y v)
    {A : Type*} [TopologicalSpace A] (ev : A → C(closedBall (0 : ℂ) 1, X)) : Prop where
  continuous : Continuous ev
  injective : Function.Injective ev
  class_eq : ∀ a, ∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v (ev a), Quot.mk _ ⟨ev a, h⟩ = ψ
  good : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
    ∀ (a : A) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) →
        Punctured.rep ξ ∈ triangleSections d ∧ triangleEquation (p := p) Φ K ξ = 0
  nearby : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
    ∀ (a : A) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) → ∀ O ∈ 𝓝 ξ,
        ∀ᶠ b in 𝓝 a, ∃ ζ ∈ O, IsTriangleSection Φ ρ (Punctured.rep ζ) (ev b)

variable {Tα Tβ Tγ : Set X} {x y v : X} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {A : Type*} [TopologicalSpace A] {ev : A → C(closedBall (0 : ℂ) 1, X)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hc

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At a point of a section the coordinate is the value of the form at the section. -/
theorem triangleCoordinate_eq {w : C(closedBall (0 : ℂ) 1, X)}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) w) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ FloerAnalysis.triangleStrip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    triangleCoordinate Ψ p₀ ℓ w = ℓ (Punctured.rep ξ p₀) :=
  congrArg ℓ (rep_eq_reading hc hξ hp₀).2.symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coordinate is continuous at a triangle with a section. -/
theorem continuousAt_triangleCoordinate (hev : Continuous ev) {u : A}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ FloerAnalysis.triangleStrip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ContinuousAt (fun a => triangleCoordinate Ψ p₀ ℓ (ev a)) u := by
  have hmap : Continuous fun a => (p₀, stripForm (ev a) p₀) := by
    refine continuous_const.prodMk ?_
    exact ((continuous_eval_const (GLUB.stripPointIn ⟨p₀.1, hp₀.1.1⟩ p₀.2)).comp hev).congr
      fun a => GLUB.apply_stripPointIn (ev a) _ _
  exact ℓ.continuous.continuousAt.comp (ContinuousAt.comp
    (hc.contMDiffOn_inverse.continuousOn.continuousAt
      (hc.isOpen_target.mem_nhds (rep_eq_reading hc hξ hp₀).1)) hmap.continuousAt)

variable (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
include hS hp hp'

/-- **Persistence.**  Completed bijectivity persists near a small section. -/
theorem eventually_bijective_eval (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀))) :
    ∀ᶠ ζ in 𝓝 ξ, Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ζ w, ℓ (Punctured.rep w p₀)) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  set g := ℓ.comp (triangleEval (d := d) (p := p) hp hp' p₀)
  have hcont : ContinuousAt (fun ζ => (fderiv ℝ (triangleEquation (p := p) Φ K) ζ).prod g) ξ :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (f := fun ζ => (fderiv ℝ (triangleEquation (p := p) Φ K) ζ, g))
      (((contDiffAt_triangleEquation hS hp hp' hc hξ).1.continuousAt_fderiv
        (by simp)).prodMk continuousAt_const)
  let e := ContinuousLinearEquiv.ofBijective ((fderiv ℝ (triangleEquation (p := p) Φ K) ξ).prod g)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with ζ ⟨e', he'⟩
  show Function.Bijective ⇑((fderiv ℝ (triangleEquation (p := p) Φ K) ζ).prod g)
  rw [← he']
  exact e'.bijective

/-- **The sections as a function of the coordinate.**  Near a triangle at whose section the
completed derivative is bijective the sections are a function, differentiable at the triangle, of
the coordinate. -/
theorem exists_triangle_section_inverse (hA : IsTriangleSpace p K ψ ev) {u : A}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ FloerAnalysis.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀))) :
    ∃ (g : ℝ → Punctured.PuncturedSections d isSpaced_zero p)
      (η : Punctured.PuncturedSections d isSpaced_zero p),
      HasStrictDerivAt g η (triangleCoordinate Ψ p₀ ℓ (ev u)) ∧
      g (triangleCoordinate Ψ p₀ ℓ (ev u)) = ξ ∧
      fderiv ℝ (triangleEquation (p := p) Φ K) ξ η = 0 ∧ ℓ (Punctured.rep η p₀) = 1 ∧
      ∀ O ∈ 𝓝 ξ, ∀ᶠ a in 𝓝 u, g (triangleCoordinate Ψ p₀ ℓ (ev a)) ∈ O ∧
        IsTriangleSection Φ ρ (Punctured.rep (g (triangleCoordinate Ψ p₀ ℓ (ev a)))) (ev a) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  set f := ℓ.comp (triangleEval (d := d) (p := p) hp hp' p₀)
  set G := fun ζ => (triangleEquation (p := p) Φ K ζ, f ζ) with hG
  have hd := ((contDiffAt_triangleEquation hS hp hp' hc
    (exists_norm_rep_le_of_isTriangleSection hc hξ)).1.hasStrictFDerivAt (by simp)).prodMk
      f.hasStrictFDerivAt
  let e := ContinuousLinearEquiv.ofBijective ((fderiv ℝ (triangleEquation (p := p) Φ K) ξ).prod f)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hs : HasStrictFDerivAt G (e : _ →L[ℝ] _) ξ := by
    simpa [e, hG, ContinuousLinearEquiv.coe_ofBijective] using hd
  have hval : ∀ (a : A) (ζ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ζ) (ev a) →
        G ζ = (0, triangleCoordinate Ψ p₀ ℓ (ev a)) := fun a ζ hζ =>
    Prod.ext (hA.good _ _ _ _ _ _ hc a ζ hζ).2 (triangleCoordinate_eq hc hζ hp₀ ℓ).symm
  refine ⟨fun t => hs.localInverse G e ξ (0, t), e.symm (0, 1), ?_, ?_, ?_, ?_, fun O hO => ?_⟩
  · have h1 := hs.to_localInverse
    rw [hval u ξ hξ] at h1
    exact h1.comp_hasStrictDerivAt _
      ((hasStrictDerivAt_const _ 0).prodMk (hasStrictDerivAt_id _))
  · show hs.localInverse G e ξ (0, triangleCoordinate Ψ p₀ ℓ (ev u)) = ξ
    rw [← hval u ξ hξ]
    exact hs.localInverse_apply_image
  · exact (congrArg Prod.fst (e.apply_symm_apply (0, (1 : ℝ))) :)
  · exact (congrArg Prod.snd (e.apply_symm_apply (0, (1 : ℝ))) :)
  filter_upwards [hA.nearby _ _ _ _ _ _ hc u ξ hξ _ (inter_mem hO hs.eventually_left_inverse)]
    with a ⟨ζ, hζ, hsec⟩
  have hinv : hs.localInverse G e ξ (0, triangleCoordinate Ψ p₀ ℓ (ev a)) = ζ :=
    hval a ζ hsec ▸ hζ.2
  exact ⟨hinv.symm ▸ hζ.1, hinv.symm ▸ hsec⟩

/-- **The linearisation at a zero.**  At a small good zero the operator of the representative is
the linearised equation. -/
theorem isTriangleLinearization_of_zero (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (h0 : triangleEquation (p := p) Φ K ξ = 0) :
    IsTriangleLinearization (triangleRep Φ K (Punctured.rep ξ)) K := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨-, heq⟩ := Punctured.contDiffOn_rep_of_zero hp hp' hab (mem_univ _) hξ h0
  obtain ⟨r, hr, hle⟩ := hξ
  refine isTriangleLinearization_triangleRep hc hf.1.2.1 (fun q _ => (hle q).trans_lt hr)
    hS.smooth hS.sq fun q hq => ?_
  have h := heq q hq
  simp only [triangleLead, triangleZero, trianglePoint] at h
  rw [Orientation.stripPoint_eq_stripMap]
  exact h

end FarFloer.Signs
