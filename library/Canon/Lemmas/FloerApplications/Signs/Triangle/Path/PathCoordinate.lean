/-
Coordinates of the pairs of a time and a triangle of a path of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.TimeBorder

/-!
# The coordinate of a pair of a time and a triangle

In a space of pairs of a time of a path of structures and a triangle at that time let a form in the
time and the section complete the linearised equation at a pair to a bijection.  Then the pairs near
it are a function, with a derivative at the pair, of the value of the form.

## Main definitions

* `FarFloer.Signs.IsTrianglePathSpace`: a space of pairs of one class read as good zeros.
* `FarFloer.Signs.pathCoordinate`: the value of the form, in a chart family.

## Main results

* `FarFloer.Signs.exists_pair_section_inverse`: the pairs as a function of the value.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The value of the form `ℓ` at the point `p₀` and of `α` at the time, in the inverse `Ψ` of a
chart family, of a time and a map. -/
def pathCoordinate (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ)
    (t : ℝ) (w : C(closedBall (0 : ℂ) 1, X)) : ℝ :=
  triangleCoordinate Ψ p₀ ℓ w + α * t

/-- The space `A` consists of pairs of a time and a triangle of the class `ψ`.  In each chart family
a section of one of them is a good unknown that solves the equation at the time, and the triangles
near one with a section have sections near it. -/
structure IsTrianglePathSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] {Tα Tβ Tγ : Set X} {x y v : X}
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (ψ : TriangleClass Tα Tβ Tγ x y v)
    {A : Type*} [TopologicalSpace A] (τ : A → ℝ) (ev : A → C(closedBall (0 : ℂ) 1, X)) : Prop where
  continuous_time : Continuous τ
  continuous : Continuous ev
  injective : Function.Injective fun a => (τ a, ev a)
  class_eq : ∀ a, ∃ h : IsWhitneyTriangle Tα Tβ Tγ x y v (ev a), Quot.mk _ ⟨ev a, h⟩ = ψ
  good : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
    ∀ (a : A) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) →
        Punctured.rep ξ ∈ triangleSections d ∧ triangleEquation (p := p) Φ (H (τ a)) ξ = 0
  nearby : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
    ∀ (a : A) (ξ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) → ∀ O ∈ 𝓝 ξ,
        ∀ᶠ b in 𝓝 a, ∃ ζ ∈ O, IsTriangleSection Φ ρ (Punctured.rep ζ) (ev b)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {A : Type*} [TopologicalSpace A] {τ : A → ℝ}
  {ev : A → C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p}

/-- **The pairs as a function of the coordinate.**  Near a pair at whose section a form completes
the linearised equation the times and sections are a function, differentiable at the pair, of the
coordinate. -/
theorem exists_pair_section_inverse (hH : IsTrianglePath Tα Tβ Tγ x y v 𝒦 H) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hA : IsTrianglePathSpace p H ψ τ ev) {u : A}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ FloerAnalysis.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {α : ℝ}
    (hb : IsCompletion Φ H (τ u, ξ) p₀ ℓ α) :
    ∃ (g : ℝ → ℝ × Punctured.PuncturedSections d isSpaced_zero p)
      (k : ℝ × Punctured.PuncturedSections d isSpaced_zero p),
      HasStrictDerivAt g k (pathCoordinate Ψ p₀ ℓ α (τ u) (ev u)) ∧
      g (pathCoordinate Ψ p₀ ℓ α (τ u) (ev u)) = (τ u, ξ) ∧
      fderiv ℝ (pathEquation (p := p) Φ H) (τ u, ξ) k = 0 ∧
      ℓ (Punctured.rep k.2 p₀) + α * k.1 = 1 ∧
      ∀ O ∈ 𝓝 (τ u, ξ), ∀ᶠ a in 𝓝 u, g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) ∈ O ∧
        (g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a))).1 = τ a ∧ IsTriangleSection Φ ρ
          (Punctured.rep (g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a))).2) (ev a) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  set f : ℝ × Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] ℝ :=
    (ℓ.comp (triangleEval (d := d) (p := p) hp hp' p₀)).comp (ContinuousLinearMap.snd ℝ _ _) +
      α • ContinuousLinearMap.fst ℝ _ _
  set G := fun z => (pathEquation (p := p) Φ H z, f z) with hG
  have hd := ((contDiffAt_pathEquation hH hp hp' hc (t := τ u)
    (exists_norm_rep_le_of_isTriangleSection hc hξ)).hasStrictFDerivAt (by simp)).prodMk
      f.hasStrictFDerivAt
  let e := ContinuousLinearEquiv.ofBijective
    ((fderiv ℝ (pathEquation (p := p) Φ H) (τ u, ξ)).prod f)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hs : HasStrictFDerivAt G (e : _ →L[ℝ] _) (τ u, ξ) := by
    simpa [e, hG, ContinuousLinearEquiv.coe_ofBijective] using hd
  have hval : ∀ (a : A) (ζ : Punctured.PuncturedSections d isSpaced_zero p),
      IsTriangleSection Φ ρ (Punctured.rep ζ) (ev a) →
        G (τ a, ζ) = (0, pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) := fun a ζ hζ =>
    Prod.ext (hA.good _ _ _ _ _ _ hc a ζ hζ).2
      (congrArg (· + α * τ a) (triangleCoordinate_eq hc hζ hp₀ ℓ).symm)
  refine ⟨fun s => hs.localInverse G e (τ u, ξ) (0, s), e.symm (0, 1), ?_, ?_, ?_, ?_,
    fun O hO => ?_⟩
  · have h1 := hs.to_localInverse
    rw [hval u ξ hξ] at h1
    exact h1.comp_hasStrictDerivAt _
      ((hasStrictDerivAt_const _ 0).prodMk (hasStrictDerivAt_id _))
  · show hs.localInverse G e (τ u, ξ) (0, pathCoordinate Ψ p₀ ℓ α (τ u) (ev u)) = (τ u, ξ)
    rw [← hval u ξ hξ]
    exact hs.localInverse_apply_image
  · exact (congrArg Prod.fst (e.apply_symm_apply (0, (1 : ℝ))) :)
  · exact (congrArg Prod.snd (e.apply_symm_apply (0, (1 : ℝ))) :)
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 (inter_mem hO hs.eventually_left_inverse)
  filter_upwards [hA.nearby _ _ _ _ _ _ hc u ξ hξ O₂ hO₂, hA.continuous_time.continuousAt hO₁]
    with a ⟨ζ, hζ, hsec⟩ ha
  have hz := hO (mk_mem_prod ha hζ)
  have hinv : hs.localInverse G e (τ u, ξ) (0, pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) = (τ a, ζ) :=
    hval a ζ hsec ▸ hz.2
  rw [hinv]
  exact ⟨hz.1, rfl, hsec⟩

end FarFloer.Signs
