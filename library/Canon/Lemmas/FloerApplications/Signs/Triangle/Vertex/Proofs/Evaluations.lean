/-
Configurations glued with their sign, from approximate sections along the neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.Direction

/-!
# Evaluations along the neck from approximations

For each late length let a chart family of the class be given with an approximate section, so that
the maps spliced at nearby lengths read near it, and so that every section near it has a completed
linearisation whose evaluation has one sign.  When small readings have sections and the value of
the form falls from one end of the interval of lengths to the other, the configuration is glued
with minus that sign.  The sign passes from an approximate section to a section along a segment of
completed linearisations.

## Main results

* `FarFloer.Signs.sign_eval_eq_of_segment`: the sign passes along a segment.
* `FarFloer.Signs.isGluedWithSign_of_approximations`: the configuration glued with its sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)}

/-- **The sign passes along a segment.**  Where an evaluation completes the linearisations along
the segment from a good small section to the section of a member, its sign at the two is one. -/
theorem sign_eval_eq_of_segment
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R) {a : A}
    {ξ g : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a))
    (hg : Punctured.rep g ∈ triangleSections d) (hgr : ∃ r < ρ, ∀ q, ‖Punctured.rep g q‖ ≤ r)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1,
      Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (fderiv ℝ (triangleEquation (p := p) Φ K) (g + τ • (ξ - g)) w,
          ℓ (Punctured.rep w q₀))) :
    (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) ∧
    o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) =
      o.sign ψ K (triangleRep Φ K (Punctured.rep g)) (Continuation.evalBorder q₀ ℓ) := by
  obtain ⟨hu, hψ⟩ := hA.class_eq a
  obtain ⟨r₁, hr₁, hle₁⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r₂, hr₂, hle₂⟩ := hgr
  refine ⟨by simpa using hb 1 (right_mem_Icc.2 zero_le_one), ?_⟩
  subst hψ
  exact sign_eval_segment hS hp hp' hc hu hξ o.toTriangleDeterminantOrientation hK hg
    (hA.good _ _ _ _ _ _ hc a ξ hξ).1 (max_lt hr₁ hr₂) (fun q => (hle₂ q).trans (le_max_right _ _))
    (fun q => (hle₁ q).trans (le_max_left _ _)) hq₀ fun τ hτ => by
      rw [show (1 - τ) • g + τ • ξ = g + τ • (ξ - g) by module]
      exact hb τ hτ

/-- **The sign of a configuration from approximations.**  Let a configuration be glueable at a
vertex and small readings of maps of the space have sections.  For late lengths `L₀` let a chart
family and values `g` be given so that the maps spliced at lengths in `[L₀, L₀ + δ]` read within
`m` of `g`, the sections that stay within `m` of `g` have a completed linearisation of sign `s`,
and the value of the form is lower at the far end.  Then the configuration is glued with `-s`. -/
theorem isGluedWithSign_of_approximations
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
    (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hchart : ∀ a : A, ∃ e : OpenPartialHomeomorph A ℝ, a ∈ e.source) {k : Fin 3}
    {U D : C(closedBall (0 : ℂ) 1, X)} (hnode : D (vertexPoint 2) = U (vertexPoint k))
    (hne₁ : ∃ s t, U (vertexReading k s t) ≠ U (vertexPoint (k - 1)))
    (hne₂ : ∃ s t, D (GLUB.stripPointIn s t) ≠ D (vertexPoint 0))
    (hglue : IsVertexGluable ev k U D) {s : ℤ}
    (hsec : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
      IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R → ∀ (a : A) (r : ℝ), r < ρ →
      (∀ q ∈ FloerAnalysis.triangleStrip,
        (q, stripForm (ev a) q) ∈ W ∧ ‖Ψ (q, stripForm (ev a) q)‖ ≤ r) →
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a))
    (happ : ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀,
      ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
        (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) (q₀ : ℝ × ℝ)
        (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (r m : ℝ) (g : ℝ × ℝ → Fin d → ℂ),
        IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
        q₀ ∈ ContactIndependence.triangleStrip ∧ r < ρ ∧
        (∀ a, ∀ T ∈ Icc L₀ (L₀ + δ),
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 T (fun s t => ev a (vertexReading k s t)) →
          ∀ q ∈ FloerAnalysis.triangleStrip, (q, stripForm (ev a) q) ∈ W ∧
            ‖Ψ (q, stripForm (ev a) q)‖ ≤ r ∧ ‖Ψ (q, stripForm (ev a) q) - g q‖ ≤ m) ∧
        (∀ a (ξ : Punctured.PuncturedSections d isSpaced_zero p),
          IsTriangleSection Φ ρ (Punctured.rep ξ) (ev a) →
          (∀ q ∈ FloerAnalysis.triangleStrip, ‖Punctured.rep ξ q - g q‖ ≤ m) →
          (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
            (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w q₀))) ∧
          o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder q₀ ℓ) = s) ∧
        ∀ a b,
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 L₀ (fun s t => ev a (vertexReading k s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading k s t))
            (fun s t => D (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => ev b (vertexReading k s t)) →
          triangleCoordinate Ψ q₀ ℓ (ev b) < triangleCoordinate Ψ q₀ ℓ (ev a)) :
    IsGluedWithSign ev k U D (positiveTriangleCoordinates o p K ψ ev) (-s) := by
  obtain ⟨ε, hε, δ, hδ, T₀, h⟩ := happ
  refine isGluedWithSign_of_evaluations hS hA hK hp hp' hchart hnode hne₁ hne₂ hglue
    ⟨ε, hε, δ, hδ, T₀, fun L₀ hL₀ => ?_⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, q₀, ℓ, r, m, g, hc, hq₀, hr, hread, hnear, hends⟩ := h L₀ hL₀
  refine ⟨Φ, Ψ, V, W, ρ, R, q₀, ℓ, hc, hq₀, fun a T hT hs => ?_, hends⟩
  obtain ⟨ξ, hξ⟩ := hsec Φ Ψ V W ρ R hc a r hr
    fun q hq => ⟨(hread a T hT hs q hq).1, (hread a T hT hs q hq).2.1⟩
  refine ⟨ξ, hξ, hnear a ξ hξ fun q hq => ?_⟩
  rw [(rep_eq_reading hc hξ hq).2]
  exact (hread a T hT hs q hq).2.2

end FarFloer.Signs

end
