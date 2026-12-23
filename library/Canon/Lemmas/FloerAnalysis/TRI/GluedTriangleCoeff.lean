/-
The coefficients in a chart family along a triangle glued with a disc.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# The coefficients of a glued triangle

A family of structures over the triangle that beyond the time `R` is a family of paths gives, in
the glued chart family, the coefficients of the triangle up to the time `2T - R` and those of the
disc, moved on by `2T`, from the time `R` on.

## Main statements

* `FloerAnalysis.IsJoinedTop.triangle_coefficients_left`,
  `FloerAnalysis.IsJoinedTop.triangle_coefficients_right`.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.IsJoinedTop

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {P : Type*}
  {Tα Tβ Tγ : Set X} {x y v z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ}
  (h : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

include h

/-- Before the time `2T - R` the coefficients are those of the triangle. -/
theorem triangle_coefficients_left {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (ht : p.2 < 2 * T - R)
    {a : P × (Fin d → ℂ)} (ha : a.2 ∈ ball 0 ρ) :
    triangleLead (glueTop T Φ₁ Φ₂) J p a = triangleLead Φ₁ J p a ∧
      triangleZero (glueTop T Φ₁ Φ₂) J p a = triangleZero Φ₁ J p a :=
  h.coefficients_left (fun _ => J a.1 (trianglePoint p)) (q := (p, a.2)) ht
    (h.fst.subset_source ⟨hp, ha⟩)

/-- After the time `R` they are those of the disc, moved. -/
theorem triangle_coefficients_right {K : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hK : ∀ i (q : ℝ × ℝ), q ∈ triangleStrip → R < q.2 → J i (trianglePoint q) = K i q.1)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (ht : R < p.2) {a : P × (Fin d → ℂ)}
    (ha : a.2 ∈ ball 0 ρ) :
    triangleLead (glueTop T Φ₁ Φ₂) J p a = TR.chartLead Φ₂ K (p + (0, -(2 * T))) a ∧
      triangleZero (glueTop T Φ₁ Φ₂) J p a = TR.chartZero Φ₂ K (p + (0, -(2 * T))) a := by
  have hm : (p + (0, -(2 * T)), a.2) ∈ V₂ :=
    h.snd.subset_source ⟨⟨by simpa using hp.1.1, mem_univ _⟩, ha⟩
  obtain ⟨h₁, h₂⟩ := h.coefficients_right (fun _ => J a.1 (trianglePoint p)) (q := (p, a.2)) ht hm
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · simp [TR.chartLead, GLUB.chartA, GLUB.flatPath, hK a.1 p hp ht]
  · simp [TR.chartZero, GLUB.chartB, GLUB.flatPath, hK a.1 p hp ht]

end FloerAnalysis.IsJoinedTop
