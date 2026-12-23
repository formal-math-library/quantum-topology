/-
The section of one holomorphic triangle in a chart family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceSection

/-!
# The section of a triangle in a chart family

A holomorphic triangle of a piece whose values lie in a chart family, read there with norm at
most a number less than the radius, is the section of a map of class `W^{1,p}` of the punctured
strip that solves the equation of the family.

## Main results

* `FloerAnalysis.IsTriangleChart.exists_section_of_pieceTriangle`.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- **The section of a triangle.**  A holomorphic triangle of a piece with small reading in a
chart family is a section that solves the equation. -/
theorem IsTriangleChart.exists_section_of_pieceTriangle {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ T₀ T₁ : Set X}
    {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r K : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hp' : p ≠ ⊤) (hr : r < ρ) (hK : 0 < K)
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J z q (J z q w) = -w)
    {u : C(closedBall (0 : ℂ) 1, X)} (hW : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
      J z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hu : IsPieceTriangle e x y v K u)
    (hread : ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u q)) triangleStrip ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ) = 0 := by
  obtain ⟨K', hK', hdecay⟩ := h.exists_piece_decay he hK hr
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK'
    (one_div_pos.2 hK) (hdecay u hW hsm hu hread)
  rw [puncturedStrip_zero] at hξ
  exact ⟨ξ, hξ, puncturedMap_eq_zero_of_section h hJ hsm heq
    ⟨⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩, fun q hq => by
      rw [hξ hq]
      exact (h.right_inv _ (hread q hq).1).2.symm⟩⟩

end FloerAnalysis
