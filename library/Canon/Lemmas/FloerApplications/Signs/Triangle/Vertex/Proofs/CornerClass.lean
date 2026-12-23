/-
Lemmas only: the glued chart family at the middle vertex reads triangles of the glued class.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.Proofs.CornerSigned

/-!
# Triangles of the glued class in the glued chart family

Where a triangle and a disc at its middle vertex are gluable into a space of triangles of a class,
the triangles spliced from the two are, for high joining levels and late necks, small sections in
the glued chart family.  So that family reads some triangle of the class.

## Main results

* `FarFloer.Signs.IsJoinedCorner.exists_section_glueCorner`: such a triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (cornerCoordinate)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X}
  {x y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R r : ℝ}

/-- **A triangle of the glued class.**  For high levels and late necks the glued family has a small
section whose triangle is of the class of the space into which the two glue. -/
theorem IsJoinedCorner.exists_section_glueCorner
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hr : r < ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {χ : TriangleClass Tα Tβ Tγ x y' v} {A : Type*} [TopologicalSpace A]
    {ev : A → C(closedBall (0 : ℂ) 1, X)} (hA : IsTriangleSpace p K χ ev)
    {U w : C(closedBall (0 : ℂ) 1, X)} (hglue : IsVertexGluable ev 1 U (Duality.halfTurn w))
    (hnode : Duality.halfTurn w (vertexPoint 2) = U (vertexPoint 1))
    {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ}
    (hb₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ FloerAnalysis.triangleStrip,
      (cornerCoord q).2 ≤ -R' → ‖ξ₁ q‖ ≤ δ)
    (hU : ∀ q ∈ FloerAnalysis.triangleStrip, stripForm U q = Φ₁ (q, ξ₁ q))
    (hw : ∀ q ∈ strip, stripForm w q = Φ₂ (q, ξ₂ q)) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Tα Tβ Tγ x y' v u),
        Quot.mk _ ⟨u, hu⟩ = χ ∧
          ∃ ξ, IsTriangleSection (glueCornerChart N T g Φ₁ Φ₂) ρ ξ u := by
  obtain ⟨η, hη, N₀, hclose⟩ := h.exists_dist_cornerSplice_le (f := stripForm U)
    (w := stripForm w) hr hb₁ hb₂ hs₁ hU hw (half_pos (sub_pos.2 hr))
  obtain ⟨ε, hε, δ, hδ, T₁, hsplice⟩ := exists_dist_cornerSplice_of_isSplicedAt hnode hη
  obtain ⟨F, -, hex, -⟩ := hglue
  obtain ⟨T₂, hT₂⟩ := hex ε hε
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨T₃, hT₃⟩ := hclose N ((le_max_left _ _).trans hN)
  refine ⟨max (max T₁ T₃) (max 1 ((T₂ + Real.log 2 / Real.pi) / 2)), fun T hT => ?_⟩
  simp only [max_lt_iff] at hT
  obtain ⟨⟨hT1, hT3⟩, hT0, hT2⟩ := hT
  obtain ⟨a, ha, -⟩ := hT₂ (2 * T - Real.log 2 / Real.pi) (by linarith)
  have hd := hT₃ T hT3 (stripForm (ev a))
    (hsplice T hT1 _ ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩ (ev a) ha)
  obtain ⟨hu, hχ⟩ := hA.class_eq a
  refine ⟨ev a, hu, hχ, fun q => glueCornerChart N T g Ψ₁ Ψ₂ (q, stripForm (ev a) q),
    ⟨r + (ρ - r) / 2, by linarith, fun q hq => ?_⟩, fun q hq => (hd q hq).2.1.symm⟩
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ (hd q hq).2.2)
  split_ifs
  · exact hb₁ q hq
  · exact hb₂ _ (h.deepPoint_mem (N := N) (T := T) hq (by linarith)).1

end FarFloer.Signs

end
