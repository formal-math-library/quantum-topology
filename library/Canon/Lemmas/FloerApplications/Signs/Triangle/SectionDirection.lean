/-
Triangles with sections in one chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedSlice
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Triangles and their sections in a chart family

A section of a triangle in a chart family is read by the inverse chart, and determines the triangle.

## Main results

* `FarFloer.Signs.rep_eq_reading`: a section is the reading of its triangle.
* `FarFloer.Signs.eq_of_isTriangleSection`: triangles with one section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y z : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A section reads as the inverse chart of its triangle. -/
theorem rep_eq_reading (h : IsTriangleChart Tα Tβ Tγ x y z Φ Ψ V W ρ R) {ζ : ℝ × ℝ → Fin d → ℂ}
    {w : C(closedBall (0 : ℂ) 1, X)} (hζ : IsTriangleSection Φ ρ ζ w) {q : ℝ × ℝ}
    (hq : q ∈ triangleStrip) : (q, stripForm w q) ∈ W ∧ ζ q = Ψ (q, stripForm w q) := by
  obtain ⟨⟨r, hr, hle⟩, he⟩ := hζ
  obtain ⟨h₁, h₂⟩ := h.left_inv (q, ζ q) (h.subset_source
    ⟨hq, mem_ball_zero_iff.2 ((hle q hq).trans_lt hr)⟩)
  rw [he q hq]
  exact ⟨h₁, h₂.symm⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Two triangles with one section are equal. -/
theorem eq_of_isTriangleSection {w w' : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyTriangle Tα Tβ Tγ x y z w) (hw' : IsWhitneyTriangle Tα Tβ Tγ x y z w')
    {ζ : ℝ × ℝ → Fin d → ℂ} (h : IsTriangleSection Φ ρ ζ w) (h' : IsTriangleSection Φ ρ ζ w') :
    w = w' := by
  refine GLUB.eq_of_forall_stripPointIn fun s t => ?_
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, h.2 _ hst, h'.2 _ hst]
  · have h0 : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
      by_contra hne
      exact hst ⟨⟨s.2, mem_univ _⟩, hne⟩
    obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h0
    simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
    have hm1 : (GLUB.stripPointIn s t : ℂ) = -1 := by
      simp [GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair, hs0, ht0,
        stripMap_zero_eq]
    rw [hw.2.1 _ hm1, hw'.2.1 _ hm1]

end FarFloer.Signs
