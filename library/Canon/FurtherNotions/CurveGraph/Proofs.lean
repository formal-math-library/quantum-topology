/-
The infinite diameter of the curve graph, and the uniform translation of pseudo-Anosov classes on
it: proofs.
-/
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.General
import Canon.FurtherNotions.CurveGraph.Statements
import Canon.StandardForms.CurveGraph.Proofs

/-!
# The curve graph has infinite diameter: proofs

* `ComparisonTheorems.CurveGraph.exists_le_dist_curveGraph_proved`: the infinite diameter.
* `ComparisonTheorems.CurveGraph.exists_pos_mul_abs_le_dist_curveGraphAction_proved`: the uniform rate.
-/

open Surface
open scoped Manifold

namespace ComparisonTheorems.CurveGraph

/-- The curve graph has infinite diameter, and then no vertex has bounded distance from all others.

Route: as in Masur and Minsky, the orbit of a vertex under a pseudo-Anosov class is unbounded
(`FurtherTheorems.CurveGraphDiameter.exists_lt_dist_curveGraph_of_le`).  If all vertices had distance
less than `N` from `a`, any two of them would have distance less than `2 N`. -/
theorem exists_le_dist_curveGraph_proved {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] (ι : S → Sbar) (g n : ℕ) (hgn : 5 ≤ 3 * g + n)
    (hS : IsPuncturedSurface ι g n) :
    (curveGraph S).Connected ∧
      (∀ N : ℕ, ∃ a b : EssentialCurveClass S, N ≤ (curveGraph S).dist a b) ∧
        ∀ (a : EssentialCurveClass S) (N : ℕ), ∃ b, N ≤ (curveGraph S).dist a b := by
  obtain ⟨hG, h⟩ := FurtherTheorems.CurveGraphDiameter.exists_lt_dist_curveGraph_of_le hS hgn
  refine ⟨hG, fun N => (h N).imp fun a ⟨b, hb⟩ => ⟨b, hb.le⟩, fun a N => ?_⟩
  by_contra! hN
  obtain ⟨b, c, hbc⟩ := h (2 * N)
  have := hG.dist_triangle (u := b) (v := a) (w := c)
  have hb := hN b
  rw [SimpleGraph.dist_comm] at hb
  have := hN c
  omega

/-- Pseudo-Anosov classes move the curve graph at a uniform linear rate.

Route: `StandardForms.CurveGraph.exists_uniform_pos_mul_abs_le_dist_curveGraphAction_proved`, which
departs from Masur and Minsky: in place of train tracks it nests the windows of a flat structure on
a universal cover, whose number is bounded by the rank of the deck group. -/
theorem exists_pos_mul_abs_le_dist_curveGraphAction_proved (g n : ℕ) (hgn : 5 ≤ 3 * g + n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S Sbar : Type) [TopologicalSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
      (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar), IsPuncturedSurface ι g n →
      (curveGraph S).Connected ∧
        ∀ h : HomeoMod o (∅ : Set S), IsPseudoAnosovClass ι h →
          ∀ (γ : EssentialCurveClass S) (k : ℤ),
            c * |(k : ℝ)| ≤ ((curveGraph S).dist (curveGraphAction o (h ^ k) γ) γ : ℝ) := by
  obtain ⟨c, hc, h⟩ :=
    StandardForms.CurveGraph.exists_uniform_pos_mul_abs_le_dist_curveGraphAction_proved g n hgn
  exact ⟨c, hc, fun S Sbar _ _ _ _ o ι hS => (h S Sbar o ι hS).imp_right fun h f hf => (h f hf).1⟩

end ComparisonTheorems.CurveGraph
