/-
Holomorphic triangles of classes free of the basepoints miss a neighbourhood of them.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAvoid

/-!
# Triangles away from the basepoints

There is an open set about the basepoints that no holomorphic triangle of a class free of them
meets, for any three families and any family of structures over the triangle: such a
triangle is a polygon that does not wind about the basepoints.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_avoid_basepoints`: the open set.
-/

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- **Avoidance of the basepoints by triangles.** -/
theorem exists_avoid_basepoints :
    ∃ N : Set D.Surface, IsOpen N ∧ (∀ m, D.w m ∈ N) ∧
      ∀ (i j l : Fin n)
        (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
        (T : ℝ) (J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
        IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J →
        ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
          (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) x.1 y.1 v.1),
          IsWFreeTriangle D.w ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ,
            ∀ z, ∀ p ∈ SymmetricProductSpace.points (u z), p ∉ N := by
  obtain ⟨N, hNo, hwN, hN⟩ := Δ.exists_avoid_basepoints_polygon
  refine ⟨N, hNo, hwN, ?_⟩
  intro i j l Jab Jbc Jac T J hfam x y v ψ hψ u hu
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ∈ puncturedTriangle := fun ζ hζ =>
    ⟨ball_subset_closedBall hζ, fun hv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> simp at hζ⟩
  refine hN J u (fun ζ hζ => (hfam.2.1 ζ (hmem ζ hζ)).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    hsm hhol (fun ζ hζ q hq => mem_circles_of_isWhitneyTriangle hW hζ hq) fun m => ?_
  have hm : D.w m ∉ ⋃ a, familySet D.curve a := fun h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact D.w_notMem m a ha
  exact (isTriangleMultiplicity_mk_iff (D.notMem_circle hm i) (D.notMem_circle hm j)
    (D.notMem_circle hm l) hW).1 ((hψ m 0).2 rfl)

end MultiAnalyticData

end FloerAnalysis
