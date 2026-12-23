/-
The surface of a diagram of a non-empty balanced sutured manifold is not empty.
-/
import Canon.Lemmas.Sutured.LevelNearBoundary

/-!
# The surface of a balanced diagram is not empty

A non-empty balanced sutured manifold has a suture, a boundary point of height zero, and points
of the surface lie next to it.

## Main results

* `Sutured.BalancedDiagram.nonempty_surface`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The surface of a diagram of a non-empty balanced sutured manifold is not empty. -/
theorem nonempty_surface (D : BalancedDiagram γ) (hγ : γ.IsBalanced) [Nonempty M] :
    Nonempty D.Surface := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨x, -, hx⟩ := hγ.1 x₀
  obtain ⟨y, -, hy⟩ := hγ.2.2 x hx
  obtain ⟨i, ⟨z, -⟩, -, -⟩ := mem_iUnion.1 hy
  have hq : γ.suture i z ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self (z, 0))
  have h0 : D.height (γ.suture i z) = 0 := D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, y', ⟨-, p, -⟩, -⟩ :=
    D.exists_slit_surface hq h0 univ_mem
  exact ⟨p⟩

end Sutured.BalancedDiagram
