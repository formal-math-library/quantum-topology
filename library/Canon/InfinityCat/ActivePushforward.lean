/-
Active pushforwards in infinity-categories with compatible tensor products.
-/
import Canon.InfinityCat.DeltaAlgebra

/-!
# Active pushforwards

In an infinity-category with `n` compatible tensor products, given as a map
`p : C ⟶ N((Δⁿ)ᵒᵖ)`, a diagram is pushed forward along active morphisms of the base by a map
from the cylinder on its shape whose components are `p`-coCartesian edges over active edges.
Relative tensor products are colimits of diagrams obtained in this way from the values of an
algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- A map `G : K ⊗ Δ[1] ⟶ C` is an *active pushforward*, for `p : C ⟶ N((Δⁿ)ᵒᵖ)`, if for every
vertex `k` of `K` the edge of `C` obtained by restricting `G` to `{k} × Δ[1]` is
`p`-coCartesian and lies over an active edge. -/
def IsActivePushforward (p : C ⟶ NDelta.{u} n) {K : SSet.{u}} (G : K ⊗ Δ[1] ⟶ C) : Prop :=
  ∀ k : K _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G)) ∧
    NDelta.IsActiveEdge (p.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ G)))

end InfinityCat
