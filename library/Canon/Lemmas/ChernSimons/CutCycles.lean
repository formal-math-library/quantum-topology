/-
Fundamental cycles of a three-manifold cut along a surface.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Manifold.FundamentalCyclePushDense
import Canon.Manifold.OrientedBoundary

/-!
# Fundamental cycles of cut three-manifolds

Let `π : X' → X` be a smooth map that preserves orientation and is one to one over the interior
points outside a closed surface, as the map from a three-manifold cut along the surface.  A
smooth fundamental cycle of `X'` whose boundary has as image the image of a chain of the boundary
of `X` goes to a smooth fundamental cycle of `X` with this boundary.

## Main results

* `Manifold.SmoothFundamentalCycle.exists_push_cut`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Module

noncomputable section

namespace Manifold.SmoothFundamentalCycle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {o : Orientation (𝓡∂ 3) X}
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X' : Type} [TopologicalSpace X'] [ChartedSpace H' X']
  [IsManifold I' ∞ X'] {o' : Orientation I' X'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {oY : Orientation (𝓡 2) Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]

/-- The image of a fundamental cycle of a cut three-manifold is a fundamental cycle of the
three-manifold. -/
theorem exists_push_cut {π : X' → X} (hπ : ContMDiff I' (𝓡∂ 3) ∞ π) {i : S → X}
    (hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hcut : ∀ p, (𝓡∂ 3).IsInteriorPoint p → p ∉ range i → ∃ x, π x = p ∧ I'.IsInteriorPoint x ∧
      o'.PreservesAt o π x ∧ ∀ x', π x' = p → x' = x)
    {j : Y → X} (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : oY.IsBoundary j o)
    (x' : SmoothFundamentalCycle o' 3) {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ}
    (hy : pushChain hπ 2 (chainBoundary 2 x'.chain) = pushChain hj 2 y) :
    ∃ x : SmoothFundamentalCycle o 3, x.chain = pushChain hπ 3 x'.chain ∧
      chainBoundary 2 x.chain = pushChain hj 2 y := by
  have hb : chainBoundary 2 (pushChain hπ 3 x'.chain) = pushChain hj 2 y := by
    rw [chainBoundary_pushChain, hy]
  refine ⟨⟨pushChain hπ 3 x'.chain, ?_⟩, rfl, hb⟩
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 X' := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) X
  have h : singularChainBoundary X 3
      (singularChainPush 3 ⟨π, hπ.continuous⟩ (toSingularChain 3 x'.chain)) ∈
        singularChainsIn X ((𝓡∂ 3).boundary X) 2 := by
    rw [← toSingularChain_pushChain hπ, singularChainBoundary_toSingularChain, hb,
      toSingularChain_pushChain]
    exact singularChainPush_mem_singularChainsIn_of_forall 2 _
      (fun p => hbd.2.2.1 ▸ mem_range_self p) _
  rw [toSingularChain_pushChain]
  refine x'.isFundamentalCycle.push_of_dense (n := 3) (by simp) ⟨π, hπ.continuous⟩ h
    (S := (range i)ᶜ) (fun p hp => mem_closure_compl_range_of_finrank_lt (by simp) hi hp)
    fun p hp hpi => ?_
  obtain ⟨x, hx, hxi, hxo, huniq⟩ := hcut p hpi hp
  exact ⟨x, hx, hxi, (hπ x).mdifferentiableAt (by simp), hxo, huniq⟩

end Manifold.SmoothFundamentalCycle
