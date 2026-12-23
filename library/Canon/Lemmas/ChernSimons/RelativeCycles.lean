/-
Smooth relative fundamental cycles of three-manifolds with boundary.
-/
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Geometry.Manifold.SmoothHomologyBoundary

/-!
# Relative fundamental cycles of three-manifolds

A compact oriented three-manifold with oriented boundary has, for every smooth fundamental cycle
of the boundary, a smooth fundamental cycle with that boundary, and two such with a change of the
cycle of the boundary differ by a smooth boundary.

## Main results

* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_push`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_relative`
* `Manifold.SmoothFundamentalCycle.chainBoundary_eq_zero_of_isEmpty`
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Manifold.SmoothFundamentalCycle

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {o : Orientation (𝓡∂ 3) X}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {oY : Orientation (𝓡 2) Y} {j : Y → X}

/-- Every smooth fundamental cycle of the boundary is the boundary of one of the manifold. -/
theorem exists_chainBoundary_eq_push (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j)
    (hbd : oY.IsBoundary j o) (y : SmoothFundamentalCycle oY 2) :
    ∃ x : SmoothFundamentalCycle o 3, chainBoundary 2 x.chain = pushChain hj 2 y.chain := by
  obtain ⟨w, hw, hbw⟩ := (hbd.exists_bordism_fundamentalCycle hj).1 _ y.isFundamentalCycle
  rw [← toSingularChain_pushChain hj 2] at hbw
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_two_of_boundary hbw
  obtain ⟨e, he, b, hb⟩ := exists_toSingularChain_homologous_of_boundary
    (z := w - toSingularChain 3 v) (k := 2) (n := 3)
    (by rw [map_sub, hbw, singularChainBoundary_toSingularChain, hv, sub_self])
  refine ⟨⟨v + e, ?_⟩, by rw [map_add, hv, he, add_zero]⟩
  have h : toSingularChain 3 (v + e) = w + singularChainBoundary X 4 b := by
    rw [map_add, hb]
    abel
  rw [h]
  exact hw.add_singularChainBoundary b rfl

/-- Fundamental cycles of the manifold over homologous cycles of the boundary differ, up to the
image of the homology, by a smooth boundary. -/
theorem exists_chainBoundary_eq_relative (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j)
    (hbd : oY.IsBoundary j o) {x x' : SmoothFundamentalCycle o 3}
    {y y' : SmoothFundamentalCycle oY 2} {w : SmoothSimplex (𝓡 2) Y 3 →₀ ℤ}
    (hw : chainBoundary 2 w = y'.chain - y.chain)
    (hx : chainBoundary 2 x.chain = pushChain hj 2 y.chain)
    (hx' : chainBoundary 2 x'.chain = pushChain hj 2 y'.chain) :
    ∃ v, chainBoundary 3 v = x'.chain - (x.chain + pushChain hj 3 w) := by
  have hfund : IsFundamentalCycle o (toSingularChain 3 (x.chain + pushChain hj 3 w)) := by
    rw [map_add, toSingularChain_pushChain]
    refine x.isFundamentalCycle.add_of_mem_boundary ?_
    exact singularChainPush_mem_singularChainsIn_of_forall 3 _
      (fun p => hbd.2.2.1 ▸ Set.mem_range_self p) _
  obtain ⟨b, hb⟩ := (hbd.exists_bordism_fundamentalCycle hj).2 _ _ hfund x'.isFundamentalCycle (by
    rw [singularChainBoundary_toSingularChain, singularChainBoundary_toSingularChain, map_add, hx,
      chainBoundary_pushChain, hw, hx', map_sub, add_sub_cancel])
  rw [← map_sub] at hb
  exact exists_chainBoundary_eq_three_of_boundary hb

omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] in
/-- A fundamental cycle of a manifold with empty boundary is a cycle. -/
theorem chainBoundary_eq_zero_of_isEmpty [IsEmpty Y] (hbd : oY.IsBoundary j o)
    (x : SmoothFundamentalCycle o 3) : chainBoundary 2 x.chain = 0 := by
  apply toSingularChain_injective 2
  rw [← singularChainBoundary_toSingularChain, map_zero]
  have h : singularChainBoundary X 3 (toSingularChain 3 x.chain) ∈
      singularChainsIn X ((𝓡∂ 3).boundary X) 2 := x.isFundamentalCycle.2.1
  rw [← hbd.2.2.1, Set.range_eq_empty] at h
  exact eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left h h

end Manifold.SmoothFundamentalCycle
