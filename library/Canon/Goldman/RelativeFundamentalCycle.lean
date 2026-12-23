/-
The relative fundamental class of a compact oriented surface as a class of bar chains.
-/
import Canon.Surface.StandardGenerators

/-!
# Relative fundamental cycles of surfaces

The fundamental class of a compact connected oriented surface relative to its boundary is
represented by a singular chain bounded by the boundary circles.  The loops of the edges turn it
into a bar chain of the fundamental group, whose boundary is the sum of the boundary loops.

## Main definitions

* `Goldman.IsRelativeFundamentalGroupCycle`: the chains of the relative fundamental class.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- On a compact connected oriented surface `S` the bar chain `z` of `π₁(S, x)` **represents the
relative fundamental class**, the loops `ℓ` being the boundary loops of `S`, when there are a
singular chain `w` and paths `q` from `x` to all points as follows. The chain `w` represents the
fundamental class of `S` relative to its boundary, and its own boundary is the sum of the disjoint
circles that make up the boundary of `S`, each run through once in the direction of the boundary
orientation. The loop `ℓⱼ` goes along `q` to the `j`-th circle, once round it and back. And `z`
differs by a boundary from the chain that puts the pair (loop of the edge `01`, loop of the edge
`12`) in the place of each simplex of `w`.

See more: standard textbooks
Convention: products run through the first loop first; `S` is a surface, hence Hausdorff, and only compact connected ones have such chains. -/
def IsRelativeFundamentalGroupCycle (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {r : ℕ}
    (ℓ : Fin r → FundamentalGroup.Concat S x)
    (z : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ) : Prop :=
  ∃ (γ : Fin r → ℝ → S) (l : ∀ j, Path (γ j 0) (γ j 0)) (w : singularChain S 2)
    (q : ∀ y, Path x y),
    (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
    (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
    (⋃ j, Set.range (γ j)) = (𝓡∂ 2).boundary S ∧
    (∀ j (t : unitInterval), l j t = γ j t) ∧
    Manifold.IsFundamentalCycle o w ∧
    singularChainBoundary S 2 w = ∑ j, Finsupp.single (Hurewicz.pathSimplex (l j)) 1 ∧
    (∀ j, edgeLoop q (Hurewicz.pathSimplex (l j)) = ℓ j) ∧
    z - Finsupp.mapDomain (fun τ => (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ),
        edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ))) w ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)

end Goldman
