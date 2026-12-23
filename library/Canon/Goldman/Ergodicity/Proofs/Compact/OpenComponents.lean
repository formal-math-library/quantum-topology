/-
The components of the classes of representations in a compact connected group are open and of
positive measure.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CommutatorCover
import Canon.Goldman.Ergodicity.Proofs.Compact.Components

/-!
# The components are open and not null

For a compact connected Lie group the lifted relator labels the components of the space of
classes: they are open, so each of them has positive Liouville measure.

## Main results

* `Goldman.CompactErgodicity.isOpen_connectedComponent`: the components are open.
* `Goldman.CompactErgodicity.connectedComponent_clauses`: they are open and not null.
-/

open Set MeasureTheory
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
  (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
  (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
    (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
  [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
include hS hg hsymm hpos hinv in
/-- The components of the space of classes are open. -/
theorem isOpen_connectedComponent (y : HomConj (FundamentalGroup.Concat S x) G) :
    letI := homConjTopology (FundamentalGroup.Concat S x) G
    IsOpen (connectedComponent y) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, -, hB, hsym, hposc, -⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨P, _, _, _, _, _, _, _, p, j, c, -, -, -, -, -, _, hc, hcomm, -, -, hfib⟩ :=
    exists_commutatorCover Bc hB hsym hposc
  obtain ⟨_, -, -, -, -, hopen⟩ := exists_componentLabel e hc j hcomm (hfib g (by omega))
  exact hopen y

include hS hg hsymm hpos hinv in
/-- **Each component is open and has positive Liouville measure.** -/
theorem connectedComponent_clauses {c} (hc : IsFundamentalGroupCycle oS x c)
    {ν : letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
      @Measure (HomConj (FundamentalGroup.Concat S x) G) (borel _)}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) ν)
    (y : HomConj (FundamentalGroup.Concat S x) G) :
    letI := homConjTopology (FundamentalGroup.Concat S x) G
    IsOpen (connectedComponent y) ∧ ν (connectedComponent y) ≠ 0 :=
  have h := isOpen_connectedComponent g hS hg x B hsymm hpos hinv y
  ⟨h, measure_connectedComponent_ne_zero oS g hS hg x B hsymm hpos hinv hc hν y h⟩

end Goldman.CompactErgodicity
