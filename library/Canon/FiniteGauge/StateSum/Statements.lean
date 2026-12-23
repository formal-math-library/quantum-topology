/-
The Dijkgraaf–Witten state sum of a closed oriented 3-manifold as a weighted count of bundles.
-/
import Canon.FiniteGauge.Action
import Canon.FiniteGauge.StateSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The Dijkgraaf–Witten state sum counts principal bundles

On a triangulated closed oriented `3`-manifold the Dijkgraaf–Witten state sum of a finite group
`G` and a circle-valued `3`-cocycle `ω` is the partition function of the gauge theory twisted by
`ω`: the sum of the phases `⟨P^* ω, [M]⟩ / #Aut P` over the isomorphism classes of principal
`G`-bundles `P`.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- **The Dijkgraaf–Witten partition function.** Let `G` be a finite group, `ω` a `3`-cocycle
of `G` with values in the circle group, and `M` a closed `3`-manifold (compact, Hausdorff,
locally Euclidean of dimension `3`) with a triangulation `T` with ordered vertices and an
orientation `o`, given by the signs `ε(Δ) = ±1` of the tetrahedra, whose signed sum is the
fundamental cycle.  Then there are finitely many isomorphism classes of principal `G`-bundles
over `M`, every such bundle has finitely many automorphisms, the phase `⟨P^* ω, [M]⟩` of a
bundle `P`, the value of the pull-back `P^* ω` of `ω` along a classifying map of `P` on the
fundamental class `[M]` of the oriented triangulation, depends only on the isomorphism class of
`P`, and the state sum `|G| ^ (-v) * ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)` over the flat
`G`-colourings `g` of `T` is the sum of `⟨P^* ω, [M]⟩ / #Aut P` over the isomorphism classes of
principal `G`-bundles `P` over `M`.

Catalogue: qt-thm-newst-040
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction {G : Type v} [Group G] [Finite G]
    {ω : (Fin 3 → G) → Circle} (hω : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) ω)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : TriangulationB M) (o : T.Orientation 3) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB G M))) ∧
      (∀ P : PrincipalBundleB G M, Finite (Aut P)) ∧
      (∀ P Q : PrincipalBundleB G M, IsIsomorphic P Q → P.action ω hω o = Q.action ω hω o) ∧
      T.dijkgraafWitten o (fun a b c => ω ![a, b, c]) = twistedPartitionFunction ω hω o :=
  sorry

end FiniteGauge
