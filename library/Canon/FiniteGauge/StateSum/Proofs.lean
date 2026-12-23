/-
Proof that the Dijkgraaf–Witten state sum is a weighted count of principal bundles.
-/
import Canon.FiniteGauge.StateSum.Statements
import Canon.Lemmas.FiniteGauge.StateSum

/-!
# The Dijkgraaf–Witten state sum counts principal bundles: proof

The flat colourings of the triangulation classify the principal bundles with a chosen point
over every vertex; a bundle has `|G| ^ v` such choices, on which its automorphisms act freely;
and the weight of a flat colouring is the value of the characteristic class of its bundle on
the fundamental class.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

/-- Proof of the formula for the Dijkgraaf–Witten partition function.

Route: the published argument identifies flat colourings modulo gauge transformations at the
vertices with principal bundles and the weight of a colouring with the characteristic number of its
bundle. Here a bundle with a chosen point over every vertex has a flat colouring
(`FiniteGauge.PrincipalBundleB.colouring`); every flat colouring arises, from a covering complex
(`FiniteGauge.PrincipalBundleB.exists_colouring_eq`, on
`AbstractSimplicialComplex.exists_isQuotientCoveringMap_edgeHolonomy_eq_of_lt`); two such bundles
with the same colouring are isomorphic by a map matching the chosen points
(`FiniteGauge.PrincipalBundleB.exists_hom_of_colouring_eq`, on
`AbstractSimplicialComplex.exists_isHomeomorph_of_edgeHolonomy_eq_of_lt`), which is unique
(`FiniteGauge.PrincipalBundleB.hom_ext_of_framing`); counting the chosen points replaces the orbit
count of the gauge group (`FiniteGauge.finsum_isoClass_eq_finsum_framed_div`); the characteristic
class does not depend on the points chosen in the fibres
(`FiniteGauge.PrincipalBundleB.charClass_eq_mk`) and its value on the fundamental class is the
weight of the colouring (`FiniteGauge.PrincipalBundleB.toMul_kronecker_charClass_fundamentalClass`),
all assembled in `FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation`. The two
finiteness claims are `FiniteGauge.finite_isoClass_of_triangulation` and
`FiniteGauge.PrincipalBundleB.finite_aut_of_triangulation`, and isomorphic bundles have the same
characteristic class (`FiniteGauge.PrincipalBundleB.charClass_eq_of_hom`), hence the same action.
Departures: the source pulls the class of `ω` back along a classifying map of the bundle, and here
the characteristic class is formed from the parallel transports of the bundle; the two sums over the
bundles agree (`Checks.GaugeTheory.twistedPartitionFunction_eq`). The manifold hypotheses are not
used; the proof holds for every triangulated space and every choice of signs that makes the sum of
the tetrahedra a cycle. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction_proved {G : Type v} [Group G] [Finite G]
    {ω : (Fin 3 → G) → Circle} (hω : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) ω)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : TriangulationB M) (o : T.Orientation 3) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB G M))) ∧
      (∀ P : PrincipalBundleB G M, Finite (Aut P)) ∧
      (∀ P Q : PrincipalBundleB G M, IsIsomorphic P Q → P.action ω hω o = Q.action ω hω o) ∧
      T.dijkgraafWitten o (fun a b c => ω ![a, b, c]) = twistedPartitionFunction ω hω o :=
  ⟨finite_isoClass_of_triangulation T, fun P => P.finite_aut_of_triangulation T,
    fun P Q h => h.elim fun e => by
      rw [PrincipalBundleB.action, PrincipalBundleB.action, PrincipalBundleB.charNumber,
        PrincipalBundleB.charNumber, PrincipalBundleB.charClass_eq_of_hom e.hom hω],
    dijkgraafWitten_eq_twistedPartitionFunction_orientation T o hω⟩

end FiniteGauge
