/-
Khovanov homology is an invariant of oriented links: proof.
-/
import Canon.Khovanov.Invariance.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Proof that Khovanov homology is a link invariant

Two diagrams of one oriented link are joined by a chain of relabellings and oriented
Reidemeister moves through planar codes, and Khovanov homology is invariant under each step of
such a chain.  The Khovanov polynomial collects the dimensions of the groups, so it is invariant
too, and with `-1` put for `t` it is the graded Euler characteristic, which is the unnormalized
Jones polynomial.
-/

open LaurentPolynomial

open scoped Manifold

namespace KhovanovB

attribute [local instance 2000] chartedSpaceSelf

/-- **Khovanov homology is a link invariant**, proved.

Route: every link has a diagram (`Diagram.PD.exists_isDiagramOf_link`); a diagram of a link
isotopic to `L` is a diagram of `L`, isotopy being transitive (`Knot.Link.IsotopicB.trans`); and
two diagrams of one oriented link are joined by a chain of relabellings and oriented Reidemeister
moves through planar codes, which is Reidemeister's theorem in the form
`Diagram.PD.IsDiagramOf.planarChain`.
Along the chain (`KhovanovB.nonempty_homologyEquiv_of_planarChain`) the homology is invariant
under a relabelling, where the cubes of resolutions are isomorphic
(`KhovanovB.nonempty_homologyEquiv_of_isoCarrying`), and under the three moves
(`KhovanovB.nonempty_homologyEquiv_of_orientedCurl`,
`KhovanovB.nonempty_homologyEquiv_of_orientedBigon`,
`KhovanovB.nonempty_homologyEquiv_of_orientedTriangle`).  Departure from the published proofs,
which exhibit for each move a homotopy equivalence, or a splitting into an acyclic part and a
copy of the other complex: here each move is treated by Gaussian elimination on the cube of
resolutions over the integers.  Pairs of generators joined by an incidence number `1` or `-1`
are cancelled (`Cancellation.matchingPieceHomologyEquiv`), which leaves, for the first two
moves, the cube of the smaller diagram up to signs and a shift of the bidegree, and for the
third move two cubes that agree up to signs (`KhovanovR3.IsTrianglePair.exists_matchings`); the
shift is absorbed by the change of the numbers of positive and negative crossings.  The Khovanov
polynomials of the two diagrams have the same coefficients, the dimensions of isomorphic spaces.
At `t = -1` the Khovanov polynomial is the graded Euler characteristic of the homology
(`KhovanovB.eval₂_neg_one_finsum_finrank_homology`), which for a planar code is the unnormalized
Jones polynomial of the same code
(`KhovanovB.finsum_negOnePow_finrank_homology_eq_unnormalizedJones`: the Euler characteristic of
the homology is that of the chain groups, counted state by state, the comparison that the source
calls trivial by design); and the unnormalized Jones polynomial does not depend on the diagram
(`LinkPoly.unnormalizedJones_eq_of_jones_eq` with `LinkPoly.jones_eq_of_isDiagramOf`, the
invariance of the Kauffman bracket under the moves). -/
theorem nonempty_homology_linearEquiv_of_isDiagramOf_proved (R : Type*) [CommRing R] (F : Type*)
    [Field F] (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      ∀ L₁ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₁ → L.IsotopicB L₂ →
        ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
          D.IsDiagramOf o L₁ → D'.IsDiagramOf o' L₂ →
            (∀ i j : ℤ, Nonempty (homology R D o i j ≃ₗ[R] homology R D' o' i j)) ∧
              khovanovPolynomial F D o = khovanovPolynomial F D' o' ∧
              eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) =
                LinkPoly.unnormalizedJones D' o' := by
  refine ⟨Diagram.PD.exists_isDiagramOf_link L, fun L₁ L₂ h₁ h₂ D D' o o' hD₁ hD₂ => ?_⟩
  -- a diagram of a link isotopic to `L` is a diagram of `L`
  obtain ⟨P, hP, K, hK, hPK⟩ := hD₁
  obtain ⟨P', hP', K', hK', hPK'⟩ := hD₂
  have hD : D.IsDiagramOf o L := ⟨P, hP, K, h₁.trans hK, hPK⟩
  have hD' : D'.IsDiagramOf o' L := ⟨P', hP', K', h₂.trans hK', hPK'⟩
  refine ⟨fun i j => nonempty_homologyEquiv_of_planarChain R (hD.planarChain hD') i j, ?_, ?_⟩
  · unfold khovanovPolynomial
    refine finsum_congr fun p => ?_
    obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain F (hD.planarChain hD') p.1 p.2
    rw [e.finrank_eq]
  · exact (eval₂_neg_one_finsum_finrank_homology F o).trans
      ((finsum_negOnePow_finrank_homology_eq_unnormalizedJones F hD.isPlanar o).trans
        (LinkPoly.unnormalizedJones_eq_of_jones_eq hD hD' fun _ =>
          LinkPoly.jones_eq_of_isDiagramOf hD hD'))

end KhovanovB
