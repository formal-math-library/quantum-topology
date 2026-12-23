/-
Infinite families of prime links with the Jones polynomial of a trivial link: proof.
-/
import Canon.JonesUnknot.Links.Statements
import Canon.Lemmas.Checks.PrimeLink.Split
import Canon.Lemmas.JonesUnknot.PrimeFamily
import Canon.Lemmas.LinkPoly.JonesTrivialLink

/-!
# Prime links with the Jones polynomial of a trivial link: proof

The proof begins with closed braids.  On eight strands the word
`Braid.TrivialJones.blockWord n = C P σ₄ ^ (n + 1) σ₅⁻¹ σ₄ ^ (-(n + 2)) S C⁻¹`, with fixed words
`C`, `P` and `S`, closes to a link of two components with the Jones polynomial of the trivial link
of two components, for every `n`.  One of its components is a knot of determinant
`8 (n + 1) (n + 2) + 5`.  For every further component a trefoil is put around two neighbouring
strands, by the word `Braid.TrivialJones.ringWord` on these strands and five new ones: this
multiplies the Jones polynomial by `-t ^ (1 / 2) - t ^ (-1 / 2)`.

These links need not be prime.  But a decomposition of one of them is restricted by its Jones
polynomial and its linking numbers: one summand is a knot with the Jones polynomial `1`.  So a link
of least genus with the same Jones polynomial, the same linking numbers and a component of the same
determinant is prime.  A link has finitely many components, so infinitely many of the prime links
that are found in this way for `n = 0, 1, 2, …` are pairwise inequivalent.
-/

open scoped Manifold

/- The statement is elaborated with `ℝ³` charted by itself; the imports of this file also bring
the charted space structure of a bundled topological space, so the former is given priority
here. -/
attribute [local instance 2000] chartedSpaceSelf

namespace JonesUnknot

/-- Prime links with the Jones polynomial of a trivial link.  For every `k ≥ 2` there is an infinite
set of pairwise inequivalent oriented links with `k` components in `ℝ³`, none of them split and all
of them prime, each of which has the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)` on
every oriented diagram; this is also the Jones polynomial of the trivial link with `k` components.

Route: not the construction of Eliahou, Kauffman and Thistlethwaite, who insert tangles into the
Hopf link of two bands and compare Kauffman brackets of tangles; the statement asks for the
existence of the links only.  The proof starts from the closed braids of the words
`Braid.TrivialJones.fanWord n (k - 2)`, which were found by a search
(`JonesUnknot.exists_link_of_fanWord`).  Jones polynomial: every diagram of a link has the Jones
polynomial of its closed braid diagram (`LinkPoly.jones_eq_of_isDiagramOf`, Reidemeister's
theorem), which is the coloured Jones polynomial of the word for the two-dimensional
representation (`ColoredJones.normalized_two_eq_jonesAt`, `Braid.jones_closureDiagram_eq_pow`).
For two components it is `T² + T⁻²` (`Braid.TrivialJones.normalized_two_blockWord`), by the skein
relation at two twist regions and four base values that the kernel computes; every further
component multiplies it by `T² + T⁻²` (`Braid.TrivialJones.normalized_two_pairSum_ringWord`),
because the new part of the word acts on two strands as a scalar.  The linking numbers are read
off the word (`Braid.TrivialJones.exists_isClosedBraidFrom_fanWord`), and one component is the
closed braid of a word on six strands (`Braid.IsClosedBraidFrom.exists_isClosedBraid_component`)
with the determinant `8 (n + 1) (n + 2) + 5` (`Braid.TrivialJones.natAbs_alex_innerWord`, from the
Burau matrix).  Prime links: among the links with this Jones polynomial, such linking numbers and
a component with the same Jones polynomial one of least total genus is prime
(`JonesUnknot.exists_isPrime`).  This uses that the Jones polynomial is multiplicative under
connected sum (`JonesUnknot.jones_eq_mul_of_isConnectedSum`), the linking numbers of a connected
sum (`JonesUnknot.exists_numbering_of_isConnectedSum`), that a knot whose Jones polynomial divides
that of a trivial link has the Jones polynomial `1` (`JonesUnknot.jones_eq_one_of_mul_eq`), that a
link of two components with such a Jones polynomial has a linking number divisible by `4`
(`JonesUnknot.four_dvd_linkingNumber`, from the value at `t = i`), that the genus of knots is
additive (`Knot.genus_eq_add_of_isConnectedSum`) and that it vanishes for the unknot only
(`Knot.genus_eq_zero_iff_isotopic_unknot`).  Inequivalent: a link has finitely many components, so
it is equivalent to finitely many of the prime links that belong to `n = 0, 1, 2, …`
(`JonesUnknot.exists_infinite_isPrime`).  Not split: prime links are not split
(`Checks.PrimeLink.not_isSplitLink_of_isPrime`).  The trivial link:
`LinkPoly.exists_isDiagramOf_trivialLink_and_jones`.
Departures: the family is not the one of the source, and its links are found as links of least
genus, not drawn; the source shows by other means that its links are prime and differ from each
other. -/
theorem exists_infinite_not_isSplit_jones_eq_proved (k : ℕ) (hk : 2 ≤ k) :
    (∃ C : Set (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      C.Infinite ∧ C.Pairwise (fun L L' => ¬ L.Equivalent L') ∧
        ∀ L ∈ C, ¬ L.IsSplitLink ∧ L.toSphere.IsPrime ∧
          (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
            ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L →
              LinkPoly.jones P o =
                (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ (k - 1)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k)) ∧
        ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k) →
          LinkPoly.jones P o = (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨C, hC, hC', h⟩ := exists_infinite_isPrime j
  refine ⟨⟨C, hC, hC', fun L hL => ?_⟩, LinkPoly.exists_isDiagramOf_trivialLink_and_jones (j + 2)⟩
  obtain ⟨hp, hj⟩ := h L hL
  exact ⟨Checks.PrimeLink.not_isSplitLink_of_isPrime hp, hp,
    Diagram.PD.exists_isDiagramOf_link L, fun _ _ hP => (jones_eq_jonesPolynomial hP).trans hj⟩

end JonesUnknot

