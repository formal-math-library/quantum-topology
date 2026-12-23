/-
Khovanov–Rozansky homology for n = 2 and Khovanov homology: proof.
-/
import Canon.KhovanovRozansky.LinkHomology.Statements
import Canon.Khovanov.Invariance.Proofs
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.RationalCoefficients
import Canon.Lemmas.KhovanovRozansky.Subdivision
import Canon.Lemmas.KhovanovRozansky.SlTwoKhovanov

/-!
# Proof of the case `n = 2` of the link homology of Khovanov and Rozansky

The cohomology of a resolution of a link diagram is computed, with its grading, from a regular
sequence, and the complex of the diagram is compared, vertex by vertex and edge by edge of the
cube of resolutions, with the Khovanov cube of the mirror image of the diagram.
-/

open scoped TensorProduct DirectSum Manifold

namespace KhovanovRozansky

attribute [local instance 2000] chartedSpaceSelf

/-- **Khovanov–Rozansky homology for `n = 2`**, proved.

Route: the source states both parts without proof, the second as an easy consequence of the
first. Part (1): a code that is a diagram of a link is planar (`Diagram.PD.IsDiagramOf.isPlanar`);
the factorization of a resolution is of Koszul type for a sequence that is regular in a suitable
order, so its cohomology is the quotient of the polynomial ring by the ideal of the sequence, of
dimension `2 ^ k`, the classes of degree `j` being those of the polynomials homogeneous of degree
`j + k`, since the generator has degree `-k`; modulo that ideal every variable is, up to sign,
the variable at a chosen mark of its circle, whose square vanishes, so the products of these
variables over the sets of circles form a basis, and the isomorphism sends the product over a
set of `m` circles, of degree `2 m - k`, to the tensor with `X` at these circles and `1` at the
others (`KhovanovRozansky.ClosedGraph.exists_cohomology_linearEquiv_mem_iff`, for every closed
graph without unmarked loops whose parity is that of the number of wide edges plus `k`);
further marks on the arcs change neither `k` nor the parity
(`KhovanovRozansky.markedResolution.numCirclesDeletingWideEdges_subdivide`,
`KhovanovRozansky.markedResolution.parity_subdivide`), so the isomorphism holds with any number of
marks (`KhovanovRozansky.exists_cohomology_markedResolution_linearEquiv_mem_iff`). Part (2): the
complex of `D` is split over the cube of resolutions, with the circles without crossings as
further directions; at every vertex the cohomology classes are functions on the labellings of
the circles of a state of the mirror image, and every edge in the direction of a crossing acts
as a non-zero multiple of the merging or splitting map of the Khovanov cube, so in one parity
the complex has the homology of the Khovanov bracket of the mirror image, and in the other
parity none (`KhovanovRozansky.exists_parity_homology_linkComplex`, put together in
`KhovanovRozansky.nonempty_linkHomology_linearEquiv_homology_mirror`). The mirror image of `D` is
a diagram of the mirror image of `L` (`Diagram.PD.IsDiagramOf.mirror`); Khovanov homology, the
theory that the source cites, does not depend on the diagram
(`KhovanovB.nonempty_homology_linearEquiv_of_isDiagramOf_proved`), and over `ℚ` it is the integral
theory tensored with `ℚ` (`KhovanovB.nonempty_rat_tensor_homology_linearEquiv`). Departure: the
invariance of `H₂` under the Reidemeister moves is not used; the comparison is made on the given
diagram and the change of diagram is made on the side of Khovanov homology. -/
theorem nonempty_cohomology_linearEquiv_and_linkHomology_linearEquiv_proved {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) :
    (∀ (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool),
      ∃ e : (⨁ j : ℤ, (markedResolution D o r s).cohomology 2 j) ≃ₗ[ℚ]
          ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges) (CohomologyRing 2).1,
        ∀ (j : ℤ) (t : ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges)
            (CohomologyRing 2).1),
          t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2
              (markedResolution D o r s).numCirclesDeletingWideEdges j ↔
            ∃ x : (markedResolution D o r s).cohomology 2 j,
              e (DirectSum.of (fun j => (markedResolution D o r s).cohomology 2 j) j x) = t) ∧
    ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L.mirror → ∀ i j : ℤ,
      Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] ℚ ⊗[ℤ] KhovanovB.homology ℤ D' o' i (-j)) := by
  refine ⟨fun r s => exists_cohomology_markedResolution_linearEquiv_mem_iff D o hD.isPlanar r s,
    fun D' o' hD' i j => ?_⟩
  obtain ⟨e₁⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D o hD.isPlanar i j
  obtain ⟨e₂⟩ := ((KhovanovB.nonempty_homology_linearEquiv_of_isDiagramOf_proved ℚ ℚ k
    L.mirror).2 L.mirror L.mirror (Knot.Link.IsotopicB.refl _) (Knot.Link.IsotopicB.refl _)
    D.mirror D' _ o' hD.mirror hD').1 i (-j)
  obtain ⟨e₃⟩ := KhovanovB.nonempty_rat_tensor_homology_linearEquiv D' o' i (-j)
  exact ⟨(e₁.trans e₂).trans e₃.symm⟩

end KhovanovRozansky
