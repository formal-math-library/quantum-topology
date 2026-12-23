/-
Proof of the theorem of Lipshitz and Sarkar on the Khovanov stable homotopy type.
-/
import Canon.Khovanov.Spectrum.Statements
import Canon.Lemmas.Khovanov.SpectrumAssembly
import Canon.Lemmas.Khovanov.SpectrumBigon
import Canon.Lemmas.Khovanov.SpectrumCohomologyVertex
import Canon.Lemmas.Khovanov.SpectrumCurl
import Canon.Lemmas.Khovanov.SpectrumIndependent
import Canon.Lemmas.Khovanov.SpectrumRelabel
import Canon.Lemmas.Khovanov.SpectrumTriangle
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum

/-!
# The Khovanov stable homotopy type: proof

The Khovanov spectra made from framed flow categories are stably equivalent to those that Lawson,
Lipshitz and Sarkar make from the Khovanov functor to the Burnside category
(`StatementNotions.IsFlowSpectrum.exists_isSpectrum`).  For the latter the clauses of the theorem are
put together in `KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_of_blocks` from six
facts: the reduced cohomology of a Khovanov spectrum is Khovanov homology; two Khovanov spectra of
one oriented diagram are stably equivalent (`KhovanovB.IsSpectrum.stablyEquivalent`); and a
relabelling of the diagram, a curl, a bigon and a strand moved across a crossing change the
Khovanov spectrum by a stable equivalence (`KhovanovB.exists_stablyEquivalent_of_isoCarrying`,
`KhovanovB.exists_stablyEquivalent_of_addsOrientedCurl`,
`KhovanovB.exists_stablyEquivalent_of_orientedBigon`,
`KhovanovB.exists_stablyEquivalent_of_flipsOrientedTriangle`).
-/

open scoped Manifold

open CategoryTheory StatementNotions

namespace KhovanovB

-- Otherwise `TopCat.of.chartedSpace` takes the place of this instance in the two theorems.
attribute [local instance 2000] chartedSpaceSelf

/-- The theorem for the Khovanov spectra made from spatial refinements. -/
theorem isSpectrum_reducedCohomology_and_stablyEquivalent_spatialRefinement (D : Diagram.PD)
    (o : D.Orientation) (j : ℤ) :
    (∃ X, IsSpectrum D o {j} X) ∧ (∃ X, IsSpectrumLeft D o {j} X) ∧
      ∀ X, IsSpectrum D o {j} X →
        (∀ i : ℤ, Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ D o i j)) ∧
        (∀ X', IsSpectrum D o {j} X' → X.StablyEquivalent X') ∧
        (∀ X', IsSpectrumLeft D o {j} X' → X.StablyEquivalent X') ∧
        ∀ {k : ℕ} (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
          K.Equivalent K' → D.IsDiagramOf o K →
            ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' K' →
              (∃ X', IsSpectrum D' o' {j} X') ∧
                ∀ X', IsSpectrum D' o' {j} X' → X.StablyEquivalent X' :=
  isSpectrum_reducedCohomology_and_stablyEquivalent_of_blocks
    (fun _ _ _ _ h h' => h.stablyEquivalent h')
    (fun _ _ h => exists_stablyEquivalent_of_isoCarrying h j)
    (fun _ _ _ _ h => exists_stablyEquivalent_of_addsOrientedCurl h j)
    (fun parallel firstPositive _ _ h hg =>
      exists_stablyEquivalent_of_orientedBigon (parallel := parallel)
        (firstPositive := firstPositive) ⟨h, hg⟩ j)
    (fun _ _ _ _ _ h => exists_stablyEquivalent_of_flipsOrientedTriangle h j)
    (fun _ _ _ hX i => hX.nonempty_reducedCohomology_linearEquiv_homology ℤ i) D o

/-- Proof of `KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent`.

Route: the source's spectra are compared with those that Lawson, Lipshitz and Sarkar make from
spatial refinements of the Khovanov functor to the Burnside category, and the clauses are proved for
the latter in `KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_spatialRefinement`; this
is a departure from the source, which works with flow categories throughout.

The spectra exist by `StatementNotions.exists_isFlowSpectrum` and
`StatementNotions.exists_isFlowSpectrumLeft`. The results on which their construction rests,
Proposition 4.12 (the cube flow category has a framed neat embedding) and Lemmas 3.16, 3.17 and 3.19
(a framed neat immersion has a perturbation), are in
`StatementNotions.KhovanovFlow.exists_isFlowRealization`; departure: obstruction theory and general
position are not used, but the permutohedra are embedded as sets of Jacobi matrices, and the
perturbation is the graph of a function that tells the sheets apart.

The comparison is `StatementNotions.IsFlowSpectrum.exists_isSpectrum`, from
`StatementNotions.IsFlowRealization.stablyEquivalent_realization`. A perturbation is first carried out
in further coordinates. For this Lemma 3.25 (the spaces of a continuous family of framings are
equivalent) is `StatementNotions.KhovanovFlow.IsContinuousFamily.stablyEquivalent`, and Lemma 3.26
(further coordinates suspend the space) is `StatementNotions.KhovanovFlow.stablyEquivalent_extend`.
The further coordinates then give the little boxes of a spatial refinement, whose realisation is
compared with the space of the flow category, cell by cell, in
`StatementNotions.KhovanovFlow.exists_stablyEquivalent_hocolim`.

For the spectra made from spatial refinements the clauses are put together in
`KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_of_blocks`, in the order of the
source's proof. Part (Θ-1): Lemma 3.24 (the reduced cohomology of the realisation of a framed flow
category that refines a complex is the homology of the complex) is
`KhovanovB.IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology`; departure: the realisation
is a homotopy colimit over the cube and not a CW complex with one cell for every object of a flow
category, so the cellular cochain complex of the source is replaced by the filtration of the
realisation by the number of coordinates 1 of the vertices
(`Burnside.SpatialRefinement.cohomology_realization_of_vertexEquiv`), whose quotients have
cohomology in one degree (`Burnside.SpatialRefinement.subsingleton_restrictCohomology_singleton`)
and whose connecting homomorphisms are the signed pull-backs along the correspondences of the edges
of the cube (`Burnside.SpatialRefinement.exists_vertexEquiv`), and the cochains of a Khovanov
functor compute Khovanov homology by
`KhovanovB.BurnsideCochain.nonempty_linearEquiv_bracketHomology`. Part (Θ-2): Proposition 6.1
(independence of the auxiliary choices) is `KhovanovB.IsSpectrum.stablyEquivalent`; departure: two
framings of the cube flow category or two perturbations are not joined by a family (Lemmas 3.22 and
4.13), and the sign assignment is no choice of its own, because every framing is compared with the
spatial refinements; for these the choices are the Khovanov functor, unique up to isomorphism by
`KhovanovB.nonempty_laxIso_of_isBurnsideFunctor`, and the dimension and the little boxes, treated in
`Burnside.SpatialRefinement.realization_stablyEquivalent_of_laxIso`, and the ordering of the
crossings, the last choice of that proposition, is
`KhovanovB.exists_stablyEquivalent_of_isoCarrying`. Propositions 6.2, 6.3 and 6.4 (the three
Reidemeister moves) are `KhovanovB.exists_stablyEquivalent_of_addsOrientedCurl`,
`KhovanovB.exists_stablyEquivalent_of_orientedBigon` and
`KhovanovB.exists_stablyEquivalent_of_flipsOrientedTriangle`, by the cancellations of the source:
for the first two moves these are from [BN02, Sections 3.5.1 and 3.5.2], and here they are
`KhovanovB.BurnsideCurl.existsUnique_source_eq`,
`KhovanovB.BurnsideBigon.existsUnique_target_mem_counitFamily` and
`KhovanovB.BurnsideBigon.existsUnique_target_mem_unitFamily`.
Lemma 3.32, which the proofs of these propositions cite, is
`Burnside.SpatialRefinement.restrict_realization_stablyEquivalent_diff`, from the cofibre sequence
`Burnside.SpatialRefinement.isCofibreSequence_restrictStrictMap` of Lemma 3.30; departure: the part
removed is not shown to be acyclic and then contractible by Whitehead's theorem, but is contracted
directly when its correspondences along one coordinate of the cube are bijections
(`Burnside.SpatialRefinement.exists_contraction_realization_of_bijective`), and the face of the
cube that survives is compared with the cube by
`Burnside.SpatialRefinement.realization_stablyEquivalent_suspend_pullback_face`; departure: every
oriented form of the three moves is treated, so the reduction to braid-like moves by [Bal10,
Section 7.3] is not used, and Proposition 6.4 is proved for the third move itself and not for the
braid-like move with six crossings: one strand is pushed over another by the second move
(`Diagram.PD.FlipsOrientedTriangle.exists_isLensAt`) and the lens so made is removed by eight
cancellations (`KhovanovB.Lens.exists_stablyEquivalent_of_isLensAt`); that diagrams of isotopic
links are joined by a chain of these moves, which the source does not prove, is
`Diagram.PD.IsDiagramOf.planarChain`. Proposition 6.5 (independence of the ladybug matching) is
proved as in the source, by turning the diagram over: `KhovanovB.isSpectrumLeft_iff_turnOver` and
`Diagram.PD.planarChain_turnOver`. -/
theorem isSpectrum_reducedCohomology_and_stablyEquivalent_proved (D : Diagram.PD)
    (o : D.Orientation) (j : ℤ) :
    (∃ X, StatementNotions.IsFlowSpectrum D o {j} X) ∧
      (∃ X, StatementNotions.IsFlowSpectrumLeft D o {j} X) ∧
      ∀ X, StatementNotions.IsFlowSpectrum D o {j} X →
        (∀ i : ℤ, Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ D o i j)) ∧
        (∀ X', StatementNotions.IsFlowSpectrum D o {j} X' → X.StablyEquivalent X') ∧
        (∀ X', StatementNotions.IsFlowSpectrumLeft D o {j} X' → X.StablyEquivalent X') ∧
        ∀ {k : ℕ} (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
          K.Equivalent K' → D.IsDiagramOf o K →
            ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' K' →
              (∃ X', StatementNotions.IsFlowSpectrum D' o' {j} X') ∧
                ∀ X', StatementNotions.IsFlowSpectrum D' o' {j} X' → X.StablyEquivalent X' := by
  refine ⟨exists_isFlowSpectrum D o {j}, exists_isFlowSpectrumLeft D o {j}, fun X hX => ?_⟩
  obtain ⟨Z, hZ, hXZ⟩ := hX.exists_isSpectrum
  obtain ⟨hcoh, hright, hleft, hlink⟩ :=
    (isSpectrum_reducedCohomology_and_stablyEquivalent_spatialRefinement D o j).2.2 Z hZ
  refine ⟨fun i => ?_, fun X' hX' => ?_, fun X' hX' => ?_, fun K K' hK hD D' o' hD' =>
    ⟨exists_isFlowSpectrum D' o' {j}, fun X' hX' => ?_⟩⟩
  · exact ⟨(hX.nonempty_reducedCohomology_linearEquiv hZ hXZ ℤ ℤ i).some.trans (hcoh i).some⟩
  · obtain ⟨Z', hZ', h⟩ := hX'.exists_isSpectrum
    exact hXZ.trans ((hright Z' hZ').trans h.symm)
  · obtain ⟨Z', hZ', h⟩ := hX'.exists_isSpectrumLeft
    exact hXZ.trans ((hleft Z' hZ').trans h.symm)
  · obtain ⟨Z', hZ', h⟩ := hX'.exists_isSpectrum
    exact hXZ.trans (((hlink K K' hK hD D' o' hD').2 Z' hZ').trans h.symm)

end KhovanovB
