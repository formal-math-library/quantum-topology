/-
Proof of the Euler characteristic theorem of instanton homology.
-/
import Canon.InstantonFloer.Closed.Proofs.EulerFromRegularity
import Canon.InstantonFloer.Closed.Proofs.Grading.ContinuationHomotopicProved
import Canon.InstantonFloer.Closed.Proofs.Grading.ExistsRegularProved
import Canon.InstantonFloer.Closed.Statements

/-!
# The Euler characteristic of instanton homology: proof

* `InstantonFloer.Closed.eulerChar_instantonHomology_proved`: the Euler characteristic is twice
  Casson's invariant.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace InstantonFloer.Closed

/-- **The Euler characteristic of instanton homology is twice Casson's invariant.**

Route: Taubes' comparison of the signed count of perturbed flat connections with Casson's count
on a Heegaard splitting.  What it cites is proved in these lemmas.  Casson's invariant exists and
is half the intersection number of a splitting (`Canon.cassonInvariant_heegaard_proved`).  Floer's
complex: admissible data exist (`FarTopology.InstantonClosed.exists_admissible`), with finitely many
generators by compactness up to gauge (`FarTopology.InstantonClosed.exists_subseq_gauge_tendsto`,
`FarTopology.InstantonClosed.finite_irreducibleCriticalClass_of_isGeneric`) and orientations
(`FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate`); the differential
lowers the degree by one (`FarTopology.InstantonClosed.map_differential_degreePart_le_of_isGeneric`)
and squares to zero
(`FarTopology.InstantonClosed.differential_comp_differential_of_admissibleData`), and its graded
groups are invariants of the oriented manifold, by regular interpolating data
(`FarTopology.InstantonClosed.exists_isRegular_joined_perturbationSpace`) and homotopies of the
composites of continuation maps to the identity
(`FarTopology.InstantonClosed.exists_homotopy_continuation_perturbationSpace`).  The sum is twice
Casson's invariant by `FarTopology.InstantonClosed.eulerChar_of_collarModels`, with the models of
`FarTopology.InstantonClosed.exists_layerModel`.  Floer's groups of the link of `z₀² + z₁³ + z₂⁵`
come from its two classes (`InstantonFloer.Closed.Poincare.floer_clause_of_inputs`).
Departures: the parity of the spectral flow of a class is compared with the sign of its meeting by
cones of cut complexes along critical families
(`FarTopology.InstantonClosed.Casson.CollarLayers.hasCriticalCones`), on splittings stabilised
twice and moved by small layers of twists in a collar; the value `-1` at the link is read off its
two classes by the formula just proved. -/
theorem eulerChar_instantonHomology_proved :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      Casson.IsCassonInvariant lam ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
        (∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
          criticalSet P.toPerturbationFamily P.zero = {A | IsConnection A ∧ starCurvature e A = 0} ∧
            IsAdmissible P.toPerturbationFamily π ∧
              Nonempty (OrientationData P.toPerturbationFamily π)) ∧
        ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
          (d : OrientationData P.toPerturbationFamily π), IsAdmissible P.toPerturbationFamily π →
          (∀ j : ZMod 8, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
            ∑ j : ZMod 8, (-1) ^ j.val * (Module.finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
              2 * lam M o hM ∧
            (Manifold3.IsBrieskornManifold ![2, 3, 5] M o →
              lam M o hM = -1 ∧ ∀ j : ZMod 8,
                ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
                  (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3)))) :=
  eulerChar_of_regular_and_homotopic
    (fun M _ _ _ _ _ _ _ hM _ _ P _ P' _ hπ hπ' H =>
      have : CompactSpace M := hM.2.2.1
      have : ConnectedSpace M := hM.2.2.2.2.1
      exists_isRegular_joined_perturbationSpace hM P P' hπ hπ' H)
    fun M _ _ _ _ _ _ _ hM _ _ P π P' π' d d' hπ hπ' H hH K hKr hK =>
      have : CompactSpace M := hM.2.2.1
      have : ConnectedSpace M := hM.2.2.2.2.1
      exists_homotopy_continuation_perturbationSpace hM P π P' π' d d' hπ hπ' H hH K hKr hK

end InstantonFloer.Closed

end
