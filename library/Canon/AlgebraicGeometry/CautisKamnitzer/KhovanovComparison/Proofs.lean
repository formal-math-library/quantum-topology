/-
The Cautis–Kamnitzer invariant of a link and Khovanov homology: the proof.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KhovanovComparison.Proofs.AnyWeights
import Canon.AlgebraicGeometry.CautisKamnitzer.KhovanovComparison.Statements
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.DiagramExists
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelToModules
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.Assembly

/-!
# The Cautis–Kamnitzer invariant recovers Khovanov homology: the proof

Sheaves with lifts in two directions carry the dot of the one to that of the other, so the layers
of a diagram act on the values of its states as the cube of Khovanov does.

## Main results

* `CautisKamnitzer.exists_regrading_bigradedCohomology_equiv_khovanov_proved`
-/

open KernelCalculus

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Diagram

open FurtherTheory

open scoped Manifold

attribute [local instance 2000] chartedSpaceSelf

namespace CautisKamnitzer

/-- The proof of `CautisKamnitzer.exists_regrading_bigradedCohomology_equiv_khovanov`.

Route: the published proof filters the kernel of a diagram by the cube of its resolutions, as an
iterated cone (its propositions on cones of tensor products and on their images under push forward);
here a tower over the states is built layer by layer
(`KernelCalculus.KhovanovStudies.KernelTransform.built_layersKernel`), and in place of its uniqueness
of convolutions the complex of the edges computes the cohomology, each piece being pure
(`KernelCalculus.KhovanovStudies.KernelModels.exists_edgeComplex`). The space of a state is that of its
circles (`KernelCalculus.KhovanovStudies.KernelModels.finrank_stateSpace`). Departure: the published
identification of the circles and of the saddles with merge and split rests on invariance under
cobordisms and on generators of the loop braid group; here dots are the obstructions to first order
deformations, exchanged by kernels with lifts
(`KernelCalculus.KhovanovStudies.KernelCut.exchangesDots_of_isKernelLift`), so the layers have models
(`KernelCalculus.KhovanovStudies.KernelModels.layerFunctors_hasModels`) and the cube is Khovanov's up
to units, which can be removed
(`KernelCalculus.CautisKamnitzer.StateLayers.exists_marking_of_layerEdges`). The bidegrees and the
shifts by the signs of the crossings are compared in
`FurtherProofs.KernelWeights.nonempty_bigradedCohomology_tangleKernel`; no step uses the weights
of the two blocks (`FurtherProofs.KernelWeights.exists_regrading_and_invariance`). These steps
speak of equivariant modules and of the torus turned round; the kernels of coherent sheaves have the
same cohomology
(`KernelCalculus.StatementNotions.CautisKamnitzer.nonempty_cohomology_tangleKernel_equiv`). Departure:
invariance of the cohomology of the kernel is deduced from that of Khovanov homology
(`KhovanovB.nonempty_homologyEquiv_of_planarChain`), not from that of the kernels; a diagram of a
link comes from a braid whose closure it is (`KernelCalculus.CautisKamnitzer.exists_isDiagramOf`).
-/
theorem exists_regrading_bigradedCohomology_equiv_khovanov_proved :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ, (∀ i j : ℤ, φ (i, j) = (i + j, j)) ∧ ∀ (n : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ) (hN : D.width ≤ N) (i j : ℤ),
            Nonempty (TangleKernel.cohomology 1 ![-2, -2]
              (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ) (hN : D.width ≤ N) (hN' : D'.width ≤ N') (i j : ℤ),
          Nonempty (TangleKernel.cohomology 1 ![-2, -2]
            (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
              TangleKernel.cohomology 1 ![-2, -2]
                (TangleKernel.tangleKernel 1 ![-2, -2] D' hN') i j) := by
  have hw : (![-2, -2] : Fin 2 → ℤ) + ![2, 2] = 0 := by decide
  have hK {D : TangleDiagram [] []} {N : ℕ} (hN : D.width ≤ N) (i j : ℤ) :=
    StatementNotions.CautisKamnitzer.nonempty_cohomology_tangleKernel_equiv _ hw D hN i j
  refine ⟨⟨((LinearEquiv.refl ℤ ℤ).prodCongr (LinearEquiv.neg ℤ)).trans CautisKamnitzer.regrading,
    fun i j => by simp, fun n L =>
      ⟨CautisKamnitzer.exists_isDiagramOf L, Diagram.PD.exists_isDiagramOf_link L,
      fun D P o hD hP N hN i j => ?_⟩⟩, fun n L L' D D' h hD hD' N N' hN hN' i j => ?_⟩
  · obtain ⟨e⟩ := hK hN i j
    obtain ⟨f⟩ := FurtherProofs.KernelWeights.nonempty_bigradedCohomology_equiv_homology ![2, 2]
      hD hP hN i (-j)
    exact ⟨e.trans f⟩
  · obtain ⟨e⟩ := hK hN i j
    obtain ⟨f⟩ := (FurtherProofs.KernelWeights.exists_regrading_and_invariance ![2, 2]).2
      n L L' D D' h hD hD' N N' hN hN' i (-j)
    obtain ⟨g⟩ := hK hN' i j
    exact ⟨e.trans (f.trans g.symm)⟩

end CautisKamnitzer

end
