/-
The spectral sequence from reduced Khovanov cohomology to reduced singular instanton homology:
proof.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelIndependence
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsRealization
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.MarkedBases
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.ExistsComplex
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.OfRealization
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeOfDiagram
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Angles
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Bases

/-!
# From reduced Khovanov cohomology to reduced singular instanton homology: the proof

The links of a marked diagram with one more crossing, which joins the marked circle to its meridian,
form a cube.  Its changes make one complex with exact lines, and the homology of its vertices is
that of unlinks.

## Main results

* `FurtherProofs.SingularCube.exists_reducedCube_reducedHomology`: the cube that computes `I♮`.
* `SingularInstanton.exists_spectralSequence_reducedKhovanov_reducedHomology_proved`: **the spectral
  sequence**.
-/

open scoped Manifold Quaternion
open SingularInstanton Diagram GaugeAnalysis

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold SkeinTriangle

/-- **The reduced cube of a marked diagram** computes the reduced singular instanton homology. -/
theorem exists_reducedCube_reducedHomology {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) {A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]}
    (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link) {P : PD} {o : P.Orientation}
    {p : P.mirror.Edge} (hP : P.IsPointedDiagramOfSphere o p K i) :
    Nonempty (ReducedCube P p (reducedHomology D a J)) := by
  obtain ⟨X, hX, Φ, hΦ, hl, ha⟩ := exists_saddleCube D hP
  obtain ⟨h, ι, U, f, Q, hQ⟩ := exists_isAngular
  obtain ⟨V, hV, hXV, hb⟩ := hX.exists_bases
  obtain ⟨R, rfl, hRV, hR, -, hR'⟩ := X.exists_realization 5 Q hV hXV
  have hR' : R.HasModels := fun U hU hRU C T F hF n Γ A hA hC hΓ => hR' hU hRU hF hA hC hΓ
  obtain ⟨C⟩ : Nonempty (ReducedCube P p (R.vertex (consZero _ (Fin 3) fun _ => 2)).homology) := by
    by_cases h : Nonempty (R.vertex 0).Generator
    · obtain ⟨s, hs, hf⟩ := R.exists_complex hQ h
      obtain ⟨φ, φ', hφ, hμ⟩ := hb (R.withSteps hs) hRV hR'
      exact (R.withSteps hs).exists_reducedCube φ φ' hφ hμ fun _ => hf
    · obtain ⟨φ, φ', hφ, hμ⟩ := hb R hRV hR'
      exact R.exists_reducedCube φ φ' hφ hμ h.elim
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  let w : Fin (P.numCrossings + 1) → Fin 3 := consZero _ _ fun _ => 2
  obtain ⟨e'⟩ := FloerSlice.nonempty_equiv_of_isModelled
    ((hR (pictures (embed w))).map hΦ (by rwa [pictures_embed]) (by rwa [pictures_embed]))
    hN
  let _ := C.addCommGroup
  exact ⟨{ C with equiv := C.equiv.trans (e'.trans e.symm) }⟩

end FurtherProofs.SingularCube

namespace SingularInstanton

/-- **The spectral sequence from reduced Khovanov cohomology to `I♮`.**

Route: Theorem 8.12 of Kronheimer and Mrowka.  The complex of the cube of resolutions (Theorem 6.8)
is `FurtherProofs.SingularCube.SaddleCube.Realization.exists_complex`, and its pages (Corollaries
6.9 and 8.1) are those of `FurtherProofs.SingularCube.ReducedCube.exists_filteredComplex`.  The
homology of unlinks (Proposition 4.2, Corollaries 5.9 and 8.5, Lemma 8.3) is
`FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_unlink`, and the maps of the pairs of pants
(Lemma 8.7, Proposition 8.11) are `FurtherProofs.SingularCube.PlaneTubes.exists_equiv`.  Data
exist by `SingularInstanton.exists_auxData`, diagrams by `Diagram.PD.exists_isDiagramOfSphere_link`,
and the homology does not depend on the data by
`FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_isModelled`.  Departures: that three
successive changes of one crossing give an isomorphism (Section 7) is carried over from one example
in a quotient of the three-torus (`FurtherProofs.SkeinTriangle.exists_example`), and not found by
stretching the metric along further hypersurfaces; the exact sequence from the unreduced to the
reduced group is a further crossing of the cube
(`FurtherProofs.SingularCube.SaddleCube.Shows.exists_bases`); no orientations are chosen for the
signs of the differential (Lemmas 6.1 and 6.2, Corollary 6.10), since
`FurtherProofs.SingularCube.exists_reducedCube` moves all signs into the isomorphisms at the
vertices; the homology of unlinks is found from a perturbation that leaves finitely many flat
connections, with degrees of one parity, and not by excision; tubes to a circle of the Hopf link act
in place of the operator of degree two (Lemmas 8.4, 8.6, 8.8 and 8.9, Proposition 8.10), and the
numbers of closed planar surfaces determine the maps
(`FurtherProofs.SingularCube.exists_forall_eq_smul_edgeMap_of_isPlanarCount`). -/
theorem exists_spectralSequence_reducedKhovanov_reducedHomology_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
    (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)),
        (∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) →
          Nonempty (MeridianDisk K i t v)) ∧
      (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v),
        (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀)) ∧
          Nonempty (TangentField D.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation) (p : P.Edge),
        P.IsPointedDiagramOfSphere o p K i) ∧
      ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v)
        (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
        (P : Diagram.PD) (o : P.Orientation) (p : P.mirror.Edge),
        P.IsPointedDiagramOfSphere o p K i → ∀ o' : P.mirror.Orientation,
          ∃ (C : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.refl Unit))
            (F : FilteredComplex.FiniteLengthFiltration C),
            Nonempty ((DirectSum ℤ fun q => FilteredComplex.page (C.d () ()).hom (C.d () ()).hom
                (fun k => F.term k ()) (fun k => F.term k ()) (fun k => F.term k ()) 2 q) ≃+
              DirectSum (ℤ × ℤ) fun ij =>
                KhovanovB.reducedHomology ℤ P.mirror o' p ij.1 ij.2) ∧
            FilteredComplex.Converges (C.d () ()).hom (C.d () ()).hom (fun k => F.term k ())
              (fun k => F.term k ()) (fun k => F.term k ()) ∧
            Nonempty ((↥(LinearMap.ker (C.d () ()).hom) ⧸
                (LinearMap.range (C.d () ()).hom).submoduleOf (LinearMap.ker (C.d () ()).hom)) ≃+
              reducedHomology D a J) :=
  FurtherProofs.SingularCube.exists_spectralSequence_reducedKhovanov_reducedHomology_of_inputs K i
    (fun _ _ D => (exists_auxData D).imp fun _ ⟨a, _⟩ => ⟨a⟩) fun _ _ D _ a J _ _ _ hP =>
      FurtherProofs.SingularCube.exists_reducedCube_reducedHomology D a J hP

end SingularInstanton
