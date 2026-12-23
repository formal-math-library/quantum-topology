/-
The spectral sequence from Khovanov cohomology to unreduced singular instanton homology: proof.
-/
import Canon.InstantonFloer.CubeSpectralSequence.Proofs.OfInputs
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelIndependence
import Canon.Lemmas.FurtherProofs.SingularCube.CubeOfPairs
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeResolution
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialComplex
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Proofs.Bases
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.ExistsOfficialComplex
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeOfResolutions
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData

/-!
# From Khovanov cohomology to unreduced singular instanton homology: the proof

The links of a cube of resolutions have one complex of all changes with the official maps.  So the
first page of the official cube complex is the Khovanov complex, and its homology is that of the
link.

## Main results

* `FurtherProofs.SingularCube.exists_pages`: the first page and the limit.
* `SingularInstanton.exists_spectralSequence_khovanov_unreducedHomology_proved`: **the spectral
  sequence**.
-/

open scoped Manifold Quaternion
open SingularInstanton Diagram Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- **The first page and the limit** of the spectral sequence of a cube of resolutions. -/
theorem exists_pages {P : PD} {o : P.Orientation} (X : ResolutionCubeData P o) :
    (∃ e : (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
          unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+
        (KhovanovB.EnhancedState P.mirror → ℤ),
      ∀ x, e (X.firstDifferential x) = KhovanovB.differential ℤ P.mirror (e x)) ∧
    ∀ {n : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
      P.IsDiagramOfSphere o K → ∀ (B : HopfBall K) {A₀ : Form} (a : AuxData B.arcLink A₀)
        (J : TangentField B.arcLink.link),
      ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (_ : d ∘ₗ d = 0) (F : ℤ → Submodule ℤ C),
        X.IsCubeComplex d F ∧
        Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
          unreducedHomology B a J) := by
  obtain ⟨Z₀, Z, hZ₀, hl, ⟨C, Φ, hC⟩, hZ⟩ := exists_isComplexOf X
  obtain ⟨V, hV, hXV, hb⟩ := hC.exists_bases (x := raise _)
    (fun i hi => (hi (mem_range_self i)).elim) (fun _ => rfl) fun u i hi =>
      ⟨congrArg Fin.castSucc hi, Function.comp_update Fin.castSucc u i 1⟩
  obtain ⟨R, hRV, hR, hf⟩ := hZ hV hXV
  obtain ⟨φ, hφ⟩ := hb R hRV hR
  obtain ⟨f, c, m, h, hm⟩ := hf <| by
    by_contra h
    have h1 : raise P.numCrossings 0 = 0 := rfl
    have h2 := not_nonempty_iff.1 h
    rw [← h1] at h2
    have h3 : Subsingleton (R.vertex (raise P.numCrossings 0)).homology :=
      (GaugeAnalysis.CubePages.classOf_surjective _).subsingleton
    exact not_subsingleton ((P.mirror.Circle (mirrorState 0) → Bool) → ℤ)
      (φ 0).toEquiv.subsingleton
  refine ⟨h.exists_firstDifferential_eq φ hφ, fun hP B _ a J => ?_⟩
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨Φ, hΦ, hΦl, hΦa⟩ := hZ₀.exists_diffeomorph X.isDirectedCube.1 (X.ball_disjoint 0) hP B
  have h1 : pictures (embed fun _ : P.Crossing => (2 : Fin 3)) = fun _ => 2 := pictures_embed _
  obtain ⟨e'⟩ := FloerSlice.nonempty_equiv_of_isModelled
    ((hR.isModelled (pictures (embed fun _ => 2))).map hΦ (by rwa [h1, (hl _).1])
      (by rwa [h1, (hl _).2])) hN
  obtain ⟨C, _, d, hd, F, hF, ⟨E⟩⟩ := h.exists_isCubeComplexOf
  exact ⟨C, _, d, hd, F, hm.isCubeComplex hF, ⟨E.trans (e'.trans e.symm)⟩⟩

end FurtherProofs.SingularCube

namespace SingularInstanton

/-- **The spectral sequence from Khovanov cohomology to `I♯`.**

Route: Theorem 8.2 of Kronheimer and Mrowka.  The complex of the cube of resolutions (Proposition
6.7), with the official chain maps along the edges, is
`FurtherProofs.SingularCube.exists_isComplexOf`; its signs are those of
`FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_areDataSigns` (Lemma 6.1) and
`FurtherProofs.SingularCube.isMetricOrientation_sum` (Lemma 6.2), and it has the homology of the
link (Theorem 6.8) by
`FurtherProofs.SingularCube.SaddleCube.Realization.IsComplexOf.exists_isCubeComplexOf`.  Its first
page, with the differential, and its limit (Corollaries 6.9, 6.10 and 8.1) are
`GaugeAnalysis.exists_firstPage_of_isCubeComplex`.  The homology of unlinks (Proposition 4.2,
Corollaries 5.9 and 8.5, Lemma 8.3) is
`FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_unlink`, and the maps of the pairs of pants
(Lemma 8.7, Proposition 8.11) are `FurtherProofs.SingularCube.PlaneTubes.exists_equiv`.  Data
exist by `SingularInstanton.exists_auxData` and
`FurtherProofs.SingularCube.nonempty_resolutionCubeData`, a diagram by
`Diagram.PD.exists_isDiagramOfSphere_link`, and the homology does not depend on the data by
`FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_isModelled`.  Departures: that three
successive changes of one crossing give an isomorphism (Section 7) is carried over from one example
in a quotient of the three-torus (`FurtherProofs.SkeinTriangle.exists_example`), and not found by
stretching the metric along further hypersurfaces; the homology of unlinks is found from a
perturbation with finitely many critical points, of degrees of one parity, and not by excision;
tubes to a circle of the Hopf link act in place of the operator of degree two (Lemmas 8.4, 8.6, 8.8
and 8.9, Proposition 8.10), and the numbers of closed planar surfaces determine the maps
(`FurtherProofs.SingularCube.exists_forall_eq_smul_edgeMap_of_isPlanarCount`). -/
theorem exists_spectralSequence_khovanov_unreducedHomology_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (HopfBall K) ∧
      (∀ B : HopfBall K, (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData B.arcLink A₀)) ∧
        Nonempty (TangentField B.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
        Nonempty (ResolutionCubeData P o) ∧
        ∀ X : ResolutionCubeData P o,
          (∃ e : (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+
              (KhovanovB.EnhancedState P.mirror → ℤ),
            ∀ x, e (X.firstDifferential x) = KhovanovB.differential ℤ P.mirror (e x)) ∧
          ∀ (B : HopfBall K) (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData B.arcLink A₀)
            (J : TangentField B.arcLink.link) (o' : P.mirror.Orientation),
            ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (hd : d ∘ₗ d = 0)
              (F : ℤ → Submodule ℤ C),
              X.IsCubeComplex d F ∧
              (∃ e : (DirectSum ℤ fun q => FilteredComplex.page d d F F F 1 q) ≃+
                  DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                    unreducedHomology (X.ball v) (X.aux v) (X.field v),
                ∀ (q : ℤ) (x : FilteredComplex.page d d F F F 1 q),
                  e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) (q + 1)
                      (FilteredComplex.pageDifferential d d d F F F F hd hd 1 q x)) =
                    X.firstDifferential
                      (e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) q x))) ∧
              Nonempty ((DirectSum ℤ fun q => FilteredComplex.page d d F F F 2 q) ≃+
                DirectSum (ℤ × ℤ) fun ij => KhovanovB.homology ℤ P.mirror o' ij.1 ij.2) ∧
              FilteredComplex.Converges d d F F F ∧
              Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
                unreducedHomology B a J) :=
  GaugeAnalysis.exists_spectralSequence_khovanov_unreducedHomology_of_inputs K
    (fun B => ⟨(exists_auxData B.meridianDisk).imp fun _ ⟨a, _⟩ => ⟨a⟩, nonempty_tangentField _⟩)
    (fun _ _ hP => FurtherProofs.SingularCube.nonempty_resolutionCubeData hP)
    (fun _ _ _ X => (FurtherProofs.SingularCube.exists_pages X).1)
    fun _ _ hP X B _ a J => (FurtherProofs.SingularCube.exists_pages X).2 hP B a J

end SingularInstanton
