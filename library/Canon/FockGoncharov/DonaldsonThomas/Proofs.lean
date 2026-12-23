import Canon.FockGoncharov.DonaldsonThomas.Statements
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricForm
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRunExists
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SeedIndependence

/-!
# The Donaldson–Thomas transformation of framed local systems: proofs

On an admissible surface the composite of rotation, the longest element at every puncture and
duality is a run of mutations in the seed of every triangulation without self-folded faces, and
its tropical run negates the basic points.

## Main statements

* `FockGoncharov.hasClusterDTTransformation_mTriangulation_proved`: there is a cluster
  Donaldson–Thomas transformation.
* `FockGoncharov.clusterDT_eq_dual_weyl_rotation_proved`: it is that composite.
-/

namespace FockGoncharov

open GarsideBaxter.DonaldsonThomas

/-- **The geometric form of the Donaldson–Thomas transformation, proved.**

Route: that of Goncharov and Shen. A triangulation without self-folded faces exists
(`exists_idealTriangulation_injective_side`), and flips through such triangulations lead to the
rotated one (`exists_chain_renamed`). Flips are runs of mutations (Fock and Goncharov;
`isTrackedRun_of_isProperExchange`), hence so is the rotation (`isSystemRun_rotation`), and the
longest elements and the involution are too (`isTrackedRun_weyl`, `isTrackedRun_dual`); so the
composite is a run (`isSystemRun_dual_weyl_rotation`). It is a Donaldson–Thomas sequence, since its
tropical run negates the basic points (`isClusterDTSequence_of_imageAt`), and the birational map of
that run in the chart (`isBirationallyEqual_of_imageAt`).
Departures: they follow the basic points through the three actions, on a covering of the surface
whose triangulation has no loops, and come back from the covering with F-polynomials and their
constant terms (Fomin and Zelevinsky; Derksen, Weyman and Zelevinsky); here the image of the whole
composite is read from limits of flags in every triangulation (`tendsto_run_faceVertex`,
`tendsto_run_sideVertex`), without coverings or F-polynomials. The uniqueness, which they take from
Keller, follows from sign coherence and chamber vectors (`xMutationRun_eq_of_isClusterDTSequence`),
without quivers with potential or quantum dilogarithms.
The Route line of the next theorem has more of the steps. -/
theorem clusterDT_eq_dual_weyl_rotation_proved {M : Type*} [TopologicalSpace M] {g b : ℕ}
    {P : Finset M} (hM : GarsideBaxter.IsAdmissibleDecoratedSurface M g b P) {m : ℕ}
    (hm : 2 ≤ m) :
    (∃ (F E : Type) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      ∀ ks π, Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π →
        GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
          (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
          (fun _ _ L L' => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
            IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L')
          fun _ _ x i =>
            Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks x (π i) :=
  clusterDT_eq_dual_weyl_rotation_of_isSystemRun hM.1.1 P hM.1.2.1 hM.1.2.2 hM.2.1 hM.2.2 hm
    fun _ _ _ T hT => exists_geometricRun hM.1.1 hM.1.2.2 hM.2.2 hm T hT

/-- **The theorem of Goncharov and Shen, proved.**

Route: theirs in outline: `* ∘ W₀ ∘ R` is a run of mutations, and its tropical run negates the
basic points.  For what they cite:
* a triangulation without self-folded faces exists
  (`exists_idealTriangulation_injective_side`), its coordinates are a chart of
  framed systems (`exists_hasInnerCoordinates`, `isIsomorphic_of_hasInnerCoordinates`), and a flip
  is a run (`isTrackedRun_of_isProperExchange`), so the rotation is one
  (`isSystemRun_rotation`);
* a simple reflection at a puncture without loops is the run along its level cycle
  (`isTrackedRun_weylImage_swap`), which gives the longest elements (`isTrackedRun_weyl`), with
  `m = 2` on the sphere with three punctures apart (`Thrice.isTrackedRun_weyl_revPerm`);
* the involution is a run by the octahedron relation of the layer minors (`isTrackedRun_dual`);
* sign coherence is `exists_sign_tropicalXRun`, and it gives the uniqueness
  (`xMutationRun_generic_eq_of_isClusterDTSequence`) and, with the chamber vector of an exchanged
  variable, the independence of the seed (`isClusterDTSequence_conj_iff`).
Departures: no induction over the surface and no F-polynomials in the tropical step. A run is a
monomial times a unit at the origin (`hasExponent_run`), so its tropical run is read from limits
along curves through prescribed orders at zero (`exists_triangleDegeneration`,
`exists_quadDegeneration`, `tropicalXRun_single_eq_of_curves`); the limits of the image in a face
and on an edge come from the flags at the corners (`tendsto_run_faceVertex`,
`tendsto_run_sideVertex`), in every triangulation directly, loops allowed, where they pass to a
covering of the surface; the return of the matrix follows from the tropical run
(`isClusterDTSequence_of_tropical`). -/
theorem hasClusterDTTransformation_mTriangulation_proved {K : Type*} [TopologicalSpace K]
    {g b : ℕ} {M : Finset K} (hS : GarsideBaxter.IsDecoratedSurface K g b M)
    (hK : GarsideBaxter.IsAdmissibleDecoratedSurface K g b M) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (F E : Type) (T : Surface.IdealTriangulation ↥((M : Set K)ᶜ) F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((M : Set K)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      (∀ (js : List (Cluster.InnerVertex T.side m)) ks π,
        Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π ↔
        Cluster.IsClusterDTSequence
          (js.foldl (Cluster.matrixMutation id) (Cluster.mTriangulationExchange T m))
          (js.reverse ++ ks ++ js.map π) π) ∧
      ∀ ks π ks' π', Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π →
        Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks' π' → ∀ i,
          let X := fun j => algebraMap (MvPolynomial (Cluster.InnerVertex T.side m) ℚ)
            (FractionRing (MvPolynomial (Cluster.InnerVertex T.side m) ℚ)) (MvPolynomial.X j)
          Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks X (π i) =
            Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks' X (π' i) :=
  have h := clusterDT_eq_dual_weyl_rotation_proved ⟨hS, hK.2⟩ hm
  ⟨h.1, fun F E _ T hT => ⟨(h.2 F E T hT).1,
    fun js ks π => isClusterDTSequence_conj_iff (mTriangulationExchange_skew T) js ks π,
    fun _ _ _ _ hks hks' i =>
    xMutationRun_generic_eq_of_isClusterDTSequence (mTriangulationExchange_skew T) hks hks' i⟩⟩

end FockGoncharov
