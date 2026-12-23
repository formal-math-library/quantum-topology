/-
Proof of the spectral sequence of Ozsváth and Szabó for branched double covers.
-/
import Canon.HeegaardFloer.BranchedCover.Proofs.StateCube
import Canon.HeegaardFloer.BranchedCover.Statements

/-!
# The spectral sequence from Khovanov homology to Heegaard Floer homology, proved

One nice admissible Heegaard code with a strip at every crossing of a larger diagram carries the
double covers of all its resolutions.  Its complex, filtered by the states, gives the spectral
sequence on a face.  The bounds on the rank that follow are proved in
`Canon.HeegaardFloer.BranchedCover.Proofs.RankBounds`.

## Main results

* `HeegaardFloer.exists_spectral_sequence_reducedChains_isHatHomology_proved`.
-/

open Set Metric Manifold3 Diagram HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

/-- **The spectral sequence of Ozsváth and Szabó**, proved.

Route: Ozsváth and Szabó deduce Theorem 1.1 from the spectral sequence of a framed link (Theorem
4.1) with the cube flattened (Remark 4.2), the covers of the resolutions (Proposition 2.1) and their
groups and maps (Propositions 6.1 and 6.2).  In place of the surgery diagrams and counts of
polygons, one nice admissible code with a strip at each crossing carries the covers of all
resolutions (`BDC.exists_cubeSystem`, `BDC.exists_carriesResolutions_of_cubeSystem`), and its
complex, filtered by the heights of the states, gives the spectral sequence
(`BDC.exists_spectralSequence_of_hasStateCube`).  The groups of the resolutions are those of covers
of trivial links (`BDC.exists_isGradedVertex_of_unlink`,
`BDC.CarriesResolutions.finrank_face_of_unlink`).  Departures: the maps are identified with the
Khovanov maps from the ranks and gradings of the small faces alone (`BDC.exists_isGradedCube`,
`Rigidity.IsGradedCube.exists_reducedEquiv_face`), for which the diagram is a face of a larger
connected one with twin crossings (`Diagram.PD.exists_faceExtension_dependent`,
`Diagram.PD.exists_twins`); the hat homology is that of nice diagrams, so invariance under the
moves, the counts on nice diagrams and the moves that join admissible diagrams enter
(`BDC.moveInputs`, `BDC.countsPolygons_of_nice`, `BDC.areJoinedByAdmissibleMoves`). -/
theorem exists_spectral_sequence_reducedChains_isHatHomology_proved {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L)
    (o' : D.mirror.Orientation) (p : D.mirror.Edge) :
    ∃ C : FilteredComplex.OfModules.{0, 0} (ZMod 2) (ComplexShape.refl Unit),
      C.HasFiniteLength ∧
      (∃ e : ∀ q, FilteredComplex.page C.differential C.differential
            (C.piece ()) (C.piece ()) (C.piece ()) 1 q ≃ₗ[ZMod 2]
          KhovanovB.reducedChains (ZMod 2) D.mirror p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ
            FilteredComplex.pageDifferential C.differential C.differential C.differential
              (C.piece ()) (C.piece ()) (C.piece ()) (C.piece ())
              C.differential_comp_self C.differential_comp_self 1 q =
          KhovanovB.reducedChainDifferential (ZMod 2) D.mirror p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (FilteredComplex.page C.differential C.differential
          (C.piece ()) (C.piece ()) (C.piece ()) 2 q ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => KhovanovB.reducedHomology (ZMod 2) D.mirror o' p
          (q - (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
            D.mirror.sign o' c = -1).card) j)) ∧
      FilteredComplex.Converges C.differential C.differential
        (C.piece ()) (C.piece ()) (C.piece ()) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.carrier) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover π L.carrier →
          IsHatHomology Y (↥(LinearMap.ker C.differential) ⧸
            (LinearMap.range C.differential).submoduleOf (LinearMap.ker C.differential)) := by
  obtain ⟨C, _, _, d, hd, F, hF, hdF, ⟨a, b, ha, hb⟩, h⟩ :=
    BDC.exists_spectralSequence_reducedChains_of_stateCube
      (fun L D o h p => hasStateCube_mirror L D o h p) L D o hD o' p
  have hm : Antitone F := antitone_int_of_succ_le hF
  exact ⟨⟨.of _ C, d, fun _ => ⊤, fun _ => F, fun _ => hm, fun _ _ => le_top, fun _ => by simp,
      iSup_const, hd, fun _ _ _ => le_top, fun i h => absurd rfl (h i), fun _ _ q _ => hdF q⟩,
    ⟨a, b, fun _ q => ⟨fun hq => top_le_iff.1 (ha.ge.trans (hm hq)),
      fun hq => le_bot_iff.1 ((hm hq).trans hb.le)⟩⟩, h⟩

end HeegaardFloer

end
