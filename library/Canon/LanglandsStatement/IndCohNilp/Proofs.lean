import Canon.LanglandsStatement.IndCohNilp.Statements
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.FromBundleCharts
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeClosed

/-!
# Ind-coherent sheaves with nilpotent singular support: the proof

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Sections 8, 10 and 11.1.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsStatement

open LanglandsSpectral in
/-- **Ind-coherent sheaves with nilpotent singular support.**

Route: Arinkin–Gaitsgory 11.1.5–11.1.6 rest on Corollary 9.2.7, with 9.2.8, applied to the
presentation of Proposition 10.6.6, and on 4.4 for the t-structure.  The classifying stack exists
by `exists_classifyingStack_point`.  The presentation of local systems as a zero locus is
`localSystems_presentation_of_bundleChart`, from the chart of bundles
`exists_bundleChart_of_closedSubgroup`, taken for the group itself; support conditions carry over
to it by `exists_isIndCompletion_of_zeroLocus`, which uses `exists_isIndCompletion_of_section`;
the latter stands in for the library's theorem on support conditions (Corollary 9.2.7 with 9.2.8),
which the proof does not call.  The cone is closed by `isClosed_nilpotentSupport`: deformations
with prescribed forms and residues read its points as nilpotent horizontal sections, as in
Proposition 10.4.7 (`liesInCondition_nilpotentSupport_iff_of_bundleReadings`), and invariant
polynomials cut these out (Lemma 11.1.4).  It is conical by
`isConicalSupportCondition_nilpotentSupport` and contains the zero section by
`zeroSectionLocus_subset_nilpotentSupport_of_smooth`.  The clauses of 4.4, namely stability, the
t-structure and the equivalence of eventually coconnective parts (Proposition 4.4.5), are
`supportedCoherent_clauses_of_isQuasiSmoothStack`, with smooth descent by
`isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack`.
Departures: connections may have a pole of high order on one chart of a cover by two, not a simple
pole at a point, and smoothness comes from surjectivity of a scaled Čech map; the open part is cut
out among bundles, as those met by one chart; the action of `QCoh(g*/(G × Gm))` in 11.1.6 is not
used. -/
theorem indCoh_nilpotentSupport_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let N := nilpotentSupport X H η
      let C := Prestack.supportedCoherent LS N
      let Q' := rightOrthogonal (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS)
      (∀ x, Prestack.IsPerfectObject LS x → x ∈ C.obj (op ⦋0⦌)) ∧
      (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
        SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
      IsTStructure (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS) Q' ∧
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
      (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
        (∃ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
        (∀ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) C.ι →
          let P := {x | Ψ.app (op ⦋0⦌) x ∈ Prestack.connectiveSheaves LS}
          let Q := rightOrthogonal I P
          IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
            (coconnectiveUpTo (Prestack.QCoh LS : SSet.{u + 1}) Q' (-n))) ∧
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i →
          let L := coCartesianSections q (fst (Prestack.smoothPoints LS : SSet.{u + 1}) Δ[0])
          ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
            Θ ≫ L.ι ≫ fst _ _ =
                MonoidalClosed.curry (Prestack.supportedRestriction LS N ≫ i) ∧
              ∃ E : I ⟶ (L : SSet.{u + 1}),
                InfinityCat.IsEquivalence E ∧ AreEquivalentFunctors (j ≫ E) Θ :=
  LanglandsTheory.KoszulCharts.indCoh_nilpotentSupport_of_isClosed k X H hG fun _ _ hη y =>
    have : Algebra.Smooth k H := hG.1
    LanglandsSpectral.isClosed_nilpotentSupport X hG hη y

end LanglandsStatement

end
