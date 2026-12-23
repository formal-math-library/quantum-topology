import Canon.LanglandsStatement.SpectralLocalisation.Statements
import Canon.Lemmas.LanglandsSpectral.SL.ConnectedGeometrically
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionEssential
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalisationLeaves
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable

/-!
# Proof of spectral localisation

Localisation to local systems has a fully faithful colimit-preserving right adjoint because its
kernel on pairs of local systems is the structure sheaf of the diagonal, by the contractibility of
the Ran space.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
Proposition 4.3.4.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

open LanglandsSpectral in
/-- **Spectral localisation.**

Route: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL₂, Proposition
4.3.4 (joint with Lurie, stated there without proof): the right adjoint is fully faithful once
the homology along the Ran space of the functions on pairs of local systems with the same
restrictions to tuples is the structure sheaf of the diagonal (`spectralLocalisation_of_kernel`,
`spectralLocalisation_of_leaves`).  Left adjoints of pullback to products with powers of the
curve, by properness, are `isUniversallyLeftAdjointable_toPoint_tuplesDeRham`.  That the local
systems form a perfect stack is `isPerfectArtinStack_localSystems`, through frames on a two-chart
cover of the curve and connections with poles, in place of a general theorem on mapping stacks.  That the `Rep_I` are
presentable is `isPresentable_spreadSheaves`, by accessibility of the spread stack.  Restriction
to tuples is affine by `isAffineMorphism_fibreToProd_classifyingStack`, which gives continuity
and base change.  Contractibility of the Ran space is
`full_and_faithful_sheafPullback_prodFst_ranSpace`, with connectivity of homology along it
`connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace`.
Departures: continuity of the right adjoint comes from perfection of the fibres of evaluation
(`exists_cocontinuous_adjoint_evaluation_of_affine`), where Gaitsgory–Raskin, Proof of the
geometric Langlands conjecture I, 1.2.2, use rigidity and compact generation of `Rep(G)_Ran`.
The kernel is computed as a commutative algebra
(`nonempty_ranKernel_iso_of_dictionary`), both sides corepresenting lifts to paths of local
systems, after identifying connective algebras over semifree algebras with algebras over
themselves (`exists_affine_of_connective`, Lurie, Spectral algebraic geometry, Proposition
25.1.2.2). -/
theorem spectralLocalisation_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (_hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (_hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X BG)
      let pRep := restrictionFamily.proj (spreadSheaves X BG)
      let pLS := restrictionFamily.proj (sheavesWithTuples X BG)
      ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
        (_ : (restrictionFamily (sheavesWithTuples X BG)).Quasicategory)
        (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
        IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
          (ObjectProperty.homMk (forgetPullback X BG)) P ∧
        ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
          IsFamilyColimit.{u} pRep j ∧
          ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
            SSet.PreservesSmallColimits.{u} L.hom ∧
            AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
              (lift (j ≫ L.hom) pRep) (evaluationPullback X BG ≫ P.hom) ∧
            ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
              Nonempty (Adjunction L R) ∧ IsFullyFaithful R.hom ∧
                SSet.PreservesSmallColimits.{u} R.hom := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  exact spectralLocalisation_of_leaves X H
    (fun _ hB => exists_affine_of_connective hB) fun BG η hη =>
      ⟨isPerfectArtinStack_localSystems hG hη, fun I =>
        @isPresentable_spreadSheaves k _ _ X _ _ _ H _ _ BG η hη hG I
          (quasicategory_spreadSheaves X BG I)⟩

end LanglandsStatement
