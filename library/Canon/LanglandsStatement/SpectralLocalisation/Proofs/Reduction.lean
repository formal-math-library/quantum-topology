import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.DerivedGeometry.ClassifyingStack
import Canon.LanglandsStatement.SpectralLocalisation.Proofs.Values
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.StackExistence
import Canon.Lemmas.LanglandsStatement.Proofs.SpectralLocalisationDiagonals
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Spectral localisation reduced to its inputs

The clauses of spectral localisation follow from four facts about the classifying stack: the
sheaves on `(pt/G)_{X^I}` and on local systems form presentable infinity-categories, the `ev_I^*`
have right adjoints preserving colimits, and `QCoh` of local systems is the colimit of the round
trips.  Left adjoints of pullback along `X^I_dR → pt` exist as the projective line is universally
left adjointable.

## Main results

* `LanglandsStatement.spectralLocalisation_of_inputs`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **Spectral localisation from its inputs.** -/
theorem spectralLocalisation_of_inputs
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})
        (Prestack.quasicategory_qcoh _) ∧
      (∀ I, @InfinityCat.IsPresentable.{u} ((spreadSheaves X BG).obj I)
        (quasicategory_spreadSheaves X BG I)) ∧
      (∀ I, ∃ r : (⟨(sheavesWithTuples X BG).obj I, quasicategory_sheavesWithTuples X BG I⟩ :
            SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X BG).obj I, quasicategory_spreadSheaves X BG I⟩,
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
          ((evaluationTransformation X BG).app I) :
            (⟨(spreadSheaves X BG).obj I, quasicategory_spreadSheaves X BG I⟩ :
              SSet.QCat.{u + 1}) ⟶
              ⟨(sheavesWithTuples X BG).obj I, quasicategory_sheavesWithTuples X BG I⟩) r) ∧
        SSet.PreservesSmallColimits.{u} r.hom) ∧
      (∀ [Quasicategory (restrictionFamily (spreadSheaves X BG))]
        [Quasicategory (restrictionFamily (sheavesWithTuples X BG))]
        [Quasicategory ((Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
        (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint (restrictionFamily.proj (sheavesWithTuples X BG))
        (snd (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X BG)) P →
      ∀ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
        IsFamilyColimit.{u} (restrictionFamily.proj (spreadSheaves X BG)) j →
      ∀ (L : C ⟶ (⟨(Prestack.QCoh (localSystems X BG) : SSet.{u + 1}), Prestack.quasicategory_qcoh _⟩ : SSet.QCat.{u + 1}))
        (e' : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨restrictionFamily (spreadSheaves X BG), inferInstance⟩),
        InfinityCat.Adjunction (ObjectProperty.homMk (evaluationPullback X BG)) e' →
        e'.hom ≫ restrictionFamily.proj (spreadSheaves X BG) =
          restrictionFamily.proj (sheavesWithTuples X BG) →
        AreNaturallyEquivalentOver
          (snd (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) surjectionBase.{u})
          (lift (j ≫ L.hom) (restrictionFamily.proj (spreadSheaves X BG)))
          (evaluationPullback X BG ≫ P.hom) →
        ∃ b : (surjectionBase.{u} ⊗ (Prestack.QCoh (localSystems X BG) : SSet.{u + 1})) ⊗ Δ[1] ⟶
            (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}),
          ι₀ ≫ b = lift (snd _ _) (fst _ _) ≫ forgetPullback X BG ≫ e'.hom ≫ j ≫ L.hom ∧
          ι₁ ≫ b = snd _ _ ∧
          ∀ d : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌,
            IsColimitCocone (lift (𝟙 _) (SSet.const d) ▷ Δ[1] ≫ b) d)) :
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
            Nonempty (InfinityCat.Adjunction L R) ∧ InfinityCat.IsFullyFaithful R.hom ∧
              SSet.PreservesSmallColimits.{u} R.hom := by
  refine ⟨?_, fun BG η hη => ?_⟩
  · obtain ⟨BG, _, η, _, _, hη, -⟩ := exists_classifyingStack_origin k H
    exact ⟨BG, η, hη⟩
  obtain ⟨hLSp, hAp, hev, hfix⟩ := hBG BG η hη
  have hdiag : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      Prestack.IsUniversallyLeftAdjointable (tuplesDiagonal X (ULift.down f).toFun) :=
    fun f => isUniversallyLeftAdjointable_tuplesDiagonal X f
  have hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J), _ :=
    fun {I J} f => exists_adjunction_spreadSheaves_map X BG Prestack.quasicategory_qcoh hdiag f
  exact exists_spectralLocalisation_of_values X BG (Prestack.quasicategory_qcoh _) hLSp
    (quasicategory_spreadSheaves X BG) (quasicategory_sheavesWithTuples X BG) hev hl
    (fun f => exists_adjunction_sheavesWithTuples_map X BG Prestack.quasicategory_qcoh hdiag f)
    (fun f y => exists_universal_edge_evaluation X BG Prestack.quasicategory_qcoh hdiag f y)
    (fun I => exists_adjunction_forgetTuple X BG Prestack.quasicategory_qcoh
      (fun J => isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
        Prestack.isUniversallyLeftAdjointable_projectiveLine (ULift.down J).carrier) I)
    (preservesSmallColimits_forgetConeTransformation X BG)
    (exists_isFamilyColimit_spreadSheaves X BG hAp hl) hfix

end LanglandsStatement

end
