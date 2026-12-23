/-
The `1 ⊠ 1` isomorphism exists.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique

/-!
# Existence of the `1 ⊠ 1` isomorphism

The right vertical identity expansions of the chosen cells are the components of the `1 ⊠ 1`
isomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.exists_vacuumFusion`: the expansions of given choices.
* `FieldTheoryResults.ConformalNets.nonempty_vacuumFusion`: existence for all operations.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The right vertical identity expansions of given choices are the `1 ⊠ 1` isomorphism. -/
theorem exists_vacuumFusion (K : Choices) : ∃ Ω : VacuumFusion K.op,
    ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      Ω.hom D E = (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom := by
  have key {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) : IsPositiveUnitary K.op D E
      (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom := by
    obtain ⟨W, hv, hW⟩ := K.exists_unitary_expandRight D E
    obtain ⟨T, τ, G, hT, hτ, hG, hturn⟩ := K.leftGapUnit_turn B
    refine ⟨K.expandRight_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl,
      ⟨(K.op.rightFusion (K.op.vacuum D) E).iso.symm.trans W, fun v => ?_⟩,
      fun R ξ η hR hξ hη => ?_⟩
    · obtain ⟨v, rfl⟩ := (K.op.rightFusion (K.op.vacuum D) E).iso.surjective v
      exact (hv v).trans (congrArg W (LinearIsometryEquiv.symm_apply_apply _ v).symm)
    · obtain rfl := hT.unique B.isConformal hR
      exact (congrArg (fun z => (K.op.vacuumIso (K.op.comp D E)).symm z ∈
        (K.op.standard (K.op.comp D E)).cone) ((hv _).trans (hW ξ η))).mpr
          ((K.isPositive D E).2 ξ η ((isPositiveVector_congr hτ hG
            (V := K.op.middleRead B (K.leftGapUnit B)) hturn _ ξ).2 hξ) hη)
  exact ⟨⟨fun {A B C} D E => (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom,
    ⟨_, _, _, vacuumPairs K.op, K.expansionIso,
      ⟨K.op.isVacuumFunctor, K.op.isDefectFusionFunctor_compFunctor,
        K.op.isRightWhiskerFunctor_whiskerRightFunctor⟩, ⟨rfl, rfl⟩, fun D E => HEq.rfl⟩,
    fun D E _ => ⟨fun h => h.unique (key D E), fun h => h ▸ key D E⟩⟩, fun D E => rfl⟩

/-- The `1 ⊠ 1` isomorphism exists for all operations. -/
theorem nonempty_vacuumFusion (O : Operations) : Nonempty (VacuumFusion O) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  exact ⟨(exists_vacuumFusion K).choose⟩

end FieldTheoryResults.ConformalNets
