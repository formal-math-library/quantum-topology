/-
The operations of the 3-category of conformal nets exist and any two choices are isomorphic.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.OperationChoices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.IsDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist

/-!
# The operations of the 3-category of conformal nets are those of the source

The source has one composite of two defects, one vacuum sector of a defect and so on, where the
library chooses one among isomorphic ones. A choice exists, and any two choices are isomorphic, by
isomorphisms of the composites of defects that are the only ones to respect both defects.

* `FieldTheoryResults.ConformalNets.Operations.nonempty_and_exists_iso`
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

namespace FieldTheoryResults.ConformalNets.Operations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **The operations exist and do not depend on choices.** For two choices `O` and `O'` exactly one
isomorphism `κ D E` of the composites of two defects respects both defects, and over these the
vacuum sectors, the vertical and horizontal composites of sectors and the identity sectors of the
two choices are isomorphic. -/
theorem nonempty_and_exists_iso : Nonempty Operations ∧ ∀ O O' : Operations,
    ∃ κ : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      DefectIsoOver (NetIso.id A.net) (NetIso.id C.net) (O.comp D E).net (O'.comp D E).net,
      ∀ {A B C : FiniteNet} {D D' D'' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
        (H' : DefectSector D' D'') (K : DefectSector E E'),
        (∀ κ', IsFusedIso (O.fusion D E) (O'.fusion D E) (DefectIsoOver.id D.net)
          (DefectIsoOver.id E.net) κ' ↔ κ' = κ D E) ∧
        (∃ e : (⟨A, B, D, D, O.vacuum D⟩ : SectorObj) ≅ ⟨A, B, D, D, O'.vacuum D⟩,
          SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _) ∧
        (∃ e : (⟨A, B, D, D'', O.vertical H H'⟩ : SectorObj) ≅ ⟨A, B, D, D'', O'.vertical H H'⟩,
          SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _) ∧
        (∃ e : (⟨A, C, _, _, O.horizontal H K⟩ : SectorObj) ≅ ⟨A, C, _, _, O'.horizontal H K⟩,
          SectorObj.upperFunctor.map e.hom =
            (⟨NetIso.id A.net, NetIso.id C.net, κ D E⟩ : DefectHom _ _) ∧
          SectorObj.lowerFunctor.map e.hom =
            (⟨NetIso.id A.net, NetIso.id C.net, κ D' E'⟩ : DefectHom _ _)) ∧
        (∃ e : (⟨A, B, _, _, O.leftUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.leftUnit D⟩,
          SectorObj.upperFunctor.map e.hom =
            (⟨NetIso.id A.net, NetIso.id B.net, κ (Defect.identity A) D⟩ : DefectHom _ _) ∧
          SectorObj.lowerFunctor.map e.hom = 𝟙 _) ∧
        ∃ e : (⟨A, B, _, _, O.rightUnit D⟩ : SectorObj) ≅ ⟨A, B, _, _, O'.rightUnit D⟩,
          SectorObj.upperFunctor.map e.hom =
            (⟨NetIso.id A.net, NetIso.id B.net, κ D (Defect.identity B)⟩ : DefectHom _ _) ∧
          SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  refine ⟨nonempty_operations_of_isDefect fun {A B C} D E F hF => ?_, fun O O' => ?_⟩
  · obtain ⟨φ⟩ := hF
    have := D.separable BiInterval.standard
    have := E.separable BiInterval.standard
    exact isDefect_fusion A.isConformal B.isConformal C.isConformal B.isFinite φ D.isDefect
      E.isDefect
  · choose κ hκ hu using fun {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) =>
      existsUnique_comparison O O' D E
    refine ⟨κ, fun {A B C D D' D'' E E'} H H' K => ⟨fun κ' => ⟨hu D E κ', ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro rfl
      exact hκ D E
    · exact O.exists_vacuum_iso ⟨O'.standard D, O'.vacuumIso D, O'.isBimoduleUnitary_vacuumIso D⟩
    · exact O.exists_vertical_iso ⟨_, (O'.verticalFusion H H').product,
        (O'.verticalFusion H H').iso, (O'.verticalFusion H H').isBimoduleUnitary⟩
    · exact exists_horizontal_iso
        (O.horizontalFusion H K).isHorizontalFusionUnitary.isHorizontalFusion
        (O'.horizontalFusion H K).isHorizontalFusionUnitary.isHorizontalFusion
        ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
        ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩ (hκ D E) (hκ D' E')
    · exact exists_leftUnit_iso D (hκ _ D)
    · exact exists_rightUnit_iso D (hκ D _)

end FieldTheoryResults.ConformalNets.Operations
