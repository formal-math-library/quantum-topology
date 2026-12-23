/-
Unitors and associators satisfy their specifications.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalAssoc
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# Specifications of unitors and associators

The unitors and the associator of vertical composition are those of Connes fusion, and the
associator of composed defects is the associator of fusions of nets.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.isTopUnitMap`,
  `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit.isBottomUnitMap`,
  `FieldTheoryResults.ConformalNets.Operations.IsAssociatorIso.isFusionAssociatorMap`: vertical composition.
* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_isAssociator`: composition of defects.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets.Operations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A B : FiniteNet} {D E F G : Defect A B} {H : DefectSector D E}

/-- The upper unitor is a top unit. -/
theorem IsTopUnit.isTopUnitMap {e} (h : O.IsTopUnit H e) : IsTopUnitMap O H e.hom :=
  h

/-- The lower unitor is a bottom unit. -/
theorem IsBottomUnit.isBottomUnitMap {e} (h : O.IsBottomUnit H e) : IsBottomUnitMap O H e.hom :=
  h

/-- The associator is that of fusion. -/
theorem IsAssociatorIso.isFusionAssociatorMap {K : DefectSector E F} {L : DefectSector F G} {e}
    (h : O.IsAssociatorIso H K L e) : IsFusionAssociatorMap O H K L e.hom :=
  h

/-- **The associator of composable defects matches the maps of the three defects.** -/
theorem compAssocIso_isAssociator (O : Operations) {A B C N : FiniteNet} (D : Defect A B)
    (E : Defect B C) (G : Defect C N) :
    ∃ α : DefectIso (O.comp (O.comp D E) G).net (O.comp D (O.comp E G)).net,
      (∀ I y, (O.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, G⟩ rfl rfl).hom.iso.hom I y =
          α.hom I y) ∧
        BicolouredNet.IsAssociator (O.fusion D E) (O.fusion (O.comp D E) G) (O.fusion E G)
          (O.fusion D (O.comp E G)) α :=
  ⟨(O.exists_compAssociator D E G).choose, fun _ _ => rfl,
    (O.exists_compAssociator D E G).choose_spec⟩

end FieldTheoryResults.ConformalNets.Operations

end
