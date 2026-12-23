/-
The upper left and right identities of the 3-category of conformal nets are invertible.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Diagrams
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingPairsBraided

/-!
# The upper identities are invertible

Twisted standard sectors compatible with tensor products and their inverse sectors are morphisms
of the cells of nets. The units and counits are invertible 2-morphisms over identities satisfying
the triangle equations, so the sectors are an invertible family of 2-cells; the identity sectors
on the two sides are such families.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.isInvertibleFamily_twisting`: twisted standard sectors.
* `FieldTheoryResults.ConformalNets.LawfulChoices.leftId_invertible`,
  `FieldTheoryResults.ConformalNets.LawfulChoices.rightId_invertible`: the two upper identities.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet
open FieldTheoryResults.ConcreteTwoCategory (smc)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided

open SectorObj (upperFunctor lowerFunctor)

namespace Operations.Twisting

variable {O : Operations} {T : O.Twisting} [T.pairFunctor.Braided] (hT : T.IsTensorCompatible)

/-- The sectors as a morphism. -/
abbrev sectorsHom : netCells.C₁ ⟶ netCells.C₂ :=
  ⟨T.functor, functorBraided hT⟩

/-- The inverse sectors as a morphism. -/
abbrev inverseHom : netCells.C₁ ⟶ netCells.C₂ :=
  ⟨T.inverseFunctor, inverseFunctorBraided hT⟩

/-- The inverses start where the sectors end. -/
theorem inverseHom_source : inverseHom hT ≫ netCells.s₁ = sectorsHom hT ≫ netCells.t₁ :=
  ConcreteTwoCategory.hom_eq_of_sigma
    ((inverseFunctorBraided_upper hT).trans (functorBraided_lower hT).symm)

/-- The inverses end where the sectors start. -/
theorem inverseHom_target : inverseHom hT ≫ netCells.t₁ = sectorsHom hT ≫ netCells.s₁ :=
  ConcreteTwoCategory.hom_eq_of_sigma
    ((inverseFunctorBraided_lower hT).trans (functorBraided_upper hT).symm)

/-- **The units form a 2-isomorphism.** -/
theorem isTwoIso_unit (b : O.VerticalBraiding) :
    ConcreteTwoCategory.IsTwoIso
      (ConcreteTwoCategory.lift (sectorsHom hT) (inverseHom hT) (inverseHom_source hT).symm ≫
        O.vertHom b)
      (sectorsHom hT ≫ netCells.s₁ ≫ O.vacuumHom) (fun X => T.unit X.defect) :=
  ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => T.unitIso_natural m)
    (isMonoidal_unitIso hT b.splitting b.split_hom)

/-- **The counits form a 2-isomorphism.** -/
theorem isTwoIso_counit (b : O.VerticalBraiding) :
    ConcreteTwoCategory.IsTwoIso
      (ConcreteTwoCategory.lift (inverseHom hT) (sectorsHom hT) (inverseHom_target hT) ≫
        O.vertHom b)
      (sectorsHom hT ≫ netCells.t₁ ≫ O.vacuumHom) (fun X => T.counit X.defect) :=
  ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => T.counitIso_natural m)
    (isMonoidal_counitIso hT b.splitting b.split_hom)

end Operations.Twisting

namespace LawfulChoices

variable (C : LawfulChoices)

/-- **Twisted standard sectors are invertible families** of 2-cells. -/
theorem isInvertibleFamily_twisting {T : C.op.Twisting} [T.pairFunctor.Braided]
    (hT : T.IsTensorCompatible) :
    Dicategory.IsInvertibleFamily C.transformations (Operations.Twisting.sectorsHom hT) := by
  refine ⟨Operations.Twisting.inverseHom hT, Operations.Twisting.inverseHom_source hT,
    Operations.Twisting.inverseHom_target hT, fun X => T.unit X.defect, fun X => T.counit X.defect,
    Operations.Twisting.isTwoIso_unit hT _, Operations.Twisting.isTwoIso_counit hT _,
    fun X => ⟨rfl, (T.isTwistUnit X.defect).1⟩, fun X => ⟨rfl, (T.isTwistCounit X.defect).1⟩,
    fun X => ⟨rfl, (T.isTwistUnit X.defect).2.1⟩, fun X => ⟨rfl, (T.isTwistCounit X.defect).2.1⟩,
    fun X => ⟨?_, ?_⟩⟩
  · refine agree_of_hom_eq ((glue_hom _ _).trans ?_)
    refine (congrArg (fun q => _ ≫ q) (glue_hom _ _)).trans ?_
    refine Eq.trans ?_ (glue_hom _ _).symm
    exact T.triangle X.defect (C.op.exists_isAssociatorIso _ _ _).choose_spec
      (C.op.exists_isTopUnit _).choose_spec (C.op.exists_isBottomUnit _).choose_spec
      ((Category.comp_id _).trans ((T.isTwistUnit X.defect).2.1.trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans ((T.isTwistCounit X.defect).1.symm.trans
        (Category.id_comp _).symm))
  · refine agree_of_hom_eq ((glue_hom _ _).trans ?_)
    refine (congrArg (fun q => _ ≫ q) (glue_hom _ _)).trans ?_
    refine Eq.trans ?_ (glue_hom _ _).symm
    exact T.triangle_inverse X.defect (C.op.exists_isAssociatorIso _ _ _).choose_spec
      (C.op.exists_isTopUnit _).choose_spec
      (C.op.exists_isBottomUnit _).choose_spec
      ((Category.comp_id _).trans ((T.isTwistCounit X.defect).2.1.trans (Category.id_comp _).symm))
      ((Category.comp_id _).trans ((T.isTwistUnit X.defect).1.symm.trans
        (Category.id_comp _).symm))

/-- **The upper left identities are invertible.** -/
theorem leftId_invertible :
    Dicategory.IsInvertibleFamily C.transformations C.transformations.leftId :=
  letI : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
  C.isInvertibleFamily_twisting (C.op.leftUnit_isTensorCompatible C.isLeftTwist)

/-- **The upper right identities are invertible.** -/
theorem rightId_invertible :
    Dicategory.IsInvertibleFamily C.transformations C.transformations.rightId :=
  letI : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
  C.isInvertibleFamily_twisting (C.op.rightUnit_isTensorCompatible C.isRightTwist)

end LawfulChoices

end FieldTheoryResults.ConformalNets

end
