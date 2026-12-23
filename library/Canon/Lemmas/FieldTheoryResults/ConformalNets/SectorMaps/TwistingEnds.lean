/-
The ends of twisted standard sectors as braided monoidal functors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingBraided
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Braided

/-!
# The ends of twisted standard sectors with their structures

The comparisons of twisted standard sectors lie over those of the upper defects and over
identities. So followed by the upper and by the lower defect the sectors and the inverse sectors
are, with their symmetric monoidal structures, the functor of upper defects and the identity.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.functorBraided_upper`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.functorBraided_lower`: the ends of the sectors.
* `FieldTheoryResults.ConformalNets.Operations.Twisting.inverseFunctorBraided_upper`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.inverseFunctorBraided_lower`: those of the inverses.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  SectorObj.upperBraided SectorObj.lowerBraided

open SectorObj (upperFunctor lowerFunctor)

namespace Operations.Twisting

variable {O : Operations} {T : O.Twisting} [T.pairFunctor.Braided] (hT : T.IsTensorCompatible)

/-- **The upper defects of the sectors, with the structure**, are those of the family. -/
theorem functorBraided_upper :
    letI := functorBraided hT
    (⟨T.functor ⋙ upperFunctor, inferInstance⟩ : Σ J : DefectObj ⥤ DefectObj, J.Braided) =
      ⟨T.pairFunctor, inferInstance⟩ := by
  let := functorBraided hT
  refine sigma_braided_ext T.functor_upper ?_ fun X Y => ?_
  · exact ((Category.comp_id _).trans (Category.id_comp _)).trans (isTwistHom_unitComparison hT).1
  · exact (((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_comparison hT X Y).1).trans (Category.id_comp _).symm

/-- **The lower defects of the sectors, with the structure**, are the identity. -/
theorem functorBraided_lower :
    letI := functorBraided hT
    (⟨T.functor ⋙ lowerFunctor, inferInstance⟩ : Σ J : DefectObj ⥤ DefectObj, J.Braided) =
      ⟨𝟭 DefectObj, inferInstance⟩ := by
  let := functorBraided hT
  refine sigma_braided_ext T.functor_lower ?_ fun X Y => ?_
  · exact ((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_unitComparison hT).2.1
  · exact (((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_comparison hT X Y).2.1).trans (Category.id_comp _).symm

/-- **The upper defects of the inverse sectors, with the structure**, are the identity. -/
theorem inverseFunctorBraided_upper :
    letI := inverseFunctorBraided hT
    (⟨T.inverseFunctor ⋙ upperFunctor, inferInstance⟩ :
        Σ J : DefectObj ⥤ DefectObj, J.Braided) = ⟨𝟭 DefectObj, inferInstance⟩ := by
  let := inverseFunctorBraided hT
  refine sigma_braided_ext T.inverseFunctor_upper ?_ fun X Y => ?_
  · exact ((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_inverseUnitComparison hT).1
  · exact (((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_inverseComparison hT X Y).1).trans (Category.id_comp _).symm

/-- **The lower defects of the inverse sectors, with the structure**, are those of the family. -/
theorem inverseFunctorBraided_lower :
    letI := inverseFunctorBraided hT
    (⟨T.inverseFunctor ⋙ lowerFunctor, inferInstance⟩ :
        Σ J : DefectObj ⥤ DefectObj, J.Braided) = ⟨T.pairFunctor, inferInstance⟩ := by
  let := inverseFunctorBraided hT
  refine sigma_braided_ext T.inverseFunctor_lower ?_ fun X Y => ?_
  · exact ((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_inverseUnitComparison hT).2.1
  · exact (((Category.comp_id _).trans (Category.id_comp _)).trans
      (isTwistHom_inverseComparison hT X Y).2.1).trans (Category.id_comp _).symm

end Operations.Twisting

end FieldTheoryResults.ConformalNets

end
