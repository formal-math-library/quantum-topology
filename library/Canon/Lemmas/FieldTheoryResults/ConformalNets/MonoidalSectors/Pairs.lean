/-
The upper and lower defects of sectors on pairs of sectors and defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Pairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors

/-!
# Pairs with sectors

The upper and lower defects of sectors are strictly monoidal and the upper one lifts
isomorphisms, so pairs of sectors, and of sectors and defects, with one image have componentwise
tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.isIsofibration_upperFunctor`: the upper defect lifts isomorphisms.
* `FieldTheoryResults.ConformalNets.isStrictlyMonoidal_upperFunctor`,
  `FieldTheoryResults.ConformalNets.isStrictlyMonoidal_lowerFunctor`: upper and lower are strict.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided

open SectorObj (upperFunctor lowerFunctor)

/-- The upper defect of sectors lifts isomorphisms. -/
instance isIsofibration_upperFunctor : IsIsofibration upperFunctor where
  exists_lift H D φ := by
    obtain ⟨E, ψ, ha, hb, hs, ht⟩ := exists_lift_defect (lowerFunctor.obj H)
      (DefectObj.srcFunctor.mapIso φ : H.src ≅ D.src)
      (DefectObj.tgtFunctor.mapIso φ : H.tgt ≅ D.tgt)
    simp only [Functor.mapIso_hom] at hs ht
    obtain ⟨K, e, hu, -, he, -⟩ := exists_lift_sector H φ ψ
      ⟨ha.symm, ((comp_eqToHom_iff ha _ _).1 hs).symm⟩
      ⟨hb.symm, ((comp_eqToHom_iff hb _ _).1 ht).symm⟩
    exact ⟨K, e, hu, he⟩

/-- The upper defect is strictly monoidal. -/
instance isStrictlyMonoidal_upperFunctor : IsStrictlyMonoidal upperFunctor :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- The lower defect is strictly monoidal. -/
instance isStrictlyMonoidal_lowerFunctor : IsStrictlyMonoidal lowerFunctor :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

end FieldTheoryResults.ConformalNets
