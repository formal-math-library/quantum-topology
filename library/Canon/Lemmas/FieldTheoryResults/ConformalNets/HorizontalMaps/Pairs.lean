/-
The pairs of defects with one middle net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalDefects
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs

/-!
# Pairs of defects with one middle net

Source and target of defects are strictly monoidal and the source lifts isomorphisms, so pairs of
defects with one middle net have componentwise tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.isStrictlyMonoidal_srcFunctor`,
  `FieldTheoryResults.ConformalNets.isStrictlyMonoidal_tgtFunctor`: source and target are strict.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided

/-- The source of defects lifts isomorphisms. -/
instance isIsofibration_srcFunctor : IsIsofibration DefectObj.srcFunctor where
  exists_lift X _ φ := by
    obtain ⟨Y, e, ha, -, he, -⟩ := exists_lift_defect X φ (Iso.refl _)
    exact ⟨Y, e, ha, he⟩

/-- The source of defects is strictly monoidal. -/
instance isStrictlyMonoidal_srcFunctor : IsStrictlyMonoidal DefectObj.srcFunctor :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- The target of defects is strictly monoidal. -/
instance isStrictlyMonoidal_tgtFunctor : IsStrictlyMonoidal DefectObj.tgtFunctor :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

end FieldTheoryResults.ConformalNets
