/-
Units and counits of twisted standard sectors on composable pairs are monoidal.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingUnitBraided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# Monoidality of units and counits on composable pairs

For a family of twisted standard sectors compatible with tensor products and a symmetric monoidal
structure on vertical composition made by splittings that are the comparisons of vertical
composites of tensor products, the unit and the counit are monoidal isomorphisms of composite
functors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.isMonoidal_unitIso`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.isMonoidal_counitIso`: the two monoidality
  properties.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  ConcreteTwoCategory.liftBraided Operations.vacuumBraided

open SectorObj (upperFunctor lowerFunctor)
open Functor.LaxMonoidal (μ)

namespace Operations.Twisting

variable {O : Operations} {T : O.Twisting}

variable [T.pairFunctor.Braided] (hT : T.IsTensorCompatible)
include hT

/-- The sectors and their inverses are composable as braided functors. -/
theorem isMonoidal_functor_inverseFunctor :
    letI := functorBraided hT
    letI := inverseFunctorBraided hT
    NatTrans.IsMonoidal (eqToHom T.functor_inverseFunctor) :=
  ConcreteTwoCategory.isMonoidal_of_sigma_eq
    ((functorBraided_lower hT).trans (inverseFunctorBraided_upper hT).symm)

/-- The braided structure of the sectors on top of their inverses. -/
abbrev unitPairsBraided : T.unitPairs.Braided :=
  letI := functorBraided hT
  letI := inverseFunctorBraided hT
  letI := isMonoidal_functor_inverseFunctor hT
  ConcreteTwoCategory.liftBraided _ _ T.functor_inverseFunctor

/-- The inverses and their sectors are composable as braided functors. -/
theorem isMonoidal_inverseFunctor_functor :
    letI := functorBraided hT
    letI := inverseFunctorBraided hT
    NatTrans.IsMonoidal (eqToHom T.inverseFunctor_functor) :=
  ConcreteTwoCategory.isMonoidal_of_sigma_eq
    ((inverseFunctorBraided_lower hT).trans (functorBraided_upper hT).symm)

/-- The braided structure of the inverses on top of their sectors. -/
abbrev counitPairsBraided : T.counitPairs.Braided :=
  letI := functorBraided hT
  letI := inverseFunctorBraided hT
  letI := isMonoidal_inverseFunctor_functor hT
  ConcreteTwoCategory.liftBraided _ _ T.inverseFunctor_functor

/-- The comparisons of vertical identities of the upper defects of the sectors. -/
theorem μ_functor_upper_vacuum (X Y : DefectObj) :
    letI := functorBraided hT
    μ (T.functor ⋙ upperFunctor ⋙ O.vacuumFunctor) X Y =
      O.vacuumComparison (T.pairFunctor.obj X) (T.pairFunctor.obj Y) ≫
        O.vacuumFunctor.map (μ T.pairFunctor X Y) := by
  let := functorBraided hT
  show (μ O.vacuumFunctor _ _ ≫ O.vacuumFunctor.map (μ upperFunctor _ _)) ≫
    O.vacuumFunctor.map (upperFunctor.map (comparison hT X Y)) = _
  exact congrArg₂ (fun a b => a ≫ O.vacuumFunctor.map b)
    ((congrArg (fun q => _ ≫ q) (O.vacuumFunctor.map_id _)).trans (Category.comp_id _))
    (isTwistHom_comparison hT X Y).1

/-- The comparisons of vertical identities of the lower defects of the sectors. -/
theorem μ_functor_lower_vacuum (X Y : DefectObj) :
    letI := functorBraided hT
    μ (T.functor ⋙ lowerFunctor ⋙ O.vacuumFunctor) X Y = O.vacuumComparison X Y := by
  let := functorBraided hT
  show (μ O.vacuumFunctor _ _ ≫ O.vacuumFunctor.map (μ lowerFunctor _ _)) ≫
    O.vacuumFunctor.map (lowerFunctor.map (comparison hT X Y)) = _
  exact (congrArg₂ (fun a b => a ≫ b)
    ((congrArg (fun q => _ ≫ q) (O.vacuumFunctor.map_id _)).trans (Category.comp_id _))
    ((congrArg O.vacuumFunctor.map (isTwistHom_comparison hT X Y).2.1).trans
      (O.vacuumFunctor.map_id _))).trans (Category.comp_id _)

/-- **The unit is monoidal on composites.** -/
theorem isMonoidal_unitIso (S : StrictPullback.Splitting O.vertFunctor)
    (hS : ∀ x y : SectorPairs, (S.split x y).hom = O.splitVert x.eq y.eq) :
    letI := S.braided
    letI := functorBraided hT
    letI := unitPairsBraided hT
    NatTrans.IsMonoidal T.unitIso.hom := by
  let := functorBraided hT
  let := inverseFunctorBraided hT
  let := isMonoidal_functor_inverseFunctor hT
  let := unitPairsBraided hT
  refine S.isMonoidal_comp T.unitPairs T.unitIso fun X Y => ?_
  let m := (StrictPullback.tensorIso (T.unitPairs.obj X) (T.unitPairs.obj Y)).inv ≫
    μ T.unitPairs X Y
  have hm₁ : m.fst = comparison hT X Y := StrictPullback.lift_μ_fst _ X Y
  have hm₂ : m.snd = inverseComparison hT X Y := StrictPullback.lift_μ_snd _ X Y
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec
    (H := (SectorObj.tensor (T.obj X) (T.obj Y)).sector)
    (K := (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector) m.fst m.snd m.w
  replace hu := hu.trans (congrArg upperFunctor.map hm₁)
  replace hl := hl.trans (congrArg lowerFunctor.map hm₂)
  replace hv := (congr_arg₂ (fun a b => O.IsVerticalValue a b _) hm₁ hm₂).mp hv
  obtain ⟨hΘu, hΘl, hΘ⟩ := O.splitVert_spec (T.sector X.defect) (T.inverse X.defect)
    (T.sector Y.defect) (T.inverse Y.defect)
  rw [hS, μ_functor_upper_vacuum hT X Y]
  exact unit_tensor hT X Y (hu.trans (isTwistHom_comparison hT X Y).1)
    (hl.trans (isTwistHom_inverseComparison hT X Y).2.1) hv hΘu hΘl hΘ

/-- **The counit is monoidal on composites.** -/
theorem isMonoidal_counitIso (S : StrictPullback.Splitting O.vertFunctor)
    (hS : ∀ x y : SectorPairs, (S.split x y).hom = O.splitVert x.eq y.eq) :
    letI := S.braided
    letI := functorBraided hT
    letI := counitPairsBraided hT
    NatTrans.IsMonoidal T.counitIso.hom := by
  let := functorBraided hT
  let := inverseFunctorBraided hT
  let := isMonoidal_inverseFunctor_functor hT
  let := counitPairsBraided hT
  refine S.isMonoidal_comp T.counitPairs T.counitIso fun X Y => ?_
  let m := (StrictPullback.tensorIso (T.counitPairs.obj X) (T.counitPairs.obj Y)).inv ≫
    μ T.counitPairs X Y
  have hm₁ : m.fst = inverseComparison hT X Y := StrictPullback.lift_μ_fst _ X Y
  have hm₂ : m.snd = comparison hT X Y := StrictPullback.lift_μ_snd _ X Y
  obtain ⟨hu, hl, hv⟩ := O.vertMap_spec
    (H := (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector)
    (K := (SectorObj.tensor (T.obj X) (T.obj Y)).sector) m.fst m.snd m.w
  replace hu := hu.trans (congrArg upperFunctor.map hm₁)
  replace hl := hl.trans (congrArg lowerFunctor.map hm₂)
  replace hv := (congr_arg₂ (fun a b => O.IsVerticalValue a b _) hm₁ hm₂).mp hv
  obtain ⟨hΘu, hΘl, hΘ⟩ := O.splitVert_spec (T.inverse X.defect) (T.sector X.defect)
    (T.inverse Y.defect) (T.sector Y.defect)
  rw [hS, μ_functor_lower_vacuum hT X Y]
  exact counit_tensor hT X Y (hu.trans (isTwistHom_inverseComparison hT X Y).1)
    (hl.trans (isTwistHom_comparison hT X Y).2.1) hv hΘu hΘl hΘ

end Operations.Twisting

end FieldTheoryResults.ConformalNets

end
