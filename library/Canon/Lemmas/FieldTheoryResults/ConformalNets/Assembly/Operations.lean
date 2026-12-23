/-
The structure functors of the 3-category of conformal nets as the operations of cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit

/-!
# Operations of the cells of nets

Splittings of vertical composition of sectors over tensor products, given by the interchange of
vertical fusion and tensor product and lying over equalities of the outer defects, make it a
symmetric monoidal functor whose source and target are, with their structures, those of the two
sectors. This completes the structure functors to the operations of a dicategory object.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.VerticalBraiding`: such splittings.
* `FieldTheoryResults.ConformalNets.Choices.operations`: the operations on the cells of nets.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided

open SectorObj (upperFunctor lowerFunctor)

/-- The upper defect of a vertical composite of morphisms is that of the upper one. -/
theorem Operations.upper_vertMap (O : Operations) {H K H' K' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (f : H ⟶ H') (g : K ⟶ K')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g) :
    upperFunctor.map (O.vertMap e e' f g w) = eqToHom (O.upper_vertObj e) ≫
      upperFunctor.map f ≫ eqToHom (O.upper_vertObj e').symm := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact (O.vertMap_spec f g w).1.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The lower defect of a vertical composite of morphisms is that of the lower one. -/
theorem Operations.lower_vertMap (O : Operations) {H K H' K' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (f : H ⟶ H') (g : K ⟶ K')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g) :
    lowerFunctor.map (O.vertMap e e' f g w) = eqToHom (O.lower_vertObj e) ≫
      lowerFunctor.map g ≫ eqToHom (O.lower_vertObj e').symm := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact (O.vertMap_spec f g w).2.1.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The upper defect of a vertical composite is that of the upper sector. -/
theorem Operations.vertFunctor_upper (O : Operations) : O.vertFunctor ⋙ upperFunctor =
    StrictPullback.π₁ lowerFunctor upperFunctor ⋙ upperFunctor :=
  CategoryTheory.Functor.ext (fun x => O.upper_vertObj x.eq) fun x y f =>
    O.upper_vertMap x.eq y.eq f.fst f.snd f.w

/-- The lower defect of a vertical composite is that of the lower sector. -/
theorem Operations.vertFunctor_lower (O : Operations) : O.vertFunctor ⋙ lowerFunctor =
    StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor :=
  CategoryTheory.Functor.ext (fun x => O.lower_vertObj x.eq) fun x y f =>
    O.lower_vertMap x.eq y.eq f.fst f.snd f.w

/-- Splittings of vertical composition by the interchanges, over equalities of outer defects. -/
structure Operations.VerticalBraiding (O : Operations) where
  /-- The splittings. -/
  splitting : StrictPullback.Splitting O.vertFunctor
  /-- They are the interchanges. -/
  split_hom (x y : SectorPairs) : (splitting.split x y).hom = O.splitVert x.eq y.eq
  /-- The comparison of units lies over an equality of upper defects. -/
  upper_unit : ∃ e, upperFunctor.map splitting.unit.hom = eqToHom e
  /-- The comparison of units lies over an equality of lower defects. -/
  lower_unit : ∃ e, lowerFunctor.map splitting.unit.hom = eqToHom e

namespace Operations.VerticalBraiding

variable {O : Operations} (b : O.VerticalBraiding)

/-- The symmetric monoidal structure of vertical composition. -/
abbrev braided : O.vertFunctor.Braided :=
  b.splitting.braided

/-- The upper defect is, with structure, that of the upper sector. -/
theorem source : letI := b.braided
    (⟨O.vertFunctor ⋙ upperFunctor, inferInstance⟩ : Σ J : SectorPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.π₁ lowerFunctor upperFunctor ⋙ upperFunctor, inferInstance⟩ :=
  b.splitting.comp_eq O.vertFunctor_upper b.upper_unit
    (fun x y => by rw [b.split_hom]; exact O.upper_splitVert x.eq y.eq)
    (StrictPullback.comparisons_fst _).1 (StrictPullback.comparisons_fst _).2

/-- The lower defect is, with structure, that of the lower sector. -/
theorem target : letI := b.braided
    (⟨O.vertFunctor ⋙ lowerFunctor, inferInstance⟩ : Σ J : SectorPairs ⥤ DefectObj, J.Braided) =
      ⟨StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor, inferInstance⟩ :=
  b.splitting.comp_eq O.vertFunctor_lower b.lower_unit
    (fun x y => by rw [b.split_hom]; exact O.lower_splitVert x.eq y.eq)
    (StrictPullback.comparisons_snd _).1 (StrictPullback.comparisons_snd _).2

end Operations.VerticalBraiding

/-- Vertical composition as a morphism of objects of cells. -/
abbrev Operations.vertHom (O : Operations) (b : O.VerticalBraiding) : netCells.V ⟶ netCells.C₂ :=
  ⟨O.vertFunctor, b.braided⟩

namespace Choices

variable (C : Choices)

/-- **The operations** on the cells of nets, for splittings of middle standard forms and a
structure on vertical composition. -/
abbrev operations (M : C.op.MiddleSplitting) (b : C.op.VerticalBraiding) :
    Dicategory.Operations smc.{1, 0} where
  toCells := netCells
  id₁ := identityHom
  id₁_source := identityHom_source
  id₁_target := identityHom_target
  hcomp := C.op.compHom
  hcomp_source := C.op.compHom_source
  hcomp_target := C.op.compHom_target
  id₂ := C.op.vacuumHom
  id₂_source := C.op.vacuumHom_source
  id₂_target := C.op.vacuumHom_target
  vcomp := C.op.vertHom b
  vcomp_source := ConcreteTwoCategory.hom_eq_of_sigma b.source
  vcomp_target := ConcreteTwoCategory.hom_eq_of_sigma b.target
  whiskerR := C.op.whiskerRightHom M
  whiskerR_source := C.op.whiskerRightHom_source M
  whiskerR_target := C.op.whiskerRightHom_target M
  whiskerL := C.op.whiskerLeftHom M
  whiskerL_source := C.op.whiskerLeftHom_source M
  whiskerL_target := C.op.whiskerLeftHom_target M
  leftId := C.leftIdHom
  leftId_source := C.leftIdHom_source
  leftId_target := C.leftIdHom_target
  rightId := C.rightIdHom
  rightId_source := C.rightIdHom_source
  rightId_target := C.rightIdHom_target

end Choices

end FieldTheoryResults.ConformalNets

end
