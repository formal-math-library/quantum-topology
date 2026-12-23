/-
Structure functors of nets in categories, and the same with some sectors replaced by zero.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalPairs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapSplitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ZeroSectors
import Canon.FieldTheoryResults.Dicategory.Forget

/-!
# Structure functors of nets in categories

Forgetting the tensor products, choices give the structure functors of nets on their cells. If the
zero space replaces every vacuum sector, or every upper left identity, the equations with sources
and targets stay.

## Main definitions

* `FieldTheoryResults.ConformalNets.OperationsExamples.operations`: the structure functors.
* `FieldTheoryResults.ConformalNets.OperationsExamples.zeroVacuumOperations`: with zero vacuum sectors.
* `FieldTheoryResults.ConformalNets.OperationsExamples.zeroIdentityOperations`: with zero left identities.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (Hom cat forgetHom cat_hom_ext)

noncomputable section

namespace FieldTheoryResults.ConformalNets.OperationsExamples

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A composite of sectors starts at the upper defect of the first. -/
theorem vertical_upper (O : FieldTheoryResults.ConformalNets.Operations) :
    O.vertFunctor ⋙ SectorObj.upperFunctor =
      StrictPullback.π₁ SectorObj.lowerFunctor SectorObj.upperFunctor ⋙ SectorObj.upperFunctor := by
  refine CategoryTheory.Functor.ext (fun x => O.upper_vertObj x.eq) ?_
  rintro ⟨⟨A, B, D, E, H⟩, ⟨A₁, B₁, E₁, G, K⟩, e⟩ ⟨⟨A', B', D', E', H'⟩,
    ⟨A₁', B₁', E₁', G', K'⟩, e'⟩ f
  cases e
  cases e'
  exact (O.vertMap_spec f.fst f.snd f.w).1.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A composite of sectors ends at the lower defect of the second. -/
theorem vertical_lower (O : FieldTheoryResults.ConformalNets.Operations) :
    O.vertFunctor ⋙ SectorObj.lowerFunctor =
      StrictPullback.π₂ SectorObj.lowerFunctor SectorObj.upperFunctor ⋙ SectorObj.lowerFunctor := by
  refine CategoryTheory.Functor.ext (fun x => O.lower_vertObj x.eq) ?_
  rintro ⟨⟨A, B, D, E, H⟩, ⟨A₁, B₁, E₁, G, K⟩, e⟩ ⟨⟨A', B', D', E', H'⟩,
    ⟨A₁', B₁', E₁', G', K'⟩, e'⟩ f
  cases e
  cases e'
  exact (O.vertMap_spec f.fst f.snd f.w).2.1.trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (C : Choices)

/-- **The structure functors of nets** on their cells, without the tensor products. -/
abbrev operations : Dicategory.Operations cat.{1, 0} where
  toCells := netCells.forget
  id₁ := forgetHom identityHom
  id₁_source := cat_hom_ext (congrArg Hom.toFunctor identityHom_source :)
  id₁_target := cat_hom_ext (congrArg Hom.toFunctor identityHom_target :)
  hcomp := forgetHom C.op.compHom
  hcomp_source := cat_hom_ext (congrArg Hom.toFunctor C.op.compHom_source :)
  hcomp_target := cat_hom_ext (congrArg Hom.toFunctor C.op.compHom_target :)
  id₂ := forgetHom C.op.vacuumHom
  id₂_source := cat_hom_ext (congrArg Hom.toFunctor C.op.vacuumHom_source :)
  id₂_target := cat_hom_ext (congrArg Hom.toFunctor C.op.vacuumHom_target :)
  vcomp := ⟨C.op.vertFunctor, PUnit.unit⟩
  vcomp_source := cat_hom_ext (vertical_upper C.op)
  vcomp_target := cat_hom_ext (vertical_lower C.op)
  whiskerR := forgetHom (C.op.whiskerRightHom C.middleSplitting)
  whiskerR_source := cat_hom_ext
    (congrArg Hom.toFunctor (C.op.whiskerRightHom_source C.middleSplitting) :)
  whiskerR_target := cat_hom_ext
    (congrArg Hom.toFunctor (C.op.whiskerRightHom_target C.middleSplitting) :)
  whiskerL := forgetHom (C.op.whiskerLeftHom C.middleSplitting)
  whiskerL_source := cat_hom_ext
    (congrArg Hom.toFunctor (C.op.whiskerLeftHom_source C.middleSplitting) :)
  whiskerL_target := cat_hom_ext
    (congrArg Hom.toFunctor (C.op.whiskerLeftHom_target C.middleSplitting) :)
  leftId := forgetHom C.leftIdHom
  leftId_source := cat_hom_ext (congrArg Hom.toFunctor C.leftIdHom_source :)
  leftId_target := cat_hom_ext (congrArg Hom.toFunctor C.leftIdHom_target :)
  rightId := forgetHom C.rightIdHom
  rightId_source := cat_hom_ext (congrArg Hom.toFunctor C.rightIdHom_source :)
  rightId_target := cat_hom_ext (congrArg Hom.toFunctor C.rightIdHom_target :)

/-- The same with the zero space for every vacuum sector. -/
abbrev zeroVacuumOperations : Dicategory.Operations cat.{1, 0} :=
  { operations C with
    id₂ := ⟨C.op.vacuumFunctor ⋙ zeroSectors, PUnit.unit⟩
    id₂_source := cat_hom_ext C.op.vacuumFunctor_upper
    id₂_target := cat_hom_ext C.op.vacuumFunctor_lower }

/-- The same with the zero space for every upper left identity. -/
abbrev zeroIdentityOperations : Dicategory.Operations cat.{1, 0} :=
  { operations C with
    leftId := ⟨(operations C).leftId.toFunctor ⋙ zeroSectors, PUnit.unit⟩
    leftId_source := cat_hom_ext (congrArg Hom.toFunctor (operations C).leftId_source :)
    leftId_target := cat_hom_ext (congrArg Hom.toFunctor (operations C).leftId_target :) }

/-- The vacuum sectors read as zero sectors are no vertical identity. -/
theorem not_isVacuumFunctor_zero :
    ¬IsVacuumFunctor C.op (C.op.vacuumFunctor ⋙ zeroSectors) := fun h => by
  let D := Defect.identity FiniteNet.trivial
  obtain ⟨-, hX, -⟩ := h.map_eq (𝟙 (⟨_, _, D⟩ : DefectObj))
  have hs : Subsingleton (C.op.vacuum D).sector.space :=
    (congrArg (fun S : SectorObj => Subsingleton S.sector.sector.space) hX).mp
      (inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0))))
  obtain ⟨v, hv⟩ := exists_unit_trivial (C.op.standard D)
  have h2 := (C.op.vacuumIso D).norm_map v
  rw [hs.elim (C.op.vacuumIso D v) 0, norm_zero, hv] at h2
  exact zero_ne_one h2

end FieldTheoryResults.ConformalNets.OperationsExamples

end
