/-
The Sinh class when the unit object has no automorphisms.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Sinh
import Canon.Lemmas.CategoricalGroup.ObstructionClass

/-!
# Categorical groups without automorphisms of the unit

* `CategoryTheory.IsCategoricalGroup.subsingleton_unitAutModule_discrete`: in the discrete
  categorical group of a group the module is trivial.
* `CategoryTheory.IsCategoricalGroup.obstructionClass_eq_zero_of_subsingleton`,
  `sinhClass_eq_zero_of_subsingleton`: with a trivial module all the classes vanish.
* `CategoryTheory.IsCategoricalGroup.sinhClass_discrete`: the Sinh class of a discrete categorical
  group is zero.
-/

noncomputable section

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory

attribute [local instance] commGroupAutUnit groupSkeleton

/-- The unit of a discrete categorical group has one automorphism. -/
theorem subsingleton_unitAutModule_discrete (G : Type u) [Group G]
    [IsCategoricalGroup (Discrete G)] : Subsingleton (unitAutModule (Discrete G)) :=
  show Subsingleton (Additive (Aut (𝟙_ (Discrete G)))) from
    ⟨fun _ _ => Additive.toMul.injective (Iso.ext (Subsingleton.elim _ _))⟩

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

/-- With no automorphisms of the unit, the Sinh class is zero. -/
theorem sinhClass_eq_zero_of_subsingleton [Subsingleton (unitAutModule C)] : sinhClass C = 0 := by
  rw [sinhClass]
  have h : ∀ z : groupCohomology.cocycles (unitAutModule C) 3, z = 0 := fun z =>
    (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (unitAutModule C) 3)).1 inferInstance
      (funext fun g => Subsingleton.elim _ _)
  rw [h (groupCohomology.cocyclesMk _ _), map_zero]

/-- With no automorphisms of the unit, every obstruction class is zero. -/
theorem obstructionClass_eq_zero_of_subsingleton [Subsingleton (unitAutModule C)] {G : Type u}
    [Group G] (c : G →* Skeleton C) : obstructionClass c = 0 := by
  rw [obstructionClass, sinhClass_eq_zero_of_subsingleton, map_zero]

/-- **The Sinh class of a discrete categorical group is zero.** -/
theorem sinhClass_discrete (G : Type u) [Group G] [IsCategoricalGroup (Discrete G)] :
    sinhClass (Discrete G) = 0 :=
  haveI := subsingleton_unitAutModule_discrete G
  sinhClass_eq_zero_of_subsingleton

end CategoryTheory.IsCategoricalGroup

end
