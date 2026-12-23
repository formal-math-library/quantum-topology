/-
Large groups and arbitrary non-cyclic free groups.
-/
import Canon.GroupTheory.LargeGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Large groups by non-cyclic free groups

A group is large exactly when a subgroup of finite index maps onto some free group that is not
cyclic, whatever the rank of that free group is.

## Main statements

* `Checks.LargeGroup.exists_surjective_of_not_isCyclic`: a free group that is not cyclic maps onto
  the free group on two generators.
* `Checks.LargeGroup.isLarge_iff_exists_isFreeGroup`: the characterisation of large groups by
  non-cyclic free groups.
-/

namespace Checks.LargeGroup

universe u v

/-- The free group on two generators is not cyclic. -/
theorem not_isCyclic_freeGroup_two : ¬ IsCyclic (FreeGroup (Fin 2)) := by
  intro h
  have hc := IsCyclic.isMulCommutative.is_comm.comm (FreeGroup.of (0 : Fin 2)) (.of 1)
  have := congrArg (FreeGroup.lift fun i : Fin 2 =>
    if i = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2) hc
  simp only [map_mul, FreeGroup.lift_apply_of] at this
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) this) (by decide)

/-- A free group that is not cyclic has an epimorphism onto the free group on two generators. -/
theorem exists_surjective_of_not_isCyclic (F : Type v) [Group F] [IsFreeGroup F]
    (hF : ¬ IsCyclic F) : ∃ f : F →* FreeGroup (Fin 2), Function.Surjective f := by
  classical
  have hX : Nontrivial (IsFreeGroup.Generators F) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine hF ((IsFreeGroup.toFreeGroup F).isCyclic.2 ?_)
    cases isEmpty_or_nonempty (IsFreeGroup.Generators F) with
    | inl _ => infer_instance
    | inr hn =>
      have := uniqueOfSubsingleton hn.some
      infer_instance
  obtain ⟨a, b, hab⟩ := hX
  refine ⟨(FreeGroup.map fun x => if x = a then (0 : Fin 2) else 1).comp
    (IsFreeGroup.toFreeGroup F).toMonoidHom, ?_⟩
  rw [MonoidHom.coe_comp]
  refine (FreeGroup.map_surjective fun i => ?_).comp (IsFreeGroup.toFreeGroup F).surjective
  fin_cases i
  · exact ⟨a, if_pos rfl⟩
  · exact ⟨b, if_neg hab.symm⟩

/-- A group is large if and only if it has a subgroup of finite index with an epimorphism onto a
free group that is not cyclic. -/
theorem isLarge_iff_exists_isFreeGroup {G : Type u} [Group G] :
    Group.IsLarge G ↔ ∃ (H : Subgroup G) (F : Type v) (_ : Group F) (f : H →* F),
      H.FiniteIndex ∧ IsFreeGroup F ∧ ¬ IsCyclic F ∧ Function.Surjective f := by
  constructor
  · rintro ⟨H, f, hH, hf⟩
    let e : FreeGroup (Fin 2) ≃* FreeGroup (ULift.{v} (Fin 2)) :=
      FreeGroup.freeGroupCongr Equiv.ulift.symm
    exact ⟨H, FreeGroup (ULift.{v} (Fin 2)), inferInstance, e.toMonoidHom.comp f, hH,
      inferInstance, fun h => not_isCyclic_freeGroup_two (e.isCyclic.2 h), e.surjective.comp hf⟩
  · rintro ⟨H, F, _, f, hH, _, hF, hf⟩
    obtain ⟨g, hg⟩ := exists_surjective_of_not_isCyclic F hF
    exact ⟨H, g.comp f, hH, hg.comp hf⟩

end Checks.LargeGroup
