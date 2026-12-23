import Canon.AlgebraicTopology.Quasicategory.Yoneda

namespace LeftKanExtensionWidening

open CategoryTheory

/-- Every functor `Type ⥤ Type 1` has a left Kan extension along `uliftFunctor : Type ⥤ Type 1`:
the colimits of the pointwise formula exist in `Type 1`. -/
theorem uliftFunctor_hasLeftKanExtension (F : Type ⥤ Type 1) :
    (uliftFunctor.{1, 0}).HasLeftKanExtension F :=
  inferInstance

/-- The left Kan extension along `uliftFunctor : Type ⥤ Type 1`, with values in `Type 1`, is left
adjoint to precomposition with `uliftFunctor`. -/
theorem uliftFunctor_lanAdjunction :
    Nonempty ((uliftFunctor.{1, 0}).lan ⊣
      (Functor.whiskeringLeft Type (Type 1) (Type 1)).obj uliftFunctor.{1, 0}) :=
  ⟨uliftFunctor.{1, 0}.lanAdjunction (Type 1)⟩

/-- Along the fully faithful `uliftFunctor : Type ⥤ Type 1` the left Kan extension of
`F : Type ⥤ Type 1` restricts back to `F`: `(Lan F)(ULift X) ≅ F X` for every type `X`. -/
theorem uliftFunctor_lan_obj_obj_iso (F : Type ⥤ Type 1) (X : Type) :
    Nonempty (F.obj X ≅ ((uliftFunctor.{1, 0}).lan.obj F).obj (ULift.{1} X)) := by
  refine ⟨@asIso _ _ _ _ (((uliftFunctor.{1, 0}).lanUnit.app F).app X) ?_⟩
  have hp : (uliftFunctor.{1, 0}).HasPointwiseLeftKanExtension F := fun _ => inferInstance
  exact (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit uliftFunctor.{1, 0} F
    (uliftFunctor.{1, 0}.obj X)).isIso_hom_app

/-- The source's standing assumption fails for the target category `B = Type 1`: its objects are
not small for the universe `Type 1` in which `C = Type 1` has its colimits. -/
theorem type_one_not_small : ¬ Small.{1} (Type 1) :=
  not_small_type.{1, 1}

end LeftKanExtensionWidening
