import Canon.AlgebraicTopology.Quasicategory.Yoneda
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.AlgebraicTopology.SingularSet

namespace YonedaExtensionWidening

open CategoryTheory Limits

/-- At `A = Type`, `ℰ = Prop`, `Q X = Nonempty X`: the Yoneda extension of `Q` holds at the
presheaf represented by `Bool` (it agrees with `Q Bool = Nonempty Bool`). -/
theorem yonedaExtension_type_nonempty_obj_bool :
    (Presheaf.yonedaExtension.{0}
      ({ obj := fun X => Nonempty X
         map := fun f => homOfLE fun ⟨x⟩ => ⟨f x⟩ } : Type ⥤ Prop)).obj
      (uliftYoneda.{0}.obj Bool) := by
  let Q : Type ⥤ Prop :=
    { obj := fun X => Nonempty X
      map := fun f => homOfLE fun ⟨x⟩ => ⟨f x⟩ }
  have : IsIso (uliftYoneda.{0}.leftKanExtensionUnit Q) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      (uliftYoneda.{0}.leftKanExtension Q) (uliftYoneda.{0}.leftKanExtensionUnit Q)).isIso_hom
  exact ((uliftYoneda.{0}.leftKanExtensionUnit Q).app Bool).le ⟨true⟩

/-- At `A = Type`, `ℰ = Prop`, `Q X = Nonempty X`: the Yoneda extension of `Q` fails at the
presheaf represented by the empty type (it agrees with `Q PEmpty = Nonempty PEmpty`). -/
theorem yonedaExtension_type_nonempty_obj_pempty :
    ¬ (Presheaf.yonedaExtension.{0}
      ({ obj := fun X => Nonempty X
         map := fun f => homOfLE fun ⟨x⟩ => ⟨f x⟩ } : Type ⥤ Prop)).obj
      (uliftYoneda.{0}.obj PEmpty.{1}) := by
  let Q : Type ⥤ Prop :=
    { obj := fun X => Nonempty X
      map := fun f => homOfLE fun ⟨x⟩ => ⟨f x⟩ }
  have : IsIso (uliftYoneda.{0}.leftKanExtensionUnit Q) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      (uliftYoneda.{0}.leftKanExtension Q) (uliftYoneda.{0}.leftKanExtensionUnit Q)).isIso_hom
  intro h
  obtain ⟨x⟩ := (inv ((uliftYoneda.{0}.leftKanExtensionUnit Q).app PEmpty.{1})).le h
  exact x.elim

/-- At `A = Type`, `ℰ = Prop`, `Q X = Nonempty X`: the singular presheaf of the true
proposition, evaluated at `Bool`, is inhabited (it is `hom(Q Bool, True)`, lifted). -/
theorem singular_type_nonempty_obj_true_obj_bool :
    Nonempty (((Presheaf.singular.{0}
      ({ obj := fun X => Nonempty X
         map := fun f => homOfLE fun ⟨x⟩ => ⟨f x⟩ } : Type ⥤ Prop)).obj True).obj
      (Opposite.op (Bool : Type))) :=
  ⟨ULift.up (homOfLE fun _ => trivial)⟩

/-- The source's standing assumption fails at `A = Type`: the objects of `Type` are not small
for the universe `Type` of the presheaf values. -/
theorem type_not_small : ¬ Small.{0} (Type 0) :=
  not_small_type.{0, 0}

/-- The printed case: on the small category `SimplexCategory`, with `Set`-valued presheaves, the
singular functor of the topological simplices is the singular simplicial set functor. -/
theorem singular_simplexCategory_toTop : Presheaf.singular.{0} SimplexCategory.toTop.{0} =
    TopCat.toSSet.{0} :=
  rfl

end YonedaExtensionWidening
