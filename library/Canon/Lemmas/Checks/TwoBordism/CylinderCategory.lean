/-
The bordisms between two closed manifolds form a category in which the cylinders are the
identities.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of bordisms between two closed manifolds

The classes of bordisms between the bordisms from `M` to `N` are the morphisms of a category:
its composition is the vertical composition, by gluing, and the identity of `S` is the class of
the cylinder over `S`.  So the cylinder `BordismB.TwoBordism.cylinder S` is the identity that the
source asks for, and no other class is one.

## Main results

* `Checks.exists_category_id_eq_mk_cylinder`: the category.
* `Checks.eq_mk_cylinder_of_isVComp`: a class that is a unit for gluing on one side is the class
  of the cylinder.
-/

namespace Checks

open BordismB BordismB.TwoBordism CategoryTheory

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The bordisms from `M` to `N` and the classes of bordisms between them form a category.  The
composite of two classes is the one and only class of a vertical gluing of them, and the identity
of `S` is the class of the cylinder over `S`. -/
theorem exists_category_id_eq_mk_cylinder (M N : ClosedOrientedManifold m) :
    ∃ (_ : Category.{1} (BordismB M N)) (e : ∀ S T : BordismB M N, (S ⟶ T) ≃ Class S T),
      (∀ S, e S S (𝟙 S) = Class.mk (cylinder S)) ∧
        ∀ {S T U : BordismB M N} (f : S ⟶ T) (g : T ⟶ U) (c : Class S U),
          Class.IsVComp (e S T f) (e T U g) c ↔ c = e S U (f ≫ g) := by
  let C : Category.{1} (BordismB M N) :=
    { Hom := Class
      id := fun S => Class.mk (cylinder S)
      comp := Class.vcomp
      id_comp := Class.id_vcomp
      comp_id := Class.vcomp_id
      assoc := Class.vcomp_assoc }
  refine ⟨C, fun S T => Equiv.refl (Class S T), fun _ => rfl,
    fun {S T U} f g c => ⟨fun h => ?_, ?_⟩⟩
  · exact Class.IsVComp.eq_vcomp h
  · rintro rfl
    exact Class.isVComp_vcomp (S := S) (T := T) (U := U) f g

/-- A class of bordisms from `S` to `S` which, glued to every class that starts at `S`, gives it
back is the class of the cylinder. -/
theorem eq_mk_cylinder_of_isVComp {S : BordismB M N} {a : Class S S}
    (h : ∀ (T : BordismB M N) (b : Class S T), Class.IsVComp a b b) :
    a = Class.mk (cylinder S) :=
  (Class.isVComp_id a).1.unique (h S (Class.mk (cylinder S)))

end Checks
