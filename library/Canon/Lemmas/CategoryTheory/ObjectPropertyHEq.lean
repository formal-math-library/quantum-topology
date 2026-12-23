import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Properties of the values of functors

If a property holds for the value of a functor, it holds for the same functor written in another
way, for instance on a category that is given in another form.  Then only the parts are compared,
and the functor is not unfolded.

## Main results

* `CategoryTheory.ObjectProperty.prop_obj_of_heq`: one functor in two forms.
* `CategoryTheory.ObjectProperty.prop_obj_of_nonempty_iso`: two functors that are isomorphic on a
  full subcategory.
-/

universe w w' v v' u

namespace CategoryTheory.ObjectProperty

/-- A property of the value of a functor, for the same functor written in another way. -/
theorem prop_obj_of_heq {C C' : Type w} {D D' : Type w'} [cC : Category.{v} C]
    [cC' : Category.{v} C'] [cD : Category.{v'} D] [cD' : Category.{v'} D'] {Q : ObjectProperty D}
    {Q' : ObjectProperty D'} {F : C ⥤ D} {F' : C' ⥤ D'} {N : C} {N' : C'} (h : Q (F.obj N))
    (hC : C = C') (hc : cC ≍ cC') (hD : D = D') (hd : cD ≍ cD') (hQ : Q ≍ Q') (hF : F ≍ F')
    (hN : N ≍ N') : Q' (F'.obj N') := by
  subst hC hD hc hd hQ hF hN
  exact h

/-- A property of the values of two functors that are isomorphic on a full subcategory, where the
first functor may be written in another way. -/
theorem prop_obj_of_nonempty_iso {C C' : Type w} {D : Type u} [cC : Category.{v} C]
    [cC' : Category.{v} C'] [Category.{v'} D] {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] {F G : C ⥤ D} (e : Nonempty (P.ι ⋙ F ≅ P.ι ⋙ G)) {N : C}
    (hN : P N) {F' : C' ⥤ D} {N' : C'} (h : Q (F'.obj N')) (hC : C' = C) (hc : cC' ≍ cC)
    (hF : F' ≍ F) (hN' : N' ≍ N) : Q (G.obj N) := by
  subst hC hc hF hN'
  exact e.elim fun e => Q.prop_of_iso (e.app ⟨N', hN⟩) h

end CategoryTheory.ObjectProperty
