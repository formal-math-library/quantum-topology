/-
The pullback of a diagram in the Burnside category along a functor.
-/
import Canon.Lemmas.Burnside.LaxComp
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pullback of a diagram in the Burnside category along a functor

Let `G : C' ⥤ C` be a functor and `F` a strictly unitary lax 2-functor from `C` to the Burnside
category. The pullback of `F` along `G` is the strictly unitary lax 2-functor on `C'` with the
set `F (G c)` at `c`, the correspondence `F (G f)` on `f`, and the structure 2-morphisms of `F`.

## Main definitions

* `Burnside.pullback G F`: the pullback of `F` along `G`.

## Main results

* `Burnside.pullback_mapComp`: its structure 2-morphisms are those of `F`.
-/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory Bicategory

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']

/-- A functor between categories as a strictly unitary lax functor between the locally
discrete bicategories. -/
def functorToLax (G : C' ⥤ C) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete C') (LocallyDiscrete C) where
  toLaxFunctor := G.toPseudofunctor.toLax
  map_id X := by
    change (G.map (𝟙 X.as)).toLoc = 𝟙 _
    rw [G.map_id]
    rfl
  mapId_eq_eqToHom X := Subsingleton.elim _ _

/-- The pullback of a diagram `F` in the Burnside category along a functor `G`: the strictly
unitary lax 2-functor with the set `F (G c)` at an object `c`, the correspondence `F (G f)` on a
morphism `f`, and the structure 2-morphisms of `F`. -/
def pullback (G : C' ⥤ C) (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete C') FiniteSet.{u} :=
  (functorToLax G).comp F

variable (G : C' ⥤ C) (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u})

/-- A lax functor from a category sends the 2-morphism of an equality of morphisms to the
2-morphism of the equality of their images. -/
theorem map₂_eqToHom {a b : LocallyDiscrete C} {f g : a ⟶ b} (e : f = g) :
    F.map₂ (eqToHom e) = eqToHom (congrArg F.map e) := by
  subst e
  simp

/-- The structure 2-morphisms of the pullback are those of `F`. -/
theorem pullback_mapComp {x y z : C'} (f : x ⟶ y) (g : y ⟶ z) :
    (pullback G F).mapComp f.toLoc g.toLoc =
      compHom F (G.map f) (G.map g) (G.map (f ≫ g)) (G.map_comp f g).symm := by
  have h2 : (functorToLax G).mapComp f.toLoc g.toLoc =
      eqToHom (LocallyDiscrete.eq_of_hom ((functorToLax G).mapComp f.toLoc g.toLoc)) :=
    Subsingleton.elim _ _
  exact (congrArg (fun η => F.mapComp (G.map f).toLoc (G.map g).toLoc ≫ F.map₂ η) h2).trans
    (congrArg (fun η => F.mapComp (G.map f).toLoc (G.map g).toLoc ≫ η) (map₂_eqToHom F _))

end Burnside
