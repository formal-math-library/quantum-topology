/-
Isomorphisms of diagrams in the Burnside category.
-/
import Canon.Lemmas.Burnside.LaxComp

/-!
# Isomorphisms of diagrams in the Burnside category

Let `F` and `F'` be strictly unitary lax 2-functors from a category `C` to the Burnside
category. An isomorphism from `F` to `F'` consists of a bijection `F x ≃ F' x` for every object
and a bijection `F f ≃ F' f` for every morphism, which commute with the source and target maps
of the correspondences and with the structure 2-morphisms of `F` and `F'`. This is a natural
isomorphism of 2-functors whose components are bijections of finite sets.

## Main definitions

* `Burnside.LaxIso F F'`: the isomorphisms from `F` to `F'`.

## Main results

* `Burnside.LaxIso.map_compHom`: an isomorphism commutes with the structure 2-morphisms for
  composites that are given up to equality.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- An isomorphism between two strictly unitary lax 2-functors `F` and `F'` from a category to
the Burnside category: bijections `F x ≃ F' x` of the sets of the objects and bijections
`F f ≃ F' f` of the correspondences of the morphisms, which commute with the source maps, with
the target maps and with the structure 2-morphisms `F g ∘ F f ⟶ F (g ∘ f)`. -/
structure LaxIso (F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) where
  /-- The bijection of the sets of an object. -/
  obj : ∀ c : C, (F.obj ⟨c⟩).carrier ≃ (F'.obj ⟨c⟩).carrier
  /-- The bijection of the correspondences of a morphism. -/
  map : ∀ {x y : C} (f : x ⟶ y), (F.map f.toLoc).carrier ≃ (F'.map f.toLoc).carrier
  /-- The bijections commute with the source maps. -/
  source_map : ∀ {x y : C} (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
    (F'.map f.toLoc).source (map f a) = obj x ((F.map f.toLoc).source a)
  /-- The bijections commute with the target maps. -/
  target_map : ∀ {x y : C} (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
    (F'.map f.toLoc).target (map f a) = obj y ((F.map f.toLoc).target a)
  /-- The bijections commute with the structure 2-morphisms: the element of `F (g ∘ f)` of a
  pair `(b, a)` goes to the element of `F' (g ∘ f)` of the pair of the images of `b` and
  `a`. -/
  map_comp : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier),
    map (f ≫ g) ((compHom F f g (f ≫ g) rfl).toEquiv p) =
      (compHom F' f g (f ≫ g) rfl).toEquiv
        ⟨(map g p.1.1, map f p.1.2), by rw [target_map, source_map, p.2]⟩

namespace LaxIso

variable {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}

/-- The bijection of the composable pairs `F g ∘ F f ≃ F' g ∘ F' f` of an isomorphism. -/
def mapPair (Ψ : LaxIso F F') {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (F.map f.toLoc ≫ F.map g.toLoc).carrier ≃ (F'.map f.toLoc ≫ F'.map g.toLoc).carrier where
  toFun p := ⟨(Ψ.map g p.1.1, Ψ.map f p.1.2), by rw [Ψ.target_map, Ψ.source_map, p.2]⟩
  invFun p := ⟨((Ψ.map g).symm p.1.1, (Ψ.map f).symm p.1.2), by
    apply (Ψ.obj y).injective
    rw [← Ψ.target_map, ← Ψ.source_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact p.2⟩
  left_inv p := Subtype.ext (Prod.ext ((Ψ.map g).symm_apply_apply _)
    ((Ψ.map f).symm_apply_apply _))
  right_inv p := Subtype.ext (Prod.ext ((Ψ.map g).apply_symm_apply _)
    ((Ψ.map f).apply_symm_apply _))

/-- An isomorphism commutes with the structure 2-morphisms, for composites that are given up
to equality. -/
theorem map_compHom (Ψ : LaxIso F F') {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z)
    (h : f ≫ g = fg) (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier) :
    Ψ.map fg ((compHom F f g fg h).toEquiv p) =
      (compHom F' f g fg h).toEquiv (Ψ.mapPair f g p) := by
  subst h
  exact Ψ.map_comp f g p

end LaxIso

end Burnside
