/-
The theory on extended surfaces to which a theory with coloured ribbon graphs restricts.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.PlainCobordism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Restriction of a graph theory to surfaces without marked points

* `FurtherTheory.IsRestriction obj map μ u Z`: the theory `Z` on extended surfaces and extended
  bordisms is what the symmetric monoidal functor `obj`, `map`, `μ`, `u` on decorated surfaces and
  cobordisms gives on the surfaces without marked points and the cobordisms without ribbons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The theory `Z` on extended surfaces is the **restriction** of the theory with coloured ribbon
graphs `obj`, `map`, `μ`, `u`, a symmetric monoidal functor on decorated surfaces and decorated
cobordisms, to the surfaces without marked points and the cobordisms without ribbons.

See more: standard textbooks
Convention: a relation on representatives; for a symmetric monoidal functor the cobordism without ribbons may be any such, and the identity cylinder any identity cylinder. -/
structure IsRestriction (obj : DecoratedSurface C → ModuleCat.{0} ℂ)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty)
    (Z : ExtendedTQFTB fun S => obj (DecoratedSurface.ofExtended S)) : Prop where
  /-- The theory with ribbon graphs is a symmetric monoidal functor. -/
  isGraphFunctor : IsGraphFunctor obj map μ u
  /-- The map of an extended bordism is that of the same bordism, with the same weight, as a
  decorated cobordism without ribbons. -/
  map_eq : ∀ {S S' : ExtendedSurface} (X : ExtendedBordismB S S'),
    Z.map X = (map (DecoratedCobordism.plain (S := .ofExtended S) (S' := .ofExtended S') rfl rfl
      X.toBordismB X.weight)).hom
  /-- The isomorphism of the empty surface is the same. -/
  unit_eq : Z.unit.symm.toLinearMap = u.hom.hom
  /-- The isomorphism of a disjoint union is the same, followed by the map of the identity cylinder,
  which only reads the union of two empty sets of marked points as empty. -/
  tensor_eq : ∀ S S' : ExtendedSurface,
    (Z.tensor S S').toLinearMap = ((μ (.ofExtended S) (.ofExtended S')).hom ≫
      map (DecoratedCobordism.plain (S := (DecoratedSurface.ofExtended S).sum (.ofExtended S'))
        (S' := .ofExtended (S.sum S'))
        (Set.union_empty_iff.2 ⟨Set.image_empty _, Set.image_empty _⟩) rfl
        (BordismB.cylinder (S.sum S').surface) 0)).hom

end FurtherTheory

end
