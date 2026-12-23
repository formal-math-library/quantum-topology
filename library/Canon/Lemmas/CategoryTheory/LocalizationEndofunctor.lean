/-
Endofunctors on a localisation, and natural transformations between them.
-/
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Endofunctors on a localisation

An endofunctor of a category that keeps a class `W` of morphisms acts on the maps of a
localisation at `W`, and natural transformations between such endofunctors stay natural there.

## Main definitions

* `CategoryTheory.MorphismProperty.mapLocalization`: the action on maps.
-/

universe v v' u u'

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {H : Type u'} [Category.{v'} H] (W : MorphismProperty C)
  (L : C ⥤ H) [L.IsLocalization W]

/-- The map between the images of `G.obj X` and `G.obj Y` in the localisation at `W` that an
endofunctor `G` keeping `W` makes of a map between the images of `X` and `Y`. -/
noncomputable def mapLocalization (G : C ⥤ C) (hG : W ≤ W.inverseImage G) {X Y : C}
    (φ : L.obj X ⟶ L.obj Y) : L.obj (G.obj X) ⟶ L.obj (G.obj Y) :=
  have h : W.IsInvertedBy (G ⋙ L) := fun _ _ f hf => Localization.inverts L W _ (hG f hf)
  (Localization.fac (G ⋙ L) h L).inv.app X ≫ (Localization.lift (G ⋙ L) h L).map φ ≫
    (Localization.fac (G ⋙ L) h L).hom.app Y

variable {W L}

/-- Natural transformations between endofunctors keeping `W` stay natural in the localisation. -/
theorem mapLocalization_naturality {G G' : C ⥤ C} (hG : W ≤ W.inverseImage G)
    (hG' : W ≤ W.inverseImage G') (α : G ⟶ G') {X Y : C} (φ : L.obj X ⟶ L.obj Y) :
    W.mapLocalization L G hG φ ≫ L.map (α.app Y) =
      L.map (α.app X) ≫ W.mapLocalization L G' hG' φ := by
  have h : W.IsInvertedBy (G ⋙ L) := fun _ _ f hf => Localization.inverts L W _ (hG f hf)
  have h' : W.IsInvertedBy (G' ⋙ L) := fun _ _ f hf => Localization.inverts L W _ (hG' f hf)
  have key := (Localization.liftNatTrans L W (G ⋙ L) (G' ⋙ L)
    (Localization.lift (G ⋙ L) h L) (Localization.lift (G' ⋙ L) h' L)
    (Functor.whiskerRight α L)).naturality φ
  rw [Localization.liftNatTrans_app, Localization.liftNatTrans_app] at key
  have key' := congrArg (fun f => (Localization.fac (G ⋙ L) h L).inv.app X ≫ f ≫
    (Localization.fac (G' ⋙ L) h' L).hom.app Y) key
  simpa [mapLocalization, Localization.fac] using key'

/-- A natural transformation from an endofunctor keeping `W` to the identity stays natural in the
localisation. -/
theorem mapLocalization_comp_map {G : C ⥤ C} (hG : W ≤ W.inverseImage G) (α : G ⟶ 𝟭 C) {X Y : C}
    (φ : L.obj X ⟶ L.obj Y) :
    W.mapLocalization L G hG φ ≫ L.map (α.app Y) = L.map (α.app X) ≫ φ := by
  have h : W.IsInvertedBy (G ⋙ L) := fun _ _ f hf => Localization.inverts L W _ (hG f hf)
  have key := (Localization.liftNatTrans L W (G ⋙ L) L
    (Localization.lift (G ⋙ L) h L) (𝟭 _) (Functor.whiskerRight α L ≫
      (Functor.leftUnitor L).hom)).naturality φ
  rw [Localization.liftNatTrans_app, Localization.liftNatTrans_app] at key
  have key' := congrArg (fun f => (Localization.fac (G ⋙ L) h L).inv.app X ≫ f) key
  simpa [mapLocalization, Localization.fac] using key'

end CategoryTheory.MorphismProperty
