import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Yoneda

/-!
# Functors corepresented on a localization

A functor to types that inverts the maps of a localization sees only the localized maps
(`map_eq_of_map_eq`).  If its elements give maps of the localization out of one object, naturally,
and some element gives the identity, then every map out of this object comes from an element
(`surjective_of_natural`).
-/

open Opposite

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Localization

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D}
  {W : MorphismProperty C} [L.IsLocalization W]

/-- A functor that inverts the maps of a localization agrees on maps that agree there. -/
theorem map_eq_of_map_eq {E : Type*} [Category* E] {F : C ⥤ E} (hF : W.IsInvertedBy F) {X Y : C}
    {f g : X ⟶ Y} (h : L.map f = L.map g) : F.map f = F.map g := by
  rw [← cancel_epi ((fac F hF L).hom.app X), ← (fac F hF L).hom.naturality,
    ← (fac F hF L).hom.naturality, Functor.comp_map, Functor.comp_map, h]

/-- If the elements of a functor give maps of the localization out of an object, naturally, and one
of them gives the identity, then all these maps come from elements. -/
theorem surjective_of_natural {F : C ⥤ Type w} (hF : W.IsInvertedBy F) {O : C}
    {τ : ∀ X, F.obj X → (L.obj O ⟶ L.obj X)}
    (hτ : ∀ {X Y} (f : X ⟶ Y) (c : F.obj X), τ Y (F.map f c) = τ X c ≫ L.map f) {e : F.obj O}
    (he : τ O e = 𝟙 _) (X : C) : Function.Surjective (τ X) := fun φ => by
  let F₁ : C ⥤ Type max w v₂ := F ⋙ uliftFunctor.{v₂}
  let F₂ : D ⥤ Type max w v₂ := coyoneda.obj (op (L.obj O)) ⋙ uliftFunctor.{w}
  have hF₁ : W.IsInvertedBy F₁ := fun _ _ f hf => by
    have := hF f hf
    exact inferInstanceAs (IsIso (uliftFunctor.map (F.map f)))
  let F' := lift F₁ hF₁ L
  let T : F₁ ⟶ L ⋙ F₂ :=
    { app := fun X => ↾fun c => ⟨τ X c.down⟩
      naturality := fun X Y f => by
        ext c
        exact congrArg ULift.up (hτ f c.down) }
  let T' : F' ⟶ F₂ := liftNatTrans L W F₁ (L ⋙ F₂) F' F₂ T
  have hT : ∀ Y (c : F'.obj (L.obj Y)),
      T'.app (L.obj Y) c = ⟨τ Y ((fac F₁ hF₁ L).hom.app Y c).down⟩ := fun Y c => by
    rw [liftNatTrans_app]
    rfl
  let c := (fac F₁ hF₁ L).inv.app O ⟨e⟩
  have h := T'.naturality_apply φ c
  rw [hT, hT, show (fac F₁ hF₁ L).hom.app O c = ⟨e⟩ from
    (fac F₁ hF₁ L).inv_hom_id_app_apply O ⟨e⟩, he] at h
  exact ⟨_, (congrArg ULift.down h).trans (Category.id_comp φ)⟩

end CategoryTheory.Localization
