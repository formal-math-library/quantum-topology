/-
Pseudofunctors lift along those that are bijective on 2-morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Lifts of pseudofunctors

Let `G` be a pseudofunctor that is bijective on 2-morphisms.  If the values of a pseudofunctor `F`
on objects, 1-morphisms and 2-morphisms are the images under `G` of given values, then these are the
values of a pseudofunctor.

## Main results

* `CategoryTheory.Pseudofunctor.exists_toPrelaxFunctorStruct_eq`: the lift.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The structure isomorphisms lift, and with them the laws. -/
private theorem exists_of_isos (G : C ⥤ᵖ D)
    (hG : ∀ {a b : C} {f g : a ⟶ b}, Function.Bijective (G.map₂ : (f ⟶ g) → _))
    (L : PrelaxFunctorStruct B C) (ι : ∀ a : B, G.map (L.map (𝟙 a)) ≅ 𝟙 (G.obj (L.obj a)))
    (κ : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      G.map (L.map (f ≫ g)) ≅ G.map (L.map f) ≫ G.map (L.map g))
    (hid : ∀ {a b : B} (f : a ⟶ b), G.map₂ (L.map₂ (𝟙 f)) = 𝟙 (G.map (L.map f)))
    (hcomp : ∀ {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
      G.map₂ (L.map₂ (η ≫ θ)) = G.map₂ (L.map₂ η) ≫ G.map₂ (L.map₂ θ))
    (hleft : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h), G.map₂ (L.map₂ (f ◁ η)) =
      (κ f g).hom ≫ G.map (L.map f) ◁ G.map₂ (L.map₂ η) ≫ (κ f h).inv)
    (hright : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c), G.map₂ (L.map₂ (η ▷ h)) =
      (κ f h).hom ≫ G.map₂ (L.map₂ η) ▷ G.map (L.map h) ≫ (κ g h).inv)
    (hα : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), G.map₂ (L.map₂ (α_ f g h).hom) =
      (κ (f ≫ g) h).hom ≫ (κ f g).hom ▷ G.map (L.map h) ≫
        (α_ (G.map (L.map f)) (G.map (L.map g)) (G.map (L.map h))).hom ≫
          G.map (L.map f) ◁ (κ g h).inv ≫ (κ f (g ≫ h)).inv)
    (hl : ∀ {a b : B} (f : a ⟶ b), G.map₂ (L.map₂ (λ_ f).hom) =
      (κ (𝟙 a) f).hom ≫ (ι a).hom ▷ G.map (L.map f) ≫ (λ_ (G.map (L.map f))).hom)
    (hr : ∀ {a b : B} (f : a ⟶ b), G.map₂ (L.map₂ (ρ_ f).hom) =
      (κ f (𝟙 b)).hom ≫ G.map (L.map f) ◁ (ι b).hom ≫ (ρ_ (G.map (L.map f))).hom) :
    ∃ F : B ⥤ᵖ C, F.toPrelaxFunctorStruct = L := by
  have hlift : ∀ {a b : C} {f g : a ⟶ b} (i : G.map f ≅ G.map g), ∃ j : f ≅ g,
      G.map₂ j.hom = i.hom ∧ G.map₂ j.inv = i.inv := fun {a b f g} i => by
    obtain ⟨u, hu⟩ := hG.2 i.hom
    obtain ⟨v, hv⟩ := hG.2 i.inv
    exact ⟨⟨u, v, hG.1 (by simp [hu, hv]), hG.1 (by simp [hu, hv])⟩, hu, hv⟩
  choose ι' hι hι' using fun a : B => hlift (ι a ≪≫ (G.mapId (L.obj a)).symm)
  choose κ' hκ hκ' using fun {a b c : B} (f : a ⟶ b) (g : b ⟶ c) =>
    hlift (κ f g ≪≫ (G.mapComp (L.map f) (L.map g)).symm)
  exact ⟨{
    toPrelaxFunctorStruct := L
    map₂_id := fun f => hG.1 ((hid f).trans (G.map₂_id _).symm)
    map₂_comp := fun η θ => hG.1 ((hcomp η θ).trans (G.map₂_comp _ _).symm)
    mapId := ι'
    mapComp := κ'
    map₂_whisker_left := fun f _ _ η => hG.1 (by simp [hleft, hκ, hκ'])
    map₂_whisker_right := fun η f => hG.1 (by simp [hright, hκ, hκ'])
    map₂_associator := fun f g h => hG.1 (by simp [hα, hκ, hκ'])
    map₂_left_unitor := fun f => hG.1 (by simp [hl, hκ, hι])
    map₂_right_unitor := fun f => hG.1 (by simp [hr, hκ, hι]) }, rfl⟩

/-- **A pseudofunctor lifts along a pseudofunctor that is bijective on 2-morphisms** as soon as its
values lift. -/
theorem exists_toPrelaxFunctorStruct_eq (G : C ⥤ᵖ D)
    (hG : ∀ {a b : C} {f g : a ⟶ b}, Function.Bijective (G.map₂ : (f ⟶ g) → _))
    (L : PrelaxFunctorStruct B C) (F : B ⥤ᵖ D)
    (hF : F.toPrelaxFunctorStruct = L.comp G.toPrelaxFunctorStruct) :
    ∃ F' : B ⥤ᵖ C, F'.toPrelaxFunctorStruct = L := by
  obtain ⟨⟨S, hid, hcomp⟩, ι, κ, hleft, hright, hα, hl, hr⟩ := F
  obtain rfl : S = _ := hF
  exact exists_of_isos G hG L ι κ hid hcomp hleft hright hα hl hr

end CategoryTheory.Pseudofunctor
