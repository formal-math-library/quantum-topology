import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.NatIso

/-!
# Bijectivity on maps out of an object from two corepresenting classes

Let `F ⋙ G ≅ T` and let a class `η : J ⟶ G.obj (F.obj S)` corepresent `G` on maps out of
`F.obj S` and a class `u : J ⟶ T.obj S` corepresent `T` on maps out of `S`.  The class that `η`
gives for `T` differs from `u` by an endomorphism of `S`, which is split after `F`, hence has an
inverse on one side, hence is invertible if endomorphisms of `S` with a one-sided inverse are.
So `F` is bijective on maps out of `S`.

## Main results

* `CategoryTheory.bijective_map_of_corepresented`.
* `CategoryTheory.bijective_comp_map_of_iso`: a corepresenting class stays one after a fully
  faithful functor and along isomorphisms.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {N : Type u₃}
  [Category.{v₃} N] (F : C ⥤ D) (G : D ⥤ N) {T : C ⥤ N} (θ : F ⋙ G ≅ T) {S : C} {J : N}
  (η : J ⟶ G.obj (F.obj S)) (hη : ∀ b, Function.Bijective fun f : F.obj S ⟶ b => η ≫ G.map f)
  (u : J ⟶ T.obj S) (hu : ∀ Y, Function.Bijective fun g : S ⟶ Y => u ≫ T.map g)

include θ hη hu

/-- **A functor between corepresented functors is bijective on maps out of the corepresenting
object** when its endomorphisms with a one-sided inverse are invertible. -/
theorem bijective_map_of_corepresented (hS : ∀ a b : S ⟶ S, a ≫ b = 𝟙 S → b ≫ a = 𝟙 S) (Y : C) :
    Function.Bijective (F.map : (S ⟶ Y) → _) := by
  have hθ : ∀ {Z : C} (g : S ⟶ Z), θ.inv.app S ≫ G.map (F.map g) ≫ θ.hom.app Z = T.map g := by
    intro Z g
    have h : G.map (F.map g) ≫ θ.hom.app Z = θ.hom.app S ≫ T.map g := θ.hom.naturality g
    rw [h, Iso.inv_hom_id_app_assoc]
  obtain ⟨w, hw⟩ := (hu S).2 (η ≫ θ.hom.app S)
  obtain ⟨h, hh⟩ := (hη (F.obj S)).2 (u ≫ θ.inv.app S)
  dsimp only at hw hh
  have hw' : u ≫ θ.inv.app S ≫ G.map (F.map w) = η := by
    rw [← cancel_mono (θ.hom.app S), Category.assoc, Category.assoc, hθ, hw]
  have hsplit : h ≫ F.map w = 𝟙 (F.obj S) := (hη _).1 <| by
    dsimp only
    rw [G.map_comp, ← Category.assoc, hh, Category.assoc, hw', G.map_id, Category.comp_id]
  obtain ⟨x, hx⟩ := (hu S).2 (u ≫ θ.inv.app S ≫ G.map h ≫ θ.hom.app S)
  dsimp only at hx
  have hxw : x ≫ w = 𝟙 S := (hu S).1 <| by
    dsimp only
    rw [T.map_comp, ← Category.assoc, hx, ← hθ w, T.map_id, Category.comp_id]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← G.map_comp_assoc, hsplit, G.map_id, Category.id_comp]
    erw [Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hwx : w ≫ x = 𝟙 S := hS x w hxw
  have hbij : Function.Bijective fun g : S ⟶ Y => η ≫ G.map (F.map g) ≫ θ.hom.app Y := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((hu Y).comp (Iso.homCongr ⟨w, x, hwx, hxw⟩ (Iso.refl Y)).symm.bijective)
    change u ≫ T.map ((Iso.homCongr ⟨w, x, hwx, hxw⟩ (Iso.refl Y)).symm g) = _
    rw [show (Iso.homCongr ⟨w, x, hwx, hxw⟩ (Iso.refl Y)).symm g = w ≫ g by simp, T.map_comp,
      ← Category.assoc, hw, Category.assoc]
    exact congrArg (η ≫ ·) (θ.hom.naturality g).symm
  refine (Function.Bijective.of_comp_iff' ((Iso.homCongr (Iso.refl J) (θ.app Y)).bijective.comp
    (hη (F.obj Y))) _).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp hbij
  simp

omit hη hu θ in
/-- A class that corepresents a functor gives one for its composite with a fully faithful functor,
also when the objects are replaced by isomorphic ones. -/
theorem bijective_comp_map_of_iso (H : N ⥤ C) [H.Full] [H.Faithful] {V W : D}
    (ν : J ⟶ G.obj V) (hν : ∀ b, Function.Bijective fun f : V ⟶ b => ν ≫ G.map f) (c : W ≅ V)
    (ι : H.obj J ≅ S) (b : D) :
    Function.Bijective fun f : W ⟶ b => (ι.inv ≫ H.map (ν ≫ G.map c.inv)) ≫ (G ⋙ H).map f := by
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((((Iso.homCongr ι (Iso.refl (H.obj (G.obj b)))).bijective.comp
      ⟨H.map_injective, H.map_surjective⟩).comp (hν b)).comp
        (Iso.homCongr c (Iso.refl b)).bijective)
  simp

end CategoryTheory
