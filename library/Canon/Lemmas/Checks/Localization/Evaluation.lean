import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Yoneda

/-!
# Universal evaluations on localisations

Let a functor `T` between two categories induce a functor `T'` between their localisations.  A
bijection from the morphisms `a ⟶ x` of the first localisation to the morphisms `T a ⟶ y` of the
second, natural in the morphisms of the category itself, is natural in all morphisms of the
localisation, so it is composition with one morphism `T x ⟶ y`.

## Main results

* `Checks.LocalizedHom.exists_bijective_comp`
-/

universe v w

open CategoryTheory Opposite

namespace Checks.LocalizedHom

variable {C₁ C₂ H₁ H₂ : Type*} [Category* C₁] [Category* C₂] [Category.{v} H₁] [Category.{v} H₂]

/-- A map between the values of two presheaves on a localisation that is natural in the morphisms of
the category is natural in those of the localisation. -/
theorem app_map_eq {C H : Type*} [Category* C] [Category* H] (L : C ⥤ H) (W : MorphismProperty C)
    [L.IsLocalization W] {F G : Hᵒᵖ ⥤ Type w}
    (φ : ∀ a, F.obj (op (L.obj a)) → G.obj (op (L.obj a)))
    (hφ : ∀ {a a' : C} (f : a ⟶ a') (x : F.obj (op (L.obj a'))),
      φ a (F.map (L.map f).op x) = G.map (L.map f).op (φ a' x)) {a a' : C}
    (m : L.obj a ⟶ L.obj a') (x : F.obj (op (L.obj a'))) :
    φ a (F.map m.op x) = G.map m.op (φ a' x) := by
  let τ : L.op ⋙ F ⟶ L.op ⋙ G :=
    { app := fun a => ↾φ a.unop
      naturality := fun a a' f => by
        ext x
        exact hφ f.unop x }
  let τ' : F ⟶ G := (Localization.fullyFaithfulWhiskeringLeft L.op W.op (Type w)).preimage τ
  have h (a : C) (x : F.obj (op (L.obj a))) : τ'.app (op (L.obj a)) x = φ a x :=
    congrArg (fun t => t.app (op a) x)
      ((Localization.fullyFaithfulWhiskeringLeft L.op W.op (Type w)).map_preimage τ)
  rw [← h, ← h]
  exact NatTrans.naturality_apply τ' m.op x

/-- A map of morphism sets that is natural in the morphisms of a category is natural in those of its
localisation. -/
theorem comp_eq_map_comp (L₁ : C₁ ⥤ H₁) (W : MorphismProperty C₁) [L₁.IsLocalization W]
    {L₂ : C₂ ⥤ H₂} {T : C₁ ⥤ C₂} {T' : H₁ ⥤ H₂} (i : L₁ ⋙ T' ≅ T ⋙ L₂) {x : C₁} {y : H₂}
    (φ : ∀ a, (L₁.obj a ⟶ L₁.obj x) → (L₂.obj (T.obj a) ⟶ y))
    (hφ : ∀ {a a' : C₁} (f : a ⟶ a') (m : L₁.obj a' ⟶ L₁.obj x),
      φ a (L₁.map f ≫ m) = L₂.map (T.map f) ≫ φ a' m) {a : C₁} (m : L₁.obj a ⟶ L₁.obj x) :
    i.hom.app a ≫ φ a m = T'.map m ≫ i.hom.app x ≫ φ x (𝟙 _) :=
  (congrArg (i.hom.app a ≫ φ a ·) (Category.comp_id m).symm).trans
    (app_map_eq L₁ W (F := yoneda.obj (L₁.obj x)) (G := T'.op ⋙ yoneda.obj y)
      (fun a m => i.hom.app a ≫ φ a m)
      (fun f m => (congrArg (i.hom.app _ ≫ ·) (hφ f m)).trans (i.hom.naturality_assoc f _).symm)
      m (𝟙 _))

/-- **Universal evaluation**: bijections natural in the morphisms of a category are composition with
one morphism. -/
theorem exists_bijective_comp (L₁ : C₁ ⥤ H₁) (W : MorphismProperty C₁) [L₁.IsLocalization W]
    {L₂ : C₂ ⥤ H₂} {T : C₁ ⥤ C₂} {T' : H₁ ⥤ H₂} (i : L₁ ⋙ T' ≅ T ⋙ L₂) {x : C₁} {y : H₂}
    (φ : ∀ a, (L₁.obj a ⟶ L₁.obj x) ≃ (L₂.obj (T.obj a) ⟶ y))
    (hφ : ∀ {a a' : C₁} (f : a ⟶ a') (m : L₁.obj a' ⟶ L₁.obj x),
      φ a (L₁.map f ≫ m) = L₂.map (T.map f) ≫ φ a' m) :
    ∃ ev : T'.obj (L₁.obj x) ⟶ y,
      ∀ a, Function.Bijective fun m : L₁.obj a ⟶ L₁.obj x => T'.map m ≫ ev := by
  refine ⟨i.hom.app x ≫ φ x (𝟙 _), fun a => ?_⟩
  refine (congrArg Function.Bijective (funext fun m =>
    comp_eq_map_comp L₁ W i (fun a => φ a) hφ m)).mp ?_
  exact (i.app a).homFromEquiv.symm.bijective.comp (φ a).bijective

end Checks.LocalizedHom
