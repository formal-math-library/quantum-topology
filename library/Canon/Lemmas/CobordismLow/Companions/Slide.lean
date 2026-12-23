import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Sliding 1-morphisms along trivialised endomorphisms

An endomorphism of each of two objects that is isomorphic to the identity slides along every
1-morphism between them. These squares are natural, follow changes of the trivialisations, and
paste as the 1-morphisms and the trivialisations compose.

## Main definitions

* `CobordismLow.slideVia e e' f`: the square `f ≫ c' ≅ c ≫ f`.
-/

open CategoryTheory Bicategory

namespace CobordismLow

variable {B : Type*} [Bicategory B] {a b z : B}

/-- The square that slides `f` past endomorphisms isomorphic to the identities. -/
def slideVia {c : a ⟶ a} {c' : b ⟶ b} (e : c ≅ 𝟙 a) (e' : c' ≅ 𝟙 b) (f : a ⟶ b) :
    f ≫ c' ≅ c ≫ f :=
  whiskerLeftIso f e' ≪≫ ρ_ f ≪≫ (λ_ f).symm ≪≫ whiskerRightIso e.symm f

/-- The trivialisation of a composite of two trivialised endomorphisms. -/
def trivialisedComp {c d : a ⟶ a} (e : c ≅ 𝟙 a) (e₁ : d ≅ 𝟙 a) : c ≫ d ≅ 𝟙 a :=
  whiskerRightIso e d ≪≫ λ_ d ≪≫ e₁

/-- The slides are natural in the 1-morphism. -/
theorem slideVia_naturality {c : a ⟶ a} {c' : b ⟶ b} (e : c ≅ 𝟙 a) (e' : c' ≅ 𝟙 b)
    {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ c' ≫ (slideVia e e' g).hom = (slideVia e e' f).hom ≫ c ◁ η := by
  simp only [slideVia, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange]

/-- A slide after a change of both trivialised endomorphisms. -/
theorem slideVia_change {c d : a ⟶ a} {c' d' : b ⟶ b} (μ : c ≅ d) (μ' : c' ≅ d') (e : d ≅ 𝟙 a)
    (e' : d' ≅ 𝟙 b) (f : a ⟶ b) :
    f ◁ μ'.hom ≫ (slideVia e e' f).hom =
      (slideVia (μ ≪≫ e) (μ' ≪≫ e') f).hom ≫ μ.hom ▷ f := by
  simp [slideVia]

/-- Sliding along the identities is the naturality square of an identity. -/
theorem slideVia_refl (f : a ⟶ b) :
    slideVia (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) f = idNat f := by
  ext
  simp [slideVia, idNat]

/-- The slide of an identity. -/
theorem slideVia_id {c : a ⟶ a} (e : c ≅ 𝟙 a) :
    (slideVia e e (𝟙 a)).hom = (λ_ c).hom ≫ (ρ_ c).inv := by
  rw [← cancel_mono (e.hom ▷ 𝟙 a)]
  simp only [slideVia, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [← rightUnitor_inv_naturality, ← leftUnitor_naturality_assoc, unitors_equal, unitors_inv_equal]

/-- The slide of a composite. -/
theorem slideVia_comp {c : a ⟶ a} {c' : b ⟶ b} {c'' : z ⟶ z} (e : c ≅ 𝟙 a) (e' : c' ≅ 𝟙 b)
    (e'' : c'' ≅ 𝟙 z) (f : a ⟶ b) (g : b ⟶ z) :
    (slideVia e e'' (f ≫ g)).hom =
      (α_ f g c'').hom ≫ f ◁ (slideVia e' e'' g).hom ≫ (α_ f c' g).inv ≫
        (slideVia e e' f).hom ▷ g ≫ (α_ c f g).hom := by
  simp [slideVia]

/-- Slides paste along composites of trivialised endomorphisms. -/
theorem slideVia_paste {c d : a ⟶ a} {c' d' : b ⟶ b} (e : c ≅ 𝟙 a) (e₁ : d ≅ 𝟙 a)
    (e' : c' ≅ 𝟙 b) (e₁' : d' ≅ 𝟙 b) (f : a ⟶ b) :
    slideVia (trivialisedComp e e₁) (trivialisedComp e' e₁') f =
      pasteNat (slideVia e e' f) (slideVia e₁ e₁' f) := by
  ext
  simp only [slideVia, trivialisedComp, pasteNat, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ f ◁ e'.hom ▷ d' ⊗≫ (e.inv ▷ (f ≫ d') ≫ c ◁ (f ◁ e₁'.hom)) ⊗≫
          c ◁ e₁.inv ▷ f ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ e'.hom ▷ d' ⊗≫ f ◁ e₁'.hom ⊗≫ (e.inv ▷ 𝟙 a ≫ c ◁ e₁.inv) ▷ f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange e.inv (f ◁ e₁'.hom)]
      bicategory
    _ = _ := by
      rw [← whisker_exchange e.inv e₁.inv]
      bicategory

/-- A pseudofunctor carries slides to slides. -/
theorem map₂_slideVia {C : Type*} [Bicategory C] (F : Pseudofunctor C B) {a b : C} {c : a ⟶ a}
    {c' : b ⟶ b} (e : c ≅ 𝟙 a) (e' : c' ≅ 𝟙 b) (f : a ⟶ b) :
    (F.mapComp f c').inv ≫ F.map₂ (slideVia e e' f).hom ≫ (F.mapComp c f).hom =
      (slideVia (F.map₂Iso e ≪≫ F.mapId a) (F.map₂Iso e' ≪≫ F.mapId b) (F.map f)).hom := by
  have h : F.map₂ (λ_ f).inv ≫ (F.mapComp (𝟙 a) f).hom =
      (λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f := by
    rw [← cancel_epi (F.map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      F.map₂_left_unitor]
    simp
  simp [slideVia, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_right_unitor,
    reassoc_of% h]

end CobordismLow
