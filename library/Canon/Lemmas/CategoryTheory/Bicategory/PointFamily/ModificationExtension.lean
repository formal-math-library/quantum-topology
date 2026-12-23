/-
Invertible modifications from a 2-isomorphism at a generator.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Extension of invertible modifications from a generator

The endomorphisms of `R` that commute with a 2-morphism of components at `R` are closed under
composition and isomorphism, and a 2-isomorphism commuting with all of them extends to a natural
family of 2-isomorphisms.

## Main definitions and results

* `CategoryTheory.Bicategory.PointRetraction.prod`: retractions in a product.
* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_comp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_iso`.
* `CategoryTheory.Pseudofunctor.StrongTrans.exists_isoFamily_of_point`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.PointRetraction

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {R X : M} {R' Y : N}

/-- A retraction in each factor gives one in the product. -/
def prod (r : PointRetraction R X) (r' : PointRetraction R' Y) :
    PointRetraction (R, R') (X, Y) where
  point := r.point ×ₘ r'.point
  back := r.back ×ₘ r'.back
  sec := r.sec ×ₘ r'.sec
  ret := r.ret ×ₘ r'.ret
  sec_ret := Prod.ext r.sec_ret r'.sec_ret

end CategoryTheory.Bicategory.PointRetraction

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {R : M} {θ θ' : F ⟶ F'}

/-- The 1-morphisms commuting with a 2-morphism of components are closed under composition. -/
theorem commutes_comp {a b c : M} (f : a ⟶ b) (g : b ⟶ c) {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b} {C : θ.app c ⟶ θ'.app c}
    (hf : F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f)
    (hg : F.map g ◁ C ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ B ▷ F'.map g) :
    F.map (f ≫ g) ◁ C ≫ (θ'.naturality (f ≫ g)).hom =
      (θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g) := by
  rw [← cancel_mono (θ'.app a ◁ (F'.mapComp f g).hom)]
  simp only [Category.assoc, θ'.naturality_comp, ← whisker_exchange, θ.naturality_comp_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, hg, Bicategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hf, comp_whiskerRight,
    Category.assoc, associator_naturality_left]

/-- The 1-morphisms commuting with a 2-morphism of components are closed under isomorphism. -/
theorem commutes_of_iso {a b : M} {f g : a ⟶ b} (e : f ≅ g) {A : θ.app a ⟶ θ'.app a}
    {B : θ.app b ⟶ θ'.app b}
    (hf : F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f) :
    F.map g ◁ B ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ A ▷ F'.map g := by
  rw [← cancel_epi (F.map₂ e.hom ▷ θ.app b)]
  simp only [θ.naturality_naturality_assoc, whisker_exchange]
  rw [← whisker_exchange_assoc, θ'.naturality_naturality, reassoc_of% hf]

/-- **A 2-isomorphism at a generator that commutes with its endomorphisms extends to a natural
family of 2-isomorphisms.** -/
theorem exists_isoFamily_of_point (r : ∀ X, PointRetraction R X) (Γ : θ.app R ≅ θ'.app R)
    (hΓ : ∀ c : R ⟶ R,
      F.map c ◁ Γ.hom ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ Γ.hom ▷ F'.map c) :
    ∃ e : ∀ X, θ.app X ≅ θ'.app X, ∀ {X Y : M} (f : X ⟶ Y),
      F.map f ◁ (e Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (e X).hom ▷ F'.map f := by
  have hΓ' (c : R ⟶ R) :
      F.map c ◁ Γ.inv ≫ (θ.naturality c).hom = (θ'.naturality c).hom ≫ Γ.inv ▷ F'.map c := by
    rw [← cancel_mono (Γ.hom ▷ F'.map c)]
    simp only [Category.assoc, ← hΓ, inv_hom_whiskerRight, Category.comp_id,
      whiskerLeft_inv_hom_assoc]
  let m := modificationOfPoint r Γ.hom hΓ
  let m' := modificationOfPoint r Γ.inv hΓ'
  refine ⟨fun X => ⟨m.app X, m'.app X, ?_, ?_⟩, fun f => m.naturality f⟩ <;>
    apply PointTrans.hom_ext_point (r X)
  · rw [← cancel_mono (θ.naturality (r X).point).hom]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_id, Category.assoc,
      Category.id_comp]
    rw [whiskerLeft_modificationOfPoint_app r Γ.inv hΓ' (r X).point,
      reassoc_of% (whiskerLeft_modificationOfPoint_app r Γ.hom hΓ (r X).point),
      hom_inv_whiskerRight, Category.comp_id]
  · rw [← cancel_mono (θ'.naturality (r X).point).hom]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_id, Category.assoc,
      Category.id_comp]
    rw [whiskerLeft_modificationOfPoint_app r Γ.hom hΓ (r X).point,
      reassoc_of% (whiskerLeft_modificationOfPoint_app r Γ.inv hΓ' (r X).point),
      inv_hom_whiskerRight, Category.comp_id]

end CategoryTheory.Pseudofunctor.StrongTrans

end
