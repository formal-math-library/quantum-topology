import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Values of a pseudofunctor on 2-morphisms

Let `Φ : B → S` be a pseudofunctor. Composites of values of `Φ` are isomorphic to values of `Φ`
(`Presentation`), and the coherence isomorphisms of `S` and of `Φ` between them are, under these
isomorphisms, values of `Φ` on 2-morphisms (`IsImage`). So two such 2-morphisms agree as soon as
there is only one 2-morphism of `B` that they can come from, for example when source or target has
no automorphism (`IsRigid`) and all 2-morphisms of `B` are invertible.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace ComplementaryLemmas.TriDiagram

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {S : Type u₂} [Bicategory.{w₂, v₂} S] (Φ : B ⥤ᵖ S)

/-- A 1-morphism is rigid if it has no automorphism but the identity, in a bicategory all of whose
2-morphisms are invertible. -/
def IsRigid {a b : B} (f : a ⟶ b) : Prop := Subsingleton (f ⟶ f)

namespace IsRigid

variable [∀ a b : B, IsGroupoid (a ⟶ b)] {a b : B} {f g : a ⟶ b}

/-- Two 2-morphisms out of a rigid 1-morphism agree. -/
theorem eq_left (h : IsRigid f) (η θ : f ⟶ g) : η = θ := by
  rw [← cancel_mono (inv θ), IsIso.hom_inv_id]
  exact h.elim _ _

/-- Two 2-morphisms into a rigid 1-morphism agree. -/
theorem eq_right (h : IsRigid g) (η θ : f ⟶ g) : η = θ := by
  rw [← cancel_epi (inv θ), IsIso.inv_hom_id]
  exact h.elim _ _

/-- A 1-morphism isomorphic to a rigid one is rigid. -/
theorem of_hom (h : IsRigid f) (η : f ⟶ g) : IsRigid g :=
  ⟨fun θ θ' => by rw [← cancel_epi η, h.eq_left (η ≫ θ)]⟩

end IsRigid

/-- A presentation of a 1-morphism `x : Φ(a) → Φ(b)` as the value `Φ(f)` of a pseudofunctor. -/
class Presentation {a b : B} (x : Φ.obj a ⟶ Φ.obj b) where
  /-- The 1-morphism `f`. -/
  hom' : a ⟶ b
  /-- The isomorphism `Φ(f) ≅ x`. -/
  iso' : Φ.map hom' ≅ x

namespace Presentation

variable {a b c : B}

/-- The 1-morphism `f` of a presentation `Φ(f) ≅ x`. -/
abbrev hom (x : Φ.obj a ⟶ Φ.obj b) [Presentation Φ x] : a ⟶ b := hom' (Φ := Φ) x

/-- The isomorphism of a presentation `Φ(f) ≅ x`. -/
abbrev iso (x : Φ.obj a ⟶ Φ.obj b) [Presentation Φ x] : Φ.map (hom Φ x) ≅ x := iso' (Φ := Φ)

/-- A value of `Φ` is presented by itself. -/
instance map (f : a ⟶ b) : Presentation Φ (Φ.map f) := ⟨f, Iso.refl _⟩

/-- The identity is presented by the identity. -/
instance one : Presentation Φ (𝟙 (Φ.obj a)) := ⟨𝟙 a, Φ.mapId a⟩

/-- A composite is presented by the composite. -/
instance comp (x : Φ.obj a ⟶ Φ.obj b) (y : Φ.obj b ⟶ Φ.obj c) [Presentation Φ x]
    [Presentation Φ y] : Presentation Φ (x ≫ y) :=
  ⟨hom Φ x ≫ hom Φ y,
    Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ x) _ ≪≫ whiskerLeftIso _ (iso Φ y)⟩

end Presentation

open Presentation

/-- A 2-morphism between presented 1-morphisms is an image if it is, under the presentations, the
value of the pseudofunctor on a 2-morphism. -/
class IsImage {a b : B} {x y : Φ.obj a ⟶ Φ.obj b} [Presentation Φ x] [Presentation Φ y]
    (θ : x ⟶ y) : Prop where
  exists_eq' : ∃ η : hom Φ x ⟶ hom Φ y, (iso Φ x).hom ≫ θ = Φ.map₂ η ≫ (iso Φ y).hom

namespace IsImage

variable {a b c d : B} {x y z : Φ.obj a ⟶ Φ.obj b} [Presentation Φ x] [Presentation Φ y]
  [Presentation Φ z]

/-- The 2-morphism whose value is a given image. -/
theorem exists_eq (θ : x ⟶ y) [IsImage Φ θ] :
    ∃ η : hom Φ x ⟶ hom Φ y, (iso Φ x).hom ≫ θ = Φ.map₂ η ≫ (iso Φ y).hom := exists_eq'

/-- The identity is an image. -/
instance id : IsImage Φ (𝟙 x) := ⟨𝟙 _, by simp⟩

/-- Composites of images are images. -/
instance comp (θ : x ⟶ y) (θ' : y ⟶ z) [IsImage Φ θ] [IsImage Φ θ'] : IsImage Φ (θ ≫ θ') := by
  obtain ⟨η, h⟩ := exists_eq Φ θ
  obtain ⟨η', h'⟩ := exists_eq Φ θ'
  exact ⟨η ≫ η', by rw [reassoc_of% h, h', Φ.map₂_comp, Category.assoc]⟩

/-- Left whiskering an image gives an image. -/
instance whiskerLeft (t : Φ.obj c ⟶ Φ.obj a) [Presentation Φ t] (θ : x ⟶ y) [IsImage Φ θ] :
    IsImage Φ (t ◁ θ) := by
  obtain ⟨η, h⟩ := exists_eq Φ θ
  refine ⟨hom Φ t ◁ η, ?_⟩
  change (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ t) _ ≪≫ whiskerLeftIso _ (iso Φ x)).hom ≫ _ =
    _ ≫ (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ t) _ ≪≫ whiskerLeftIso _ (iso Φ y)).hom
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    Φ.map₂_whisker_left, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, h, Bicategory.whiskerLeft_comp, whisker_exchange_assoc]

/-- Right whiskering an image gives an image. -/
instance whiskerRight (θ : x ⟶ y) [IsImage Φ θ] (t : Φ.obj b ⟶ Φ.obj c) [Presentation Φ t] :
    IsImage Φ (θ ▷ t) := by
  obtain ⟨η, h⟩ := exists_eq Φ θ
  refine ⟨η ▷ hom Φ t, ?_⟩
  change (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ x) _ ≪≫ whiskerLeftIso _ (iso Φ t)).hom ≫ _ =
    _ ≫ (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ y) _ ≪≫ whiskerLeftIso _ (iso Φ t)).hom
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    Φ.map₂_whisker_right, Iso.inv_hom_id_assoc]
  rw [whisker_exchange, ← Bicategory.comp_whiskerRight_assoc, h, Bicategory.comp_whiskerRight_assoc]

variable (x)

/-- The associator is an image. -/
instance associator (s : Φ.obj b ⟶ Φ.obj c) (t : Φ.obj c ⟶ Φ.obj d) [Presentation Φ s]
    [Presentation Φ t] : IsImage Φ (α_ x s t).hom := by
  refine ⟨(α_ (hom Φ x) (hom Φ s) (hom Φ t)).hom, ?_⟩
  change (Φ.mapComp _ _ ≪≫ whiskerRightIso
      (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ x) _ ≪≫ whiskerLeftIso _ (iso Φ s)) _ ≪≫
        whiskerLeftIso _ (iso Φ t)).hom ≫ _ =
    _ ≫ (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ x) _ ≪≫
      whiskerLeftIso _ (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ s) _ ≪≫
        whiskerLeftIso _ (iso Φ t))).hom
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    Φ.map₂_associator, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
  bicategory

/-- The left unitor is an image. -/
instance leftUnitor : IsImage Φ (λ_ x).hom := by
  refine ⟨(λ_ (hom Φ x)).hom, ?_⟩
  change (Φ.mapComp _ _ ≪≫ whiskerRightIso (Φ.mapId a) _ ≪≫ whiskerLeftIso _ (iso Φ x)).hom ≫ _ = _
  simp [Φ.map₂_left_unitor]

/-- The right unitor is an image. -/
instance rightUnitor : IsImage Φ (ρ_ x).hom := by
  refine ⟨(ρ_ (hom Φ x)).hom, ?_⟩
  change (Φ.mapComp _ _ ≪≫ whiskerRightIso (iso Φ x) _ ≪≫ whiskerLeftIso _ (Φ.mapId b)).hom ≫ _ = _
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    Φ.map₂_right_unitor]
  rw [← whisker_exchange_assoc, whiskerRight_id]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {x}

/-- A value of `Φ` on a 2-morphism is an image. -/
instance map₂ {f g : a ⟶ b} (η : f ⟶ g) : IsImage Φ (Φ.map₂ η) :=
  ⟨η, (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The isomorphism `Φ(f ≫ g) ≅ Φ(f) ≫ Φ(g)` is an image. -/
instance mapComp (f : a ⟶ b) (g : b ⟶ c) : IsImage Φ (Φ.mapComp f g).hom := by
  refine ⟨𝟙 (f ≫ g), ?_⟩
  change (Iso.refl _).hom ≫ _ = Φ.map₂ (𝟙 (f ≫ g)) ≫ (Φ.mapComp f g ≪≫ whiskerRightIso
    (Iso.refl (Φ.map f)) (Φ.map g) ≪≫ whiskerLeftIso (Φ.map f) (Iso.refl (Φ.map g))).hom
  simp

/-- The isomorphism `Φ(𝟙) ≅ 𝟙` is an image. -/
instance mapId (a : B) : IsImage Φ (Φ.mapId a).hom := by
  refine ⟨𝟙 (𝟙 a), ?_⟩
  change (Iso.refl _).hom ≫ _ = Φ.map₂ (𝟙 (𝟙 a)) ≫ (Φ.mapId a).hom
  simp

variable [∀ a b : B, IsGroupoid (a ⟶ b)]

/-- Two images with the same source and target agree if the source is rigid. -/
theorem eq_left (h : IsRigid (hom Φ x)) (θ θ' : x ⟶ y) [IsImage Φ θ] [IsImage Φ θ'] : θ = θ' := by
  obtain ⟨η, e⟩ := exists_eq Φ θ
  obtain ⟨η', e'⟩ := exists_eq Φ θ'
  rw [← cancel_epi (iso Φ x).hom, e, e', h.eq_left η η']

/-- Two images with the same source and target agree if the target is rigid. -/
theorem eq_right (h : IsRigid (hom Φ y)) (θ θ' : x ⟶ y) [IsImage Φ θ] [IsImage Φ θ'] : θ = θ' := by
  obtain ⟨η, e⟩ := exists_eq Φ θ
  obtain ⟨η', e'⟩ := exists_eq Φ θ'
  rw [← cancel_epi (iso Φ x).hom, e, e', h.eq_right η η']

/-- The inverse of an image is an image. -/
instance iso_inv (θ : x ≅ y) [IsImage Φ θ.hom] : IsImage Φ θ.inv := by
  obtain ⟨η, h⟩ := exists_eq Φ θ.hom
  exact ⟨CategoryTheory.inv η, by
    rw [← cancel_epi (Φ.map₂ η), ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← Φ.map₂_comp_assoc, IsIso.hom_inv_id, Φ.map₂_id, Category.id_comp]⟩

/-- An image is one half of an isomorphism whose inverse is an image. -/
theorem exists_iso (θ : x ⟶ y) [IsImage Φ θ] : ∃ e : x ≅ y, e.hom = θ ∧ IsImage Φ e.inv := by
  obtain ⟨η, h⟩ := exists_eq Φ θ
  have : IsIso θ := by
    rw [← Iso.inv_hom_id_assoc (iso Φ x) θ, h]
    infer_instance
  have : IsImage Φ (asIso θ).hom := ‹IsImage Φ θ›
  exact ⟨asIso θ, rfl, inferInstance⟩

/-- A 2-morphism between the presenting 1-morphisms has an image, which is invertible. -/
theorem exists_iso_of_hom (η : hom Φ x ⟶ hom Φ y) :
    ∃ e : x ≅ y, IsImage Φ e.hom ∧ IsImage Φ e.inv := by
  have : IsImage Φ ((iso Φ x).inv ≫ Φ.map₂ η ≫ (iso Φ y).hom) := ⟨η, Iso.hom_inv_id_assoc _ _⟩
  obtain ⟨e, h, _⟩ := exists_iso Φ ((iso Φ x).inv ≫ Φ.map₂ η ≫ (iso Φ y).hom)
  exact ⟨e, h ▸ this, ‹_›⟩

end IsImage

end ComplementaryLemmas.TriDiagram
