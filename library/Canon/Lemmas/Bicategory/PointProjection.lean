import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Equalities of homomorphisms of bicategories, and the projection from `1 × B`

Mathlib's homomorphisms of bicategories (`Pseudofunctor`) carry no extensionality lemma. This
file proves one for homomorphisms with the same action on cells, derives the unit and
associativity laws of their composition as equalities, and studies the projection
`1 × B → B` from the product with the one-point 2-category:

* `CategoryTheory.Pseudofunctor.ext_of_heq`, `id_comp`, `comp_id`, `comp_assoc`;
* `CategoryTheory.Pseudofunctor.comp_strict_mapId`, `comp_strict_mapComp`: composing with a
  strict 2-functor keeps identity constraint cells identities;
* `CategoryTheory.Bicategory.PointTwoCat.restrict`: a homomorphism on `1 × B` that is strictly
  unital and whose composition cells at pairs `(𝟙, g₁)`, `(𝟙, g₂)` are identities restricts to
  a strict 2-functor on `B`;
* `CategoryTheory.Bicategory.PointTwoCat.snd_comp_restrict`, `snd_comp_injective`: every such
  homomorphism is the projection followed by its restriction, and a strict 2-functor on `B` is
  determined by its composite with the projection.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Two homomorphisms of bicategories with the same action on objects, 1-cells and 2-cells and
the same unit and composition constraints are equal. -/
theorem ext_of_heq {F G : B ⥤ᵖ C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hid : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  cases F
  cases G
  simp only at h
  subst h
  congr
  · funext a
    exact eq_of_heq (hid a)
  · funext a b c f g
    exact eq_of_heq (hcomp f g)

/-- Composing with the identity homomorphism on the left changes nothing. -/
theorem id_comp (F : B ⥤ᵖ C) : (Pseudofunctor.id B).comp F = F :=
  ext_of_heq rfl
    (fun a => heq_of_eq (Iso.ext (by
      change F.map₂ (𝟙 _) ≫ (F.mapId a).hom = (F.mapId a).hom
      rw [F.map₂_id, Category.id_comp])))
    (fun f g => heq_of_eq (Iso.ext (by
      change F.map₂ (𝟙 _) ≫ (F.mapComp f g).hom = (F.mapComp f g).hom
      rw [F.map₂_id, Category.id_comp])))

/-- Composing with the identity homomorphism on the right changes nothing. -/
theorem comp_id (F : B ⥤ᵖ C) : F.comp (Pseudofunctor.id C) = F :=
  ext_of_heq rfl
    (fun a => heq_of_eq (Iso.ext (by
      change (F.mapId a).hom ≫ 𝟙 _ = (F.mapId a).hom
      rw [Category.comp_id])))
    (fun f g => heq_of_eq (Iso.ext (by
      change (F.mapComp f g).hom ≫ 𝟙 _ = (F.mapComp f g).hom
      rw [Category.comp_id])))

/-- Composition of homomorphisms of bicategories is associative. -/
theorem comp_assoc (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext_of_heq rfl
    (fun a => heq_of_eq (Iso.ext (by
      change H.map₂ (G.map₂ (F.mapId a).hom ≫ (G.mapId _).hom) ≫ (H.mapId _).hom =
        H.map₂ (G.map₂ (F.mapId a).hom) ≫ H.map₂ (G.mapId _).hom ≫ (H.mapId _).hom
      rw [H.map₂_comp, Category.assoc])))
    (fun f g => heq_of_eq (Iso.ext (by
      change H.map₂ (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp _ _).hom) ≫ (H.mapComp _ _).hom =
        H.map₂ (G.map₂ (F.mapComp f g).hom) ≫ H.map₂ (G.mapComp _ _).hom ≫ (H.mapComp _ _).hom
      rw [H.map₂_comp, Category.assoc])))

/-- If the unit constraint of `F` at `a` is an identity, so is that of the composite of `F` with
a strict 2-functor. -/
theorem comp_strict_mapId (F : B ⥤ᵖ C) (G : StrictPseudofunctor C D) {a : B}
    (h : ∃ e, F.mapId a = eqToIso e) : ∃ e, (F.comp G.toPseudofunctor).mapId a = eqToIso e := by
  obtain ⟨e, he⟩ := h
  refine ⟨(congrArg G.map e).trans (G.map_id _), ?_⟩
  simp only [comp_mapId, he, PrelaxFunctor.map₂Iso_eqToIso,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  exact eqToIso_trans _ _

/-- If the composition constraint of `F` at `(f, g)` is an identity, so is that of the composite
of `F` with a strict 2-functor. -/
theorem comp_strict_mapComp (F : B ⥤ᵖ C) (G : StrictPseudofunctor C D) {a b c : B} {f : a ⟶ b}
    {g : b ⟶ c} (h : ∃ e, F.mapComp f g = eqToIso e) :
    ∃ e, (F.comp G.toPseudofunctor).mapComp f g = eqToIso e := by
  obtain ⟨e, he⟩ := h
  refine ⟨(congrArg G.map e).trans (G.map_comp _ _), ?_⟩
  simp only [comp_mapComp, he, PrelaxFunctor.map₂Iso_eqToIso,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  exact eqToIso_trans _ _

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A strict 2-functor is determined by its underlying homomorphism. -/
theorem toPseudofunctor_injective {G G' : StrictPseudofunctor B C}
    (h : G.toPseudofunctor = G'.toPseudofunctor) : G = G' := by
  obtain ⟨⟨G, _, _⟩, _, _⟩ := G
  obtain ⟨⟨G', _, _⟩, _, _⟩ := G'
  simp only at h
  subst h
  rfl

end CategoryTheory.StrictPseudofunctor

namespace CategoryTheory.Bicategory

/-- The one-point 2-category, with one object, one 1-cell and one 2-cell: the locally discrete
bicategory on the discrete category on `PUnit`. -/
abbrev PointTwoCat : Type u := LocallyDiscrete (Discrete PUnit.{u + 1})

namespace PointTwoCat

/-- The object of the one-point 2-category. -/
abbrev pt : PointTwoCat.{u} := ⟨⟨PUnit.unit⟩⟩

variable {B : Type u} [Bicategory.{u, u} B] [Bicategory.Strict B]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [Bicategory.Strict D]

/-- The 1-cell `(𝟙, g)` of `1 × B`. -/
abbrev inr {b b' : B} (g : b ⟶ b') : ((pt, b) : PointTwoCat.{u} × B) ⟶ (pt, b') :=
  𝟙 pt ×ₘ g

/-- The 2-cell `(𝟙, η)` of `1 × B`. -/
abbrev inr₂ {b b' : B} {g g' : b ⟶ b'} (η : g ⟶ g') : inr g ⟶ inr g' :=
  (𝟙 (𝟙 pt) : 𝟙 pt ⟶ 𝟙 pt) ×ₘ η

/-- The restriction of a homomorphism `F` on `1 × B` to `B`, along `b ↦ (∗, b)`: a strict
2-functor as soon as `F` is strictly unital and its composition cells at pairs `(𝟙, g₁)`,
`(𝟙, g₂)` are identities. -/
def restrict (F : PointTwoCat.{u} × B ⥤ᵖ D) (h₁ : ∀ x, ∃ e, F.mapId x = eqToIso e)
    (h₂ : ∀ {b b' b'' : B} (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
      ∃ e, F.mapComp (inr g₁) (inr g₂) = eqToIso e) :
    StrictPseudofunctor B D :=
  .mk''
    { obj b := F.obj (pt, b)
      map g := F.map (inr g)
      map₂ η := F.map₂ (inr₂ η)
      map₂_id g := F.map₂_id (inr g)
      map₂_comp η θ := F.map₂_comp (inr₂ η) (inr₂ θ)
      map_id b := (h₁ (pt, b)).choose
      map_comp g₁ g₂ := (h₂ g₁ g₂).choose
      map₂_whisker_left f g g' η := by
        obtain ⟨e, he⟩ := h₂ f g
        obtain ⟨e', he'⟩ := h₂ f g'
        have := F.map₂_whisker_left (inr f) (inr₂ η)
        rw [he, he'] at this
        exact this
      map₂_whisker_right η g := by
        obtain ⟨e, he⟩ := h₂ _ g
        obtain ⟨e', he'⟩ := h₂ _ g
        have := F.map₂_whisker_right (inr₂ η) (inr g)
        rw [he, he'] at this
        exact this }

/-- The projection `1 × B → B` followed by the restriction of `F` is `F`. -/
theorem snd_comp_restrict (F : PointTwoCat.{u} × B ⥤ᵖ D) (h₁ : ∀ x, ∃ e, F.mapId x = eqToIso e)
    (h₂ : ∀ {b b' b'' : B} (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
      ∃ e, F.mapComp (inr g₁) (inr g₂) = eqToIso e) :
    (Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp (restrict F h₁ h₂).toPseudofunctor = F := by
  refine Pseudofunctor.ext_of_heq rfl (fun x => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · obtain ⟨e, he⟩ := h₁ x
    have h : ((Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp
        (restrict F h₁ h₂).toPseudofunctor).mapId x = eqToIso e := by
      simp only [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso,
        PrelaxFunctor.map₂Iso_eqToIso]
      exact eqToIso_trans _ _
    exact h.trans he.symm
  · obtain ⟨e, he⟩ := h₂ f.2 g.2
    have h : ((Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp
        (restrict F h₁ h₂).toPseudofunctor).mapComp f g = eqToIso e := by
      simp only [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso,
        PrelaxFunctor.map₂Iso_eqToIso]
      exact eqToIso_trans _ _
    exact h.trans he.symm

/-- Projecting and then restricting gives a strict 2-functor back. -/
theorem restrict_snd_comp (G : StrictPseudofunctor B D) :
    restrict ((Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp G.toPseudofunctor)
      (fun _ => Pseudofunctor.comp_strict_mapId _ G
        ⟨_, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso _ _⟩)
      (fun _ _ => Pseudofunctor.comp_strict_mapComp _ G
        ⟨_, StrictPseudofunctor.mapComp_eq_eqToIso _ _ _⟩) = G :=
  StrictPseudofunctor.toPseudofunctor_injective <|
    Pseudofunctor.ext_of_heq rfl
      (fun x => heq_of_eq ((StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso _ x).trans
        (G.mapId_eq_eqToIso x).symm))
      (fun f g => heq_of_eq ((StrictPseudofunctor.mapComp_eq_eqToIso _ f g).trans
        (G.mapComp_eq_eqToIso f g).symm))

/-- A strict 2-functor out of `B` is determined by its composite with the projection
`1 × B → B`. -/
theorem snd_comp_injective {G G' : StrictPseudofunctor B D}
    (h : (Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp G.toPseudofunctor =
      (Prod.snd PointTwoCat.{u} B).toPseudofunctor.comp G'.toPseudofunctor) : G = G' := by
  have key : ∀ (F F' : PointTwoCat.{u} × B ⥤ᵖ D) (_ : F = F') (h₁ h₂ h₁' h₂'),
      restrict F h₁ h₂ = restrict F' h₁' h₂' := by
    rintro F _ rfl _ _ _ _
    rfl
  rw [← restrict_snd_comp G, ← restrict_snd_comp G']
  exact key _ _ h _ _ _ _

end PointTwoCat

end CategoryTheory.Bicategory
