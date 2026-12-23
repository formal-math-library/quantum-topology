/-
The unit constraint of a pseudofunctor, from its associativity.
-/
import Canon.Lemmas.Bicategory.WhiskerInverse
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The unit constraint of a pseudofunctor

A prelax functor between bicategories that preserves composites of 1-morphisms up to natural
isomorphisms compatible with the associators is a pseudofunctor as soon as it preserves identity
1-morphisms up to isomorphism: the unit constraints can be chosen so that they are compatible with
the unitors, by the argument that identifies two units of a monoidal category.

## Main results

* `CategoryTheory.PrelaxFunctor.exists_pseudofunctor`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory

namespace Bicategory

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {a b : C} {u : a ⟶ a} {f g : a ⟶ b}

/-- An isomorphism of composites with a 1-morphism isomorphic to an identity is whiskered on the
left with it. -/
theorem exists_whiskerLeft_hom_eq (i : u ≅ 𝟙 a) (ξ : u ≫ f ≅ u ≫ g) :
    ∃ η : f ≅ g, u ◁ η.hom = ξ.hom := by
  refine ⟨(λ_ f).symm ≪≫ whiskerRightIso i.symm f ≪≫ ξ ≪≫ whiskerRightIso i g ≪≫ λ_ g, ?_⟩
  have h : ∀ ζ : f ⟶ g, u ◁ ζ = i.hom ▷ f ≫ 𝟙 a ◁ ζ ≫ i.inv ▷ g := fun ζ => by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, i.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [h]
  simp

end Bicategory

namespace PrelaxFunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (P : PrelaxFunctor B C)
  (m : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), P.map (f ≫ g) ≅ P.map f ≫ P.map g)
  (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    P.map₂ (f ◁ η) = (m f g).hom ≫ P.map f ◁ P.map₂ η ≫ (m f h).inv)
  (hr : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    P.map₂ (η ▷ h) = (m f h).hom ≫ P.map₂ η ▷ P.map h ≫ (m g h).inv)
  (ha : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    P.map₂ (α_ f g h).hom = (m (f ≫ g) h).hom ≫ (m f g).hom ▷ P.map h ≫
      (α_ (P.map f) (P.map g) (P.map h)).hom ≫ P.map f ◁ (m g h).inv ≫ (m f (g ≫ h)).inv)

include hl hr ha

/-- The right unitor of `f`, whiskered with the image of an identity. -/
theorem map₂_rightUnitor_whiskerRight {a b : B} (f : a ⟶ b) :
    P.map₂ (ρ_ f).hom ▷ P.map (𝟙 b) = (m f (𝟙 b)).hom ▷ P.map (𝟙 b) ≫
      (α_ (P.map f) (P.map (𝟙 b)) (P.map (𝟙 b))).hom ≫
        P.map f ◁ ((m (𝟙 b) (𝟙 b)).inv ≫ P.map₂ (λ_ (𝟙 b)).hom) := by
  have h := congrArg P.map₂ (triangle f (𝟙 b))
  rw [P.map₂_comp, ha, hl, hr] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [cancel_epi] at h
  have h' := congrArg (· ≫ (m f (𝟙 b)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [← h', Bicategory.whiskerLeft_comp]

/-- The left unitor of `f`, whiskered with the image of an identity. -/
theorem map₂_leftUnitor_whiskerRight {a b : B} (f : a ⟶ b) :
    ((m (𝟙 a) (𝟙 a)).inv ≫ P.map₂ (λ_ (𝟙 a)).hom) ▷ P.map f =
      (α_ (P.map (𝟙 a)) (P.map (𝟙 a)) (P.map f)).hom ≫
        P.map (𝟙 a) ◁ ((m (𝟙 a) f).inv ≫ P.map₂ (λ_ f).hom) := by
  have h := congrArg P.map₂ (triangle (𝟙 a) f)
  rw [← unitors_equal, P.map₂_comp, ha, hl, hr] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [cancel_epi] at h
  have h' := congrArg (· ≫ (m (𝟙 a) f).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [comp_whiskerRight, ← h', Bicategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **Unit constraints exist.** A prelax functor with natural isomorphisms `m` of composites that
are compatible with the associators is a pseudofunctor when it preserves identities up to
isomorphism. -/
theorem exists_pseudofunctor (hu : ∀ a, Nonempty (P.map (𝟙 a) ≅ 𝟙 (P.obj a))) :
    ∃ F : Pseudofunctor B C, F.toPrelaxFunctor = P := by
  have key : ∀ a : B, ∃ ι : P.map (𝟙 a) ≅ 𝟙 (P.obj a), P.map (𝟙 a) ◁ ι.hom ≫ (ρ_ _).hom =
      (m (𝟙 a) (𝟙 a)).inv ≫ P.map₂ (λ_ (𝟙 a)).hom := fun a => by
    obtain ⟨ι, hι⟩ := exists_whiskerLeft_hom_eq (hu a).some
      ((m (𝟙 a) (𝟙 a)).symm ≪≫ P.map₂Iso (λ_ (𝟙 a)) ≪≫ (ρ_ (P.map (𝟙 a))).symm)
    exact ⟨ι, by rw [hι]; simp⟩
  choose ι hι using key
  refine ⟨
    { toPrelaxFunctor := P
      mapId := ι
      mapComp := m
      map₂_whisker_left := hl
      map₂_whisker_right := hr
      map₂_associator := ha
      map₂_left_unitor := fun {a b} f => ?_
      map₂_right_unitor := fun {a b} f => ?_ }, rfl⟩
  · have h := P.map₂_leftUnitor_whiskerRight m hl hr ha f
    rw [← hι] at h
    have h' : P.map (𝟙 a) ◁ ((ι a).hom ▷ P.map f ≫ (λ_ (P.map f)).hom) =
        P.map (𝟙 a) ◁ ((m (𝟙 a) f).inv ≫ P.map₂ (λ_ f).hom) := by
      rw [← cancel_epi (α_ (P.map (𝟙 a)) (P.map (𝟙 a)) (P.map f)).hom, ← h]
      simp
    rw [eq_of_whiskerLeft_eq (λ_ (P.map (𝟙 a)) ≪≫ (hu a).some) h', Iso.hom_inv_id_assoc]
  · have h := P.map₂_rightUnitor_whiskerRight m hl hr ha f
    rw [← hι] at h
    have h₁ : P.map₂ (ρ_ f).hom ▷ P.map (𝟙 b) =
        P.map (f ≫ 𝟙 b) ◁ (ι b).hom ≫ (ρ_ _).hom ≫ (m f (𝟙 b)).hom := by
      rw [h, ← rightUnitor_naturality, whisker_exchange_assoc]
      simp
    have h₂ : P.map₂ (ρ_ f).hom ▷ P.map (𝟙 b) ≫ P.map f ◁ (ι b).hom ≫ (ρ_ _).hom =
        P.map (f ≫ 𝟙 b) ◁ (ι b).hom ≫ (ρ_ _).hom ≫ P.map₂ (ρ_ f).hom := by
      rw [← whisker_exchange_assoc]
      simp
    rw [h₁, Category.assoc, Category.assoc, cancel_epi, cancel_epi] at h₂
    exact h₂.symm

end PrelaxFunctor

end CategoryTheory
