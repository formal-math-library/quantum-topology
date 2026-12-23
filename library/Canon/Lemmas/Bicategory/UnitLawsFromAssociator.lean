/-
Unit laws of a pseudofunctor from associativity and one identity.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Unit laws from associativity

A map of bicategories with comparisons of composites, compatible with the whiskerings and the
associators, and with comparisons of identities satisfies both unit laws as soon as it satisfies
the left one at the identity 1-cells.

## Main definitions

* `CategoryTheory.Pseudofunctor.ofUnitIdentity`: the pseudofunctor.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (obj : B → C) (map : ∀ {a b : B}, (a ⟶ b) → (obj a ⟶ obj b))
  (map₂ : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (map f ⟶ map g))
  (map₂_id : ∀ {a b : B} (f : a ⟶ b), map₂ (𝟙 f) = 𝟙 (map f))
  (map₂_comp : ∀ {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
    map₂ (η ≫ θ) = map₂ η ≫ map₂ θ)
  (mapComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), map (f ≫ g) ≅ map f ≫ map g)
  (map₂_whisker_left : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    map₂ (f ◁ η) = (mapComp f g).hom ≫ map f ◁ map₂ η ≫ (mapComp f h).inv)
  (map₂_whisker_right : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    map₂ (η ▷ h) = (mapComp f h).hom ≫ map₂ η ▷ map h ≫ (mapComp g h).inv)
  (map₂_associator : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    map₂ (α_ f g h).hom = (mapComp (f ≫ g) h).hom ≫ (mapComp f g).hom ▷ map h ≫
      (α_ (map f) (map g) (map h)).hom ≫ map f ◁ (mapComp g h).inv ≫ (mapComp f (g ≫ h)).inv)
  (mapId : ∀ a : B, map (𝟙 a) ≅ 𝟙 (obj a))
  (map₂_unit : ∀ a : B, map₂ (λ_ (𝟙 a)).hom = (mapComp (𝟙 a) (𝟙 a)).hom ≫
    (mapId a).hom ▷ map (𝟙 a) ≫ (λ_ (map (𝟙 a))).hom)

include map₂_comp map₂_whisker_left map₂_whisker_right map₂_associator map₂_unit

/-- The left unit law follows from associativity and the law at the identities. -/
theorem map₂_left_unitor_of_unit {a b : B} (f : a ⟶ b) :
    map₂ (λ_ f).hom = (mapComp (𝟙 a) f).hom ≫ (mapId a).hom ▷ map f ≫ (λ_ (map f)).hom := by
  set u := (mapId a).hom
  set X := (mapComp (𝟙 a) f).inv ≫ map₂ (λ_ f).hom with hX
  have h : map₂ (α_ (𝟙 a) (𝟙 a) f).hom ≫ map₂ (𝟙 a ◁ (λ_ f).hom) =
      map₂ ((λ_ (𝟙 a)).hom ▷ f) := by
    rw [← map₂_comp, triangle, unitors_equal]
  rw [map₂_associator, map₂_whisker_left, map₂_whisker_right, map₂_unit] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight] at h
  have h' : map (𝟙 a) ◁ X = u ▷ (map (𝟙 a) ≫ map f) ≫ (λ_ _).hom := by
    rw [cancel_epi, cancel_epi] at h
    rw [← cancel_mono (mapComp (𝟙 a) f).inv, ← cancel_epi (α_ (map (𝟙 a)) (map (𝟙 a)) (map f)).hom,
      hX, whiskerLeft_comp]
    simp only [Category.assoc] at h ⊢
    rw [h]
    simp [u]
  have hv : 𝟙 (obj a) ◁ X = (λ_ (map (𝟙 a) ≫ map f)).hom ≫ u ▷ map f := by
    rw [← cancel_epi (u ▷ (map (𝟙 a) ≫ map f)), ← whisker_exchange, h']
    simp
  have hXu : X = u ▷ map f ≫ (λ_ (map f)).hom := by
    rw [id_whiskerLeft] at hv
    have := congrArg (fun t => t ≫ (λ_ (map f)).hom) hv
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    exact (cancel_epi _).1 this
  rw [← hXu, hX, Iso.hom_inv_id_assoc]

/-- The right unit law follows from associativity and the left law at the identities. -/
theorem map₂_right_unitor_of_unit {a b : B} (f : a ⟶ b) :
    map₂ (ρ_ f).hom = (mapComp f (𝟙 b)).hom ≫ map f ◁ (mapId b).hom ≫ (ρ_ (map f)).hom := by
  set u := (mapId b).hom
  set X := (mapComp f (𝟙 b)).inv ≫ map₂ (ρ_ f).hom with hX
  have hu : u ▷ map (𝟙 b) ≫ (λ_ (map (𝟙 b))).hom = map (𝟙 b) ◁ u ≫ (ρ_ (map (𝟙 b))).hom := by
    rw [← cancel_mono u, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]
  have h : map₂ (α_ f (𝟙 b) (𝟙 b)).hom ≫ map₂ (f ◁ (λ_ (𝟙 b)).hom) =
      map₂ ((ρ_ f).hom ▷ 𝟙 b) := by
    rw [← map₂_comp, triangle]
  rw [map₂_associator, map₂_whisker_left, map₂_whisker_right, map₂_unit] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc] at h
  have h' : X ▷ map (𝟙 b) = (map f ≫ map (𝟙 b)) ◁ u ≫ (ρ_ _).hom := by
    rw [cancel_epi] at h
    rw [← cancel_mono (mapComp f (𝟙 b)).inv, hX, comp_whiskerRight]
    simp only [Category.assoc] at h ⊢
    rw [← cancel_epi ((mapComp f (𝟙 b)).hom ▷ map (𝟙 b)), hom_inv_whiskerRight_assoc, ← h]
    rw [reassoc_of% (whiskerLeft_comp (map f) _ _).symm.trans
      ((congrArg (map f ◁ ·) hu).trans (whiskerLeft_comp (map f) _ _))]
    simp
  have hv : X ▷ 𝟙 (obj b) = (ρ_ (map f ≫ map (𝟙 b))).hom ≫ map f ◁ u := by
    rw [← cancel_epi ((map f ≫ map (𝟙 b)) ◁ u), whisker_exchange, h']
    simp
  have hXu : X = map f ◁ u ≫ (ρ_ (map f)).hom := by
    rw [whiskerRight_id] at hv
    have := congrArg (fun t => t ≫ (ρ_ (map f)).hom) hv
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    exact (cancel_epi _).1 this
  rw [← hXu, hX, Iso.hom_inv_id_assoc]

include map₂_id in
/-- The pseudofunctor given by comparisons of composites and of identities which are compatible
with the associators and satisfy the left unit law at the identity 1-cells. -/
@[simps obj map map₂ mapId mapComp]
def ofUnitIdentity : B ⥤ᵖ C where
  obj := obj
  map := map
  map₂ := map₂
  map₂_id := map₂_id
  map₂_comp := map₂_comp
  mapId := mapId
  mapComp := mapComp
  map₂_whisker_left := map₂_whisker_left
  map₂_whisker_right := map₂_whisker_right
  map₂_associator := map₂_associator
  map₂_left_unitor := map₂_left_unitor_of_unit obj map map₂ map₂_comp mapComp map₂_whisker_left
    map₂_whisker_right map₂_associator mapId map₂_unit
  map₂_right_unitor := map₂_right_unitor_of_unit obj map map₂ map₂_comp mapComp map₂_whisker_left
    map₂_whisker_right map₂_associator mapId map₂_unit

end CategoryTheory.Pseudofunctor
