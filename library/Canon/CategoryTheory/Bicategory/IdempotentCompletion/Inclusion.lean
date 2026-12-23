import Canon.CategoryTheory.Bicategory.IdempotentCompletion
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The inclusion of a bicategory into its idempotent completion

An object goes to its identity monad, a 1-morphism to itself as a bimodule between identity
monads, and a 2-morphism to itself.

## Main definitions

* `IdempotentCompletion.inclusion B`: this pseudofunctor.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace MonadBimod

open SeparableMonad

/-- The identity 1-morphism of `B` gives the identity bimodule of its identity monad. -/
def ofHomIdHom (a : B) : ofHom (𝟙 a) ⟶ regular (trivial a).p where
  hom := 𝟙 (𝟙 a)
  commDom := by
    change (λ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) = 𝟙 a ◁ 𝟙 (𝟙 a) ≫ (λ_ (𝟙 a)).hom
    bicategory
  commCod := by
    change (ρ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom
    bicategory

/-- Between identity monads the composite of underlying 1-morphisms is the composite bimodule. -/
def ofHomCompHom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ofHom (f ≫ g) ⟶ (ofHom f).composite (ofHom g) where
  hom := 𝟙 (f ≫ g)
  commDom := by
    change (λ_ (f ≫ g)).hom ≫ 𝟙 (f ≫ g) =
      𝟙 a ◁ 𝟙 (f ≫ g) ≫ (α_ (𝟙 a) f g).inv ≫ (λ_ f).hom ▷ g
    bicategory
  commCod := by
    change (ρ_ (f ≫ g)).hom ≫ 𝟙 (f ≫ g) =
      𝟙 (f ≫ g) ▷ 𝟙 c ≫ (α_ f g (𝟙 c)).hom ≫ f ◁ (ρ_ g).hom
    bicategory

/-- Between identity monads the idempotent of a pair of bimodules is the identity. -/
theorem relIdem_ofHom {a b c : B} (Δ : SeparabilitySection (trivial b).p) (f : a ⟶ b)
    (g : b ⟶ c) : relIdem Δ (ofHom f).toMonadLMod (ofHom g).toMonadRMod = 𝟙 (f ≫ g) := by
  rw [← Category.comp_id (relIdem _ _ _)]
  refine relIdem_comp_eq_self _ _ _ _ ?_
  change (α_ f (𝟙 b) g).inv ≫ (ρ_ f).hom ▷ g ≫ 𝟙 (f ≫ g) = f ◁ (λ_ g).hom ≫ 𝟙 (f ≫ g)
  bicategory

end MonadBimod

namespace IdempotentCompletion

open MonadBimod

variable [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- The relative composite of two bimodules between identity monads. -/
noncomputable def relOfHom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :=
  rel (P := .trivial a) (Q := .trivial b) (R := .trivial c) (ofHom f) (ofHom g)

/-- Between identity monads the projection onto a relative composite is invertible. -/
@[reassoc]
theorem relOfHom_π_ι {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (relOfHom f g).π ≫ (relOfHom f g).ι = 𝟙 (f ≫ g) :=
  (relOfHom f g).π_ι.trans (relIdem_ofHom _ f g)

/-- Composition of bimodules between identity monads is composition in `B`. -/
noncomputable def ofHomCompIso {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ofHom (f ≫ g) ≅
      comp (P := .trivial a) (Q := .trivial b) (R := .trivial c) (ofHom f) (ofHom g) :=
  isoMk (ofHomCompHom f g ≫ (relOfHom f g).πHom) (relOfHom f g).ι
    (by
      change (𝟙 (f ≫ g) ≫ (relOfHom f g).π) ≫ (relOfHom f g).ι = 𝟙 (f ≫ g)
      rw [Category.id_comp, relOfHom_π_ι])
    (by
      change (relOfHom f g).ι ≫ 𝟙 (f ≫ g) ≫ (relOfHom f g).π = _
      rw [Category.id_comp, (relOfHom f g).ι_π])

/-- The comparison of composites is the projection. -/
theorem ofHomCompIso_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (ofHomCompIso f g).hom.hom = (relOfHom f g).π :=
  Category.id_comp _

variable (B) in
/-- The inclusion of `B` into its idempotent completion, by identity monads. -/
noncomputable def inclusion : Pseudofunctor B (SeparableMonad B) where
  obj a := .trivial a
  map f := ofHom f
  map₂ η := ofHomMap η
  map₂_id _ := hom_ext rfl
  map₂_comp _ _ := hom_ext rfl
  mapId a := isoMk (ofHomIdHom a) (𝟙 (𝟙 a)) (Category.id_comp _) (Category.id_comp _)
  mapComp f g := ofHomCompIso f g
  map₂_whisker_left {a b c} f {g h} η := hom_ext <| by
    change f ◁ η = (ofHomCompIso f g).hom.hom ≫
      (whiskerLeftHom (P := .trivial a) (Q := .trivial b) (R := .trivial c) (ofHom f)
        (ofHomMap η)).hom ≫ (relOfHom f h).ι
    rw [ofHomCompIso_hom]
    erw [π_whiskerLeftHom_assoc, relOfHom_π_ι, Category.comp_id]
    rfl
  map₂_whisker_right {a b c f g} η h := hom_ext <| by
    change η ▷ h = (ofHomCompIso f h).hom.hom ≫
      (whiskerRightHom (P := .trivial a) (Q := .trivial b) (R := .trivial c) (ofHomMap η)
        (ofHom h)).hom ≫ (relOfHom g h).ι
    rw [ofHomCompIso_hom]
    erw [π_whiskerRightHom_assoc, relOfHom_π_ι, Category.comp_id]
    rfl
  map₂_associator {a b c d} f g h := hom_ext <| by
    change (α_ f g h).hom = (ofHomCompIso (f ≫ g) h).hom.hom ≫
      (whiskerRightHom (P := .trivial a) (Q := .trivial c) (R := .trivial d)
          (ofHomCompIso f g).hom (ofHom h)).hom ≫
        (assocHom (P := .trivial a) (Q := .trivial b) (R := .trivial c) (S := .trivial d)
            (ofHom f) (ofHom g) (ofHom h)).hom ≫
          (whiskerLeftHom (P := .trivial a) (Q := .trivial b) (R := .trivial d) (ofHom f)
            (ofHomCompIso g h).inv).hom ≫ (relOfHom f (g ≫ h)).ι
    rw [ofHomCompIso_hom]
    erw [π_whiskerRightHom_assoc]
    rw [ofHomCompIso_hom]
    erw [π_assocHom_assoc, π_whiskerLeftHom_assoc]
    erw [relOfHom_π_ι, Category.comp_id, ← whiskerLeft_comp (f := f), relOfHom_π_ι,
      Bicategory.whiskerLeft_id, Category.comp_id]
  map₂_left_unitor {a b} f := hom_ext <| by
    change (λ_ f).hom = (ofHomCompIso (𝟙 a) f).hom.hom ≫
      (whiskerRightHom (P := .trivial a) (Q := .trivial a) (R := .trivial b) (ofHomIdHom a)
        (ofHom f)).hom ≫ (leftUnitorHom (P := .trivial a) (Q := .trivial b) (ofHom f)).hom
    rw [ofHomCompIso_hom]
    erw [π_whiskerRightHom_assoc, π_leftUnitorHom, id_whiskerRight, Category.id_comp]
  map₂_right_unitor {a b} f := hom_ext <| by
    change (ρ_ f).hom = (ofHomCompIso f (𝟙 b)).hom.hom ≫
      (whiskerLeftHom (P := .trivial a) (Q := .trivial b) (R := .trivial b) (ofHom f)
        (ofHomIdHom b)).hom ≫ (rightUnitorHom (P := .trivial a) (Q := .trivial b) (ofHom f)).hom
    rw [ofHomCompIso_hom]
    erw [π_whiskerLeftHom_assoc, π_rightUnitorHom, Bicategory.whiskerLeft_id, Category.id_comp]

end IdempotentCompletion

end CategoryTheory.Bicategory
