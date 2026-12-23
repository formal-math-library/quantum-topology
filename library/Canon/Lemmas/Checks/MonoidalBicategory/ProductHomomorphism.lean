/-
The product of two homomorphisms of bicategories is determined by the projections.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms

/-!
# The product of two homomorphisms

A homomorphism into a product of two bicategories is a pair of homomorphisms, one into each factor,
with all its cells. So the product `F × G : A × B ⥤ᵖ C × D` is the only homomorphism whose two
composites with the projections of `C × D` are the projections of `A × B` followed by `F` and `G`.

* `Checks.MonoidalBicategory.existsUnique_pairing`: two homomorphisms from one bicategory are the
  parts of exactly one homomorphism into the product.
* `Checks.MonoidalBicategory.eq_prod_iff`: the characterisation of `Pseudofunctor.prod`.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.Prod (fst snd)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The homomorphism into a product with two given parts. -/
def pairing (K : A ⥤ᵖ C) (L : A ⥤ᵖ D) : A ⥤ᵖ C × D where
  obj X := (K.obj X, L.obj X)
  map f := K.map f ×ₘ L.map f
  map₂ η := K.map₂ η ×ₘ L.map₂ η
  map₂_id f := Prod.ext (K.map₂_id f) (L.map₂_id f)
  map₂_comp η θ := Prod.ext (K.map₂_comp η θ) (L.map₂_comp η θ)
  mapId X := Iso.prod (K.mapId X) (L.mapId X)
  mapComp f g := Iso.prod (K.mapComp f g) (L.mapComp f g)
  map₂_whisker_left _ _ _ _ := Prod.ext (K.map₂_whisker_left _ _) (L.map₂_whisker_left _ _)
  map₂_whisker_right _ _ := Prod.ext (K.map₂_whisker_right _ _) (L.map₂_whisker_right _ _)
  map₂_associator f g h := Prod.ext (K.map₂_associator f g h) (L.map₂_associator f g h)
  map₂_left_unitor f := Prod.ext (K.map₂_left_unitor f) (L.map₂_left_unitor f)
  map₂_right_unitor f := Prod.ext (K.map₂_right_unitor f) (L.map₂_right_unitor f)

/-- The first part of a pair of homomorphisms is the given one. -/
theorem pairing_comp_fst (K : A ⥤ᵖ C) (L : A ⥤ᵖ D) :
    (pairing K L).comp (fst C D).toPseudofunctor = K := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact Category.comp_id _)

/-- The second part of a pair of homomorphisms is the given one. -/
theorem pairing_comp_snd (K : A ⥤ᵖ C) (L : A ⥤ᵖ D) :
    (pairing K L).comp (snd C D).toPseudofunctor = L := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact Category.comp_id _)

/-- A homomorphism into a product is the pair of its two parts. -/
theorem pairing_comp_projections (H : A ⥤ᵖ C × D) :
    pairing (H.comp (fst C D).toPseudofunctor) (H.comp (snd C D).toPseudofunctor) = H := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact Prod.ext (Category.comp_id _) (Category.comp_id _))

/-- **A homomorphism into a product is a pair of homomorphisms.** -/
theorem existsUnique_pairing (K : A ⥤ᵖ C) (L : A ⥤ᵖ D) :
    ∃! H : A ⥤ᵖ C × D,
      H.comp (fst C D).toPseudofunctor = K ∧ H.comp (snd C D).toPseudofunctor = L :=
  ⟨pairing K L, ⟨pairing_comp_fst K L, pairing_comp_snd K L⟩, fun H h => by
    rw [← pairing_comp_projections H, h.1, h.2]⟩

/-- The first part of a product of homomorphisms is the first homomorphism after the projection. -/
theorem prod_comp_fst (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) :
    (F.prod G).comp (fst C D).toPseudofunctor = (fst A B).toPseudofunctor.comp F := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext
     exact (Category.comp_id _).trans ((F.map₂_id _ =≫ _).trans (Category.id_comp _)).symm)

/-- The second part of a product of homomorphisms is the second one after the projection. -/
theorem prod_comp_snd (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) :
    (F.prod G).comp (snd C D).toPseudofunctor = (snd A B).toPseudofunctor.comp G := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext
     exact (Category.comp_id _).trans ((G.map₂_id _ =≫ _).trans (Category.id_comp _)).symm)

/-- **The product of two homomorphisms** is the only one that commutes with the projections. -/
theorem eq_prod_iff (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) (H : A × B ⥤ᵖ C × D) :
    H = F.prod G ↔
      H.comp (fst C D).toPseudofunctor = (fst A B).toPseudofunctor.comp F ∧
        H.comp (snd C D).toPseudofunctor = (snd A B).toPseudofunctor.comp G :=
  ⟨by rintro rfl; exact ⟨prod_comp_fst F G, prod_comp_snd F G⟩, fun h =>
    (existsUnique_pairing _ _).unique h ⟨prod_comp_fst F G, prod_comp_snd F G⟩⟩

end Checks.MonoidalBicategory
