/-
Equal composites of homomorphisms of bicategories, and the transformations between them.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# Composites of homomorphisms of bicategories

The composition of homomorphisms of bicategories is strictly associative and unital, and it is
compatible with products, with the reassociation `(A × B) × C ⥤ A × (B × C)` and with the inclusions
of one factor. So the bracketings of a tensor product of several objects, which can be written as
composites in several ways, are the same homomorphism.

* `Checks.MonoidalBicategory.recast`: a transformation read between equal homomorphisms, with the
  same components and the same naturality cells.
* `Checks.MonoidalBicategory.prodTransformation`: the product of two transformations.
* `Checks.MonoidalBicategory.reassoc_pentagon`: the two ways to reassociate a fourfold product
  agree.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

section Recast

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A transformation between two homomorphisms, read between homomorphisms equal to them. The
components and the naturality cells are given, and they are those of the transformation. -/
def recast {F F' G G' : B ⥤ᵖ C} (σ : F ⟶ G) (hF : F = F') (hG : G = G')
    (app : ∀ a, F'.obj a ⟶ G'.obj a)
    (naturality : ∀ {a b : B} (f : a ⟶ b), F'.map f ≫ app b ≅ app a ≫ G'.map f)
    (happ : HEq app σ.app) (hnat : HEq @naturality @σ.naturality) : F' ⟶ G' where
  app := app
  naturality := naturality
  naturality_naturality := by
    subst hF hG; cases happ; cases hnat; exact σ.naturality_naturality
  naturality_id := by
    subst hF hG; cases happ; cases hnat; exact σ.naturality_id
  naturality_comp := by
    subst hF hG; cases happ; cases hnat; exact σ.naturality_comp

end Recast

variable {A A' B B' C C' D : Type*} [Bicategory A] [Bicategory A'] [Bicategory B] [Bicategory B']
  [Bicategory C] [Bicategory C'] [Bicategory D]

/-- The product of two transformations. -/
def prodTransformation {F G : A ⥤ᵖ B} {F' G' : A' ⥤ᵖ B'} (σ : F ⟶ G) (σ' : F' ⟶ G') :
    F.prod F' ⟶ G.prod G' where
  app X := (σ.app X.1 ×ₘ σ'.app X.2 : (F.obj X.1, F'.obj X.2) ⟶ (G.obj X.1, G'.obj X.2))
  naturality f := Iso.prod (σ.naturality f.1) (σ'.naturality f.2)
  naturality_naturality η := Prod.ext (σ.naturality_naturality η.1) (σ'.naturality_naturality η.2)
  naturality_id X := Prod.ext (σ.naturality_id X.1) (σ'.naturality_id X.2)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1) (σ'.naturality_comp f.2 g.2)

/-- Composition of homomorphisms of bicategories is strictly associative. -/
theorem comp_assoc (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ D) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact (H.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _))

/-- Composition with the identity on the right changes nothing. -/
theorem comp_id (F : A ⥤ᵖ B) : F.comp (Pseudofunctor.id B) = F := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact Category.comp_id _)

/-- Composition with the identity on the left changes nothing. -/
theorem id_comp (F : A ⥤ᵖ B) : (Pseudofunctor.id A).comp F = F := by
  apply Bicat.pseudofunctor_ext <;> first
  | rfl
  | (apply heq_of_eq; ext; exact (F.map₂_id _ =≫ _).trans (Category.id_comp _))

/-- The composite of two products of homomorphisms is the product of the composites. -/
theorem prod_comp_prod (F : A ⥤ᵖ B) (F' : A' ⥤ᵖ B') (G : B ⥤ᵖ C) (G' : B' ⥤ᵖ C') :
    (F.prod F').comp (G.prod G') = (F.comp G).prod (F'.comp G') :=
  rfl

/-- The reassociation of a product of three bicategories is natural. -/
theorem reassoc_natural (F : A ⥤ᵖ A') (G : B ⥤ᵖ B') (H : C ⥤ᵖ C') :
    ((F.prod G).prod H).comp (Prod.reassoc A' B' C').toPseudofunctor =
      (Prod.reassoc A B C).toPseudofunctor.comp (F.prod (G.prod H)) := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    exact (Category.comp_id _).trans (((F.prod (G.prod H)).map₂_id _ =≫
      ((F.prod (G.prod H)).mapId (x.1.1, (x.1.2, x.2))).hom).trans (Category.id_comp _)).symm
  · apply heq_of_eq; ext x y z f g
    exact (Category.comp_id _).trans (((F.prod (G.prod H)).map₂_id _ =≫
      ((F.prod (G.prod H)).mapComp
        (f.1.1 ×ₘ (f.1.2 ×ₘ f.2) : (x.1.1, (x.1.2, x.2)) ⟶ (y.1.1, (y.1.2, y.2)))
        (g.1.1 ×ₘ (g.1.2 ×ₘ g.2) : _ ⟶ (z.1.1, (z.1.2, z.2)))).hom).trans
          (Category.id_comp _)).symm

/-- The two ways to reassociate a product of four bicategories agree. -/
theorem reassoc_pentagon :
    (Prod.reassoc (A × B) C D).toPseudofunctor.comp
        (Prod.reassoc A B (C × D)).toPseudofunctor =
      (((Prod.reassoc A B C).toPseudofunctor.prod (Pseudofunctor.id D)).comp
        (Prod.reassoc A (B × C) D).toPseudofunctor).comp
          ((Pseudofunctor.id A).prod (Prod.reassoc B C D).toPseudofunctor) := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    exact (Category.comp_id (𝟙 _ ≫ 𝟙 _)).symm
  · apply heq_of_eq; ext x
    exact (Category.comp_id (𝟙 _ ≫ 𝟙 _)).symm

/-- The inclusion `A ↦ (A, b)` of the first factor is natural in this factor. -/
theorem sectL_comp_prod (F : A ⥤ᵖ A') (b : B) :
    (Prod.sectL A b).toPseudofunctor.comp (F.prod (Pseudofunctor.id B)) =
      F.comp (Prod.sectL A' b).toPseudofunctor := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    refine Prod.ext ?_ rfl
    change F.map₂ (𝟙 (𝟙 x)) ≫ (F.mapId x).hom = (F.mapId x).hom ≫ 𝟙 _
    simp
  · apply heq_of_eq; ext x y z f g
    refine Prod.ext ?_ ?_
    · change F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = (F.mapComp f g).hom ≫ 𝟙 _
      simp
    · change (λ_ (𝟙 b)).inv ≫ 𝟙 _ = 𝟙 _ ≫ (λ_ (𝟙 b)).inv
      simp

/-- The inclusion `B ↦ (a, B)` of the second factor is natural in this factor. -/
theorem sectR_comp_prod (a : A) (F : B ⥤ᵖ B') :
    (Prod.sectR a B).toPseudofunctor.comp ((Pseudofunctor.id A).prod F) =
      F.comp (Prod.sectR a B').toPseudofunctor := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    refine Prod.ext rfl ?_
    change F.map₂ (𝟙 (𝟙 x)) ≫ (F.mapId x).hom = (F.mapId x).hom ≫ 𝟙 _
    simp
  · apply heq_of_eq; ext x y z f g
    refine Prod.ext ?_ ?_
    · change (ρ_ (𝟙 a)).inv ≫ 𝟙 _ = 𝟙 _ ≫ (ρ_ (𝟙 a)).inv
      simp
    · change F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = (F.mapComp f g).hom ≫ 𝟙 _
      simp

/-- Reassociated, `(B, C) ↦ ((a, B), C)` is the inclusion `(B, C) ↦ (a, (B, C))`. -/
theorem sectR_prod_reassoc (a : A) :
    ((Prod.sectR a B).toPseudofunctor.prod (Pseudofunctor.id C)).comp
        (Prod.reassoc A B C).toPseudofunctor = (Prod.sectR a (B × C)).toPseudofunctor := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))

/-- Reassociated, `(A, C) ↦ ((A, b), C)` is `(A, C) ↦ (A, (b, C))`. -/
theorem sectL_prod_reassoc (b : B) :
    ((Prod.sectL A b).toPseudofunctor.prod (Pseudofunctor.id C)).comp
        (Prod.reassoc A B C).toPseudofunctor =
      (Pseudofunctor.id A).prod (Prod.sectR b C).toPseudofunctor := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext
      ((Category.comp_id _).trans unitors_inv_equal) (Category.comp_id _))

/-- Reassociated, `(A, B) ↦ ((A, B), c)` is `(A, B) ↦ (A, (B, c))`. -/
theorem sectL_reassoc (c : C) :
    (Prod.sectL (A × B) c).toPseudofunctor.comp (Prod.reassoc A B C).toPseudofunctor =
      (Pseudofunctor.id A).prod (Prod.sectL B c).toPseudofunctor := by
  apply Bicat.pseudofunctor_ext
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))
  · apply heq_of_eq; ext x
    exact Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))

end Checks.MonoidalBicategory
