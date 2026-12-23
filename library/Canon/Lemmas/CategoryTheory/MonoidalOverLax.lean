/-
Monoidal functors over lax monoidal functors.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors over lax monoidal functors

Let `U : M ⥤ C` and `U' : M' ⥤ C'` be lax monoidal functors, the tensorators of `U'` being
epimorphisms and `U'` faithful, and let a functor `K : M ⥤ M'` lie over a lax monoidal functor
`F : C ⥤ C'`.  Isomorphisms `K X ⊗ K Y ≅ K (X ⊗ Y)` and `𝟙 ≅ K 𝟙` that lie over the comparisons
of `F` make `K` monoidal; morphisms out of the unit of `M'` are determined by their value at the
unit of `U'`; and a natural transformation over a monoidal one is monoidal.

## Main definitions

* `CategoryTheory.Functor.CoreMonoidal.ofOverLax`: the monoidal structure.

## Main results

* `CategoryTheory.NatTrans.isMonoidal_of_over`: a transformation over a monoidal one is monoidal.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe v v' w w' u u' z z'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  {M : Type z} [Category.{w} M] [MonoidalCategory M]
  {M' : Type z'} [Category.{w'} M'] [MonoidalCategory M']

/-- The unit followed by the tensorator of a lax monoidal functor is an epimorphism: it is a
unitor followed by the image of one. -/
theorem epi_unit_whiskerRight_μ (U' : M' ⥤ C') [U'.LaxMonoidal] (X : M') :
    Epi (ε U' ▷ U'.obj X ≫ Functor.LaxMonoidal.μ U' (𝟙_ M') X) := by
  have h : ε U' ▷ U'.obj X ≫ Functor.LaxMonoidal.μ U' (𝟙_ M') X =
      (λ_ (U'.obj X)).hom ≫ U'.map (λ_ X).inv := by
    rw [left_unitality U' X]
    simp [Category.assoc, ← U'.map_comp]
  rw [h]
  infer_instance

/-- The unit on the right followed by the tensorator of a lax monoidal functor is an
epimorphism. -/
theorem epi_whiskerLeft_unit_μ (U' : M' ⥤ C') [U'.LaxMonoidal] (X : M') :
    Epi (U'.obj X ◁ ε U' ≫ Functor.LaxMonoidal.μ U' X (𝟙_ M')) := by
  have h : U'.obj X ◁ ε U' ≫ Functor.LaxMonoidal.μ U' X (𝟙_ M') =
      (ρ_ (U'.obj X)).hom ≫ U'.map (ρ_ X).inv := by
    rw [right_unitality U' X]
    simp [Category.assoc, ← U'.map_comp]
  rw [h]
  infer_instance

/-- Morphisms out of the unit are determined by their value at the unit of a faithful lax monoidal
functor. -/
theorem unit_hom_ext_of_ε (U' : M' ⥤ C') [U'.LaxMonoidal] [U'.Faithful] {Z : M'}
    {g g' : 𝟙_ M' ⟶ Z} (h : ε U' ≫ U'.map g = ε U' ≫ U'.map g') : g = g' := by
  have hw : U'.map (g ▷ 𝟙_ M') = U'.map (g' ▷ 𝟙_ M') := by
    have := epi_unit_whiskerRight_μ U' (𝟙_ M')
    rw [← cancel_epi (ε U' ▷ U'.obj (𝟙_ M') ≫ Functor.LaxMonoidal.μ U' (𝟙_ M') (𝟙_ M')),
      Category.assoc, Category.assoc, ← μ_natural_left, ← μ_natural_left,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h]
  simpa using U'.map_injective hw

variable {U : M ⥤ C} [U.LaxMonoidal] {U' : M' ⥤ C'} [U'.LaxMonoidal] [U'.Faithful]
  {F : C ⥤ C'} [F.LaxMonoidal] {K : M ⥤ M'}

/-- A functor over a lax monoidal functor, with comparison isomorphisms over those of the latter,
is monoidal. -/
def Functor.CoreMonoidal.ofOverLax (τ : K ⋙ U' ⟶ U ⋙ F) [∀ X, Mono (τ.app X)]
    (e : 𝟙_ M' ≅ K.obj (𝟙_ M)) (m : ∀ X Y, K.obj X ⊗ K.obj Y ≅ K.obj (X ⊗ Y))
    (he : ε U' ≫ U'.map e.hom ≫ τ.app (𝟙_ M) = ε F ≫ F.map (ε U))
    (hm : ∀ X Y, Functor.LaxMonoidal.μ U' (K.obj X) (K.obj Y) ≫
        U'.map (m X Y).hom ≫ τ.app (X ⊗ Y) =
      (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ F (U.obj X) (U.obj Y) ≫
        F.map (Functor.LaxMonoidal.μ U X Y))
    [∀ A B, Epi (Functor.LaxMonoidal.μ U' A B)]
    [∀ (A B : M') (Z : C'), Epi (Functor.LaxMonoidal.μ U' A B ▷ Z)] : K.CoreMonoidal where
  εIso := e
  μIso := m
  μIso_hom_natural_left {X Y} f Z := U'.map_injective (by
    have hn : U'.map (K.map f) ≫ τ.app Y = τ.app X ≫ F.map (U.map f) := τ.naturality f
    have hn' : U'.map (K.map (f ▷ Z)) ≫ τ.app (Y ⊗ Z) =
        τ.app (X ⊗ Z) ≫ F.map (U.map (f ▷ Z)) := τ.naturality (f ▷ Z)
    rw [← cancel_epi (Functor.LaxMonoidal.μ U' (K.obj X) (K.obj Z)), ← cancel_mono (τ.app (Y ⊗ Z))]
    simp only [Functor.map_comp, Category.assoc, ← μ_natural_left_assoc, hm, hn']
    rw [reassoc_of% hm X Z, ← F.map_comp, ← μ_natural_left, F.map_comp,
      ← μ_natural_left_assoc]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hn, Category.comp_id,
      Category.id_comp])
  μIso_hom_natural_right {X Y} Z f := U'.map_injective (by
    have hn : U'.map (K.map f) ≫ τ.app Y = τ.app X ≫ F.map (U.map f) := τ.naturality f
    have hn' : U'.map (K.map (Z ◁ f)) ≫ τ.app (Z ⊗ Y) =
        τ.app (Z ⊗ X) ≫ F.map (U.map (Z ◁ f)) := τ.naturality (Z ◁ f)
    rw [← cancel_epi (Functor.LaxMonoidal.μ U' (K.obj Z) (K.obj X)), ← cancel_mono (τ.app (Z ⊗ Y))]
    simp only [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, hm, hn']
    rw [reassoc_of% hm Z X, ← F.map_comp, ← μ_natural_right, F.map_comp,
      ← μ_natural_right_assoc]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hn, Category.id_comp,
      Category.comp_id])
  associativity X Y Z := U'.map_injective (by
    have hn : U'.map (K.map (α_ X Y Z).hom) ≫ τ.app (X ⊗ Y ⊗ Z) =
        τ.app ((X ⊗ Y) ⊗ Z) ≫ F.map (U.map (α_ X Y Z).hom) := τ.naturality _
    rw [← cancel_epi (Functor.LaxMonoidal.μ U' (K.obj X ⊗ K.obj Y) (K.obj Z)),
      ← cancel_epi (Functor.LaxMonoidal.μ U' (K.obj X) (K.obj Y) ▷ U'.obj (K.obj Z)),
      ← cancel_mono (τ.app (X ⊗ Y ⊗ Z))]
    simp only [Functor.map_comp, Category.assoc, hn]
    rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc, hm,
      ← μ_natural_left_assoc, reassoc_of% hm (X ⊗ Y) Z]
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hm,
      Category.id_comp]
    dsimp only [Functor.comp_obj] at hn ⊢
    have hA : ((τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ F (U.obj X) (U.obj Y) ≫
          F.map (Functor.LaxMonoidal.μ U X Y) ⊗ₘ τ.app Z) =
        ((τ.app X ⊗ₘ τ.app Y) ⊗ₘ τ.app Z) ≫
          Functor.LaxMonoidal.μ F (U.obj X) (U.obj Y) ▷ _ ≫
            F.map (Functor.LaxMonoidal.μ U X Y) ▷ F.obj (U.obj Z) := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Functor.comp_obj, Category.comp_id]
    have hB : (τ.app X ⊗ₘ (τ.app Y ⊗ₘ τ.app Z) ≫ Functor.LaxMonoidal.μ F (U.obj Y) (U.obj Z) ≫
          F.map (Functor.LaxMonoidal.μ U Y Z)) =
        (τ.app X ⊗ₘ (τ.app Y ⊗ₘ τ.app Z)) ≫
          _ ◁ Functor.LaxMonoidal.μ F (U.obj Y) (U.obj Z) ≫
            F.obj (U.obj X) ◁ F.map (Functor.LaxMonoidal.μ U Y Z) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Functor.comp_obj, Category.comp_id]
    rw [hA, hB]
    dsimp only [Functor.comp_obj]
    simp only [Category.assoc, μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp]
    rw [Functor.LaxMonoidal.associativity (F := U), F.map_comp]
    rw [Functor.LaxMonoidal.associativity_assoc (F := F), associator_naturality_assoc])
  left_unitality X := U'.map_injective (by
    have hn : U'.map (K.map (λ_ X).hom) ≫ τ.app X =
        τ.app (𝟙_ M ⊗ X) ≫ F.map (U.map (λ_ X).hom) := τ.naturality _
    have := epi_unit_whiskerRight_μ U' (K.obj X)
    rw [← cancel_epi (ε U' ▷ U'.obj (K.obj X) ≫ Functor.LaxMonoidal.μ U' (𝟙_ M') (K.obj X)),
      ← cancel_mono (τ.app X)]
    simp only [Functor.map_comp, Category.assoc, hn]
    rw [← Functor.LaxMonoidal.left_unitality_assoc, ← μ_natural_left_assoc,
      reassoc_of% hm (𝟙_ M) X]
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, he,
      Category.id_comp]
    rw [← leftUnitor_naturality, ← F.map_comp, tensorHom_def', comp_whiskerRight]
    simp only [Category.assoc, μ_natural_left_assoc, ← F.map_comp]
    rw [← Functor.LaxMonoidal.left_unitality U (X := X), ← Functor.LaxMonoidal.left_unitality]
    rfl)
  right_unitality X := U'.map_injective (by
    have hn : U'.map (K.map (ρ_ X).hom) ≫ τ.app X =
        τ.app (X ⊗ 𝟙_ M) ≫ F.map (U.map (ρ_ X).hom) := τ.naturality _
    have := epi_whiskerLeft_unit_μ U' (K.obj X)
    rw [← cancel_epi (U'.obj (K.obj X) ◁ ε U' ≫ Functor.LaxMonoidal.μ U' (K.obj X) (𝟙_ M')),
      ← cancel_mono (τ.app X)]
    simp only [Functor.map_comp, Category.assoc, hn]
    rw [← Functor.LaxMonoidal.right_unitality_assoc, ← μ_natural_right_assoc,
      reassoc_of% hm X (𝟙_ M)]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, he,
      Category.id_comp]
    rw [← rightUnitor_naturality, ← F.map_comp, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, μ_natural_right_assoc, ← F.map_comp]
    rw [← Functor.LaxMonoidal.right_unitality U (X := X), ← Functor.LaxMonoidal.right_unitality]
    rfl)

/-- A natural transformation over a monoidal one is monoidal. -/
theorem NatTrans.isMonoidal_of_over {K₁ K₂ : M ⥤ M'} [K₁.LaxMonoidal] [K₂.LaxMonoidal]
    {F₁ F₂ : C ⥤ C'} [F₁.LaxMonoidal] [F₂.LaxMonoidal] (θ : F₁ ⟶ F₂) [NatTrans.IsMonoidal θ]
    (τ₁ : K₁ ⋙ U' ⟶ U ⋙ F₁) (τ₂ : K₂ ⋙ U' ⟶ U ⋙ F₂) [∀ X, Mono (τ₂.app X)]
    [∀ A B, Epi (Functor.LaxMonoidal.μ U' A B)] (α : K₁ ⟶ K₂)
    (hα : ∀ X, U'.map (α.app X) ≫ τ₂.app X = τ₁.app X ≫ θ.app (U.obj X))
    (he₁ : ε U' ≫ U'.map (ε K₁) ≫ τ₁.app (𝟙_ M) = ε F₁ ≫ F₁.map (ε U))
    (he₂ : ε U' ≫ U'.map (ε K₂) ≫ τ₂.app (𝟙_ M) = ε F₂ ≫ F₂.map (ε U))
    (hm₁ : ∀ X Y, Functor.LaxMonoidal.μ U' (K₁.obj X) (K₁.obj Y) ≫
        U'.map (Functor.LaxMonoidal.μ K₁ X Y) ≫ τ₁.app (X ⊗ Y) =
      (τ₁.app X ⊗ₘ τ₁.app Y) ≫ Functor.LaxMonoidal.μ F₁ (U.obj X) (U.obj Y) ≫
        F₁.map (Functor.LaxMonoidal.μ U X Y))
    (hm₂ : ∀ X Y, Functor.LaxMonoidal.μ U' (K₂.obj X) (K₂.obj Y) ≫
        U'.map (Functor.LaxMonoidal.μ K₂ X Y) ≫ τ₂.app (X ⊗ Y) =
      (τ₂.app X ⊗ₘ τ₂.app Y) ≫ Functor.LaxMonoidal.μ F₂ (U.obj X) (U.obj Y) ≫
        F₂.map (Functor.LaxMonoidal.μ U X Y)) :
    NatTrans.IsMonoidal α where
  unit := unit_hom_ext_of_ε U' (by
    rw [← cancel_mono (τ₂.app (𝟙_ M))]
    simp only [Functor.map_comp, Category.assoc, hα, he₂, reassoc_of% he₁]
    rw [θ.naturality, NatTrans.IsMonoidal.unit_assoc])
  tensor X Y := U'.map_injective (by
    rw [← cancel_epi (Functor.LaxMonoidal.μ U' (K₁.obj X) (K₁.obj Y)),
      ← cancel_mono (τ₂.app (X ⊗ Y))]
    simp only [Functor.map_comp, Category.assoc, hα, reassoc_of% hm₁ X Y, ← μ_natural_assoc,
      hm₂, tensorHom_comp_tensorHom_assoc]
    dsimp only [Functor.comp_obj]
    rw [θ.naturality, NatTrans.IsMonoidal.tensor_assoc, tensorHom_comp_tensorHom_assoc])

end CategoryTheory
