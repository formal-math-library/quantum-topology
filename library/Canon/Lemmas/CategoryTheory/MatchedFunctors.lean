/-
Functors on matched symmetric monoidal categories.
-/
import Canon.Lemmas.CategoryTheory.Matching

/-!
# Functors on matched symmetric monoidal categories

When markings match the objects and morphisms of two symmetric monoidal categories, the symmetric
monoidal functors on one of them are those on the other: every such functor has a partner with the
same values on marked objects and on matched morphisms.

## Main definitions

* `CategoryTheory.Matching.symm`: a matching read in the other direction.

## Main results

* `CategoryTheory.Matching.exists_functor`: the partner of a functor.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Matching

open MonoidalCategory Functor.LaxMonoidal

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ]
  {𝒞 : Type u₃} [Category.{v₃} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- A matching read from the second category to the first. -/
def symm (M : Matching.{w} 𝒜 ℬ) : Matching.{w} ℬ 𝒜 where
  Mark B A := M.Mark A B
  Rel s t g f := M.Rel s t f g
  id := M.id
  comp := M.comp
  unit := M.unit
  tensor := M.tensor
  tensorHom := M.tensorHom
  associator := M.associator
  leftUnitor := M.leftUnitor
  rightUnitor := M.rightUnitor
  braiding := M.braiding
  exists_right := M.exists_left
  exists_left := M.exists_right
  exists_hom_right := M.exists_hom_left
  exists_hom_left := M.exists_hom_right
  right_unique := M.left_unique
  left_unique := M.right_unique

/-- A symmetric monoidal functor `Z` on the second of two matched categories has a partner `Z'` on
the first: on marked objects they have the same values, which they map in the same way along matched
morphisms, also for tensor products and units. -/
theorem exists_functor (M : Matching.{w} 𝒜 ℬ) (Z : ℬ ⥤ 𝒞) [Z.Braided] :
    ∃ (Z' : 𝒜 ⥤ 𝒞) (_ : Z'.Braided) (e : ∀ {A B}, M.Mark A B → (Z.obj B ≅ Z'.obj A)),
      (∀ {A A' : 𝒜} {B B' : ℬ} {s : M.Mark A B} {t : M.Mark A' B'} {f : A ⟶ A'} {g : B ⟶ B'},
        M.Rel s t f g → Z.map g ≫ (e t).hom = (e s).hom ≫ Z'.map f) ∧
      (∀ {A A' : 𝒜} {B B' : ℬ} (s : M.Mark A B) (t : M.Mark A' B'),
        μ Z B B' ≫ (e (M.tensor s t)).hom = ((e s).hom ⊗ₘ (e t).hom) ≫ μ Z' A A') ∧
      ε Z ≫ (e M.unit).hom = ε Z' := by
  refine ⟨M.functor ⋙ Z, inferInstance, fun s => Z.mapIso (M.iso s (M.mark _)),
    fun {A A' B B' s t f g} h => ?_, fun {A A' B B'} s t => ?_, rfl⟩
  · change Z.map g ≫ Z.map (M.hom t (M.mark A') (𝟙 A')) =
      Z.map (M.hom s (M.mark A) (𝟙 A)) ≫ Z.map (M.hom (M.mark A) (M.mark A') f)
    rw [← M.hom_eq h, ← Z.map_comp, ← Z.map_comp, M.hom_comp, M.hom_comp, Category.comp_id,
      Category.id_comp]
  · change μ Z B B' ≫ Z.map (M.hom (M.tensor s t) (M.mark (A ⊗ A')) (𝟙 (A ⊗ A'))) =
      (Z.map (M.hom s (M.mark A) (𝟙 A)) ⊗ₘ Z.map (M.hom t (M.mark A') (𝟙 A'))) ≫
        μ Z _ _ ≫ Z.map (M.hom (M.tensor (M.mark A) (M.mark A')) (M.mark (A ⊗ A')) (𝟙 (A ⊗ A')))
    rw [μ_natural_assoc, M.hom_tensorHom, ← Z.map_comp, M.hom_comp, id_tensorHom_id,
      Category.comp_id]

end CategoryTheory.Matching
