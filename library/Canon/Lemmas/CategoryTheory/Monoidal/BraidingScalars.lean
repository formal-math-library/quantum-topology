/-
The scalars of the braidings of invertible objects.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.Lemmas.FurtherNotions.InvertibleObject

/-!
# Scalars of the braidings of invertible objects

An endomorphism of the unit object acts on every object, by tensoring and the left unitor.  On an
invertible object this gives every endomorphism exactly once.  So the braiding of an invertible
object with itself, and the double braiding of two invertible objects, are multiplication by exactly
one endomorphism of the unit object, which only depends on the isomorphism classes.

## Main results

* `CategoryTheory.BraidedCategory.pointedQuadraticForm_eq_iff`: the braiding of an object with
  itself.
* `CategoryTheory.BraidedCategory.pointedBilinearForm_eq_iff`: the double braiding.
-/

namespace CategoryTheory.BraidedCategory

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Every endomorphism of an invertible object is multiplication by exactly one endomorphism of the
unit object. -/
theorem existsUnique_unit_smul (X : C) [(tensorRight X).IsEquivalence] (f : X ⟶ X) :
    ∃! s : 𝟙_ C ⟶ 𝟙_ C, f = (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom := by
  obtain ⟨s, hs⟩ := (tensorRight X).map_surjective ((λ_ X).hom ≫ f ≫ (λ_ X).inv)
  have hs : s ▷ X = (λ_ X).hom ≫ f ≫ (λ_ X).inv := hs
  refine ⟨s, by simp [hs], fun t ht => (tensorRight X).map_injective ?_⟩
  change t ▷ X = s ▷ X
  simp [hs, ht]

/-- Isomorphisms commute with the multiplication by an endomorphism of the unit object. -/
theorem eq_unit_smul_iff_of_iso {X Y : C} (e : X ≅ Y) {f : X ⟶ X} {g : Y ⟶ Y}
    (h : f ≫ e.hom = e.hom ≫ g) {s : 𝟙_ C ⟶ 𝟙_ C} :
    f = (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom ↔ g = (λ_ Y).inv ≫ s ▷ Y ≫ (λ_ Y).hom := by
  have h1 : ((λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom) ≫ e.hom =
      e.hom ≫ (λ_ Y).inv ≫ s ▷ Y ≫ (λ_ Y).hom := by
    rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
      leftUnitor_inv_naturality_assoc]
  rw [← cancel_mono e.hom, h, h1, cancel_epi]

variable [BraidedCategory C] {a b : (Skeleton C)ˣ} {Y Z : C} {s : 𝟙_ C ⟶ 𝟙_ C}

/-- An object whose isomorphism class is a unit is invertible. -/
theorem isEquivalence_tensorRight_of_toSkeleton_eq (h : toSkeleton Z = a) :
    (tensorRight Z).IsEquivalence := by
  let W := (fromSkeleton C).obj a⁻¹.val
  have e : Z ⊗ W ≅ 𝟙_ C := Skeleton.isoOfEq <| by
    rw [Skeleton.toSkeleton_tensorObj, h, toSkeleton_fromSkeleton_obj, a.mul_inv]
    rfl
  exact FurtherNotions.isEquivalence_tensorRight e (β_ W Z ≪≫ e)

/-- The double braiding of two invertible objects `Y` and `Z` is multiplication by the scalar that
`pointedBilinearForm` gives their classes, and by no other. -/
theorem pointedBilinearForm_eq_iff (hY : toSkeleton Y = a) (hZ : toSkeleton Z = b) :
    pointedBilinearForm C a b = s ↔ (β_ Y Z).hom ≫ (β_ Z Y).hom =
      (λ_ (Y ⊗ Z)).inv ≫ s ▷ (Y ⊗ Z) ≫ (λ_ (Y ⊗ Z)).hom := by
  let A := (fromSkeleton C).obj a.val
  let B := (fromSkeleton C).obj b.val
  obtain ⟨e⟩ := toSkeleton_eq_iff.1 hY
  obtain ⟨e'⟩ := toSkeleton_eq_iff.1 hZ
  have := isEquivalence_tensorRight_of_toSkeleton_eq (a := a * b) (Z := A ⊗ B) <| by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj,
      Units.val_mul]
  have h1 := existsUnique_unit_smul (A ⊗ B) ((β_ A B).hom ≫ (β_ B A).hom)
  have h2 := h1.exists.choose_spec
  rw [eq_unit_smul_iff_of_iso (e ⊗ᵢ e') (g := (β_ A B).hom ≫ (β_ B A).hom)
    (by rw [tensorIso_hom, braiding_naturality_assoc, braiding_naturality, Category.assoc]),
    pointedBilinearForm, monodromyScalar, dif_pos h1.exists]
  exact ⟨fun h => h ▸ h2, h1.unique h2⟩

/-- The braiding of an invertible object `Z` with itself is multiplication by the scalar that
`pointedQuadraticForm` gives the class of `Z`, and by no other. -/
theorem pointedQuadraticForm_eq_iff (h : toSkeleton Z = a) : pointedQuadraticForm C a = s ↔
    (β_ Z Z).hom = (λ_ (Z ⊗ Z)).inv ≫ s ▷ (Z ⊗ Z) ≫ (λ_ (Z ⊗ Z)).hom := by
  let A := (fromSkeleton C).obj a.val
  obtain ⟨e⟩ := toSkeleton_eq_iff.1 h
  have := isEquivalence_tensorRight_of_toSkeleton_eq (a := a * a) (Z := A ⊗ A) <| by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_fromSkeleton_obj, Units.val_mul]
  have h1 := existsUnique_unit_smul (A ⊗ A) (β_ A A).hom
  have h2 := h1.exists.choose_spec
  rw [eq_unit_smul_iff_of_iso (e ⊗ᵢ e) (braiding_naturality _ _).symm, pointedQuadraticForm,
    selfBraidingScalarEnd, dif_pos h1.exists]
  exact ⟨fun h => h ▸ h2, h1.unique h2⟩

end CategoryTheory.BraidedCategory
