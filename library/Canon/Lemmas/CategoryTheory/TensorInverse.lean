/-
Objects with a tensor inverse: exact pairings with invertible evaluation and coevaluation.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Simple

/-!
# Tensor inverses in a monoidal category

Facts, in Mathlib's terms alone, about objects `X` of a monoidal category that have a
two-sided inverse `Y` for the tensor product up to isomorphism (`X ⊗ Y ≅ 𝟙_ C` and
`Y ⊗ X ≅ 𝟙_ C`).

* `CategoryTheory.ExactPairing.exists_of_tensorIso`: two such isomorphisms can be improved to
  an exact pairing, so `Y` is a right dual of `X` with invertible evaluation and coevaluation
  (the passage from an equivalence to an adjoint equivalence, in the one-object bicategory of
  the monoidal category).
* `CategoryTheory.ExactPairing.isIso_evaluation_iff`, `isIso_coevaluation_iff`: invertibility
  of the evaluation and of the coevaluation does not depend on the right dual.
* `CategoryTheory.exists_exactPairing_isIso_iff`: having a right dual with invertible
  evaluation and coevaluation is the same as having a two-sided tensor inverse.
* `CategoryTheory.ExactPairing.nonempty_rightDual_iso_of_tensorIso`,
  `nonempty_leftDual_iso_of_tensorIso`: the right duals and the left duals of such an `X` are
  all isomorphic to `Y`.
* `CategoryTheory.ExactPairing.isIso_of_map_tensorIso`: the same can be tested after applying
  a monoidal functor that reflects isomorphisms.
* `CategoryTheory.tensorInverseIso`, `tensorIsoUnitTensor`, `tensorIsoUnitOfIso`,
  `Functor.Monoidal.mapTensorIsoUnit`: inverses are unique, multiply, transport along
  isomorphisms and are preserved by monoidal functors.
* `CategoryTheory.isUnit_toSkeleton_iff`: these objects are the units of Mathlib's monoid
  `Skeleton C` of isomorphism classes.
* `CategoryTheory.simple_of_tensorIso_unit`: they are simple when the unit object is.
* `CategoryTheory.Functor.isEquivalence_iff_exists_tensorIso`: among endofunctors, under
  composition, they are the equivalences.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ExactPairing

/-- Isomorphisms `𝟙_ C ≅ X ⊗ Y` and `Y ⊗ X ≅ 𝟙_ C` can be improved to an exact pairing of `X`
with `Y`: its coevaluation is the first isomorphism, and its evaluation is an isomorphism
(the second one, corrected so that the zigzag identities hold). -/
theorem exists_of_tensorIso {X Y : C} (η : 𝟙_ C ≅ X ⊗ Y) (ε : Y ⊗ X ≅ 𝟙_ C) :
    ∃ p : ExactPairing X Y, p.coevaluation' = η.hom ∧ IsIso p.evaluation' := by
  let a : MonoidalSingleObj C := MonoidalSingleObj.star C
  let f : a ⟶ a := X
  let g : a ⟶ a := Y
  let η' : 𝟙 a ≅ f ≫ g := η
  let ε' : g ≫ f ≅ 𝟙 a := ε
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'
  have h1 := e.left_triangle_hom
  have h2 := e.right_triangle_hom
  simp only [Bicategory.rightZigzag, Bicategory.leftZigzag, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Iso.symm_hom] at h1 h2
  exact ⟨⟨η.hom, e.counit.hom, h2, h1⟩, rfl, e.counit.isIso_hom⟩

/-- The evaluations of two right duals of one object differ by the canonical isomorphism
between the duals. -/
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ p₂.evaluation' = p₁.evaluation' := by
  have h := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- The coevaluations of two right duals of one object differ by the canonical isomorphism
between the duals. -/
theorem coevaluation_whiskerLeft_rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    p₁.coevaluation' ≫ X ◁ (rightDualIso p₁ p₂).hom = p₂.coevaluation' := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  rw [MonoidalCategory.id_whiskerRight, Category.comp_id] at h
  exact h

/-- Whether the evaluation is an isomorphism does not depend on the right dual chosen. -/
theorem isIso_evaluation_iff {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    IsIso p₁.evaluation' ↔ IsIso p₂.evaluation' := by
  rw [← rightDualIso_hom_whiskerRight_evaluation p₁ p₂]
  constructor
  · intro h
    exact IsIso.of_isIso_comp_left ((rightDualIso p₁ p₂).hom ▷ X) p₂.evaluation'
  · intro h
    infer_instance

/-- Whether the coevaluation is an isomorphism does not depend on the right dual chosen. -/
theorem isIso_coevaluation_iff {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : IsIso p₁.coevaluation' ↔ IsIso p₂.coevaluation' := by
  rw [← coevaluation_whiskerLeft_rightDualIso_hom p₁ p₂]
  constructor
  · intro h
    infer_instance
  · intro h
    exact IsIso.of_isIso_comp_right p₁.coevaluation' (X ◁ (rightDualIso p₁ p₂).hom)

end ExactPairing

/-- An object has a right dual with invertible evaluation and coevaluation exactly when it
has a two-sided inverse for the tensor product, up to isomorphism. -/
theorem exists_exactPairing_isIso_iff (X : C) :
    (∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y)) ↔
      ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨Y, p, hε, hη⟩
    exact ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩
  · rintro ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩
    obtain ⟨p, hp, hε⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
    refine ⟨Y, p, hε, ?_⟩
    change IsIso p.coevaluation'
    rw [hp]
    infer_instance

/-- If `X` has a two-sided tensor inverse, then the evaluation and the coevaluation of every
exact pairing of `X` with a right dual are isomorphisms. -/
theorem ExactPairing.isIso_of_tensorIso {X Y Y' : C} [p : ExactPairing X Y'] (e₁ : X ⊗ Y ≅ 𝟙_ C)
    (e₂ : Y ⊗ X ≅ 𝟙_ C) : IsIso (ε_ X Y') ∧ IsIso (η_ X Y') := by
  obtain ⟨Z, q, hε, hη⟩ := (exists_exactPairing_isIso_iff X).2 ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩
  exact ⟨(ExactPairing.isIso_evaluation_iff q p).1 hε,
    (ExactPairing.isIso_coevaluation_iff q p).1 hη⟩

/-- If `X` has a two-sided tensor inverse `Y`, then every right dual of `X` is isomorphic to
`Y`. -/
theorem ExactPairing.nonempty_rightDual_iso_of_tensorIso {X Y Z : C} [p : ExactPairing X Z]
    (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : Nonempty (Z ≅ Y) := by
  obtain ⟨q, -, -⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
  exact ⟨rightDualIso p q⟩

/-- If `X` has a two-sided tensor inverse `Y`, then every left dual of `X` is isomorphic to
`Y`. -/
theorem ExactPairing.nonempty_leftDual_iso_of_tensorIso {X Y Z : C} [p : ExactPairing Z X]
    (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : Nonempty (Z ≅ Y) := by
  obtain ⟨q, -, -⟩ := ExactPairing.exists_of_tensorIso (X := Y) (Y := X) e₂.symm e₁
  exact ⟨leftDualIso p q⟩

section TensorInverse

/-- A right inverse and a left inverse of an object for the tensor product are isomorphic. -/
def tensorInverseIso {X Y Y' : C} (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y' ⊗ X ≅ 𝟙_ C) : Y ≅ Y' :=
  (λ_ Y).symm ≪≫ whiskerRightIso e₂.symm Y ≪≫ α_ Y' X Y ≪≫ whiskerLeftIso Y' e₁ ≪≫ ρ_ Y'

/-- Tensor inverses multiply in the opposite order: if `X ⊗ Y ≅ 𝟙_ C` and `X' ⊗ Y' ≅ 𝟙_ C`
then `(X ⊗ X') ⊗ (Y' ⊗ Y) ≅ 𝟙_ C`. -/
def tensorIsoUnitTensor {X Y X' Y' : C} (e : X ⊗ Y ≅ 𝟙_ C) (e' : X' ⊗ Y' ≅ 𝟙_ C) :
    (X ⊗ X') ⊗ (Y' ⊗ Y) ≅ 𝟙_ C :=
  α_ X X' (Y' ⊗ Y) ≪≫ whiskerLeftIso X ((α_ X' Y' Y).symm ≪≫ whiskerRightIso e' Y ≪≫ λ_ Y) ≪≫ e

/-- A tensor inverse of `X` is a tensor inverse of every object isomorphic to `X`. -/
def tensorIsoUnitOfIso {X X' Y : C} (i : X' ≅ X) (e : X ⊗ Y ≅ 𝟙_ C) : X' ⊗ Y ≅ 𝟙_ C :=
  whiskerRightIso i Y ≪≫ e

/-- A tensor inverse of `X` on the left is one of every object isomorphic to `X`. -/
def tensorIsoUnitOfIso' {X X' Y : C} (i : X' ≅ X) (e : Y ⊗ X ≅ 𝟙_ C) : Y ⊗ X' ≅ 𝟙_ C :=
  whiskerLeftIso Y i ≪≫ e

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal functor carries a tensor inverse to a tensor inverse. -/
def Functor.Monoidal.mapTensorIsoUnit (F : C ⥤ D) [F.Monoidal] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    F.obj X ⊗ F.obj Y ≅ 𝟙_ D :=
  Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm

/-- Let `F` be a monoidal functor that reflects isomorphisms and `X` an object with a right
dual `Y`. If `F.obj X` has a two-sided tensor inverse, then the evaluation and the
coevaluation of `X` with `Y` are isomorphisms. -/
theorem ExactPairing.isIso_of_map_tensorIso (F : C ⥤ D) [F.Monoidal] [F.ReflectsIsomorphisms]
    {X Y : C} [ExactPairing X Y] {Z : D} (e₁ : F.obj X ⊗ Z ≅ 𝟙_ D) (e₂ : Z ⊗ F.obj X ≅ 𝟙_ D) :
    IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  let q : ExactPairing (F.obj X) (F.obj Y) := Functor.Monoidal.mapExactPairing F X Y
  obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_tensorIso (p := q) e₁ e₂
  have hε' : IsIso (Functor.LaxMonoidal.μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F) := hε
  have hη' : IsIso (Functor.LaxMonoidal.ε F ≫ F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y) := hη
  have h₁ : IsIso (F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ F Y X) _
  have h₂ : IsIso (F.map (ε_ X Y)) := IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.η F)
  have h₃ : IsIso (F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε F) _
  have h₄ : IsIso (F.map (η_ X Y)) := IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ F X Y)
  exact ⟨isIso_of_reflects_iso (ε_ X Y) F, isIso_of_reflects_iso (η_ X Y) F⟩

end TensorInverse

section Skeleton

/-- The class of an object in the monoid of isomorphism classes of objects is a unit exactly
when the object has a two-sided tensor inverse up to isomorphism. -/
theorem isUnit_toSkeleton_iff (X : C) :
    IsUnit (toSkeleton X) ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b, h₁, h₂⟩
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep b
    change toSkeleton X * toSkeleton Y = toSkeleton (𝟙_ C) at h₁
    change toSkeleton Y * toSkeleton X = toSkeleton (𝟙_ C) at h₂
    rw [← Skeleton.toSkeleton_tensorObj] at h₁ h₂
    exact ⟨Y, Quotient.exact h₁, Quotient.exact h₂⟩
  · rintro ⟨Y, h₁, h₂⟩
    refine ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound h₁
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound h₂

end Skeleton

section TensorLeft

/-- Tensoring on the left with an object that has a two-sided tensor inverse is an
equivalence of categories. -/
theorem isEquivalence_tensorLeft_of_tensorIso {X Y : C} (e₁ : X ⊗ Y ≅ 𝟙_ C)
    (e₂ : Y ⊗ X ≅ 𝟙_ C) : (tensorLeft X).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorLeft Y)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso e₂.symm ≪≫ tensorLeftTensor Y X)
    ((tensorLeftTensor X Y).symm ≪≫ (tensoringLeft C).mapIso e₁ ≪≫ leftUnitorNatIso C)

/-- In a monoidal category with zero morphisms whose unit object is simple, every object
with a two-sided tensor inverse is simple. -/
theorem simple_of_tensorIso_unit [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)] {X Y : C}
    (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : Simple X := by
  have : (tensorLeft Y).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso e₂ e₁
  have : Simple ((tensorLeft Y).obj X) := Simple.of_iso e₂
  exact (simple_obj_iff (tensorLeft Y) X).1 inferInstance

end TensorLeft

section End

variable (D : Type u) [Category.{v} D]

attribute [local instance] endofunctorMonoidalCategory

/-- In the monoidal category of endofunctors of a category, with composition as tensor
product, the objects with a two-sided tensor inverse are the equivalences. -/
theorem Functor.isEquivalence_iff_exists_tensorIso (F : D ⥤ D) :
    F.IsEquivalence ↔
      ∃ G : D ⥤ D, Nonempty (F ⊗ G ≅ 𝟙_ (D ⥤ D)) ∧ Nonempty (G ⊗ F ≅ 𝟙_ (D ⥤ D)) := by
  constructor
  · intro h
    exact ⟨F.inv, ⟨F.asEquivalence.unitIso.symm⟩, ⟨F.asEquivalence.counitIso⟩⟩
  · rintro ⟨G, ⟨e₁⟩, ⟨e₂⟩⟩
    exact Functor.IsEquivalence.mk' G e₁.symm e₂

end End

end CategoryTheory
