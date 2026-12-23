/-
Tests for the invertible objects of a monoidal category.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Canon.TensorCat.DeltaCategory
import Canon.TensorCat.Invertible.Sanity
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CategoryTheory.MonoidalCategory.invertibleObjects`

* In a rigid monoidal category an object `X` is invertible exactly when the evaluation
  `X* ⊗ X ⟶ 𝟙` and the coevaluation `𝟙 ⟶ X ⊗ X*` of its dual are isomorphisms; this holds for the
  right dual, for the left dual and for every exact pairing, and the dual is then an inverse of
  `X` for the tensor product.
* The invertible objects are the invertible objects of `TensorCat.IsInvertible`.
* The unit object is invertible, and invertible objects are closed under tensor products, duals
  and isomorphisms.
* Values: a finite-dimensional vector space is invertible exactly in dimension one, so that the
  rational plane is not; an element of a monoid, as an object of the discrete monoidal category,
  exactly when it is a unit; a module over a commutative ring exactly when it is an invertible
  module; an endofunctor exactly when it is an equivalence.  The endofunctors `n ↦ n + 1` and
  `n ↦ n - 1` of the ordered set of natural numbers, each with an inverse on one side only, are
  not invertible.

# Tests for `CategoryTheory.MonoidalSubcategory`

* Its objects contain the unit and are closed under tensor products; its morphisms contain the
  identities, the associativity and unit constraints with their inverses, and are closed under
  composition and tensor products. It is a monoidal category with the tensor product, the unit
  object and the constraints of the ambient category.
* In the free monoidal category on no generators the unit constraint `λ_ 𝟙` joins two different
  objects, so the identities alone are not the morphisms of a monoidal subcategory.
* The finite-dimensional vector spaces form a proper full monoidal subcategory of the vector
  spaces, the isomorphisms a monoidal subcategory that is not full, and neither the class of
  infinite-dimensional spaces nor an empty class of morphisms belongs to a monoidal subcategory.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u w

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The invertible objects are those of `TensorCat.IsInvertible`: the objects with a dual whose
evaluation and coevaluation are isomorphisms. -/
theorem invertibleObjects_iff_isInvertible (X : C) :
    invertibleObjects C X ↔ TensorCat.IsInvertible X :=
  (TensorCat.isInvertible_iff_exists_tensorIso X).symm

/-- For every duality datum of `X`, with dual `Y`, the object `X` is invertible exactly when the
evaluation `Y ⊗ X ⟶ 𝟙` and the coevaluation `𝟙 ⟶ X ⊗ Y` are isomorphisms. -/
theorem invertibleObjects_iff_of_exactPairing (X Y : C) [ExactPairing X Y] :
    invertibleObjects C X ↔ IsIso (ε_ X Y) ∧ IsIso (η_ X Y) :=
  (invertibleObjects_iff_isInvertible X).trans (TensorCat.isInvertible_iff_of_exactPairing X Y)

/-- In a category with right duals, `X` is invertible exactly when the evaluation
`Xᘁ ⊗ X ⟶ 𝟙` and the coevaluation `𝟙 ⟶ X ⊗ Xᘁ` of its right dual are isomorphisms. -/
theorem invertibleObjects_iff_isIso_rightDual [RightRigidCategory C] (X : C) :
    invertibleObjects C X ↔ IsIso (ε_ X Xᘁ) ∧ IsIso (η_ X Xᘁ) :=
  invertibleObjects_iff_of_exactPairing X Xᘁ

/-- In a category with left duals, `X` is invertible exactly when the evaluation
`X ⊗ ᘁX ⟶ 𝟙` and the coevaluation `𝟙 ⟶ ᘁX ⊗ X` of its left dual are isomorphisms. -/
theorem invertibleObjects_iff_isIso_leftDual [LeftRigidCategory C] (X : C) :
    invertibleObjects C X ↔ IsIso (ε_ (ᘁX) X) ∧ IsIso (η_ (ᘁX) X) := by
  constructor
  · intro h
    exact (invertibleObjects_iff_of_exactPairing (ᘁX) X).1
      ((invertibleObjects_iff_isInvertible (ᘁX)).2
        (TensorCat.isInvertible_leftDual ((invertibleObjects_iff_isInvertible X).1 h)))
  · rintro ⟨h₁, h₂⟩
    exact ⟨ᘁX, ⟨asIso (ε_ (ᘁX) X)⟩, ⟨(asIso (η_ (ᘁX) X)).symm⟩⟩

/-- The dual of an invertible object is an inverse for the tensor product, on both sides. -/
theorem nonempty_tensorIso_rightDual_of_invertibleObjects [RightRigidCategory C] {X : C}
    (h : invertibleObjects C X) : Nonempty (X ⊗ Xᘁ ≅ 𝟙_ C) ∧ Nonempty (Xᘁ ⊗ X ≅ 𝟙_ C) := by
  obtain ⟨h₁, h₂⟩ := (invertibleObjects_iff_isIso_rightDual X).1 h
  exact ⟨⟨(asIso (η_ X Xᘁ)).symm⟩, ⟨asIso (ε_ X Xᘁ)⟩⟩

/-- The unit object is invertible. -/
theorem invertibleObjects_tensorUnit : invertibleObjects C (𝟙_ C) :=
  (invertibleObjects_iff_isInvertible _).2 TensorCat.isInvertible_tensorUnit

/-- The tensor product of two invertible objects is invertible. -/
theorem invertibleObjects_tensorObj {X Y : C} (hX : invertibleObjects C X)
    (hY : invertibleObjects C Y) : invertibleObjects C (X ⊗ Y) :=
  (invertibleObjects_iff_isInvertible _).2
    (TensorCat.isInvertible_tensorObj ((invertibleObjects_iff_isInvertible X).1 hX)
      ((invertibleObjects_iff_isInvertible Y).1 hY))

/-- An object isomorphic to an invertible object is invertible. -/
theorem invertibleObjects_of_iso {X X' : C} (i : X ≅ X') (h : invertibleObjects C X) :
    invertibleObjects C X' :=
  (invertibleObjects_iff_isInvertible _).2
    (TensorCat.isInvertible_of_iso i ((invertibleObjects_iff_isInvertible X).1 h))

/-- The right dual of an invertible object is invertible. -/
theorem invertibleObjects_rightDual {X : C} [HasRightDual X] (h : invertibleObjects C X) :
    invertibleObjects C Xᘁ :=
  (invertibleObjects_iff_isInvertible _).2
    (TensorCat.isInvertible_rightDual ((invertibleObjects_iff_isInvertible X).1 h))

end General

section End

attribute [local instance] endofunctorMonoidalCategory

/-- Among the endofunctors of a category, with composition as tensor product, the invertible
objects are the equivalences. -/
theorem invertibleObjects_endofunctor_iff (D : Type u) [Category.{v} D] (F : D ⥤ D) :
    invertibleObjects (D ⥤ D) F ↔ F.IsEquivalence :=
  (invertibleObjects_iff_isInvertible F).trans (TensorCat.isInvertible_endofunctor_iff D F)

/-- The endofunctor `n ↦ n + 1` of the ordered set of natural numbers is not invertible,
although `n ↦ n - 1` is an inverse of it on one side. -/
theorem not_invertibleObjects_natSuccFunctor : ¬ invertibleObjects (ℕ ⥤ ℕ) natSuccFunctor :=
  fun h => TensorCat.natSuccFunctor_not_isInvertible ((invertibleObjects_iff_isInvertible _).1 h)

/-- The endofunctor `n ↦ n - 1` of the ordered set of natural numbers is not invertible,
although `n ↦ n + 1` is an inverse of it on one side. -/
theorem not_invertibleObjects_natPredFunctor : ¬ invertibleObjects (ℕ ⥤ ℕ) natPredFunctor :=
  fun h => TensorCat.natPredFunctor_not_isInvertible ((invertibleObjects_iff_isInvertible _).1 h)

end End

section Values

/-- In the discrete monoidal category of a monoid `M`, whose objects are the elements of `M`
with the product as tensor product, the invertible objects are the units of `M`. -/
theorem invertibleObjects_discrete_iff {M : Type u} [Monoid M] (X : Discrete M) :
    invertibleObjects (Discrete M) X ↔ IsUnit X.as :=
  (invertibleObjects_iff_isInvertible X).trans (TensorCat.isInvertible_discrete_iff X)

/-- A module over a commutative ring is an invertible object of the category of modules exactly
when it is an invertible module. -/
theorem invertibleObjects_moduleCat_iff (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    invertibleObjects (ModuleCat.{u} R) M ↔ Module.Invertible R M :=
  (invertibleObjects_iff_isInvertible M).trans (TensorCat.moduleCat_isInvertible_iff R M)

/-- A finite-dimensional vector space is invertible exactly when it has dimension one. -/
theorem invertibleObjects_fgModuleCat_iff {k : Type u} [Field k] (V : FGModuleCat.{u} k) :
    invertibleObjects (FGModuleCat.{u} k) V ↔ Module.finrank k V = 1 :=
  (invertibleObjects_iff_isInvertible V).trans (TensorCat.fgModuleCat_isInvertible_iff V)

/-- The rational plane is not an invertible vector space, although it has a dual. -/
theorem not_invertibleObjects_rat_plane :
    ¬ invertibleObjects (FGModuleCat ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  fun h => TensorCat.fgModuleCat_rat_plane_not_isInvertible
    ((invertibleObjects_iff_isInvertible _).1 h)

end Values

section Invertibles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The objects of `Inv(C)` are the invertible objects of `C`. -/
theorem invertibles_obj_iff (X : C) :
    (MonoidalSubcategory.invertibles C).obj X ↔ invertibleObjects C X :=
  Iff.rfl

/-- In a category with right duals, the objects of `Inv(C)` are the objects `X` whose evaluation
`Xᘁ ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Xᘁ` are isomorphisms. -/
theorem invertibles_obj_iff_isIso_rightDual [RightRigidCategory C] (X : C) :
    (MonoidalSubcategory.invertibles C).obj X ↔ IsIso (ε_ X Xᘁ) ∧ IsIso (η_ X Xᘁ) :=
  invertibleObjects_iff_isIso_rightDual X

/-- Every morphism of `C` between invertible objects is a morphism of `Inv(C)`. -/
theorem invertibles_hom {X Y : (MonoidalSubcategory.invertibles C).obj.FullSubcategory}
    (f : X ⟶ Y) : (MonoidalSubcategory.invertibles C).hom f :=
  trivial

/-- The unit object belongs to `Inv(C)`, and so does the tensor product of two of its objects:
the monoidal structure of `C` restricts to `Inv(C)`. -/
theorem invertibles_obj_tensor :
    (MonoidalSubcategory.invertibles C).obj (𝟙_ C) ∧
      ∀ X Y : C, (MonoidalSubcategory.invertibles C).obj X →
        (MonoidalSubcategory.invertibles C).obj Y →
          (MonoidalSubcategory.invertibles C).obj (X ⊗ Y) :=
  ⟨invertibleObjects_tensorUnit, fun _ _ hX hY => invertibleObjects_tensorObj hX hY⟩

/-- The right dual of an object of `Inv(C)` is an object of `Inv(C)`. -/
theorem invertibles_obj_rightDual {X : C} [HasRightDual X]
    (h : (MonoidalSubcategory.invertibles C).obj X) :
    (MonoidalSubcategory.invertibles C).obj Xᘁ :=
  invertibleObjects_rightDual h

/-- For a monoid `M`, the objects of `Inv` of the discrete monoidal category of `M` are the
units of `M`. -/
theorem invertibles_obj_discrete_iff {M : Type u} [Monoid M] (X : Discrete M) :
    (MonoidalSubcategory.invertibles (Discrete M)).obj X ↔ IsUnit X.as :=
  invertibleObjects_discrete_iff X

/-- In the discrete monoidal category of the natural numbers, with the sum as tensor product,
`0` is an object of `Inv` and `1` is not. -/
theorem invertibles_obj_discrete_nat :
    (MonoidalSubcategory.invertibles (Discrete (Multiplicative ℕ))).obj
        ⟨Multiplicative.ofAdd 0⟩ ∧
      ¬ (MonoidalSubcategory.invertibles (Discrete (Multiplicative ℕ))).obj
        ⟨Multiplicative.ofAdd 1⟩ := by
  refine ⟨(invertibles_obj_discrete_iff _).2 isUnit_one, fun h => ?_⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ((invertibles_obj_discrete_iff _).1 h)
  have h1 : 1 + Multiplicative.toAdd b = 0 := congrArg Multiplicative.toAdd hb
  omega

/-- The objects of `Inv` of the category of finite-dimensional vector spaces are the lines. -/
theorem invertibles_obj_fgModuleCat_iff {k : Type u} [Field k] (V : FGModuleCat.{u} k) :
    (MonoidalSubcategory.invertibles (FGModuleCat.{u} k)).obj V ↔ Module.finrank k V = 1 :=
  invertibleObjects_fgModuleCat_iff V

/-- The rational plane is not an object of `Inv` of the rational vector spaces. -/
theorem not_invertibles_obj_rat_plane :
    ¬ (MonoidalSubcategory.invertibles (FGModuleCat ℚ)).obj (FGModuleCat.of ℚ (Fin 2 → ℚ)) :=
  not_invertibleObjects_rat_plane

/-- The zero map between two invertible rational vector spaces is a morphism of `Inv`: the
morphisms of `Inv(C)` are not only the isomorphisms. -/
theorem invertibles_hom_zero (X Y : (MonoidalSubcategory.invertibles
    (ModuleCat.{0} ℚ)).obj.FullSubcategory) :
    (MonoidalSubcategory.invertibles (ModuleCat.{0} ℚ)).hom
      (ObjectProperty.homMk (0 : X.obj ⟶ Y.obj)) :=
  invertibles_hom _

end Invertibles

section Subcategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The objects of a monoidal subcategory contain the unit object and are closed under tensor
products. -/
theorem MonoidalSubcategory.obj_unit_and_tensor (S : MonoidalSubcategory C) :
    S.obj (𝟙_ C) ∧ ∀ X Y : C, S.obj X → S.obj Y → S.obj (X ⊗ Y) :=
  ⟨S.obj.prop_unit, fun _ _ hX hY => S.obj.prop_tensor hX hY⟩

/-- The morphisms of a monoidal subcategory contain the identities and are closed under
composition and tensor products. -/
theorem MonoidalSubcategory.hom_id_comp_tensor (S : MonoidalSubcategory C) :
    (∀ X : S.obj.FullSubcategory, S.hom (𝟙 X)) ∧
      (∀ {X Y Z : S.obj.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
        S.hom f → S.hom g → S.hom (f ≫ g)) ∧
      ∀ {X₁ Y₁ X₂ Y₂ : S.obj.FullSubcategory} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        S.hom f → S.hom g → S.hom (f ⊗ₘ g) :=
  ⟨fun X => S.hom.id_mem X, fun f g hf hg => S.hom.comp_mem f g hf hg,
    fun f g hf hg => S.hom.tensorHom_mem f g hf hg⟩

/-- The morphisms of a monoidal subcategory contain the associativity and unit constraints and
their inverses, in particular the unit isomorphism `ι = λ_ 𝟙` and its inverse. -/
theorem MonoidalSubcategory.hom_constraints (S : MonoidalSubcategory C)
    (X Y Z : S.obj.FullSubcategory) :
    S.hom (α_ X Y Z).hom ∧ S.hom (α_ X Y Z).inv ∧ S.hom (λ_ X).hom ∧ S.hom (λ_ X).inv ∧
      S.hom (ρ_ X).hom ∧ S.hom (ρ_ X).inv :=
  ⟨S.hom.associator_hom_mem X Y Z, S.hom.associator_inv_mem X Y Z, S.hom.leftUnitor_hom_mem X,
    S.hom.leftUnitor_inv_mem X, S.hom.rightUnitor_hom_mem X, S.hom.rightUnitor_inv_mem X⟩

/-- A monoidal subcategory `D` of `C` is a monoidal category on the objects and the morphisms of
`D`: its tensor product, unit object and associativity and unit constraints are those of `C`. -/
theorem MonoidalSubcategory.wideSubcategory_monoidal (S : MonoidalSubcategory C)
    (X Y Z : WideSubcategory S.hom) :
    (X ⊗ Y).obj.obj = X.obj.obj ⊗ Y.obj.obj ∧ (𝟙_ (WideSubcategory S.hom)).obj.obj = 𝟙_ C ∧
      (α_ X Y Z).hom.1.hom = (α_ X.obj.obj Y.obj.obj Z.obj.obj).hom ∧
      (λ_ X).hom.1.hom = (λ_ X.obj.obj).hom ∧ (ρ_ X).hom.1.hom = (ρ_ X.obj.obj).hom :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In the free monoidal category on no generators every monoidal subcategory has a morphism
between two different objects, the unit constraint `λ_ 𝟙 : 𝟙 ⊗ 𝟙 ⟶ 𝟙`. So the identities alone,
which are closed under composition and tensor products, are not the morphisms of a monoidal
subcategory. -/
theorem MonoidalSubcategory.exists_hom_ne
    (S : MonoidalSubcategory (FreeMonoidalCategory PEmpty.{1})) :
    ∃ (X Y : S.obj.FullSubcategory) (f : X ⟶ Y), S.hom f ∧ X ≠ Y := by
  refine ⟨𝟙_ _ ⊗ 𝟙_ _, 𝟙_ _, (λ_ (𝟙_ _)).hom, S.hom.leftUnitor_hom_mem _, ?_⟩
  intro h
  have h2 := congrArg ObjectProperty.FullSubcategory.obj h
  cases h2

/-- The full monoidal subcategory on a class `P` of objects has `P` as its objects and all
morphisms between them. -/
theorem MonoidalSubcategory.full_obj_and_hom (P : ObjectProperty C) [P.IsMonoidal] :
    (MonoidalSubcategory.full P).obj = P ∧
      ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (MonoidalSubcategory.full P).hom f :=
  ⟨rfl, fun _ => trivial⟩

end Subcategory

section SubcategoryExamples

variable (k : Type u) [Field k]

/-- The finite-dimensional vector spaces form a full monoidal subcategory of the category of all
vector spaces over `k`; it is proper, since the space of finitely supported sequences is not in
it, and it contains `k`. -/
theorem MonoidalSubcategory.full_isFG :
    (MonoidalSubcategory.full (ModuleCat.isFG.{u} k)).obj (ModuleCat.of k k) ∧
      ¬ (MonoidalSubcategory.full (ModuleCat.isFG.{u} k)).obj (ModuleCat.of k (ℕ →₀ k)) := by
  refine ⟨(inferInstance : Module.Finite k k), fun h => ?_⟩
  rcases Module.finite_finsupp_self_iff.1 (h : Module.Finite k (ℕ →₀ k)) with h1 | h1
  · exact not_subsingleton k h1
  · exact not_finite ℕ

/-- No monoidal subcategory of the category of vector spaces has the infinite-dimensional spaces
as its objects: the unit object `k` would have to be among them. -/
theorem MonoidalSubcategory.obj_ne_not_isFG :
    ¬ ∃ S : MonoidalSubcategory (ModuleCat.{u} k), S.obj = fun X => ¬ ModuleCat.isFG k X := by
  rintro ⟨S, hS⟩
  have h : S.obj (𝟙_ (ModuleCat.{u} k)) := S.obj.prop_unit
  rw [hS] at h
  exact h (inferInstance : Module.Finite k k)

/-- No monoidal subcategory has an empty class of morphisms: the identities belong to it. -/
theorem MonoidalSubcategory.hom_ne_bot :
    ¬ ∃ S : MonoidalSubcategory (ModuleCat.{u} k), S.hom = ⊥ := by
  rintro ⟨S, hS⟩
  have h : S.hom (𝟙 (𝟙_ S.obj.FullSubcategory)) := S.hom.id_mem _
  rw [hS] at h
  exact h

/-- The zero map between two finite-dimensional vector spaces is a morphism of their full
monoidal subcategory: a full subcategory keeps every morphism between its objects, not only the
isomorphisms. -/
theorem MonoidalSubcategory.full_isFG_hom_zero
    (X Y : (MonoidalSubcategory.full (ModuleCat.isFG.{u} k)).obj.FullSubcategory) :
    (MonoidalSubcategory.full (ModuleCat.isFG.{u} k)).hom
      (ObjectProperty.homMk (0 : X.obj ⟶ Y.obj)) :=
  trivial

end SubcategoryExamples

section EvenGraded

/-- The objects of even degree of `C_{ℤ/4}(ℤˣ)`: the objects `δ_0` and `δ_2`. -/
def evenGraded : ObjectProperty (TensorCat.DeltaCategory (Multiplicative (ZMod 4)) ℤˣ) :=
  fun X => X.as = Multiplicative.ofAdd 0 ∨ X.as = Multiplicative.ofAdd 2

/-- The objects of even degree contain the unit `δ_0` and are closed under tensor products. -/
instance evenGraded_isMonoidal : evenGraded.IsMonoidal where
  prop_unit := Or.inl rfl
  prop_tensor X Y hX hY := by
    change X.as * Y.as = Multiplicative.ofAdd 0 ∨ X.as * Y.as = Multiplicative.ofAdd 2
    rcases hX with hX | hX <;> rcases hY with hY | hY <;> rw [hX, hY] <;> decide

/-- The objects `δ_0` and `δ_2` of even degree form a full monoidal subcategory of
`C_{ℤ/4}(ℤˣ)`. It is proper: `δ_1` and `δ_3` are not in it. -/
theorem MonoidalSubcategory.full_evenGraded :
    (MonoidalSubcategory.full evenGraded).obj (.of (Multiplicative.ofAdd 0)) ∧
      (MonoidalSubcategory.full evenGraded).obj (.of (Multiplicative.ofAdd 2)) ∧
      ¬ (MonoidalSubcategory.full evenGraded).obj (.of (Multiplicative.ofAdd 1)) ∧
      ¬ (MonoidalSubcategory.full evenGraded).obj (.of (Multiplicative.ofAdd 3)) := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩ <;>
  · rintro (h | h) <;> exact absurd h (by decide)

end EvenGraded

section Core

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The class of all objects contains the unit and is closed under tensor products. -/
theorem top_isMonoidal : (⊤ : ObjectProperty C).IsMonoidal :=
  { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial }

attribute [local instance] top_isMonoidal

/-- All objects with the isomorphisms between them form a monoidal subcategory, which is not
full unless every morphism is invertible. -/
def MonoidalSubcategory.core : MonoidalSubcategory C where
  obj := ⊤
  hom := MorphismProperty.isomorphisms _
  isMonoidalStable :=
    { id_mem := fun X => (inferInstance : IsIso (𝟙 X))
      comp_mem := fun f g (_ : IsIso f) (_ : IsIso g) => (inferInstance : IsIso (f ≫ g))
      whiskerLeft := fun X _ _ g (_ : IsIso g) => (inferInstance : IsIso (X ◁ g))
      whiskerRight := fun f (_ : IsIso f) Y => (inferInstance : IsIso (f ▷ Y))
      associator_hom_mem := fun X Y Z => (inferInstance : IsIso (α_ X Y Z).hom)
      associator_inv_mem := fun X Y Z => (inferInstance : IsIso (α_ X Y Z).inv)
      leftUnitor_hom_mem := fun X => (inferInstance : IsIso (λ_ X).hom)
      leftUnitor_inv_mem := fun X => (inferInstance : IsIso (λ_ X).inv)
      rightUnitor_hom_mem := fun X => (inferInstance : IsIso (ρ_ X).hom)
      rightUnitor_inv_mem := fun X => (inferInstance : IsIso (ρ_ X).inv) }

/-- The monoidal subcategory of isomorphisms of the category of vector spaces is not full: the
zero endomorphism of `k` is not in it. -/
theorem MonoidalSubcategory.core_not_full (k : Type u) [Field k] :
    ¬ ∀ {X Y : (MonoidalSubcategory.core (ModuleCat.{u} k)).obj.FullSubcategory} (f : X ⟶ Y),
      (MonoidalSubcategory.core (ModuleCat.{u} k)).hom f := by
  intro h
  let X : (⊤ : ObjectProperty (ModuleCat.{u} k)).FullSubcategory := ⟨ModuleCat.of k k, trivial⟩
  let f : X ⟶ X := ObjectProperty.homMk (0 : X.obj ⟶ X.obj)
  have h1 : IsIso f := h f
  have h2 : IsIso ((⊤ : ObjectProperty (ModuleCat.{u} k)).ι.map f) := inferInstance
  have h3 : (0 : X.obj ⟶ X.obj) ≫ inv ((⊤ : ObjectProperty (ModuleCat.{u} k)).ι.map f) = 𝟙 X.obj :=
    IsIso.hom_inv_id ((⊤ : ObjectProperty (ModuleCat.{u} k)).ι.map f)
  rw [Limits.zero_comp] at h3
  have h4 := congrArg (fun g : X.obj ⟶ X.obj => g.hom (1 : k)) h3
  exact zero_ne_one h4

end Core


end CategoryTheory
