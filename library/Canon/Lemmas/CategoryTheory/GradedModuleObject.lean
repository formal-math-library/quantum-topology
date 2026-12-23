import Canon.Algebra.Module.GradedModule.TensorHom
import Canon.Lemmas.PrTensor.GradedVect
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Graded modules as an additive monoidal category

For a commutative ring `k` and a commutative additive monoid `I`, the `k`-modules graded by `I`
are Mathlib's `GradedObject I (ModuleCat k)`: a family `(X i)` of `k`-modules, with the families
of linear maps `X i ⟶ Y i` as morphisms. Mathlib's tensor product is
`(X ⊗ Y) n = ⨁_{i + j = n} X i ⊗ Y j`, with unit `k` in degree `0`. For `k = ℤ` these are the
graded abelian groups.

This file collects what the bicategory of monoids and bimodules of this category needs.

* `GradedModuleObject.hasCoequalizers`: coequalizers exist, degree by degree.
* `GradedModuleObject.tensorLeftAdjunction`: `X ⊗ -` is left adjoint to the internal Hom
  `Z ↦ (∏ i, Hom (X i, Z (i + j)))_j`; so `X ⊗ -` and `- ⊗ X` preserve colimits.
* `GradedModuleObject.monoidalPreadditive`: with morphisms added degree by degree, the tensor
  product of morphisms is additive in each variable.
* `GradedModuleObject.hasFiniteBiproducts`: finite direct sums exist, degree by degree.

The sum of two morphisms is `PrTensorLemmas.gradedObjectPreadditive`, which is no global
instance; the two statements about it take it as a local instance, and so does a file that uses
them.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradedModuleObject

variable {k : Type} [CommRing k] {I : Type} [AddCommMonoid I] [DecidableEq I]

/-- Graded modules have coequalizers: a colimit of graded objects is computed in each
degree. -/
instance hasCoequalizers : HasCoequalizers (GradedObject I (ModuleCat.{0} k)) :=
  ⟨fun F => pi.hasColimit_of_hasColimit_comp_eval (F := F)⟩

/-- The internal Hom out of a graded module `X`: in degree `j` it is the product over `i` of
the modules of linear maps `X i ⟶ Z (i + j)`. -/
noncomputable def internalHom (X : GradedObject I (ModuleCat.{0} k)) :
    GradedObject I (ModuleCat.{0} k) ⥤ GradedObject I (ModuleCat.{0} k) where
  obj Z j := ∏ᶜ (fun i : I => (ihom (X i)).obj (Z (i + j)))
  map f j := Limits.Pi.map (fun i => (ihom (X i)).map (f (i + j)))

/-- The map `X ⊗ Y ⟶ Z` of graded modules that corresponds to a map from `Y` to the internal
Hom from `X` to `Z`: on the summand `X i ⊗ Y j` it is the uncurried component. -/
noncomputable def tensorLeftDesc (X Y Z : GradedObject I (ModuleCat.{0} k))
    (g : Y ⟶ (internalHom X).obj Z) : (tensorLeft X).obj Y ⟶ Z :=
  fun n => GradedObject.Monoidal.tensorObjDesc (fun i j h =>
    MonoidalClosed.uncurry (g j ≫ Pi.π _ i) ≫ eqToHom (by rw [h]))

/-- The restriction of `tensorLeftDesc` to the summand `X i ⊗ Y j`. -/
lemma ι_tensorLeftDesc (X Y Z : GradedObject I (ModuleCat.{0} k))
    (g : Y ⟶ (internalHom X).obj Z) (i j n : I) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj X Y i j n h ≫ tensorLeftDesc X Y Z g n =
      MonoidalClosed.uncurry (g j ≫ Pi.π (fun i => (ihom (X i)).obj (Z (i + j))) i) ≫
        eqToHom (by rw [h]) := by
  simp [tensorLeftDesc]

/-- Tensoring on the left with a graded module `X` is left adjoint to the internal Hom out of
`X`. -/
noncomputable def tensorLeftAdjunction (X : GradedObject I (ModuleCat.{0} k)) :
    tensorLeft X ⊣ internalHom X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z =>
        { toFun := fun f j => Pi.lift (fun i =>
            MonoidalClosed.curry (GradedObject.Monoidal.ιTensorObj X Y i j (i + j) rfl ≫ f (i + j)))
          invFun := tensorLeftDesc X Y Z
          left_inv := by
            intro f
            funext n
            apply GradedObject.Monoidal.tensorObj_ext
            intro i j h
            erw [ι_tensorLeftDesc]
            cases h
            erw [Limits.Pi.lift_π]
            simp
          right_inv := by
            intro g
            funext j
            apply Pi.hom_ext
            intro i
            simp [tensorLeftDesc]
            rfl }
      homEquiv_naturality_left_symm := by
        intro Y Y' Z f g
        show tensorLeftDesc X Y Z (f ≫ g) = (tensorLeft X).map f ≫ tensorLeftDesc X Y' Z g
        funext n
        apply GradedObject.Monoidal.tensorObj_ext
        intro i j h
        rw [ι_tensorLeftDesc, Pi.comp_apply]
        erw [GradedObject.Monoidal.ι_tensorHom_assoc]
        rw [ι_tensorLeftDesc]
        simp [MonoidalClosed.uncurry_eq]
        erw [← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
      homEquiv_naturality_right := by
        intro Y Z Z' f g
        funext j
        apply Pi.hom_ext
        intro i
        dsimp only [Equiv.coe_fn_mk, internalHom]
        rw [Pi.comp_apply, Category.assoc]
        erw [Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
        rw [Pi.comp_apply, ← MonoidalClosed.curry_natural_right, Category.assoc] }

/-- Tensoring on the left with a graded module preserves colimits: it is a left adjoint. -/
instance preservesColimitsOfSize_tensorLeft (X : GradedObject I (ModuleCat.{0} k)) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (tensorLeftAdjunction X).leftAdjoint_preservesColimits

/-- Tensoring on the right with a graded module preserves colimits: by the symmetry it is
isomorphic to tensoring on the left. -/
instance preservesColimitsOfSize_tensorRight (X : GradedObject I (ModuleCat.{0} k)) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

section Additive

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

/-- With morphisms of graded modules added degree by degree, the tensor product of morphisms
is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive (GradedObject I (ModuleCat.{0} k)) where
  whiskerLeft_zero := by
    intro X Y Z
    funext n
    apply GradedObject.Monoidal.tensorObj_ext
    intro i j h
    erw [GradedObject.Monoidal.ι_tensorHom]
    simp
  zero_whiskerRight := by
    intro X Y Z
    funext n
    apply GradedObject.Monoidal.tensorObj_ext
    intro i j h
    erw [GradedObject.Monoidal.ι_tensorHom]
    simp
  whiskerLeft_add := by
    intro X Y Z f g
    funext n
    apply GradedObject.Monoidal.tensorObj_ext
    intro i j h
    have e1 : (X ◁ f + X ◁ g) n = (X ◁ f) n + (X ◁ g) n := rfl
    have e2 : (f + g) j = f j + g j := rfl
    erw [GradedObject.Monoidal.ι_tensorHom]
    rw [e1, Preadditive.comp_add]
    erw [GradedObject.Monoidal.ι_tensorHom, GradedObject.Monoidal.ι_tensorHom]
    simp [e2, Preadditive.add_comp]
  add_whiskerRight := by
    intro X Y Z f g
    funext n
    apply GradedObject.Monoidal.tensorObj_ext
    intro i j h
    have e1 : (f ▷ X + g ▷ X) n = (f ▷ X) n + (g ▷ X) n := rfl
    have e2 : (f + g) i = f i + g i := rfl
    erw [GradedObject.Monoidal.ι_tensorHom]
    rw [e1, Preadditive.comp_add]
    erw [GradedObject.Monoidal.ι_tensorHom, GradedObject.Monoidal.ι_tensorHom]
    simp [e2, Preadditive.add_comp]

omit [AddCommMonoid I] [DecidableEq I] in
/-- Graded modules have finite direct sums, computed degree by degree. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts (GradedObject I (ModuleCat.{0} k)) :=
  haveI : HasFiniteProducts (GradedObject I (ModuleCat.{0} k)) :=
    ⟨fun _ => ⟨fun F => pi.hasLimit_of_hasLimit_comp_eval (F := F)⟩⟩
  HasFiniteBiproducts.of_hasFiniteProducts

end Additive

end CategoryTheory.GradedModuleObject
