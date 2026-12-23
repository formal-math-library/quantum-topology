import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.Lemmas.TensorCat.FiberAction
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Models.TwoGroupoidActionModels
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for the objects and 1-morphisms of `Fus`

* Objects: `Fus.vec` (vector spaces), `Fus.vecG` (vector spaces graded by a finite group, with the
  convolution product), `Fus.repTwo` (representations of the group of order two) and, the unit
  object not being simple, `Vec ⊕ Vec`; `Fus.equivMultiFus` identifies the objects with the
  multifusion categories. A `FusionCat` is a finite semisimple tensor category with `End(𝟙) = k`,
  its unit object is simple and the tensor product of two objects that are not zero is not zero;
  `MultiFus.pair` (`Vec ⊕ Vec`), `MultiFus.realComplex` and `MultiFus.zero` are no `FusionCat`.
* Bimodule categories between multifusion categories: the regular one and the zero one; their
  morphism spaces are finite-dimensional, they have finitely many simple objects, the category of
  all vector spaces does not embed in them, and over a multifusion category with zero unit object,
  acting on either side, they have only zero objects.
* 1-morphisms: the regular bimodule `Fus.Hom.regular`, the zero bimodule `Fus.Hom.zero` and the
  fibre bimodule `Fus.Hom.fibre` from the representations of the group of order two to vector
  spaces; both actions of a 1-morphism are bilinear.
* `Fus.Hom.toBimodule` is a bijection onto the bimodule categories between the underlying
  multifusion categories.
-/

noncomputable section

universe w v u

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits

section Objects

open FusionBimodulePrep in
/-- The fusion category of finite-dimensional vector spaces over `k`. -/
def FusionCat.vec (k : Type w) [Field k] : FusionCat.{w, w, w + 1} k :=
  letI := fgModuleCatRigid_prep k
  letI := isFusionCategory_fgModuleCat_prepWitness k
  { carrier := FGModuleCat.{w} k }

/-- The fusion category of finite-dimensional vector spaces graded by a finite group `G`, with
the convolution product. -/
def FusionCat.vecG (k : Type w) [Field k] (G : Type) [Group G] [Finite G] :
    FusionCat.{w, w, w + 1} k :=
  letI := TwoGroupoidActionModels.isFusionCategory_groupGradedVec k (G := G)
  { carrier := GrFGModuleCat k G }

/-- The finite-dimensional vector spaces over `k`, as an object of `Fus`. -/
def Fus.vec (k : Type w) [Field k] : Fus.{w, w, w + 1} k :=
  (FusionCat.vec k).toFus

/-- The vector spaces graded by a finite group, as an object of `Fus`. -/
def Fus.vecG (k : Type w) [Field k] (G : Type) [Group G] [Finite G] : Fus.{w, w, w + 1} k :=
  (FusionCat.vecG k G).toFus

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.functorCategory_monoidalPreadditive TensorCat.functorCategory_monoidalLinear in
/-- `Vec ⊕ Vec`, the pairs of finite-dimensional vector spaces with the componentwise tensor
product: a multifusion category. -/
def MultiFus.pair (k : Type) [Field k] : MultiFus.{0, 0, 1} k :=
  letI := isMultifusionCategory_pair k
  { carrier := Discrete WalkingPair ⥤ FGModuleCat.{0} k }

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.fgModuleCat_monoidalLinear_of_algebra in
/-- The finite-dimensional complex vector spaces, as a multifusion category over the real
numbers. -/
def MultiFus.realComplex : MultiFus.{0, 0, 1} ℝ :=
  letI := isMultifusionCategory_real_complex
  { carrier := FGModuleCat.{0} ℂ }

/-- The zero category, a multifusion category over every field. -/
def MultiFus.zero (k : Type) [Field k] : MultiFus.{0, 0, 0} k :=
  letI := isMultifusionCategory_zeroCat k
  { carrier := TensorCat.ZeroCat.{0, 0} }

/-- The endomorphisms of the unit object of a fusion category are one-dimensional. -/
theorem FusionCat.finrank_end_tensorUnit {k : Type} [Field k] (A : FusionCat.{0, 0, 1} k) :
    Module.finrank k (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 1 :=
  A.isFusion.finrank_end_tensorUnit

variable {k : Type w} [Field k]

/-- Every endomorphism of the unit object of a fusion category is a scalar, and the unit object
is not zero. -/
theorem FusionCat.exists_smul_id_tensorUnit (A : FusionCat.{w, v, u} k) (f : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) :
    (∃ a : k, a • 𝟙 (𝟙_ A.carrier) = f) ∧ ¬ IsZero (𝟙_ A.carrier) :=
  ⟨IsFusionCategory.exists_smul_id_tensorUnit f, IsFusionCategory.not_isZero_tensorUnit (k := k)⟩

/-- The unit object of a fusion category is simple. -/
theorem FusionCat.simple_tensorUnit (A : FusionCat.{w, v, u} k) : Simple (𝟙_ A.carrier) :=
  @TensorCat.IsFusion.simple_unit k _ A.carrier _ _ _ _ (isFusionCategory_iff_isFusion.1 A.isFusion)

/-- In a fusion category the tensor product of two objects that are not zero is not zero. -/
theorem FusionCat.not_isZero_tensorObj (A : FusionCat.{w, v, u} k) {X Y : A.carrier} (hX : ¬ IsZero X)
    (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) :=
  @TensorCat.not_isZero_tensor_of_isFusion k _ A.carrier _ _ _ _
    (isFusionCategory_iff_isFusion.1 A.isFusion) X Y hX hY

/-- A fusion category is a tensor category (rigid, with bilinear tensor product and `End(𝟙) = k`)
that is finite and semisimple. -/
theorem FusionCat.isTensor_and_isFiniteAbelian_and_isSemisimple (A : FusionCat.{w, v, u} k) :
    TensorCat.IsTensor k A.carrier ∧ TensorCat.IsFiniteAbelian k A.carrier ∧
      TensorCat.IsSemisimple A.carrier :=
  isFusionCategory_iff_isTensor_and_isFiniteAbelian_and_isSemisimple.1 A.isFusion

/-- The objects of `Fus` are the multifusion categories: the same category with the same
structure. -/
def Fus.equivMultiFus : Fus.{w, v, u} k ≃ MultiFus.{w, v, u} k where
  toFun A := A.toMultiFus
  invFun A := ⟨A⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identification of `Fus` with `MultiFus` keeps the category. -/
theorem Fus.equivMultiFus_carrier (A : Fus.{w, v, u} k) :
    (Fus.equivMultiFus A).carrier = A.carrier :=
  rfl

/-- A multifusion category is a multitensor category that is finite and semisimple. -/
theorem MultiFus.isMultitensor_and_isFiniteAbelian_and_isSemisimple (A : MultiFus.{w, v, u} k) :
    TensorCat.IsMultitensor k A.carrier ∧ TensorCat.IsFiniteAbelian k A.carrier ∧
      TensorCat.IsSemisimple A.carrier :=
  isMultifusionCategory_iff_isMultitensor_and_isFiniteAbelian_and_isSemisimple.1 A.isMultifusion

/-- Among the multifusion categories, those underlying a fusion category are the ones whose unit
object has one-dimensional endomorphisms. -/
theorem MultiFus.exists_toMultiFus_eq_iff (A : MultiFus.{w, v, u} k) :
    (∃ F : FusionCat.{w, v, u} k, F.toFus.toMultiFus = A) ↔
      Module.finrank k (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 1 :=
  ⟨fun ⟨F, hF⟩ => hF ▸ F.isFusion.finrank_end_tensorUnit, fun h =>
    ⟨{ carrier := A.carrier
       isFusion := { toIsMultifusionCategory := A.isMultifusion, finrank_end_tensorUnit := h } },
      rfl⟩⟩

/-- The finite-dimensional vector spaces are a multifusion category with simple unit object and
one-dimensional endomorphisms of it, underlying a fusion category: having a simple unit is
allowed, and the characterisation `MultiFus.exists_toMultiFus_eq_iff` is not vacuous. -/
theorem MultiFus.exists_carrier_eq_fgModuleCat (k : Type) [Field k] :
    ∃ A : MultiFus.{0, 0, 1} k, A.carrier = FGModuleCat.{0} k ∧ Simple (𝟙_ A.carrier) ∧
      Module.finrank k (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 1 ∧
      ∃ F : FusionCat.{0, 0, 1} k, F.toFus.toMultiFus = A :=
  ⟨(Fus.vec k).toMultiFus, rfl, FusionCat.simple_tensorUnit (FusionCat.vec k),
    FusionCat.finrank_end_tensorUnit (FusionCat.vec k), FusionCat.vec k, rfl⟩

/-- The vector spaces graded by a finite group, with the convolution product, are a multifusion
category with one-dimensional endomorphisms of the unit object. -/
theorem MultiFus.exists_carrier_eq_groupGradedVec (k : Type) [Field k] (G : Type) [Group G]
    [Finite G] :
    ∃ A : MultiFus.{0, 0, 1} k, A.carrier = GrFGModuleCat k G ∧
      Module.finrank k (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 1 :=
  ⟨(Fus.vecG k G).toMultiFus, rfl, FusionCat.finrank_end_tensorUnit (FusionCat.vecG k G)⟩

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.functorCategory_monoidalPreadditive TensorCat.functorCategory_monoidalLinear in
/-- The endomorphisms of the unit object `(k, k)` of `Vec ⊕ Vec` are not one-dimensional. -/
theorem MultiFus.finrank_end_tensorUnit_pair (k : Type) [Field k] :
    Module.finrank k (𝟙_ (MultiFus.pair k).carrier ⟶ 𝟙_ (MultiFus.pair k).carrier) ≠ 1 :=
  fun h => not_isFusionCategory_pair k
    { toIsMultifusionCategory := isMultifusionCategory_pair k, finrank_end_tensorUnit := h }

/-- There is a multifusion category that is not fusion: the endomorphisms of its unit object
are not one-dimensional. -/
theorem MultiFus.exists_finrank_end_tensorUnit_ne_one :
    ∃ A : MultiFus.{0, 0, 1} ℚ, Module.finrank ℚ (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) ≠ 1 :=
  ⟨MultiFus.pair ℚ, MultiFus.finrank_end_tensorUnit_pair ℚ⟩

/-- `Vec ⊕ Vec` is not the multifusion category underlying a fusion category. -/
theorem FusionCat.toMultiFus_ne_pair {k : Type} [Field k] (A : FusionCat.{0, 0, 1} k) :
    A.toFus.toMultiFus ≠ MultiFus.pair k := fun h =>
  MultiFus.finrank_end_tensorUnit_pair k
    ((congrArg (fun X : MultiFus.{0, 0, 1} k => Module.finrank k (𝟙_ X.carrier ⟶ 𝟙_ X.carrier))
      h).symm.trans A.isFusion.finrank_end_tensorUnit)

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.fgModuleCat_monoidalLinear_of_algebra in
/-- The complex vector spaces over the real numbers are not the multifusion category underlying
a fusion category: the endomorphisms of the unit object are two-dimensional. -/
theorem FusionCat.toMultiFus_ne_realComplex (A : FusionCat.{0, 0, 1} ℝ) :
    A.toFus.toMultiFus ≠ MultiFus.realComplex := fun h =>
  not_isFusionCategory_real_complex
    { toIsMultifusionCategory := isMultifusionCategory_real_complex
      finrank_end_tensorUnit :=
        (congrArg (fun X : MultiFus.{0, 0, 1} ℝ => Module.finrank ℝ (𝟙_ X.carrier ⟶ 𝟙_ X.carrier))
          h).symm.trans A.isFusion.finrank_end_tensorUnit }

/-- The zero category is not the multifusion category underlying a fusion category. -/
theorem FusionCat.toMultiFus_ne_zero {k : Type} [Field k] (A : FusionCat.{0, 0, 0} k) :
    A.toFus.toMultiFus ≠ MultiFus.zero k := fun h =>
  not_isFusionCategory_zeroCat k
    { toIsMultifusionCategory := isMultifusionCategory_zeroCat k
      finrank_end_tensorUnit :=
        (congrArg (fun X : MultiFus.{0, 0, 0} k => Module.finrank k (𝟙_ X.carrier ⟶ 𝟙_ X.carrier))
          h).symm.trans A.isFusion.finrank_end_tensorUnit }

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory
  TensorCat.functorCategory_monoidalPreadditive TensorCat.functorCategory_monoidalLinear in
/-- `Vec ⊕ Vec` is an object of `Fus` whose unit object is not simple. -/
theorem Fus.exists_not_simple_tensorUnit :
    ∃ A : Fus.{0, 0, 1} ℚ, A.carrier = (Discrete WalkingPair ⥤ FGModuleCat.{0} ℚ) ∧
      ¬ Simple (𝟙_ A.carrier) :=
  ⟨Fus.equivMultiFus.symm (MultiFus.pair ℚ), rfl,
    TensorCat.pairFGModuleCat_not_simple_unit (k := ℚ)⟩

/-- There is an object of `Fus` whose unit object has endomorphisms other than the scalars. -/
theorem Fus.exists_finrank_end_tensorUnit_ne_one :
    ∃ A : Fus.{0, 0, 1} ℚ, Module.finrank ℚ (𝟙_ A.carrier ⟶ 𝟙_ A.carrier) ≠ 1 :=
  ⟨Fus.equivMultiFus.symm (MultiFus.pair ℚ), MultiFus.finrank_end_tensorUnit_pair ℚ⟩

end Objects

section OneMorphisms

variable {k : Type w} [Field k]

/-- The regular bimodule of a fusion category `A`: `A` acting on itself on both sides by the
tensor product, the identity 1-morphism of `A`. -/
def Fus.Hom.regular (A : Fus.{w, v, u} k) : A.Hom A where
  carrier := A.carrier
  bimodule := regularBimoduleAction
  isFiniteSemisimple :=
    { finiteDimensional_hom := A.isMultifusion.finiteDimensional_hom
      exists_iso_biproduct_simple := A.isMultifusion.exists_iso_biproduct_simple
      exists_simple_representatives := A.isMultifusion.exists_simple_representatives
      linear_left := fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.whiskerLeft_add _ _⟩,
        ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _⟩⟩
      linear_right := fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.add_whiskerRight _ _⟩,
        ⟨fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩⟩ }
  linear_right := ⟨fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.add_whiskerRight _ _⟩,
      ⟨fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩⟩,
    fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.whiskerLeft_add _ _⟩,
      ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _⟩⟩⟩

/-- The regular bimodule of a multifusion category. -/
def MultiFus.Bimodule.regular (A : MultiFus.{w, v, u} k) : A.Bimodule A where
  carrier := A.carrier
  bimodule := regularBimoduleAction
  isFiniteSemisimple :=
    { finiteDimensional_hom := A.isMultifusion.finiteDimensional_hom
      exists_iso_biproduct_simple := A.isMultifusion.exists_iso_biproduct_simple
      exists_simple_representatives := A.isMultifusion.exists_simple_representatives
      linear_left := fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.whiskerLeft_add _ _⟩,
        ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _⟩⟩
      linear_right := fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.add_whiskerRight _ _⟩,
        ⟨fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩⟩ }
  linear_right := ⟨fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.add_whiskerRight _ _⟩,
      ⟨fun _ _ => MonoidalLinear.smul_whiskerRight _ _ _⟩⟩,
    fun _ => ⟨⟨fun {_ _ _ _} => MonoidalPreadditive.whiskerLeft_add _ _⟩,
      ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul _ _ _⟩⟩⟩

open TensorCat in
/-- The zero bimodule between two multifusion categories: the zero category, on which every
object acts as the identity functor. -/
def MultiFus.Bimodule.zero (A B : MultiFus.{w, v, u} k) : A.Bimodule B :=
  letI : MonoidalLeftAction A.carrier ZeroCat.{v, u} := trivialLeftAction A.carrier ZeroCat
  letI : MonoidalRightAction B.carrier ZeroCat.{v, u} := trivialRightAction B.carrier ZeroCat
  { carrier := ZeroCat.{v, u}
    bimodule :=
      { middleAssoc := fun _ _ _ => ZeroCat.iso _ _
        middleAssoc_naturality_left := fun _ _ _ => Subsingleton.elim _ _
        middleAssoc_naturality_mid := fun _ _ _ _ _ => Subsingleton.elim _ _
        middleAssoc_naturality_right := fun _ _ _ _ _ => Subsingleton.elim _ _
        pentagon_left := fun _ _ _ _ => Subsingleton.elim _ _
        pentagon_right := fun _ _ _ _ => Subsingleton.elim _ _
        triangle_left := fun _ _ => Subsingleton.elim _ _
        triangle_right := fun _ _ => Subsingleton.elim _ _ }
    isFiniteSemisimple :=
      { finiteDimensional_hom := fun _ _ => inferInstanceAs (Module.Finite k PUnit.{v + 1})
        exists_iso_biproduct_simple := fun m => ⟨0, fun i => i.elim0, fun i => i.elim0,
          ⟨(ZeroCat.isZero m).iso (ZeroCat.isZero _)⟩⟩
        exists_simple_representatives := ⟨0, fun i => i.elim0,
          fun x _ => absurd (ZeroCat.isZero x) (Simple.not_isZero x)⟩
        linear_left := fun _ => ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩⟩
        linear_right := fun _ => ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩⟩ }
    linear_right := ⟨fun _ => ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩⟩,
      fun _ => ⟨⟨Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩⟩⟩ }

/-- Every bimodule category between the multifusion categories underlying two fusion categories
is a 1-morphism of `Fus`, with the same category and actions. -/
def Fus.Hom.ofBimodule {A B : Fus.{w, v, u} k} (M : A.toMultiFus.Bimodule B.toMultiFus) :
    A.Hom B where
  carrier := M.carrier
  left := M.left
  right := M.right
  bimodule := M.bimodule
  isFiniteSemisimple := M.isFiniteSemisimple
  linear_right := M.linear_right

/-- The zero bimodule between two fusion categories, the zero 1-morphism. -/
def Fus.Hom.zero (A B : Fus.{w, v, u} k) : A.Hom B :=
  Fus.Hom.ofBimodule (MultiFus.Bimodule.zero A.toMultiFus B.toMultiFus)

/-- Between any two fusion categories there is a 1-morphism all of whose objects are zero
objects. -/
theorem Fus.Hom.exists_forall_isZero {k : Type} [Field k] (A B : Fus.{0, 0, 1} k) :
    ∃ M : A.Hom B, ∀ m : M.carrier, IsZero m :=
  ⟨Fus.Hom.zero A B, fun m => TensorCat.ZeroCat.isZero m⟩

/-- Between any two multifusion categories there is a bimodule category all of whose objects
are zero objects. -/
theorem MultiFus.Bimodule.exists_forall_carrier_isZero {k : Type} [Field k]
    (A B : MultiFus.{0, 0, 1} k) :
    ∃ M : A.Bimodule B, ∀ m : M.carrier, IsZero m :=
  ⟨MultiFus.Bimodule.zero A B, fun m => TensorCat.ZeroCat.isZero m⟩

/-- In the regular bimodule both actions are the tensor product and the middle associativity
constraint is the associator. -/
theorem Fus.Hom.regular_actionObj (A : Fus.{w, v, u} k) (a b : A.carrier)
    (m : (Fus.Hom.regular A).carrier) :
    a ⊙ₗ m = MonoidalCategoryStruct.tensorObj (C := A.carrier) a m ∧
      m ⊙ᵣ b = MonoidalCategoryStruct.tensorObj (C := A.carrier) m b ∧
      (BimoduleAction.middleAssoc a m b).hom =
        (MonoidalCategoryStruct.associator (C := A.carrier) a m b).hom :=
  ⟨rfl, rfl, rfl⟩

section Bimodule

variable {A B : MultiFus.{w, v, u} k}

/-- The morphism spaces of a bimodule category between multifusion categories are
finite-dimensional, and both actions are additive in the object acted on. -/
theorem MultiFus.Bimodule.finite_hom (M : A.Bimodule B) (a : A.carrier) (b : B.carrier)
    {m n : M.carrier} (f g : m ⟶ n) :
    Module.Finite k (m ⟶ n) ∧ a ⊴ₗ (f + g) = a ⊴ₗ f + a ⊴ₗ g ∧
      (f + g) ⊵ᵣ b = f ⊵ᵣ b + g ⊵ᵣ b := by
  obtain ⟨h₁, -⟩ := M.isFiniteSemisimple.linear_left a
  obtain ⟨h₂, -⟩ := M.linear_right.1 b
  exact ⟨M.isFiniteSemisimple.finiteDimensional_hom m n, h₁.map_add, h₂.map_add⟩

/-- A bimodule category between multifusion categories has finitely many simple objects up to
isomorphism: in a sequence of simple objects two are isomorphic. -/
theorem MultiFus.Bimodule.exists_iso_of_simple (M : A.Bimodule B) (T : ℕ → M.carrier)
    (hT : ∀ j, Simple (T j)) : ∃ a b, a ≠ b ∧ Nonempty (T a ≅ T b) := by
  obtain ⟨n, S, hS⟩ := M.isFiniteSemisimple.exists_simple_representatives
  choose f hf using fun j => hS (T j) (hT j)
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact ⟨a, b, hab, ⟨(hf a).some ≪≫ eqToIso (congrArg S h) ≪≫ (hf b).some.symm⟩⟩

/-- The category of all vector spaces over `k` is not a bimodule category between multifusion
categories and does not embed in one: no `k`-linear functor from it to such a bimodule category
is faithful, because the endomorphisms of a space of infinite dimension are not
finite-dimensional. -/
theorem MultiFus.Bimodule.not_faithful_moduleCat (M : A.Bimodule B)
    (F : ModuleCat.{w} k ⥤ M.carrier) [F.Additive] [F.Linear k] : ¬ F.Faithful := by
  intro hF
  have h₁ : Module.Finite k (F.obj (ModuleCat.of k (ℕ →₀ k)) ⟶ F.obj (ModuleCat.of k (ℕ →₀ k))) :=
    M.isFiniteSemisimple.finiteDimensional_hom _ _
  have h₂ : Module.Finite k (ModuleCat.of k (ℕ →₀ k) ⟶ ModuleCat.of k (ℕ →₀ k)) :=
    Module.Finite.of_injective (F.mapLinearMap k) F.map_injective
  have h₃ : Module.Finite k (ℕ →₀ k) := by
    refine Module.Finite.of_injective
      ((ModuleCat.homLinearEquiv (S := k) (M := ModuleCat.of k (ℕ →₀ k))
        (N := ModuleCat.of k (ℕ →₀ k))).symm.toLinearMap ∘ₗ
          LinearMap.smulRightₗ (Finsupp.lapply (0 : ℕ))) fun v v' h => ?_
    have h' := congrArg (fun g : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) => g (Finsupp.single 0 1))
      ((ModuleCat.homLinearEquiv (S := k)).symm.injective h)
    simpa using h'
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

/-- A bimodule category on which a multifusion category with zero unit object acts from the right
has only zero objects: every object `m` is isomorphic to `m ⊙ᵣ 𝟙`, and the right action is
additive in the acting object. -/
theorem MultiFus.Bimodule.isZero_of_isZero_tensorUnit_right {k : Type} [Field k]
    {A B : MultiFus.{0, 0, 1} k} (h : IsZero (𝟙_ B.carrier)) (M : A.Bimodule B) (m : M.carrier) :
    IsZero m := by
  obtain ⟨_, -⟩ := M.linear_right.2 m
  exact ((MonoidalRightAction.actionLeft B.carrier m).map_isZero h).of_iso (ρᵣ m).symm

/-- A bimodule category on which a multifusion category with zero unit object acts from the left
has only zero objects. -/
theorem MultiFus.Bimodule.isZero_of_isZero_tensorUnit_left {k : Type} [Field k]
    {A B : MultiFus.{0, 0, 1} k} (h : IsZero (𝟙_ A.carrier)) (M : A.Bimodule B) (m : M.carrier) :
    IsZero m := by
  obtain ⟨_, -⟩ := M.isFiniteSemisimple.linear_right m
  exact ((MonoidalLeftAction.actionRight A.carrier m).map_isZero h).of_iso (λₗ m).symm

end Bimodule

variable {A B : Fus.{w, v, u} k}

/-- The left action of a 1-morphism is additive and `k`-linear in the acting object. -/
theorem Fus.Hom.actionHomLeft_add_smul (M : A.Hom B) {a a' : A.carrier} (f g : a ⟶ a') (r : k)
    (m : M.carrier) :
    (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m ∧ (r • f) ⊵ₗ m = r • f ⊵ₗ m := by
  obtain ⟨h₁, h₂⟩ := M.isFiniteSemisimple.linear_right m
  exact ⟨h₁.map_add, h₂.map_smul f r⟩

/-- The left action of a 1-morphism is additive and `k`-linear in the object acted on. -/
theorem Fus.Hom.actionHomRight_add_smul (M : A.Hom B) (a : A.carrier) {m m' : M.carrier}
    (f g : m ⟶ m') (r : k) :
    a ⊴ₗ (f + g) = a ⊴ₗ f + a ⊴ₗ g ∧ a ⊴ₗ (r • f) = r • a ⊴ₗ f := by
  obtain ⟨h₁, h₂⟩ := M.isFiniteSemisimple.linear_left a
  exact ⟨h₁.map_add, h₂.map_smul f r⟩

/-- The right action of a 1-morphism is additive and `k`-linear in the object acted on. -/
theorem Fus.Hom.rightActionHomLeft_add_smul (M : A.Hom B) {m m' : M.carrier} (f g : m ⟶ m')
    (r : k) (b : B.carrier) :
    (f + g) ⊵ᵣ b = f ⊵ᵣ b + g ⊵ᵣ b ∧ (r • f) ⊵ᵣ b = r • f ⊵ᵣ b := by
  obtain ⟨h₁, h₂⟩ := M.linear_right.1 b
  exact ⟨h₁.map_add, h₂.map_smul f r⟩

/-- The right action of a 1-morphism is additive and `k`-linear in the acting object. -/
theorem Fus.Hom.rightActionHomRight_add_smul (M : A.Hom B) (m : M.carrier) {b b' : B.carrier}
    (f g : b ⟶ b') (r : k) :
    m ⊴ᵣ (f + g) = m ⊴ᵣ f + m ⊴ᵣ g ∧ m ⊴ᵣ (r • f) = r • m ⊴ᵣ f := by
  obtain ⟨h₁, h₂⟩ := M.linear_right.2 m
  exact ⟨h₁.map_add, h₂.map_smul f r⟩

/-- The morphism spaces of a 1-morphism of `Fus` are finite-dimensional. -/
theorem Fus.Hom.finite_hom (M : A.Hom B) (m n : M.carrier) : Module.Finite k (m ⟶ n) :=
  M.isFiniteSemisimple.finiteDimensional_hom m n

/-- A 1-morphism of `Fus` has finitely many simple objects up to isomorphism: in a sequence of
simple objects two are isomorphic. -/
theorem Fus.Hom.exists_iso_of_simple (M : A.Hom B) (T : ℕ → M.carrier) (hT : ∀ j, Simple (T j)) :
    ∃ a b, a ≠ b ∧ Nonempty (T a ≅ T b) :=
  M.toBimodule.exists_iso_of_simple T hT

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- Semisimplicity: every nonzero object of a 1-morphism of `Fus` receives a nonzero morphism
from a simple object. -/
theorem Fus.Hom.exists_simple_hom_ne_zero (M : A.Hom B) (m : M.carrier) (hm : ¬ IsZero m) :
    ∃ (S : M.carrier) (f : S ⟶ m), Simple S ∧ f ≠ 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := M.isFiniteSemisimple.exists_iso_biproduct_simple m
  by_contra! H
  have H' : ∀ j, biproduct.ι S j ≫ e.inv = 0 := fun j => H _ _ (hS j)
  apply hm
  rw [IsZero.iff_id_eq_zero]
  have : e.hom ≫ (∑ j, biproduct.π S j ≫ biproduct.ι S j) ≫ e.inv = 0 := by
    simp only [Preadditive.sum_comp, Category.assoc, H', comp_zero, Finset.sum_const_zero]
  simpa [biproduct.total] using this

/-- The category of all vector spaces over `k` is not a 1-morphism of `Fus` and does not embed
in one: no `k`-linear functor from it to a 1-morphism is faithful. -/
theorem Fus.Hom.not_faithful_moduleCat (M : A.Hom B) (F : ModuleCat.{w} k ⥤ M.carrier)
    [hF : F.Additive] [hF' : F.Linear k] : ¬ F.Faithful :=
  @MultiFus.Bimodule.not_faithful_moduleCat k _ _ _ M.toBimodule F hF hF'

/-- A bimodule category between the multifusion categories underlying two fusion categories,
made into a 1-morphism of `Fus` and back, is unchanged. -/
theorem Fus.Hom.toBimodule_ofBimodule (N : A.toMultiFus.Bimodule B.toMultiFus) :
    (Fus.Hom.ofBimodule N).toBimodule = N :=
  rfl

/-- `Fus.Hom.toBimodule` is a bijection from the 1-morphisms `A → B` of `Fus` to the bimodule
categories between the underlying multifusion categories: `Fus` is full on 1-morphisms. -/
theorem Fus.Hom.toBimodule_bijective :
    Function.Bijective (Fus.Hom.toBimodule (A := A) (B := B)) :=
  ⟨fun _ _ h => congrArg Fus.Hom.ofBimodule h, fun N => ⟨Fus.Hom.ofBimodule N, rfl⟩⟩

/-- Every bimodule category between the multifusion categories underlying two fusion categories
comes from a 1-morphism of `Fus`. -/
theorem Fus.Hom.toBimodule_surjective {k : Type} [Field k] {A B : Fus.{0, 0, 1} k} :
    Function.Surjective (Fus.Hom.toBimodule (A := A) (B := B)) :=
  fun N => ⟨Fus.Hom.ofBimodule N, rfl⟩

/-- `Fus.Hom.toBimodule` keeps the category, and sends the regular and the zero bimodule to the
regular and the zero bimodule. -/
theorem Fus.Hom.toBimodule_carrier (M : A.Hom B) :
    M.toBimodule.carrier = M.carrier ∧
      (Fus.Hom.regular A).toBimodule = MultiFus.Bimodule.regular A.toMultiFus ∧
      (Fus.Hom.zero A B).toBimodule = MultiFus.Bimodule.zero A.toMultiFus B.toMultiFus :=
  ⟨rfl, rfl, rfl⟩

end OneMorphisms

section Fibre

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory in
/-- The fusion category of the finite-dimensional representations of the group of order two
over a field of characteristic zero. -/
def Fus.repTwo (k : Type) [Field k] [CharZero k] : Fus.{0, 0, 1} k :=
  letI : IsMultifusionCategory k (FDRep k ℤˣ) :=
    (isFusionCategory_fdRep_intUnits k two_ne_zero).toIsMultifusionCategory
  { carrier := FDRep k ℤˣ }

open FusionBimodulePrep in
/-- Vector spaces as a bimodule category from the representations of the group of order two to
vector spaces: a representation acts on the left through its underlying space, the fibre
functor, and a vector space acts on the right by the tensor product. -/
def Fus.Hom.fibre (k : Type) [Field k] [CharZero k] : (Fus.repTwo k).Hom (Fus.vec k) :=
  letI := fgModuleCatRigid_prep k
  have hV := isFusionCategory_fgModuleCat_prepWitness k
  letI : MonoidalLeftAction (Fus.repTwo k).carrier (FGModuleCat.{0} k) :=
    TensorCat.fiberAction (FGModuleCat.{0} k) ℤˣ
  letI : MonoidalRightAction (Fus.vec k).carrier (FGModuleCat.{0} k) :=
    inferInstanceAs (MonoidalRightAction (FGModuleCat.{0} k) (FGModuleCat.{0} k))
  { carrier := FGModuleCat.{0} k
    bimodule :=
      { middleAssoc := fun V m b =>
          MonoidalCategoryStruct.associator (C := FGModuleCat.{0} k) V.V m b
        middleAssoc_naturality_left := fun f m b =>
          associator_naturality_left (C := FGModuleCat.{0} k) f.hom m b
        middleAssoc_naturality_mid := fun V m m' g b =>
          associator_naturality_middle (C := FGModuleCat.{0} k) V.V g b
        middleAssoc_naturality_right := fun V m b b' h =>
          associator_naturality_right (C := FGModuleCat.{0} k) V.V m h
        pentagon_left := fun V V' m b =>
          (pentagon (C := FGModuleCat.{0} k) V.V V'.V m b).symm
        pentagon_right := fun V m b b' => by
          change (α_ V.V m (b ⊗ b')).hom ≫ V.V ◁ (α_ m b b').inv =
            (α_ (V.V ⊗ m) b b').inv ≫ (α_ V.V m b).hom ▷ b' ≫ (α_ V.V (m ⊗ b) b').hom
          monoidal
        triangle_left := fun m b => by
          change (α_ (𝟙_ (FGModuleCat.{0} k)) m b).hom ≫ (λ_ (m ⊗ b)).hom = (λ_ m).hom ▷ b
          monoidal
        triangle_right := fun V m => by
          change (α_ V.V m (𝟙_ (FGModuleCat.{0} k))).hom ≫ V.V ◁ (ρ_ m).hom = (ρ_ (V.V ⊗ m)).hom
          monoidal }
    isFiniteSemisimple :=
      { finiteDimensional_hom := hV.finiteDimensional_hom
        exists_iso_biproduct_simple := hV.exists_iso_biproduct_simple
        exists_simple_representatives := hV.exists_simple_representatives
        linear_left := fun V => ⟨⟨fun {_ _ _ _} =>
            MonoidalPreadditive.whiskerLeft_add (C := FGModuleCat.{0} k) _ _⟩,
          ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul (C := FGModuleCat.{0} k) _ _ _⟩⟩
        linear_right := fun m => ⟨⟨fun {_ _ _ _} =>
            MonoidalPreadditive.add_whiskerRight (C := FGModuleCat.{0} k) _ _⟩,
          ⟨fun _ _ => MonoidalLinear.smul_whiskerRight (C := FGModuleCat.{0} k) _ _ _⟩⟩ }
    linear_right := ⟨fun _ => ⟨⟨fun {_ _ _ _} =>
          MonoidalPreadditive.add_whiskerRight (C := FGModuleCat.{0} k) _ _⟩,
        ⟨fun _ _ => MonoidalLinear.smul_whiskerRight (C := FGModuleCat.{0} k) _ _ _⟩⟩,
      fun _ => ⟨⟨fun {_ _ _ _} =>
          MonoidalPreadditive.whiskerLeft_add (C := FGModuleCat.{0} k) _ _⟩,
        ⟨fun _ _ => MonoidalLinear.whiskerLeft_smul (C := FGModuleCat.{0} k) _ _ _⟩⟩⟩ }

/-- In the fibre bimodule a representation acts on the left by the tensor product with its
underlying space and a vector space acts on the right by the tensor product; the middle
associativity constraint is the associator of vector spaces. -/
theorem Fus.Hom.fibre_actionObj (k : Type) [Field k] [CharZero k] (V : (Fus.repTwo k).carrier)
    (m : (Fus.Hom.fibre k).carrier) (W : (Fus.vec k).carrier) :
    V ⊙ₗ m = MonoidalCategoryStruct.tensorObj (C := FGModuleCat.{0} k)
        (show FDRep k ℤˣ from V).V m ∧
      m ⊙ᵣ W = MonoidalCategoryStruct.tensorObj (C := FGModuleCat.{0} k) m W ∧
      (BimoduleAction.middleAssoc V m W).hom =
        (MonoidalCategoryStruct.associator (C := FGModuleCat.{0} k)
          (show FDRep k ℤˣ from V).V m W).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The left action of the fibre bimodule only sees the underlying space of a representation:
representations with isomorphic underlying spaces act by isomorphic objects. -/
theorem Fus.Hom.fibre_nonempty_iso (k : Type) [Field k] [CharZero k]
    (V W : (Fus.repTwo k).carrier)
    (e : (show FDRep k ℤˣ from V).V ≅ (show FDRep k ℤˣ from W).V)
    (m : (Fus.Hom.fibre k).carrier) : Nonempty (V ⊙ₗ m ≅ W ⊙ₗ m) :=
  ⟨whiskerRightIso (C := FGModuleCat.{0} k) e m⟩

/-- The fibre bimodule is not zero: it has an object that is not a zero object. -/
theorem Fus.Hom.fibre_not_isZero (k : Type) [Field k] [CharZero k] :
    ∃ m : (Fus.Hom.fibre k).carrier, ¬ IsZero m :=
  ⟨𝟙_ (Fus.vec k).carrier,
    IsFusionCategory.not_isZero_tensorUnit (k := k) (C := (FusionCat.vec k).carrier)⟩

end Fibre

end CategoryTheory

end

section RexTensor

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RexCat

/-- The finite-dimensional rational vector spaces, as an object of `RexCat`. -/
def fgVec : RexCat.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ

/-- For the monoidal structure given by the direct sum, tensoring with a nonzero object does not
send zero to zero, so it is not bilinear: no tensor category. -/
theorem not_isTensorCategory_coprod :
    letI : MonoidalCategory fgVec := monoidalOfHasFiniteCoproducts _
    ¬ IsTensorCategory ℚ fgVec := by
  let _ : MonoidalCategory fgVec := monoidalOfHasFiniteCoproducts _
  intro h
  let V : fgVec := (FGModuleCat.of ℚ ℚ : FGModuleCat.{0} ℚ)
  have hadd := (h.isBilinear_tensor.1 V).1
  have h0 : V ◁ (0 : V ⟶ V) = 0 := (((curriedTensor fgVec.carrier).obj V)).map_zero V V
  have h1 : (coprod.inl : V ⟶ V ⨿ V) ≫ coprod.map (𝟙 V) (0 : V ⟶ V) = coprod.inl ≫ 0 :=
    congrArg (fun f => coprod.inl ≫ f) h0
  rw [coprod.inl_map, Category.id_comp, comp_zero] at h1
  have h2 : 𝟙 V = 0 := by
    have := congrArg (· ≫ coprod.desc (𝟙 V) (0 : V ⟶ V)) h1
    rw [coprod.inl_desc, zero_comp] at this
    exact this
  have h3 := congrArg (fun f : (FGModuleCat.of ℚ ℚ : FGModuleCat.{0} ℚ) ⟶
      FGModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h2
  exact one_ne_zero h3

/-- Tensoring with a finite-dimensional vector space, on either side, is linear and right
exact. -/
theorem fgVec_tensor_bilinear (X : FGModuleCat.{0} ℚ) :
    ((tensorLeft X).Additive ∧ (tensorLeft X).Linear ℚ ∧ PreservesFiniteColimits (tensorLeft X)) ∧
      (tensorRight X).Additive ∧ (tensorRight X).Linear ℚ ∧
        PreservesFiniteColimits (tensorRight X) := by
  let _ : RigidCategory (FGModuleCat.{0} ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance,
    inferInstance⟩

/-- The usual tensor product of finite-dimensional vector spaces makes a tensor category. -/
theorem isTensorCategory_fgVec :
    letI : MonoidalCategory fgVec := inferInstanceAs (MonoidalCategory (FGModuleCat.{0} ℚ))
    IsTensorCategory ℚ fgVec := by
  let _ : MonoidalCategory fgVec := inferInstanceAs (MonoidalCategory (FGModuleCat.{0} ℚ))
  exact ⟨fun X => (fgVec_tensor_bilinear X).1, fun Y => (fgVec_tensor_bilinear Y).2⟩

end CategoryTheory.RexCat

end RexTensor
