import Canon.CategoryTheory.Monoidal.Fusion.SemisimpleTensor
import Canon.Lemmas.CategoryTheory.Monoidal.GradedVecCartesian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for semisimple tensor categories

* `Laws`: consequences of bilinearity that hold in every semisimple tensor category.
* `Coherence`: the pentagon and triangle equations in the form of the source.
* `Mathlib`: a semisimple tensor category is a monoidal structure on `Vec_M` that is
  `MonoidalPreadditive` and `MonoidalLinear ℂ`.
* `Pointwise`: the example `(X ✷ Y)_a = X_a ⊗ Y_a` for a finite label set, with its fusion rules.
* `DirectSum`: the direct-sum tensor structure on `Vec_M` is not semisimple.
-/

namespace CategoryTheory.SemisimpleTensorSanity

open CategoryTheory MonoidalCategory gradedVecCategories

universe w v

section Laws

variable {M : Type w} (S : SemisimpleTensorCategory.{w, v} M)

/-- The product of a zero morphism with any morphism is zero. -/
theorem zero_tensorHom {A A' B B' : (gradedVecCategories.{w, v} M).2} (g : B ⟶ B') :
    S.tensorHom (0 : A ⟶ A') g = 0 := by
  have h := S.add_smul_tensorHom (0 : A ⟶ A') 0 g 0 0
  simp only [zero_smul, add_zero] at h
  exact h

/-- The product of any morphism with a zero morphism is zero. -/
theorem tensorHom_zero {A A' B B' : (gradedVecCategories.{w, v} M).2} (f : A ⟶ A') :
    S.tensorHom f (0 : B ⟶ B') = 0 := by
  have h := S.tensorHom_add_smul f (0 : B ⟶ B') 0 0 0
  simp only [zero_smul, add_zero] at h
  exact h

/-- The product is additive in its first argument. -/
theorem add_tensorHom {A A' B B' : (gradedVecCategories.{w, v} M).2} (f f' : A ⟶ A')
    (g : B ⟶ B') : S.tensorHom (f + f') g = S.tensorHom f g + S.tensorHom f' g := by
  simpa using S.add_smul_tensorHom f f' g 1 1

/-- The product is additive in its second argument. -/
theorem tensorHom_add {A A' B B' : (gradedVecCategories.{w, v} M).2} (f : A ⟶ A')
    (g g' : B ⟶ B') : S.tensorHom f (g + g') = S.tensorHom f g + S.tensorHom f g' := by
  simpa using S.tensorHom_add_smul f g g' 1 1

/-- Scalars come out of both arguments of the product, and multiply. -/
theorem smul_tensorHom_smul {A A' B B' : (gradedVecCategories.{w, v} M).2} (c d : ℂ)
    (f : A ⟶ A') (g : B ⟶ B') : S.tensorHom (c • f) (d • g) = (c * d) • S.tensorHom f g := by
  have h1 := S.add_smul_tensorHom f 0 (d • g) c 0
  have h2 := S.tensorHom_add_smul f g 0 d 0
  simp only [zero_smul, add_zero] at h1 h2
  rw [h1, h2, smul_smul]

/-- The product of differences of morphisms expands bilinearly. -/
theorem sub_tensorHom_sub {A A' B B' : (gradedVecCategories.{w, v} M).2} (f f' : A ⟶ A')
    (g g' : B ⟶ B') :
    S.tensorHom (f - f') (g - g') =
      S.tensorHom f g - S.tensorHom f g' - S.tensorHom f' g + S.tensorHom f' g' := by
  have h1 := S.add_smul_tensorHom f f' (g - g') 1 (-1)
  have h2 := S.tensorHom_add_smul f g g' 1 (-1)
  have h3 := S.tensorHom_add_smul f' g g' 1 (-1)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3
  rw [h1, h2, h3]
  abel

end Laws

section Coherence

variable {M : Type w} (S : SemisimpleTensorCategory.{w, v} M)

/-- The pentagon equation in the source's form, for the associativity isomorphism
`F_{A,B,C} = (S.associator A B C).hom`:
`F_{X,Y,Z✷W} ∘ F_{X✷Y,Z,W} = (id_X ✷ F_{Y,Z,W}) ∘ F_{X,Y✷Z,W} ∘ (F_{X,Y,Z} ✷ id_W)`. -/
theorem pentagon_source_form (X Y Z W : (gradedVecCategories.{w, v} M).2) :
    (S.associator (S.tensorObj X Y) Z W).hom ≫ (S.associator X Y (S.tensorObj Z W)).hom =
      S.tensorHom (S.associator X Y Z).hom (𝟙 W) ≫ (S.associator X (S.tensorObj Y Z) W).hom ≫
        S.tensorHom (𝟙 X) (S.associator Y Z W).hom := by
  let _ := S.toMonoidalCategory
  change (α_ (X ⊗ Y) Z W).hom ≫ (α_ X Y (Z ⊗ W)).hom =
    ((α_ X Y Z).hom ⊗ₘ 𝟙 W) ≫ (α_ X (Y ⊗ Z) W).hom ≫ (𝟙 X ⊗ₘ (α_ Y Z W).hom)
  rw [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon]

/-- The triangle equation in the source's form, for the unit isomorphisms
`α_X = (S.rightUnitor X).inv : X ⟶ X ✷ 1` and `β_W = (S.leftUnitor W).inv : W ⟶ 1 ✷ W`:
`F_{X,1,W} ∘ (α_X ✷ id_W) = id_X ✷ β_W`. -/
theorem triangle_source_form (X W : (gradedVecCategories.{w, v} M).2) :
    S.tensorHom (S.rightUnitor X).inv (𝟙 W) ≫ (S.associator X S.tensorUnit W).hom =
      S.tensorHom (𝟙 X) (S.leftUnitor W).inv := by
  let _ := S.toMonoidalCategory
  change ((ρ_ X).inv ⊗ₘ 𝟙 W) ≫ (α_ X (𝟙_ (gradedVecCategories.{w, v} M).2) W).hom =
    𝟙 X ⊗ₘ (λ_ W).inv
  rw [tensorHom_id, id_tensorHom]
  exact triangle_assoc_comp_right_inv X W

/-- The product is a functor of two variables: it preserves composition and identities. -/
theorem tensorHom_comp_source_form {A A' A'' B B' B'' : (gradedVecCategories.{w, v} M).2}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    S.tensorHom (f ≫ f') (g ≫ g') = S.tensorHom f g ≫ S.tensorHom f' g' ∧
      S.tensorHom (𝟙 A) (𝟙 B) = 𝟙 (S.tensorObj A B) :=
  ⟨(S.tensorHom_comp_tensorHom f g f' g').symm, S.id_tensorHom_id A B⟩

end Coherence

section Mathlib

variable {M : Type w}

/-- The product of a semisimple tensor category is additive in Mathlib's sense. -/
theorem monoidalPreadditive (S : SemisimpleTensorCategory.{w, v} M) :
    @MonoidalPreadditive (gradedVecCategories.{w, v} M).2 _ _ S.toMonoidalCategory :=
  letI := S.toMonoidalCategory
  { whiskerLeft_zero := by
      intro X Y Z
      rw [← id_tensorHom]
      exact tensorHom_zero S _
    zero_whiskerRight := by
      intro X Y Z
      rw [← tensorHom_id]
      exact zero_tensorHom S _
    whiskerLeft_add := by
      intro X Y Z f g
      rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom]
      exact tensorHom_add S _ _ _
    add_whiskerRight := by
      intro X Y Z f g
      rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id]
      exact add_tensorHom S _ _ _ }

/-- The product of a semisimple tensor category is `ℂ`-linear in Mathlib's sense. -/
theorem monoidalLinear (S : SemisimpleTensorCategory.{w, v} M) :
    @MonoidalLinear ℂ _ (gradedVecCategories.{w, v} M).2 _ _ _ S.toMonoidalCategory
      (monoidalPreadditive S) :=
  letI := S.toMonoidalCategory
  @MonoidalLinear.mk ℂ _ (gradedVecCategories.{w, v} M).2 _ _ _ _ (monoidalPreadditive S)
    (by
      intro X Y Z r f
      rw [← id_tensorHom, ← id_tensorHom]
      simpa using smul_tensorHom_smul S 1 r (𝟙 X) f)
    (by
      intro r Y Z f X
      rw [← tensorHom_id, ← tensorHom_id]
      simpa using smul_tensorHom_smul S r 1 f (𝟙 X))

/-- In a monoidal category whose product is additive and `ℂ`-linear in Mathlib's sense, the
product is `ℂ`-linear in its first argument. -/
theorem add_smul_tensorHom_of_monoidalLinear {C : Type*} [Category C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {A A' B B' : C} (f f' : A ⟶ A') (g : B ⟶ B') (c d : ℂ) :
    (c • f + d • f') ⊗ₘ g = c • (f ⊗ₘ g) + d • (f' ⊗ₘ g) := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Linear.smul_comp]

/-- In a monoidal category whose product is additive and `ℂ`-linear in Mathlib's sense, the
product is `ℂ`-linear in its second argument. -/
theorem tensorHom_add_smul_of_monoidalLinear {C : Type*} [Category C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {A A' B B' : C} (f : A ⟶ A') (g g' : B ⟶ B') (c d : ℂ) :
    f ⊗ₘ (c • g + d • g') = c • (f ⊗ₘ g) + d • (f ⊗ₘ g') := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
    MonoidalLinear.whiskerLeft_smul, Preadditive.comp_add, Linear.comp_smul]

/-- Conversely, a monoidal structure on `Vec_M` whose product is additive and `ℂ`-linear in
Mathlib's sense is a semisimple tensor category. -/
def ofMonoidalLinear (𝒞 : MonoidalCategory (gradedVecCategories.{w, v} M).2)
    [MonoidalPreadditive (gradedVecCategories.{w, v} M).2]
    [MonoidalLinear ℂ (gradedVecCategories.{w, v} M).2] :
    SemisimpleTensorCategory.{w, v} M where
  toMonoidalCategory := 𝒞
  add_smul_tensorHom := add_smul_tensorHom_of_monoidalLinear
  tensorHom_add_smul := tensorHom_add_smul_of_monoidalLinear

/-- The semisimple tensor category built from Mathlib's classes has the given monoidal
structure. -/
theorem ofMonoidalLinear_toMonoidalCategory (𝒞 : MonoidalCategory (gradedVecCategories.{w, v} M).2)
    [MonoidalPreadditive (gradedVecCategories.{w, v} M).2]
    [MonoidalLinear ℂ (gradedVecCategories.{w, v} M).2] :
    (ofMonoidalLinear 𝒞).toMonoidalCategory = 𝒞 :=
  rfl

end Mathlib

section Pointwise

variable (M : Type w) [Finite M]

/-- An object of `Vec_M`, the second component of `gradedVecCategories M`, as the family of its
vector spaces. -/
def family {M : Type w} (X : (gradedVecCategories.{w, v} M).2) : VecFamily.{w, v} M :=
  X

/-- The isomorphism of `Vec_M` given by a family of linear equivalences. -/
def isoOfEquiv {M : Type w} {X Y : VecFamily.{w, v} M} (e : ∀ a, X.space a ≃ₗ[ℂ] Y.space a) :
    X ≅ Y where
  hom := fun a => (e a).toLinearMap
  inv := fun a => (e a).symm.toLinearMap
  hom_inv_id := funext fun a => LinearMap.ext fun x => (e a).symm_apply_apply x
  inv_hom_id := funext fun a => LinearMap.ext fun x => (e a).apply_symm_apply x

/-- The degreewise tensor product of two families of `Vec_M`, for a finite label set. -/
def tensorFamily (X Y : VecFamily.{w, 0} M) : VecFamily.{w, 0} M :=
  ⟨fun a => TensorProduct ℂ (X.space a) (Y.space a), fun _ => inferInstance,
    fun _ => inferInstance, fun a => by
      have : FiniteDimensional ℂ (X.space a) := X.2.2.2.1 a
      have : FiniteDimensional ℂ (Y.space a) := Y.2.2.2.1 a
      exact Module.Finite.tensorProduct ℂ (X.space a) (Y.space a), Set.toFinite _⟩

/-- The family constantly `ℂ`, an object of `Vec_M` for a finite label set. -/
def unitFamily : VecFamily.{w, 0} M :=
  ⟨fun _ => ℂ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstanceAs (FiniteDimensional ℂ ℂ), Set.toFinite _⟩

/-- The degreewise tensor product on `Vec_M`: `(X ✷ Y)_a = X_a ⊗ Y_a` on objects and morphisms,
unit the family constantly `ℂ`, and the associativity and unit isomorphisms of the tensor product
of vector spaces in every degree. -/
@[instance_reducible]
def pointwiseStruct : MonoidalCategoryStruct (VecFamily.{w, 0} M) where
  tensorObj := tensorFamily M
  whiskerLeft X _ _ f := fun a => LinearMap.lTensor (X.space a) (f a)
  whiskerRight f Y := fun a => LinearMap.rTensor (Y.space a) (f a)
  tensorHom f g := fun a => TensorProduct.map (f a) (g a)
  tensorUnit := unitFamily M
  associator X Y Z := isoOfEquiv fun a => TensorProduct.assoc ℂ (X.space a) (Y.space a) (Z.space a)
  leftUnitor X := isoOfEquiv fun a => TensorProduct.lid ℂ (X.space a)
  rightUnitor X := isoOfEquiv fun a => TensorProduct.rid ℂ (X.space a)

/-- The functor from `Vec_M` to the families of `ℂ`-modules that bundles every space. -/
def pointwiseForget : VecFamily.{w, 0} M ⥤ (M → ModuleCat.{0} ℂ) where
  obj X a := ModuleCat.of ℂ (X.space a)
  map f a := ModuleCat.ofHom (f a)

omit [Finite M] in
/-- A morphism of `Vec_M` is determined by its family of linear maps. -/
theorem pointwiseForget_faithful : (pointwiseForget M).Faithful where
  map_injective {X Y} _ _ h := funext fun a =>
    congrArg (fun t : (pointwiseForget M).obj X ⟶ (pointwiseForget M).obj Y => (t a).hom) h

/-- The degreewise tensor product on `Vec_M` is the one of the families of `ℂ`-modules. -/
def inducingData :
    @Monoidal.InducingFunctorData _ _ _ _ _ (pointwiseStruct M) (pointwiseForget M) :=
  letI := pointwiseStruct M
  { μIso := fun _ _ => Iso.refl _
    whiskerLeft_eq := fun _ _ _ _ => by funext a; rfl
    whiskerRight_eq := fun _ _ => by funext a; rfl
    tensorHom_eq := fun _ _ => by funext a; rfl
    εIso := Iso.refl _
    associator_eq := fun _ _ _ => by
      funext a
      exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
    leftUnitor_eq := fun _ => by
      funext a
      exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
    rightUnitor_eq := fun _ => by
      funext a
      exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- `Vec_M` with the degreewise tensor product is a monoidal category, for a finite label set. -/
@[instance_reducible]
def pointwiseMonoidal : MonoidalCategory (VecFamily.{w, 0} M) :=
  letI := pointwiseStruct M
  haveI := pointwiseForget_faithful M
  Monoidal.induced (pointwiseForget M) (inducingData M)

/-- The degreewise tensor product of morphisms is `ℂ`-linear in its first argument. -/
theorem pointwiseStruct_add_smul_tensorHom {A A' B B' : VecFamily.{w, 0} M} (f f' : A ⟶ A')
    (g : B ⟶ B') (c d : ℂ) :
    (pointwiseStruct M).tensorHom (c • f + d • f') g =
      c • (pointwiseStruct M).tensorHom f g + d • (pointwiseStruct M).tensorHom f' g :=
  funext fun a => (TensorProduct.map_add_left _ _ _).trans (congrArg₂ (· + ·)
    (TensorProduct.map_smul_left c (f a) (g a)) (TensorProduct.map_smul_left d (f' a) (g a)))

/-- The degreewise tensor product of morphisms is `ℂ`-linear in its second argument. -/
theorem pointwiseStruct_tensorHom_add_smul {A A' B B' : VecFamily.{w, 0} M} (f : A ⟶ A')
    (g g' : B ⟶ B') (c d : ℂ) :
    (pointwiseStruct M).tensorHom f (c • g + d • g') =
      c • (pointwiseStruct M).tensorHom f g + d • (pointwiseStruct M).tensorHom f g' :=
  funext fun a => (TensorProduct.map_add_right _ _ _).trans (congrArg₂ (· + ·)
    (TensorProduct.map_smul_right c (f a) (g a)) (TensorProduct.map_smul_right d (f a) (g' a)))

/-- Example: for a finite label set `M`, the degreewise tensor product
`(X ✷ Y)_a = X_a ⊗ Y_a`, with unit the family constantly `ℂ`, makes `Vec_M` a semisimple tensor
category. For a one-element `M` this is the tensor category of finite-dimensional vector
spaces. -/
def pointwise : SemisimpleTensorCategory.{w, 0} M where
  toMonoidalCategory := pointwiseMonoidal M
  add_smul_tensorHom := pointwiseStruct_add_smul_tensorHom M
  tensorHom_add_smul := pointwiseStruct_tensorHom_add_smul M

/-- Every finite label set carries a semisimple tensor category. -/
theorem nonempty_semisimpleTensorCategory : Nonempty (SemisimpleTensorCategory.{w, 0} M) :=
  ⟨pointwise M⟩

/-- The product of `pointwise M` is the tensor product of vector spaces in every degree. -/
theorem pointwise_tensorObj_space (X Y : VecFamily.{w, 0} M) (a : M) :
    (family ((pointwise M).tensorObj X Y)).space a = TensorProduct ℂ (X.space a) (Y.space a) :=
  rfl

/-- The unit of `pointwise M` is `ℂ` in every degree. -/
theorem pointwise_tensorUnit_space (a : M) :
    (family (pointwise M).tensorUnit).space a = ℂ :=
  rfl

/-- The product of morphisms of `pointwise M` is the tensor product of linear maps in every
degree. -/
theorem pointwise_tensorHom_apply {A A' B B' : VecFamily.{w, 0} M} (f : A ⟶ A') (g : B ⟶ B')
    (a : M) : (pointwise M).tensorHom f g a = TensorProduct.map (f a) (g a) :=
  rfl

/-- The fusion rules of `pointwise M`: the product of the one-dimensional objects concentrated in
degrees `a` and `b` is one-dimensional in degree `c` when `a = b = c`, and zero otherwise. -/
theorem finrank_pointwise_line_tensor_line [DecidableEq M] (a b c : M) :
    Module.finrank ℂ ((family
      ((pointwise M).tensorObj (GradedVecCartesian.line a) (GradedVecCartesian.line b))).space c) =
      if c = a ∧ c = b then 1 else 0 := by
  change Module.finrank ℂ (TensorProduct ℂ ((GradedVecCartesian.line a).space c)
    ((GradedVecCartesian.line b).space c)) = _
  have h1 : FiniteDimensional ℂ ((GradedVecCartesian.line a).space c) :=
    (GradedVecCartesian.line a).2.2.2.1 c
  have h2 : FiniteDimensional ℂ ((GradedVecCartesian.line b).space c) :=
    (GradedVecCartesian.line b).2.2.2.1 c
  rw [Module.finrank_tensorProduct, GradedVecCartesian.finrank_line_space,
    GradedVecCartesian.finrank_line_space]
  by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp [h1, h2]

end Pointwise

section Lines

variable {M : Type w}

/-- The object `line a` used in the tests: it has dimension one in degree `a` and zero in every
other degree. -/
theorem finrank_line_space [DecidableEq M] (a b : M) :
    Module.finrank ℂ ((GradedVecCartesian.line a).space b) = if b = a then 1 else 0 :=
  GradedVecCartesian.finrank_line_space a b

end Lines

section DirectSum

variable (M : Type w)

/-- The direct-sum tensor structure on `Vec_M`: its product is the product of vector spaces in
every degree. -/
theorem cartesian_tensorObj_space (X Y : VecFamily.{w, v} M) (a : M) :
    ((GradedVecCartesian.cartesian M).tensorObj X Y).space a = (X.space a × Y.space a) :=
  rfl

/-- The unit of the direct-sum tensor structure is zero in every degree. -/
theorem cartesian_tensorUnit_space (a : M) :
    ((GradedVecCartesian.cartesian.{w, v} M).tensorUnit).space a = PUnit.{v + 1} :=
  rfl

/-- The product of the direct-sum tensor structure is not additive on morphisms: `0 ✷ 𝟙` is not
zero. -/
theorem cartesian_zero_tensorHom_id_ne_zero (a : M) :
    (GradedVecCartesian.cartesian M).tensorHom
      (0 : GradedVecCartesian.line a ⟶ GradedVecCartesian.line a)
      (𝟙 (GradedVecCartesian.line a)) ≠ 0 := fun h =>
  GradedVecCartesian.id_line_ne_zero a
    (@GradedVecCartesian.id_eq_zero_of_zero_tensorHom_id _ _ _ (GradedVecCartesian.cartesian M)
      _ _ h)

/-- Non-example: the direct-sum tensor structure on `Vec_M`, for `M` nonempty, is a tensor
category with base `Vec_M` that is not semisimple. -/
theorem cartesian_not_semisimple (a : M) :
    ¬ ∃ S : SemisimpleTensorCategory.{w, 0} M,
      S.toMonoidalCategory = (GradedVecCartesian.cartesian M).toMonoidalCategory := by
  rintro ⟨S, hS⟩
  have h := zero_tensorHom S (A := GradedVecCartesian.line a) (A' := GradedVecCartesian.line a)
    (𝟙 (GradedVecCartesian.line a))
  rw [hS] at h
  exact cartesian_zero_tensorHom_id_ne_zero M a h

end DirectSum

end CategoryTheory.SemisimpleTensorSanity
