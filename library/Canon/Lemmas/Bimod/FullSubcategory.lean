/-
Algebras and bimodules of a full monoidal subcategory, read in the ambient category.
-/
import Canon.Lemmas.Bimod.TensorPi
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Bimodules of a full monoidal subcategory

Let `P` be a full monoidal subcategory of a monoidal category `C`.  An algebra of `P` is an
algebra of `C`, and a bimodule of `P` is a bimodule of `C` over the same algebras.

* `CategoryTheory.Mon.ofFullSubcategory P A`: the algebra `A` of `P`, as an algebra of `C`.
* `Bimod.ofFullSubcategory P M`, `Bimod.ofFullSubcategoryFunctor P`: a bimodule of `P` as a
  bimodule of `C`; the functor is fully faithful (`Bimod.fullyFaithfulOfFullSubcategoryFunctor`),
  and its image consists of the bimodules whose underlying object lies in `P`
  (`Bimod.toFullSubcategory`).
* `Bimod.ofFullSubcategoryTensor P M N`: when the inclusion of `P` preserves coequalizers, the
  tensor product over the middle algebra computed in `C` is the one computed in `P`; the
  isomorphism is natural and compatible with the associators and the unitors.
* `BimodCatB.ofFullSubcategoryFunctor P A`, with `BimodCatB.ofFullSubcategoryFunctor_monoidal`: the
  functor from the bimodules over an algebra `A` of `P` to the bimodules over `A` in `C` is
  monoidal, full, faithful, and linear when the categories are.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal]

/-- An algebra of a full monoidal subcategory, as an algebra of the ambient category: the same
object with the same unit and multiplication. -/
def Mon.ofFullSubcategory (A : Mon P.FullSubcategory) : Mon C where
  X := A.X.obj
  mon :=
    { one := η[A.X].hom
      mul := μ[A.X].hom
      one_mul := congrArg InducedCategory.Hom.hom (MonObj.one_mul A.X)
      mul_one := congrArg InducedCategory.Hom.hom (MonObj.mul_one A.X)
      mul_assoc := congrArg InducedCategory.Hom.hom (MonObj.mul_assoc A.X) }

end CategoryTheory

namespace Bimod

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal] {A B : Mon P.FullSubcategory}

/-- A bimodule of a full monoidal subcategory, as a bimodule of the ambient category over the
same algebras: the same object with the same actions. -/
abbrev ofFullSubcategory (M : Bimod A B) :
    Bimod (Mon.ofFullSubcategory P A) (Mon.ofFullSubcategory P B) where
  X := M.X.obj
  actLeft := M.actLeft.hom
  actRight := M.actRight.hom
  one_actLeft := congrArg InducedCategory.Hom.hom M.one_actLeft
  left_assoc := congrArg InducedCategory.Hom.hom M.left_assoc
  actRight_one := congrArg InducedCategory.Hom.hom M.actRight_one
  right_assoc := congrArg InducedCategory.Hom.hom M.right_assoc
  middle_assoc := congrArg InducedCategory.Hom.hom M.middle_assoc

/-- A bimodule of the ambient category over algebras of a full monoidal subcategory whose
underlying object lies in the subcategory, as a bimodule of the subcategory. -/
def toFullSubcategory (N : Bimod (Mon.ofFullSubcategory P A) (Mon.ofFullSubcategory P B))
    (hN : P N.X) : Bimod A B where
  X := ⟨N.X, hN⟩
  actLeft := ObjectProperty.homMk N.actLeft
  actRight := ObjectProperty.homMk N.actRight
  one_actLeft := ObjectProperty.hom_ext _ N.one_actLeft
  left_assoc := ObjectProperty.hom_ext _ N.left_assoc
  actRight_one := ObjectProperty.hom_ext _ N.actRight_one
  right_assoc := ObjectProperty.hom_ext _ N.right_assoc
  middle_assoc := ObjectProperty.hom_ext _ N.middle_assoc

/-- A map of bimodules of a full monoidal subcategory, as a map of bimodules of the ambient
category. -/
def ofFullSubcategoryMap {M N : Bimod A B} (f : M ⟶ N) :
    ofFullSubcategory P M ⟶ ofFullSubcategory P N where
  hom := f.hom.hom
  left_act_hom := congrArg InducedCategory.Hom.hom f.left_act_hom
  right_act_hom := congrArg InducedCategory.Hom.hom f.right_act_hom

/-- The underlying morphism of a map of bimodules read in the ambient category. -/
@[simp] theorem ofFullSubcategoryMap_hom {M N : Bimod A B} (f : M ⟶ N) :
    (ofFullSubcategoryMap P f).hom = f.hom.hom := rfl

/-- The functor that regards the bimodules of a full monoidal subcategory as bimodules of the
ambient category. -/
def ofFullSubcategoryFunctor :
    Bimod A B ⥤ Bimod (Mon.ofFullSubcategory P A) (Mon.ofFullSubcategory P B) where
  obj M := ofFullSubcategory P M
  map f := ofFullSubcategoryMap P f

/-- The bimodule maps of the ambient category between bimodules of a full monoidal subcategory
are the bimodule maps of the subcategory. -/
def fullyFaithfulOfFullSubcategoryFunctor :
    (ofFullSubcategoryFunctor P (A := A) (B := B)).FullyFaithful where
  preimage {M N} g :=
    { hom := ObjectProperty.homMk g.hom
      left_act_hom := ObjectProperty.hom_ext _ g.left_act_hom
      right_act_hom := ObjectProperty.hom_ext _ g.right_act_hom }

end Basic

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers P.FullSubcategory]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair P.ι]
  {A B D E : Mon P.FullSubcategory}

/-- The tensor product over the middle algebra of two bimodules of a full monoidal subcategory
whose inclusion preserves coequalizers, computed in the ambient category, is the tensor product
computed in the subcategory: the isomorphism of the underlying objects. -/
noncomputable def ofFullSubcategoryTensorIso (M : Bimod A B) (N : Bimod B D) :
    ((ofFullSubcategory P M).tensorBimod (ofFullSubcategory P N)).X ≅
      (ofFullSubcategory P (M.tensorBimod N)).X :=
  PreservesCoequalizer.iso P.ι (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)

/-- The comparison of the two tensor products takes the quotient morphism of the ambient
category to the quotient morphism of the subcategory. -/
@[reassoc (attr := simp)]
theorem tensorπ_ofFullSubcategoryTensorIso_hom (M : Bimod A B) (N : Bimod B D) :
    tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N) ≫
        (ofFullSubcategoryTensorIso P M N).hom = (tensorπ M N).hom :=
  ι_comp_coequalizerComparison (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft) P.ι

/-- The tensor product over the middle algebra of two bimodules of a full monoidal subcategory
whose inclusion preserves coequalizers, computed in the ambient category, is the tensor product
computed in the subcategory: the isomorphism of bimodules. -/
noncomputable def ofFullSubcategoryTensor (M : Bimod A B) (N : Bimod B D) :
    (ofFullSubcategory P M).tensorBimod (ofFullSubcategory P N) ≅
      ofFullSubcategory P (M.tensorBimod N) :=
  isoOfIso (ofFullSubcategoryTensorIso P M N)
    (by
      refine (cancel_epi ((Mon.ofFullSubcategory P A).X ◁
        tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N))).1 ?_
      rw [whiskerLeft_tensorπ_actLeft_assoc, tensorπ_ofFullSubcategoryTensorIso_hom,
        ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_ofFullSubcategoryTensorIso_hom]
      exact (congrArg InducedCategory.Hom.hom (whiskerLeft_tensorπ_actLeft M N)).symm)
    (by
      refine (cancel_epi (tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N) ▷
        (Mon.ofFullSubcategory P D).X)).1 ?_
      rw [tensorπ_whiskerRight_actRight_assoc, tensorπ_ofFullSubcategoryTensorIso_hom,
        ← comp_whiskerRight_assoc, tensorπ_ofFullSubcategoryTensorIso_hom]
      exact (congrArg InducedCategory.Hom.hom (tensorπ_whiskerRight_actRight M N)).symm)

/-- The underlying morphism of the comparison of the two tensor products. -/
@[simp]
theorem ofFullSubcategoryTensor_hom_hom (M : Bimod A B) (N : Bimod B D) :
    (ofFullSubcategoryTensor P M N).hom.hom = (ofFullSubcategoryTensorIso P M N).hom := rfl

/-- The comparison of the tensor products is natural in the first bimodule. -/
theorem ofFullSubcategoryTensor_natural_left {M M' : Bimod A B} (f : M ⟶ M') (N : Bimod B D) :
    whiskerRight (ofFullSubcategoryMap P f) (ofFullSubcategory P N) ≫
        (ofFullSubcategoryTensor P M' N).hom =
      (ofFullSubcategoryTensor P M N).hom ≫ ofFullSubcategoryMap P (whiskerRight f N) := by
  ext
  refine (cancel_epi (tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N))).1 ?_
  simp only [comp_hom', ofFullSubcategoryTensor_hom_hom, ofFullSubcategoryMap_hom]
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_ofFullSubcategoryTensorIso_hom,
    tensorπ_ofFullSubcategoryTensorIso_hom_assoc]
  exact (congrArg InducedCategory.Hom.hom (tensorπ_whiskerRight_hom f N)).symm

/-- The comparison of the tensor products is natural in the second bimodule. -/
theorem ofFullSubcategoryTensor_natural_right (M : Bimod A B) {N N' : Bimod B D} (f : N ⟶ N') :
    whiskerLeft (ofFullSubcategory P M) (ofFullSubcategoryMap P f) ≫
        (ofFullSubcategoryTensor P M N').hom =
      (ofFullSubcategoryTensor P M N).hom ≫ ofFullSubcategoryMap P (whiskerLeft M f) := by
  ext
  refine (cancel_epi (tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N))).1 ?_
  simp only [comp_hom', ofFullSubcategoryTensor_hom_hom, ofFullSubcategoryMap_hom]
  rw [tensorπ_whiskerLeft_hom_assoc, tensorπ_ofFullSubcategoryTensorIso_hom,
    tensorπ_ofFullSubcategoryTensorIso_hom_assoc]
  exact (congrArg InducedCategory.Hom.hom (tensorπ_whiskerLeft_hom M f)).symm

/-- The comparison of the tensor products is compatible with the associators. -/
theorem ofFullSubcategoryTensor_associator (M : Bimod A B) (N : Bimod B D) (L : Bimod D E) :
    whiskerRight (ofFullSubcategoryTensor P M N).hom (ofFullSubcategory P L) ≫
        (ofFullSubcategoryTensor P (M.tensorBimod N) L).hom ≫
          ofFullSubcategoryMap P (associatorBimod M N L).hom =
      (associatorBimod (ofFullSubcategory P M) (ofFullSubcategory P N)
          (ofFullSubcategory P L)).hom ≫
        whiskerLeft (ofFullSubcategory P M) (ofFullSubcategoryTensor P N L).hom ≫
          (ofFullSubcategoryTensor P M (N.tensorBimod L)).hom := by
  ext
  refine (cancel_epi (tensorπ (ofFullSubcategory P M) (ofFullSubcategory P N) ▷
    (ofFullSubcategory P L).X ≫ tensorπ ((ofFullSubcategory P M).tensorBimod
      (ofFullSubcategory P N)) (ofFullSubcategory P L))).1 ?_
  simp only [comp_hom', ofFullSubcategoryTensor_hom_hom, ofFullSubcategoryMap_hom,
    Category.assoc]
  rw [tensorπ_whiskerRight_hom_assoc, tensorπ_ofFullSubcategoryTensorIso_hom_assoc,
    ← comp_whiskerRight_assoc, ofFullSubcategoryTensor_hom_hom,
    tensorπ_ofFullSubcategoryTensorIso_hom,
    tensorπ_tensorπ_associator_hom_assoc (ofFullSubcategory P M) (ofFullSubcategory P N)
      (ofFullSubcategory P L),
    tensorπ_whiskerLeft_hom_assoc, tensorπ_ofFullSubcategoryTensorIso_hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ofFullSubcategoryTensor_hom_hom,
    tensorπ_ofFullSubcategoryTensorIso_hom]
  exact congrArg InducedCategory.Hom.hom (tensorπ_tensorπ_associator_hom M N L)

/-- The comparison of the tensor products is compatible with the left unitors. -/
theorem ofFullSubcategoryTensor_leftUnitor (M : Bimod A B) :
    (leftUnitorBimod (ofFullSubcategory P M)).hom =
      (ofFullSubcategoryTensor P (regular A) M).hom ≫
        ofFullSubcategoryMap P (leftUnitorBimod M).hom := by
  ext
  refine (cancel_epi (tensorπ (regular (Mon.ofFullSubcategory P A))
    (ofFullSubcategory P M))).1 ?_
  rw [tensorπ_leftUnitor_hom]
  exact (congrArg InducedCategory.Hom.hom (tensorπ_leftUnitor_hom M)).symm.trans
    ((congrArg (· ≫ (leftUnitorBimod M).hom.hom.hom)
      (tensorπ_ofFullSubcategoryTensorIso_hom P (regular A) M)).symm.trans
        (Category.assoc _ _ _))

/-- The comparison of the tensor products is compatible with the right unitors. -/
theorem ofFullSubcategoryTensor_rightUnitor (M : Bimod A B) :
    (rightUnitorBimod (ofFullSubcategory P M)).hom =
      (ofFullSubcategoryTensor P M (regular B)).hom ≫
        ofFullSubcategoryMap P (rightUnitorBimod M).hom := by
  ext
  refine (cancel_epi (tensorπ (ofFullSubcategory P M)
    (regular (Mon.ofFullSubcategory P B)))).1 ?_
  rw [tensorπ_rightUnitor_hom]
  exact (congrArg InducedCategory.Hom.hom (tensorπ_rightUnitor_hom M)).symm.trans
    ((congrArg (· ≫ (rightUnitorBimod M).hom.hom.hom)
      (tensorπ_ofFullSubcategoryTensorIso_hom P M (regular B))).symm.trans
        (Category.assoc _ _ _))

end Tensor

end Bimod

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal] (A : Mon P.FullSubcategory)

/-- The functor that regards the bimodules over an algebra of a full monoidal subcategory as
bimodules of the ambient category over the same algebra. -/
def ofFullSubcategoryFunctor : BimodCatB A ⥤ BimodCatB (Mon.ofFullSubcategory P A) :=
  Bimod.ofFullSubcategoryFunctor P

/-- The functor to the bimodules of the ambient category is full. -/
instance ofFullSubcategoryFunctor_full : (ofFullSubcategoryFunctor P A).Full :=
  (Bimod.fullyFaithfulOfFullSubcategoryFunctor P).full

/-- The functor to the bimodules of the ambient category is faithful. -/
instance ofFullSubcategoryFunctor_faithful : (ofFullSubcategoryFunctor P A).Faithful :=
  (Bimod.fullyFaithfulOfFullSubcategoryFunctor P).faithful

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers P.FullSubcategory]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair P.ι]

/-- The functor from the bimodules over an algebra of a full monoidal subcategory to the
bimodules of the ambient category is monoidal when the inclusion of the subcategory preserves
coequalizers: the two tensor products over the algebra are coequalizers of the same pair of
morphisms. -/
noncomputable instance ofFullSubcategoryFunctor_monoidal :
    (ofFullSubcategoryFunctor P A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun M N => Bimod.ofFullSubcategoryTensor P M N
      μIso_hom_natural_left := fun f N => Bimod.ofFullSubcategoryTensor_natural_left P f N
      μIso_hom_natural_right := fun M f => Bimod.ofFullSubcategoryTensor_natural_right P M f
      associativity := fun M N L => Bimod.ofFullSubcategoryTensor_associator P M N L
      left_unitality := fun M =>
        (Bimod.ofFullSubcategoryTensor_leftUnitor P M).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (id_whiskerRight
              (𝟙_ (BimodCatB (Mon.ofFullSubcategory P A)))
              ((ofFullSubcategoryFunctor P A).obj M)).symm))
      right_unitality := fun M =>
        (Bimod.ofFullSubcategoryTensor_rightUnitor P M).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id
              ((ofFullSubcategoryFunctor P A).obj M)
              (𝟙_ (BimodCatB (Mon.ofFullSubcategory P A)))).symm)) }

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [MonoidalPreadditive P.FullSubcategory]

/-- The functor to the bimodules of the ambient category is additive. -/
instance ofFullSubcategoryFunctor_additive : (ofFullSubcategoryFunctor P A).Additive where
  map_add := rfl

/-- The functor to the bimodules of the ambient category is linear. -/
instance ofFullSubcategoryFunctor_linear (k : Type w) [Semiring k] [Linear k C]
    [MonoidalLinear k C] [MonoidalLinear k P.FullSubcategory] :
    (ofFullSubcategoryFunctor P A).Linear k where
  map_smul _ _ := rfl

end Linear

end BimodCatB
