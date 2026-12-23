import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of differential graded symmetric monoidal categories

A full subcategory of a dg category is a dg category, and if its objects are closed under the
tensor product it is a dg symmetric monoidal category, whose inclusion is a dg symmetric monoidal
functor with identity comparison maps, in particular h-split.  A strict structure restricts to a
strict one if its unit lies in the subcategory.

## Main definitions

* `ChainFactorization.fullDGSymmetricMonoidal`: the structure on a tensor-closed full subcategory.
* `ChainFactorization.fullStrictUnital`: the same for strict structures with a strict unit.
* `ChainFactorization.fullInclusion`: its inclusion, with identity comparison maps.
-/

universe w v u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] (P : ObjectProperty C)

/-- The morphisms of a full subcategory are those of the category, linearly. -/
def fullHom (X Y : P.FullSubcategory) : (X ⟶ Y) ≃ₗ[R] (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  invFun f := P.homMk f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance fullChainDGCategory : ChainDGCategory R P.FullSubcategory where
  homDeg X Y n := (homDeg X.obj Y.obj n).comap (fullHom (R := R) P X Y).toLinearMap
  decomposition X Y := DirectSum.IsInternal.chooseDecomposition _ <| by
    have h := DirectSum.Decomposition.isInternal (homDeg (R := R) X.obj Y.obj)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
    refine ⟨?_, ?_⟩
    · exact h.1.map_orderIso (Submodule.orderIsoMapComap (fullHom (R := R) P X Y)).symm
    · simp only [Submodule.comap_equiv_eq_map_symm, ← Submodule.map_iSup, h.2, Submodule.map_top,
        LinearEquiv.range]
  d X Y := (fullHom P X Y).symm.toLinearMap ∘ₗ d X.obj Y.obj ∘ₗ (fullHom P X Y).toLinearMap
  d_mem h := d_mem (C := C) h
  d_d f := InducedCategory.hom_ext (d_d (C := C) f.hom)
  id_mem X := id_mem (C := C) X.obj
  comp_mem hf hg := comp_mem (C := C) hf hg
  d_comp f _ hg := InducedCategory.hom_ext (d_comp (C := C) f.hom hg)

section Monoidal

variable [DGSymmetricMonoidalCategory R C]

/-- A tensor-closed full subcategory of a dg symmetric monoidal category is one. -/
@[implicit_reducible]
def fullDGSymmetricMonoidal (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y)) :
    DGSymmetricMonoidalCategory R P.FullSubcategory where
  tensorObj X Y := ⟨tensorObj X.obj Y.obj, hP _ _ X.property Y.property⟩
  tensorHom := LinearMap.mk₂ R
    (fun f g => P.homMk (tensorHom f.hom g.hom))
    (fun f f' g => InducedCategory.hom_ext (LinearMap.map_add₂ tensorHom f.hom f'.hom g.hom))
    (fun r f g => InducedCategory.hom_ext (LinearMap.map_smul₂ tensorHom r f.hom g.hom))
    (fun f g g' => InducedCategory.hom_ext (map_add (tensorHom f.hom) g.hom g'.hom))
    (fun r f g => InducedCategory.hom_ext (map_smul (tensorHom f.hom) r g.hom))
  tensorHom_mem hf hg := tensorHom_mem (C := C) hf hg
  d_tensorHom g hf := InducedCategory.hom_ext (d_tensorHom (C := C) g.hom hf)
  tensorHom_id X Y := InducedCategory.hom_ext (tensorHom_id X.obj Y.obj)
  tensorHom_comp {_ _ _ _ _ _ _ _ _} f' g {_} hf hg' :=
    InducedCategory.hom_ext (tensorHom_comp (C := C) f'.hom g.hom hf hg')
  associator X Y Z := InducedCategory.isoMk (associator X.obj Y.obj Z.obj)
  associator_mem X Y Z := ⟨(associator_mem X.obj Y.obj Z.obj).1,
    InducedCategory.hom_ext (associator_mem X.obj Y.obj Z.obj).2⟩
  associator_naturality f g h :=
    InducedCategory.hom_ext (associator_naturality f.hom g.hom h.hom)
  braiding X Y := InducedCategory.isoMk (braiding X.obj Y.obj)
  braiding_mem X Y := ⟨(braiding_mem X.obj Y.obj).1,
    InducedCategory.hom_ext (braiding_mem X.obj Y.obj).2⟩
  braiding_naturality hf hg := InducedCategory.hom_ext (braiding_naturality (C := C) hf hg)
  pentagon W X Y Z := InducedCategory.hom_ext (pentagon W.obj X.obj Y.obj Z.obj)
  hexagon X Y Z := InducedCategory.hom_ext (hexagon X.obj Y.obj Z.obj)
  symmetry X Y := InducedCategory.hom_ext (symmetry X.obj Y.obj)

/-- The inclusion of a tensor-closed full subcategory, with identity comparison maps. -/
def fullInclusion (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y)) :
    letI := fullDGSymmetricMonoidal P hP
    DGSymmetricMonoidalFunctor R P.FullSubcategory C :=
  letI := fullDGSymmetricMonoidal P hP
  { obj := fun X => X.obj
    map := fun f => f.hom
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_mem := fun h => h
    map_d := fun _ => rfl
    μ := fun X Y => (𝟙 _ : tensorObj X.obj Y.obj ⟶ _)
    μ_mem := fun _ _ => (closedDegZero C).id_mem _
    μ_natural := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    associativity := fun X Y Z => by
      show tensorHom (𝟙 (tensorObj X.obj Y.obj)) (𝟙 Z.obj) ≫ 𝟙 _ ≫
          (associator X.obj Y.obj Z.obj).hom =
        (associator X.obj Y.obj Z.obj).hom ≫ tensorHom (𝟙 X.obj) (𝟙 (tensorObj Y.obj Z.obj)) ≫ 𝟙 _
      rw [tensorHom_id, tensorHom_id]
      simp only [Category.id_comp, Category.comp_id]
    symmetry := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The inclusion of a tensor-closed full subcategory is h-split. -/
theorem isHSplit_fullInclusion (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y)) :
    letI := fullDGSymmetricMonoidal P hP
    (fullInclusion P hP).IsHSplit := fun X Y =>
  show IsIso ((CategoryTheory.Quotient.functor (zeroBoundaryRel C)).map
      (𝟙 (⟨tensorObj X.obj Y.obj⟩ : ZeroCycleCategory C))) by
    rw [CategoryTheory.Functor.map_id]; infer_instance

end Monoidal

section Strict

open StrictDGSymmetricMonoidalCategory StrictUnitalDGSymmetricMonoidalCategory

omit [Preadditive C] [Linear R C] [ChainDGCategory R C] in
/-- The morphism of an equality of objects of a full subcategory is that of the category. -/
theorem eqToHom_fullSubcategory_hom {X Y : P.FullSubcategory} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg (fun Z => Z.obj) h) := by
  subst h
  rfl

/-- A tensor-closed full subcategory that contains the strict unit of a strictly monoidal dg
category is strictly monoidal with that unit. -/
@[implicit_reducible]
def fullStrictUnital [StrictUnitalDGSymmetricMonoidalCategory R C]
    (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y))
    (h₁ : P (StrictUnitalDGSymmetricMonoidalCategory.unit (R := R))) :
    StrictUnitalDGSymmetricMonoidalCategory R P.FullSubcategory :=
  letI := fullDGSymmetricMonoidal P hP
  let e : P.FullSubcategory := ⟨StrictUnitalDGSymmetricMonoidalCategory.unit (R := R), h₁⟩
  have hl (X : P.FullSubcategory) : tensorObj e X = X :=
    ObjectProperty.FullSubcategory.ext (unit_tensor X.obj)
  have hr (X : P.FullSubcategory) : tensorObj X e = X :=
    ObjectProperty.FullSubcategory.ext (tensor_unit X.obj)
  have ha (X Y Z : P.FullSubcategory) :
      tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z) :=
    ObjectProperty.FullSubcategory.ext (tensor_assoc X.obj Y.obj Z.obj)
  { toDGSymmetricMonoidalCategory := fullDGSymmetricMonoidal P hP
    tensor_assoc := ha
    associator_eq X Y Z := InducedCategory.hom_ext <|
      (associator_eq X.obj Y.obj Z.obj).trans (eqToHom_fullSubcategory_hom P (ha X Y Z)).symm
    unit := e
    unit_tensor := hl
    tensor_unit := hr
    unit_tensorHom {X Y} f := InducedCategory.hom_ext <|
      (congrArg (tensorHom (𝟙 e.obj) f.hom ≫ ·) (eqToHom_fullSubcategory_hom P (hl Y))).trans
        ((unit_tensorHom (R := R) f.hom).trans
          (congrArg (· ≫ f.hom) (eqToHom_fullSubcategory_hom P (hl X)).symm))
    tensorHom_unit {X Y} f := InducedCategory.hom_ext <|
      (congrArg (tensorHom f.hom (𝟙 e.obj) ≫ ·) (eqToHom_fullSubcategory_hom P (hr Y))).trans
        ((tensorHom_unit (R := R) f.hom).trans
          (congrArg (· ≫ f.hom) (eqToHom_fullSubcategory_hom P (hr X)).symm))
    braiding_unit X := InducedCategory.hom_ext <|
      (braiding_unit X.obj).trans
        (eqToHom_fullSubcategory_hom P ((hr X).trans (hl X).symm)).symm }

end Strict

end ChainFactorization

end
