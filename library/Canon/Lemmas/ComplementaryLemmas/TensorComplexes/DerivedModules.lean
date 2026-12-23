import Canon.GradedObject.ModuleCat
import Canon.Lemmas.Algebra.Homology.KFlatLine
import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.Complexes
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The derived tensor product of modules

The derived category of a commutative ring is a symmetric monoidal category: it is the localization
of the symmetric monoidal category of K-flat complexes at the quasi-isomorphisms.
-/

universe w u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable (R : Type u) [CommRing R]

/-- The K-flat complexes of modules. -/
def kFlat : ObjectProperty (CochainComplex (ModuleCat.{u} R) ℤ) := fun K => K.IsKFlat

/-- The unit is K-flat and tensor products of K-flat complexes are K-flat. -/
instance : (kFlat R).IsMonoidal where
  prop_unit := CochainComplex.IsKFlat.tensorUnit
  prop_tensor _ _ hK hL := CochainComplex.IsKFlat.tensorObj hK hL

/-- The quasi-isomorphisms of K-flat complexes. -/
abbrev kFlatQuasiIso : MorphismProperty (kFlat R).FullSubcategory :=
  (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).inverseImage (kFlat R).ι

/-- Tensor products of K-flat complexes preserve quasi-isomorphisms. -/
instance : (kFlatQuasiIso R).IsMonoidal where
  whiskerLeft K _ _ g hg := by
    have : QuasiIso g.hom := hg
    exact CochainComplex.IsKFlat.quasiIso_tensor_left K.property g.hom
  whiskerRight {K L} f hf M := by
    have : QuasiIso f.hom := hf
    exact CochainComplex.IsKFlat.quasiIso_tensor_right K.property L.property f.hom M.obj

/-- The semifree resolution, which is K-flat. -/
def kFlatResolution : CochainComplex (ModuleCat.{u} R) ℤ ⥤ (kFlat R).FullSubcategory :=
  (kFlat R).lift (CochainComplex.SemifreeResolution.functor R) fun K => by
    have : ((CochainComplex.SemifreeResolution.functor R).obj K).IsKProjective :=
      CochainComplex.SemifreeResolution.isKProjective_complex K
    exact CochainComplex.isKFlat_of_isKProjective _

/-- The inclusion of the K-flat complexes, with the quasi-isomorphisms on both sides. -/
abbrev kFlatInclusion : LocalizerMorphism (kFlatQuasiIso R)
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) where
  functor := (kFlat R).ι
  map _ _ _ h := h

/-- Every complex has a K-flat resolution, so the derived category is the localization of the K-flat
complexes at the quasi-isomorphisms. -/
instance [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    ((kFlat R).ι ⋙ DerivedCategory.Q).IsLocalization (kFlatQuasiIso R) := by
  let i : 𝟭 (CochainComplex (ModuleCat.{u} R) ℤ)ᵒᵖ ⟶
      (kFlatResolution R).op ⋙ (kFlatInclusion R).op.functor :=
    { app K := ((CochainComplex.SemifreeResolution.augmentation R).app K.unop).op
      naturality _ _ f := Quiver.Hom.unop_inj
        ((CochainComplex.SemifreeResolution.augmentation R).naturality f.unop).symm }
  have := (kFlatInclusion R).op.isLocalizedEquivalence_of_functorial_right_resolutions i
    (fun K => CochainComplex.SemifreeResolution.quasiIso_augmentation_app R K.unop) rfl
  rw [← Functor.IsLocalization.op_iff]
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization (kFlatInclusion R).op
    DerivedCategory.Q.op

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The localization functor from the K-flat complexes to the derived category. -/
abbrev kFlatQ : (kFlat R).FullSubcategory ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (kFlat R).ι ⋙ DerivedCategory.Q

/-- The derived tensor product of modules. -/
@[implicit_reducible]
def derivedMonoidal : MonoidalCategory (DerivedCategory (ModuleCat.{u} R)) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (kFlatQ R) (kFlatQuasiIso R) (Iso.refl _)))

attribute [local instance] derivedMonoidal complexSymmetric

/-- The derived tensor product of modules is symmetric. -/
@[implicit_reducible]
def derivedSymmetric : SymmetricCategory (DerivedCategory (ModuleCat.{u} R)) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (kFlatQ R) (kFlatQuasiIso R) (Iso.refl _)))

attribute [local instance] derivedSymmetric

/-- The functor from K-flat complexes to the derived category is monoidal. -/
@[implicit_reducible]
def kFlatQMonoidal : (kFlatQ R).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (kFlatQ R) (kFlatQuasiIso R)
    (Iso.refl _)).Monoidal

attribute [local instance] kFlatQMonoidal

/-- The functor from K-flat complexes to the derived category is braided. -/
@[implicit_reducible]
def kFlatQBraided : (kFlatQ R).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (kFlatQ R) (kFlatQuasiIso R)
    (Iso.refl _)).Braided

end ComplementaryLemmas.TensorComplexes
