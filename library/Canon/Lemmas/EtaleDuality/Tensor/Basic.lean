import Canon.GradedObject.ModuleCat
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.FieldDegrees
import Canon.Lemmas.CategoryTheory.Sites.SheafTensor
import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.Homology.TensorQuasiIso
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW

/-!
# Tensor products of étale sheaves and of their complexes

The étale sheaves of `κ`-modules on a scheme form a symmetric monoidal category, in which tensor
products are additive and commute with colimits. If `κ` is a field, then the tensor product of
complexes preserves quasi-isomorphisms, so that the derived category is symmetric monoidal too. It
has internal Homs.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable (κ : Type u) (X : Scheme.{u})

section Ring

variable [CommRing κ]

instance preservesColimits_tensorRight_moduleCat (M : ModuleCat.{u} κ) :
    PreservesColimitsOfSize.{u, u} (tensorRight M) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} ((curriedTensor (ModuleCat.{u} κ)).flip.obj M))

instance isMonoidal_W : (X.smallEtaleTopology.W (A := ModuleCat.{u} κ)).IsMonoidal :=
  (isConservativeFamilyOfPoints_pointSmallEtale' X).isMonoidal_W _

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

instance monoidalPreadditive : MonoidalPreadditive (EtaleSheaf κ X) :=
  SheafTensor.monoidalPreadditive

instance hasColimits : HasColimitsOfSize.{0, 0} (EtaleSheaf κ X) :=
  have : HasColimitsOfSize.{u, u} (EtaleSheaf κ X) := ⟨fun _ _ ↦ inferInstance⟩
  hasColimitsOfSizeShrink.{0, 0, u, u} _

instance hasTensor (F G : GradedObject ℤ (EtaleSheaf κ X)) : GradedObject.HasTensor F G :=
  DerivedTensor.hasTensor F G

variable {X} (F : EtaleSheaf κ X)

instance preservesColimits_tensorLeft : PreservesColimitsOfSize.{u, u} (tensorLeft F) :=
  ⟨SheafTensor.preservesColimitsOfShape_tensorLeft (fun _ ↦ inferInstance) F⟩

instance preservesColimits_tensorRight : PreservesColimitsOfSize.{u, u} (tensorRight F) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)

instance preservesColimits_curriedTensor :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (EtaleSheaf κ X)).obj F) :=
  preservesColimitsOfSize_shrink.{0, u, 0, u} (tensorLeft F)

instance preservesColimits_curriedTensor_flip :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (EtaleSheaf κ X)).flip.obj F) :=
  preservesColimitsOfSize_shrink.{0, u, 0, u} (tensorRight F)

end Ring

variable [Field κ]

instance isMonoidal_quasiIso_moduleCat :
    (HomologicalComplex.quasiIso (ModuleCat.{u} κ) (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft K _ _ f hf := by
    have : QuasiIso f := hf
    exact (TensorComplexes.isKFlat_of_field K).quasiIso_tensor_left f
  whiskerRight {K L} f hf M := by
    have : QuasiIso f := hf
    exact CochainComplex.IsKFlat.quasiIso_tensor_right (TensorComplexes.isKFlat_of_field K)
      (TensorComplexes.isKFlat_of_field L) f M

instance additive_sheafFiber (Φ : GrothendieckTopology.Point.{u} X.smallEtaleTopology) :
    (Φ.sheafFiber (A := ModuleCat.{u} κ)).Additive :=
  have : (Φ.presheafFiber (A := ModuleCat.{u} κ)).Additive := ⟨fun {P Q f g} ↦ by
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    simp [Preadditive.comp_add, Preadditive.add_comp]⟩
  inferInstanceAs (sheafToPresheaf _ _ ⋙ Φ.presheafFiber).Additive

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

/-- Tensor products of complexes of étale sheaves of vector spaces preserve quasi-isomorphisms. -/
instance isMonoidal_quasiIso :
    (HomologicalComplex.quasiIso (EtaleSheaf κ X) (ComplexShape.up ℤ)).IsMonoidal :=
  DerivedTensor.isMonoidal_quasiIso
    ((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (ModuleCat.{u} κ))

variable {X} in
instance preservesMonomorphisms_tensorRight (F : EtaleSheaf κ X) :
    (tensorRight F).PreservesMonomorphisms :=
  DerivedTensor.preservesMonomorphisms_tensorRight
    ((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
      (ModuleCat.{u} κ)) F

/-- The derived tensor product of étale sheaves of vector spaces. -/
@[implicit_reducible]
def derivedMonoidal : MonoidalCategory (DerivedCategory (EtaleSheaf κ X)) :=
  DerivedTensor.monoidalCategory (EtaleSheaf κ X)

attribute [local instance] derivedMonoidal

instance derivedSymmetric : SymmetricCategory (DerivedCategory (EtaleSheaf κ X)) :=
  DerivedTensor.symmetricCategory (EtaleSheaf κ X)

instance derivedClosed : MonoidalClosed (DerivedCategory (EtaleSheaf κ X)) :=
  DerivedTensor.monoidalClosed.{u} (EtaleSheaf κ X)

attribute [local instance] TensorComplexes.complexSymmetric

/-- The derived tensor product is the tensor product of complexes. -/
instance braidedQ : (DerivedCategory.Q (C := EtaleSheaf κ X)).Braided :=
  DerivedTensor.braidedQ (EtaleSheaf κ X)

end EtaleDuality
