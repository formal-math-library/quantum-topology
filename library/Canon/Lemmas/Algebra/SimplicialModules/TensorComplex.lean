import Canon.Algebra.Homology.TensorProduct
import Canon.Lemmas.Algebra.Homology.BifunctorColimits
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.LeftAdjoint
import Canon.Lemmas.Algebra.SimplicialModules.GradedSum
import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.Algebra.SimplicialModules.TensorHom
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Tensor products with a complex of simplicial modules

Tensoring complexes of modules over a simplicial ring with a fixed complex preserves small
colimits, so has a right adjoint, and monomorphisms when the fixed complex is flat at every level
and degree.

## Main definitions and results

* `SimplicialDifferential.tensorWith M`.
* `SimplicialDifferential.isLeftAdjoint_tensorWith`, `preservesMonomorphisms_tensorWith`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory Limits TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}

/-- Tensor products of simplicial modules are additive in each variable. -/
instance monoidalPreadditive_simplicialModules :
    MonoidalPreadditive (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) where
  whiskerLeft_zero {_ _ Z} := tensor_hom_ext fun n x _ =>
    TensorProduct.tmul_zero (R := A.obj n) (Z.obj n) x
  zero_whiskerRight {_ _ Z} := tensor_hom_ext fun n _ y =>
    TensorProduct.zero_tmul (R := A.obj n) (Z.obj n) y
  whiskerLeft_add f g := tensor_hom_ext fun n x y =>
    TensorProduct.tmul_add (R := A.obj n) x (f.app n y) (g.app n y)
  add_whiskerRight f g := tensor_hom_ext fun n x y =>
    TensorProduct.add_tmul (R := A.obj n) (f.app n x) (g.app n x) y

/-- Complexes of simplicial modules have tensor products. -/
instance hasTensor_moduleComplex (K L : ModuleComplex A) : HomologicalComplex.HasTensor K L :=
  fun _ => inferInstance

variable (M : ModuleComplex A)

/-- Tensoring on the right with a complex. -/
noncomputable def tensorWith : ModuleComplex A ⥤ ModuleComplex A :=
  (Functor.map₂HomologicalComplex
    (curriedTensor (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)))
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)).flip.obj M

/-- Tensoring with a complex preserves small colimits. -/
theorem preservesColimits_tensorWith : PreservesColimitsOfSize.{u, u} (tensorWith M) where
  preservesColimitsOfShape {J _} := by
    have (q : ℤ) : PreservesColimitsOfShape J ((curriedTensor
        (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))).flip.obj (M.X q)) :=
      inferInstanceAs (PreservesColimitsOfShape J (tensorRight (M.X q)))
    exact HomologicalComplex.preservesColimitsOfShape_map₂_flip (curriedTensor _) M

/-- **Tensoring with a complex has a right adjoint.** -/
theorem isLeftAdjoint_tensorWith : (tensorWith M).IsLeftAdjoint := by
  have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    isGrothendieckAbelian _
  have := preservesColimits_tensorWith M
  let e := ChainComplex.cochainComplexEquivalence
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  have := CochainComplex.isLeftAdjoint_of_preservesColimits (e.inverse ⋙ tensorWith M)
  exact ((Adjunction.ofNatIsoLeft (e.toAdjunction.comp
    (Adjunction.ofIsLeftAdjoint (e.inverse ⋙ tensorWith M)))
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
      Functor.leftUnitor _))).isLeftAdjoint

/-- Tensoring with a complex that is flat at every level and degree preserves monomorphisms. -/
theorem preservesMonomorphisms_tensorWith
    (hM : ∀ q n, Module.Flat (A.obj n) ((M.X q).obj n)) :
    (tensorWith M).PreservesMonomorphisms where
  preserves {K L} f hf := by
    have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
      isGrothendieckAbelian _
    refine HomologicalComplex.mono_map₂_flip_map (curriedTensor _) M f fun p q =>
      PresheafOfModules.mono_of_injective fun n => ?_
    have hinj : Function.Injective ((f.f p).app n) := PresheafOfModules.injective_of_mono _ n
    have := hM q n
    exact Module.Flat.rTensor_preserves_injective_linearMap (R := A.obj n)
      (M := (M.X q).obj n) ((f.f p).app n).hom hinj

end SimplicialDifferential
