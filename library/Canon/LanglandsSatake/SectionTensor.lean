import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExternalStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairing

/-!
# Tensors of sections of two D-modules

Two sections `m` and `n` on an open give the section `m ⊗ n` of the tensor product of their
modules over the functions: the class of multiplication tensored with the pair of `m` and `n`.

## Main definitions

* `LanglandsSatake.sectionTensor`: `(m, n) ↦ m ⊗ n`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
  (M N : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- A section of a module as one of the complex with that module in degree zero. -/
def singleSection (W : Z.left.Opens) :
    DSections M W →+
      (linearSections Z W).obj (((single _ (ComplexShape.up ℤ) 0).obj M).X 0) :=
  ((singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val.app (op W)).hom.toAddMonoidHom

/-- The class of multiplication tensored with a pair of sections. -/
def tensorOfPair (W : Z.left.Opens) :
    sectionsPair (singlePair M N).1 (singlePair M N).2 W →+
      DSections ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj
        (externalModuleOfPair M N)) W :=
  (mulTensor (externalModuleOfPair M N).val (le_refl W)).comp
    (externalPairSection (singlePair M N).1 (singlePair M N).2 W)

/-- The section `m ⊗ n` of the tensor product over the functions of two modules over the
differential operators, for sections `m` and `n` of them on one open.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I (Spring 2024), Lecture 11, Construction 3.1; Stacks
Project, Tag 01CA
Convention: the tensor over the functions is the sheaf tensor by the bidifferential bimodule, as in the external product, `m ⊗ n` the class of multiplication with the pair; on smooth schemes in characteristic zero it is `M ⊗_O N`, elsewhere a stated default. -/
def sectionTensor (W : Z.left.Opens) :
    DSections M W →+ DSections N W →+
      DSections ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj
        (externalModuleOfPair M N)) W :=
  AddMonoidHom.mk' (fun m => (tensorOfPair M N W).comp
      (((TensorProduct.mk k ((linearSections Z W).obj ((singlePair M N).1.X 0))
        ((linearSections Z W).obj ((singlePair M N).2.X 0))
        (singleSection M W m)).toAddMonoidHom).comp (singleSection N W)))
    fun m m' => AddMonoidHom.ext fun n => (congrArg (tensorOfPair M N W)
      ((congrArg (fun q => q ⊗ₜ[k] singleSection N W n) (map_add (singleSection M W) m m')).trans
        (TensorProduct.add_tmul _ _ _))).trans (map_add _ _ _)

end LanglandsSatake

end
