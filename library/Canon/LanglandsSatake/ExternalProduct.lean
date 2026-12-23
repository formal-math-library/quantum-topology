import Canon.LanglandsSatake.ExternalProduct.Basic
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap
import Canon.Lemmas.LanglandsSatake.ExternalProduct.SectionTensor
import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorAdditive

/-!
# The pairing into the external product

The external product is additive in each variable, and the sections `(1 ⊗ m) ⊗ (1 ⊗ n)` make it the
target of a pairing of `M` and `N`.

## Main definitions

* `LanglandsSatake.externalPairing`: the pairing `(m, n) ↦ m ⊠ n`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))

theorem externalProduct_obj_obj (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).obj M).obj N =
      (bidifferentialBimodule (X ⨯ Y)).sheafTensorOnSheaves.obj (externalModuleOfPair
        (transferPullback (prod.fst : X ⨯ Y ⟶ X) M) (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N)) := by
  rw [externalProduct_eq]
  rfl

variable {X Y}

instance (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((externalProduct X Y).obj M).Additive :=
  additive_externalProduct_obj M

instance (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ((externalProduct X Y).flip.obj N).Additive :=
  additive_externalProduct_flip_obj N

variable (X Y) [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The sections `(1 ⊗ m) ⊗ (1 ⊗ n)`, the pairing of `M` and `N` into their external product: to
sections `m` over `U` and `n` over `V` it gives the tensor over the functions, on the meet of the
preimages of `U` and `V`, of the inverse images of `m` and `n` along the two projections.  The
source has smooth algebraic varieties over the complex numbers; here `X` and `Y` are any smooth
schemes over a field of characteristic zero, separated and of finite type or not.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I, Lecture 11, Fact 5.17 -/
def externalPairing (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) M N
      (((externalProduct X Y).obj M).obj N) :=
  pairingOfMaps (transferUnit prod.fst M) (transferUnit prod.snd N)

end LanglandsSatake

end
