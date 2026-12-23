import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorModules
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The external product of D-modules

For schemes `X` and `Y` over a field the external product `M ⊠ N` of left D-modules is the tensor
product over the functions of `X × Y` of the inverse images of `M` and `N` along the projections,
with the vector fields acting by the Leibniz rule.

## Main definitions

* `LanglandsSatake.externalProduct`: the functor `(M, N) ↦ M ⊠ N`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))

/-- The external product `M ⊠ N` of left D-modules on `X` and `Y`: the tensor product over the
functions of `X × Y` of their inverse images along the two projections.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I (Spring 2024), Lecture 11, Construction 4.1, Fact 5.17
Convention: the tensor products are not derived; on smooth schemes over a field of characteristic zero this is the derived external product, and it is defined for every pair of schemes over a field. -/
def externalProduct :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)) :=
  Functor.curry.obj ((transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.prod
    (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves ⋙ tensorModules (X ⨯ Y))

end LanglandsSatake

end
