/-
Coend algebras of the two parts of the library.
-/
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Other.Proofs.Lemmas.Category.Pattern.Algebra

/-!
# Coend algebras in the two parts of the library

`CategoryTheory.BraidedCategory.CoendAlgebra` and `Canon.CoendAlgebra` have the same legs,
product and unit; the first carries the algebra laws, the second an algebra object together with
the joint epimorphy of the legs of the square, which holds as soon as tensoring with each object
is a left adjoint.

* `FactorizationHomology.Bridge.coendToOther`, `coendOfOther`: coend algebras.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.BraidedCategory (CoendAlgebra)

universe v u

noncomputable section

namespace FactorizationHomology.Bridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A coend algebra of ours as one of the other part of the library. -/
def coendToOther (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    Canon.CoendAlgebra C where
  pt := A.X
  ι := A.ι
  dinatural {V W} _ _ f := (A.dinatural V W f).symm
  isUniversal d := A.universal d.pt d.ι fun _ _ _ _ f => (d.dinatural f).symm
  tensor_hom_ext _ _ h := A.tensor_hom_ext fun V W _ _ => h W V
  monObj :=
    { one := A.one
      mul := A.mul
      one_mul := A.one_mul
      mul_one := A.mul_one
      mul_assoc := A.mul_assoc }
  mul_ι := A.mul_ι
  one_ι := A.one_eq

/-- A coend algebra of the other part of the library as one of ours. -/
def coendOfOther (F : Canon.CoendAlgebra C) : CoendAlgebra C where
  X := F.pt
  ι := F.ι
  universal M g hg := F.isUniversal ⟨M, g, fun {V W} _ _ f => (hg V W f).symm⟩
  dinatural _ _ _ _ f := (F.dinatural f).symm
  mul := F.monObj.mul
  tensor_ext h := F.tensor_hom_ext _ _ fun V W _ _ => h V W
  mul_ι := F.mul_ι
  one := F.monObj.one
  one_eq := F.one_ι
  one_mul := F.monObj.one_mul
  mul_one := F.monObj.mul_one
  mul_assoc := F.monObj.mul_assoc

end FactorizationHomology.Bridge

end
