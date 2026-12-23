/-
The Drinfeld centre of a fusion category is a fusion category.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The centre of a fusion category

* `RefAgreement.centreIsFusion`: over an algebraically closed field of characteristic zero the
  Drinfeld centre of a fusion category, with the addition and scalar multiplication of morphisms
  inherited from the category, is abelian and is a fusion category.
-/

universe w v u

namespace RefAgreement

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- **The Drinfeld centre of a fusion category is fusion.** Let `C` be a fusion category over an
algebraically closed field `k` of characteristic zero. The centre `Z(C)`, with the tensor product
of half-braided objects, has sums and scalar multiples of morphisms inherited from `C`
(`TensorCat.DrinfeldCenter.IsInherited`), and for every such structure it has finite products,
kernels and cokernels; every monomorphism is a kernel and every epimorphism a cokernel; so it is
abelian for this additive structure, and with this linear monoidal structure it is a fusion
category over `k`.

Catalogue: qt-thm-w-ref-add-centreisfusion -/
theorem centreIsFusion (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [P : Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          HasFiniteProducts (DrinfeldCenter C) ∧ HasKernels (DrinfeldCenter C) ∧
            HasCokernels (DrinfeldCenter C) ∧ IsNormalMonoCategory (DrinfeldCenter C) ∧
            IsNormalEpiCategory (DrinfeldCenter C) ∧
            (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = P) ∧
            IsFusion k (DrinfeldCenter C) :=
  sorry

end RefAgreement
