/-
The Drinfeld centre as a symmetric monoidal functor on indecomposable multifusion categories.
-/
import Canon.FurtherTheorems.SymmetricCentre
import Canon.TensorCat.BimoduleEndBimodule
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre as a symmetric monoidal functor

* `FurtherTheorems.SymmetricCentre.drinfeldCenter_symmetricMonoidal`: sending an indecomposable
  multifusion category to its Drinfeld centre and a nonzero semisimple bimodule category to its
  category of bimodule endofunctors is a symmetric monoidal functor for the Deligne tensor product.
-/

universe w v

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits TensorCat

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- **The centre functor is symmetric monoidal.** Over an algebraically closed field of
characteristic zero, `C ↦ Z(C)`, `[M] ↦ [Fun_{C|D}(M, M)]` is a symmetric monoidal functor from
indecomposable multifusion categories and equivalence classes of nonzero semisimple bimodule
categories to nondegenerate braided fusion categories and equivalence classes of closed multifusion
bimodules, both with the Deligne tensor product. Explicitly:

* `C ⊠ C'` exists and is indecomposable multifusion, and `Z(C ⊠ C')` is the Deligne tensor product
  `Z(C) ⊠ Z(C')` as a braided category;
* `M ⊠ M'` exists and is nonzero and semisimple, and `Fun_{C|D}(M ⊠ M', M ⊠ M')`, for `C = C₁ ⊠ C₂`
  and `D = D₁ ⊠ D₂`, is the product of `Fun_{C₁|D₁}(M, M)` and `Fun_{C₂|D₂}(M', M')` as a monoidal
  bimodule;
* `Z(Vec)` is braided equivalent to `Vec`;
* these identifications can be chosen natural, coherent and compatible with the symmetry.

Convention: products are given by their universal properties. Categories are small; every multifusion category and every finite semisimple bimodule category is equivalent to a small one.

Catalogue: qt-thm-w-part-kong-zheng-centre-functor-1 -/
theorem drinfeldCenter_symmetricMonoidal :
    (∀ C C' : FinTensorCat.{w, v, v} k, IsIndecomposableMultifusion k C.carrier →
        IsIndecomposableMultifusion k C'.carrier →
          (∃ E : FinTensorCat.{w, v, v} k, Nonempty (FinTensorCat.Product C C' E)) ∧
            ∀ E : FinTensorCat.{w, v, v} k, Nonempty (FinTensorCat.Product C C' E) →
              IsIndecomposableMultifusion k E.carrier ∧
                Nonempty (BraidedProduct k (linearMonoidalCat k C.carrier)
                  (linearMonoidalCat k C'.carrier) (linearMonoidalCat k E.carrier))) ∧
      (∀ C₁ C₂ C D₁ D₂ D : FinTensorCat.{w, v, v} k, IsIndecomposableMultifusion k C₁.carrier →
        IsIndecomposableMultifusion k C₂.carrier → IsIndecomposableMultifusion k D₁.carrier →
        IsIndecomposableMultifusion k D₂.carrier →
        ∀ (S : FinTensorCat.Product C₁ C₂ C) (T : FinTensorCat.Product D₁ D₂ D)
          (M : FinBimodCat k C₁ D₁) (M' : FinBimodCat k C₂ D₂),
          IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsSemisimple M'.carrier → (∃ m : M'.carrier, ¬ IsZero m) →
            (∃ P : FinBimodCat k C D, Nonempty (FinBimodCat.ExternalProduct M M' S T P)) ∧
              ∀ P : FinBimodCat k C D, Nonempty (FinBimodCat.ExternalProduct M M' S T P) →
                IsSemisimple P.carrier ∧ (∃ p : P.carrier, ¬ IsZero p) ∧
                  ∃ (S' : BraidedProduct k (linearMonoidalCat k C₁.carrier)
                      (linearMonoidalCat k C₂.carrier) (linearMonoidalCat k C.carrier))
                    (T' : BraidedProduct k (linearMonoidalCat k D₁.carrier)
                      (linearMonoidalCat k D₂.carrier) (linearMonoidalCat k D.carrier)),
                    Nonempty (BimoduleProduct S' T' M.endBimodule M'.endBimodule P.endBimodule)) ∧
      IsBraidedEquivalent k (linearMonoidalCat k (FGModuleCat.{w} k)) (FGModuleCat.{w} k) ∧
      Nonempty (SymmetricMonoidalFunctor k
        (fun C : FinTensorCat.{w, v, v} k => linearMonoidalCat k C.carrier)
        fun M => M.endBimodule) :=
  sorry

end FurtherTheorems.SymmetricCentre
