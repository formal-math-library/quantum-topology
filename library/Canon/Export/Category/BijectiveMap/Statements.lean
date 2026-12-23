/-
Statement: for a non-degenerate braided category the functor from the product with the reverse
to the centre is fully faithful on compact objects.
-/
import Canon.PrTensor.IndCompletion
import Canon.PrTensor.RegularAlgebra
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Full faithfulness towards the centre

For a non-degenerate braided tensor category `X` in the presentable setting, a functor from
`X ⊠ X.bop` to the Drinfeld centre of `X` that is the tensor product with the two braidings on
pure tensors is bijective on morphisms of compact objects.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type (u + 1)} [Category.{u} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A]

/-- Let `X` be a non-degenerate braided tensor category in the presentable setting, the
ind-completion of a braided fusion category `A` with trivial Müger centre.  A product `P` of `X`
with its braiding reverse and a functor `H` from `P` to the centre, cocontinuous and linear after
forgetting half-braidings, which on pure tensors is `a ⊗ b` with the braiding on `a` and the
reverse braiding on `b` exist, and every such `H` is bijective on morphisms between finitely presentable objects.

Catalogue: qt-thm-w-export-bijective-map
Convention: non-degenerate means ind-completion of a braided fusion category with trivial Müger centre over an algebraically closed field (semisimplicity narrows the text; false for other units or without rigidity); presentable-setting functors are cocontinuous linear on carriers; compact is for k's universe. -/
theorem bijective_map (hA : TensorCat.HasTrivialMugerCenter A) (X : PrTensor.BrTensCat k)
    (I : A ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) :
    (∃ (P : PrTensor.BrTensCat k) (T : PrTensor.BrTensCat.Product X X.bop P)
        (H : P.carrier ⥤ Center X.carrier),
        PrTensor.IsCocontinuousLinear k (H ⋙ Center.forget X.carrier) ∧
          Nonempty (T.functor ⋙ H ≅ (PrTensor.CentralAlg.regular X).functor)) ∧
      ∀ (P : PrTensor.BrTensCat k) (T : PrTensor.BrTensCat.Product X X.bop P)
        (H : P.carrier ⥤ Center X.carrier),
        PrTensor.IsCocontinuousLinear k (H ⋙ Center.forget X.carrier) →
        Nonempty (T.functor ⋙ H ≅ (PrTensor.CentralAlg.regular X).functor) →
        ∀ p q : P.carrier, IsFinitelyPresentable.{u} p → IsFinitelyPresentable.{u} q →
          Function.Bijective fun f : p ⟶ q => H.map f :=
  sorry

end Export
