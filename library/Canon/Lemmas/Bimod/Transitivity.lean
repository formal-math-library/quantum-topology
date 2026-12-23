import Canon.Lemmas.Bimod.UnderlyingFrobenius
import Canon.Lemmas.Bimod.UnderlyingMonoidal
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# Transitivity of solvable algebras

Let `A` be a special Frobenius algebra of a `k`-linear monoidal category `C` whose bimodules
form a fusion category. A solvable algebra of the category of `A`-`A`-bimodules, that is a
special Frobenius algebra `B'` of that category whose bimodules form a cyclically nilpotent
fusion category, gives a solvable algebra of `C`: the underlying algebra of `B'`. It is special
Frobenius (`TensorCat.isSpecialFrobenius_underlyingMon`) and its bimodules are tensor
equivalent to the bimodules over `B'` (`TensorCat.BimodCatB.isTensorEquivalent_underlyingMon`).

* `TensorCat.HasSolvableAlgebra.of_bimodCat`: the statement.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Transitivity: a solvable algebra of the fusion category of bimodules over a special
Frobenius algebra `A` of `C` gives a solvable algebra of `C`, its underlying algebra. -/
theorem HasSolvableAlgebra.of_bimodCat (A : Mon C) (hfrob : IsSpecialFrobenius A.X)
    (hfus : IsFusion k (BimodCatB A)) (h : HasSolvableAlgebra k (BimodCatB A)) :
    HasSolvableAlgebra k C := by
  obtain ⟨hadd, hlin, hco, hL, hR, B', hB', hfusB', hnilB'⟩ := h
  have e := BimodCatB.isTensorEquivalent_underlyingMon k A hfus B'
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Bimod.underlyingMon B', isSpecialFrobenius_underlyingMon hfrob B' hB', e.isFusion,
    IsCyclicallyNilpotent.of_isTensorEquivalent k hnilB' e⟩

end TensorCat
