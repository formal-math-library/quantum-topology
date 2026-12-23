/-
Finite monoidal categories as module categories with a balanced tensor product.
-/
import Canon.Lemmas.Checks.FiniteAbelian
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.FurtherNotions.MonoidalBimodule

/-!
# Finite monoidal categories

A finite monoidal category is a monoidal category that is equivalent to the modules over a
finite-dimensional algebra and has a balanced tensor product.

## Main results

* `ComparisonTheorems.MonoidalBimodule.isFiniteMonoidal_iff`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace ComparisonTheorems.MonoidalBimodule

universe w

/-- **Finite monoidal categories.** A monoidal category with actions of the finite-dimensional
vector spaces is finite monoidal exactly when it is linearly equivalent to the category of finitely
generated modules over a finite-dimensional algebra and its tensor product is a balanced functor
over the vector spaces. -/
theorem isFiniteMonoidal_iff {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalRightAction (FGModuleCat.{w} k) C]
    [MonoidalLeftAction (FGModuleCat.{w} k) C]
    (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) C))
    (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) C)) :
    IsFiniteMonoidal k C ↔
      (∃ (A : Type w) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (e : C ≌ FGModuleCat.{w} A), e.functor.Additive ∧ e.functor.Linear k) ∧
      ∃ B : BalancedFunctor k (FGModuleCat.{w} k) C C C, B.functor = curriedTensor C := by
  rw [← Checks.isFiniteAbelian_iff_exists_equivalence]
  exact ⟨fun h => ⟨h.1, FiniteModules.vectBalancedFunctor hr hl h.2, rfl⟩,
    fun ⟨h, B, hB⟩ => { h with tensor_bilinear := hB ▸ B.isRightExactBilinear }⟩

end ComparisonTheorems.MonoidalBimodule
