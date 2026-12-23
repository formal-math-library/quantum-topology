/-
A Deligne product is the completion of the linear product under finite direct sums.
-/
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.DeligneNatIso
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison

/-!
# Deligne products and the completion under finite direct sums

The `k`-linear product `C ⊗ₖ D` (`TensorCat.LinearProduct`) has the pairs `(X, Y)` as objects and
the spaces `Hom(X, X') ⊗ₖ Hom(Y, Y')` as morphisms. Its completion under finite direct sums is
Mathlib's category `Mat_` of finite families of objects and matrices of morphisms.

* `TensorCat.isDeligneProduct_iff_completion`: a functor on `C × D` exhibits a Deligne product
  exactly when its target is equivalent to this completion, each pair going to its image.
-/

open CategoryTheory

universe w v u₁ u₂ u₃

namespace TensorCat

attribute [local instance] matCompletionLinear

/-- **The Deligne product is the completion of `C ⊗ₖ D` under finite direct sums.** A functor
`T : C × D ⥤ E` exhibits `E` as the Deligne product of `C` and `D` if and only if there is a
`k`-linear equivalence of that completion with `E` that sends the pair `(X, Y)` to `T (X, Y)`,
naturally in `X` and `Y`. -/
theorem isDeligneProduct_iff_completion {k : Type w} [Field k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E} :
    IsDeligneProduct k T ↔ ∃ G : Mat_ (LinearProduct k C D) ⥤ E,
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧
        Nonempty (DeligneProduct.box k C D ⋙ G ≅ T) := by
  refine ⟨(DeligneProduct.isDeligneProduct_box k C D).exists_functor_isEquivalence, ?_⟩
  rintro ⟨G, _, _, _, ⟨e⟩⟩
  exact ((DeligneProduct.isDeligneProduct_box k C D).comp_isEquivalence G).of_natIso e

end TensorCat
