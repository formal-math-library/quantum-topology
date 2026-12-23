import Canon.FurtherTheorems.LieQuantization
import Mathlib.Algebra.CharP.Defs
import Mathlib.CategoryTheory.Equivalence

/-!
# Quantisation of Lie bialgebras over the power series ring is an equivalence

Over a field of characteristic zero, quantisation is an equivalence from the category of
topologically free Lie bialgebras over `k⟦h⟧` to the category of quantized universal enveloping
algebras over `k`.
-/

universe u v

open CategoryTheory

namespace FurtherTheorems.LieQuantization

/-- **Quantisation is an equivalence of categories.** Over a field `k` of characteristic zero there
is a functor `Q` from the category of topologically free Lie bialgebras over `k⟦h⟧` to the category
of QUE algebras over `k` that quantises every Lie bialgebra and is an equivalence of categories.
In particular every QUE algebra over `k` is isomorphic to the quantisation `Q a` of a Lie bialgebra
`a` over `k⟦h⟧`.

Catalogue: qt-thm-w-part-etingof-kazhdan-quantization-1 -/
theorem exists_quantization_isEquivalence (k : Type u) [Field k] [CharZero k] :
    ∃ Q : FormalLieBialgCat.{u, v} k ⥤ QUEAlgCat.{u, v} k,
      IsQuantizationFunctor (𝟭 (FormalLieBialgCat.{u, v} k)) Q ∧ Q.IsEquivalence ∧
        ∀ A : QUEAlgCat.{u, v} k, ∃ a : FormalLieBialgCat.{u, v} k, Nonempty (Q.obj a ≅ A) :=
  sorry

end FurtherTheorems.LieQuantization
