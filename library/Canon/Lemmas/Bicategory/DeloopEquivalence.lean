/-
The 1-morphisms of the idempotent completion of a delooping are the bimodules.
-/
import Canon.Lemmas.Bicategory.DeloopBimod

/-!
# Bimodules as 1-morphisms of an idempotent completion

Between two separable algebras, seen as objects of the idempotent completion of a delooping, the
1-morphisms with their 2-morphisms are equivalent to the bimodules with their maps.

## Main results

* `CategoryTheory.Bicategory.SeparableMonad.exists_equivalence_bimod`
-/

universe v u

namespace CategoryTheory.Bicategory.SeparableMonad

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- **The 1-morphisms are the bimodules**: taking the bimodule of a 1-morphism from `P` to `Q` is an
equivalence with the bimodules over the algebras of `Q` and `P`. -/
theorem exists_equivalence_bimod (P Q : SeparableMonad (MonoidalDelooping A)) :
    ∃ e : MonadBimod P.p Q.p ≌ Bimod Q.algebra P.algebra, ∀ M, e.functor.obj M = bimod M := by
  have := bimodFunctor_isEquivalence (P := P) (Q := Q)
  exact ⟨(bimodFunctor P Q).asEquivalence, fun _ => rfl⟩

end CategoryTheory.Bicategory.SeparableMonad
