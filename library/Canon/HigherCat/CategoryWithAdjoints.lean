/-
`(∞, n)`-categories with adjoints, in the form in which Ayala and Francis state the condition.
-/
import Canon.HigherCat.Adjoints
import Canon.HigherCat.InftyCategory

/-!
# `(∞, n)`-categories with adjoints, after Ayala and Francis

Ayala and Francis say that an `(∞, n)`-category has adjoints when, for every `k` strictly
between `0` and `n`, each of its `k`-morphisms has a left adjoint and a right adjoint, and they
write `Cat_n^adj` for the full subcategory of the `(∞, n)`-categories that these span.

## Main definitions

* `HigherCat.IsCategoryWithAdjoints X`: the n-uple simplicial space `X` is an `(∞, n)`-category
  that has adjoints.
-/

namespace HigherCat

universe u

/-- An n-uple simplicial space `X` is an `(∞, n)`-category with adjoints, in the sense of Ayala
and Francis, when two conditions hold. First, `X` is an `(∞, n)`-category: a complete n-fold
Segal space. Second, for every `k` with `0 < k < n`, every `k`-morphism of `X` has a left
adjoint and a right adjoint. The `k`-morphisms may have any common source and target, and the
unit and the counit of an adjunction are `(k + 1)`-morphisms that satisfy the two triangle
identities, all compared up to the invertible morphisms of the next dimension. Nothing is asked
of the objects nor of the `n`-morphisms. The `(∞, n)`-categories with adjoints span the full
subcategory `Cat_n^adj` of the `(∞, n)`-categories.

See more: ayala-francis-cobordism-hypothesis p.16
See more: ayala-francis-cobordism-hypothesis p.5
See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: ayala-francis-cobordism-hypothesis p.16
Convention: the `(∞, n)`-categories are the complete n-fold Segal spaces; adjoints are those of `AdmitsAdjoints`, with a unit, a counit and two triangle identities; for `n ≤ 1` no `k` is in range and every `(∞, n)`-category qualifies. -/
def IsCategoryWithAdjoints {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : Prop :=
  IsInftyNCategory X ∧ ∀ k : ℕ, 0 < k → k < n → AdmitsAdjoints k X

end HigherCat
