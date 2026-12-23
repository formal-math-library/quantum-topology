/-
The higher Morita category of algebras with n compatible multiplications, by recursion on n.
-/
import Canon.HigherCat.AlgUple
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.UnderlyingSegal
import Canon.InfinityCat.RelativeTensor

/-!
# The higher Morita category `Alg_(n)(S)`

Let `S` be an infinity-category with `n` compatible tensor products in which relative tensor
products exist and are preserved by tensoring.  Its higher Morita category `Alg_(n)(S)` is an
`(∞, n + 1)`-category, described by recursion on `n`: `Alg_(0)(S)` is `S`; for `n > 0` the
objects of `Alg_(n)(S)` are the algebras with `n` compatible multiplications in `S`, and the
`(∞, n)`-category of morphisms from an algebra `A` to an algebra `B` is `Alg_(n - 1)` of the
infinity-category of `A`-`B`-bimodules, which has `n - 1` compatible tensor products.  Unwound,
a `k`-morphism for `k ≤ n` is a bimodule between `(k - 1)`-morphisms that carries `n - k`
compatible multiplications, an `(n + 1)`-morphism is a map of such bimodules, and composition
in the first `n` directions is the relative tensor product.

We state the unwound form, in the model of complete fold Segal spaces: `X` is `Alg_(n)(S)` if
it is a completion of the `(n + 1)`-fold Segal space underlying the `(n + 1)`-uple simplicial
space of composite algebras of `S`, whose level at `(I, [j])` is the space of chains of `j`
maps between composite algebras of the shape `I`.  The `(∞, n)`-category `Alg°_(n)(S)`, left
when the `(n + 1)`-morphisms that are not invertible are thrown away, is then the truncation
`(HigherCat.NUpleSimplicialSpace.truncation n 1).obj X`.

## Main definitions

* `HigherCat.IsHigherMoritaCategory p X`: the `(n + 1)`-uple simplicial space `X` is a higher
  Morita category `Alg_(n)(S)` of `S`, given as a map `p : C ⟶ N((Δⁿ)ᵒᵖ)`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- An `(n + 1)`-uple simplicial space `X` *is a higher Morita category* `Alg_(n)(S)` of the
infinity-category `S` with `n` compatible tensor products given by `p : C ⟶ N((Δⁿ)ᵒᵖ)` if `p`
is a `Δⁿ`-monoidal infinity-category each of whose underlying monoidal infinity-categories has
good relative tensor products, and `X` is a completion of the `(n + 1)`-fold Segal space
underlying an `(n + 1)`-uple simplicial space `Y` of composite algebras of `p`.  So `X` is a
complete `(n + 1)`-fold Segal space, an `(∞, n + 1)`-category, with a Dwyer–Kan equivalence
from the fold Segal space underlying `Y`.  With no tensor product a composite algebra is an
object of `S`, the points of `Y` at `[j]` are the chains of `j` maps of `S`, and `X` is `S`
itself, as a complete Segal space.  With `n > 0` tensor products the objects of `Y` are the
algebras with `n` compatible multiplications; its points at `([1], I', [j])` between two
algebras `A` and `B` are the chains of `j` maps of composite algebras of shape `I'`, for the
other `n - 1` tensor products, in the `A`-`B`-bimodules; and the points at `([2], …)` compose
bimodules by the relative tensor product.  This unwinds the recursion that takes, as the
`(∞, n)`-category of morphisms from `A` to `B`, the higher Morita category of the
infinity-category of `A`-`B`-bimodules with its `n - 1` compatible tensor products.

See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the recursion is unwound by Haugseng's construction, a completion of the fold Segal space of composite algebras; an (∞, n + 1)-category is a complete (n + 1)-fold Segal space; of the source's good S only good relative tensor products, for each of the n tensor products, are asked. -/
def IsHigherMoritaCategory (p : C ⟶ NDelta.{u} n) (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Prop :=
  IsDeltaMonoidal n p ∧
    (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) ∧
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (i : (underlyingSegal (n + 1)).obj Y ⟶ X),
      IsAlgUple p Y ∧ IsCompletion i

end HigherCat
