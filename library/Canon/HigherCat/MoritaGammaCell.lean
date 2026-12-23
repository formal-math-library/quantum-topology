/-
The cells of the symmetric monoidal Morita category given by composite algebras.
-/
import Canon.HigherCat.MoritaCell
import Canon.HigherCat.MoritaGammaPresentation
import Canon.HigherCat.Truncation

/-!
# The cells of the symmetric monoidal Morita category

A presentation of the symmetric monoidal Morita category of a symmetric monoidal infinity-category
makes its cells from composite algebras.  This file says when a cell comes from a single composite
algebra, with which values.

## Main definitions

* `HigherCat.MoritaGammaPresentation.IsGivenBy M x a`: the cell `x` is given by a single composite
  algebra with the values `a`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

open InfinityCat

variable {n : ℕ} {V : SSet.{u}}

/-- Let `I` be the first `n` entries of `K`, and let `x` be a point of the level `I` of the
truncated fold Segal space underlying the composite algebras: a cell without a direction for maps
of bimodules.  It *is given by* a map `a` from the nerve of the opposite of `Δⁿ_{/I}` to `V` if
the composite algebra of shape `I` below it has the values `a`: the degenerate cell of `x` of
shape `K` goes to the constant chain at `a`.

Convention: the last entry of K is any; for the entry [0] the chain is the single map a.

See more: standard textbooks -/
def MoritaGammaPresentation.IsGivenBy {q : V ⟶ NFin.{u}}
    {X : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (M : MoritaGammaPresentation q n X)
    {K : Fin (n + 1) → SimplexCategory}
    (x : ((((M.algebras ⋙ underlyingSegal (n + 1)) ⋙ NUpleSimplicialSpace.truncation n 1).obj
      (1 : ℕ)).obj (op ((initFunctor n).obj K))) _⦋0⦌)
    (a : NDelta.over.{u} ((initFunctor n).obj K) ⟶ V) : Prop :=
  (M.values.app (op K)).app (op ⦋0⦌) ((((NUpleSimplicialSpace.truncation.ι n).app
    ((M.algebras ⋙ underlyingSegal (n + 1)).obj (1 : ℕ))).app (op K)).app (op ⦋0⦌) x) =
      algCell K (fst _ _ ≫ a)

end HigherCat
