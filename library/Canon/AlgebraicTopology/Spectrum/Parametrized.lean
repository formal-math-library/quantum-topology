import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Parametrized spectra

A parametrized spectrum over a space `X` is a functor of ∞-categories from `X`, regarded as an
∞-groupoid by its singular simplicial set, to the ∞-category `Sp` of spectra. They are the objects
of the functor ∞-category `Sp^X = Fun(X, Sp)`.

## Main definitions

* `TopCat.parametrizedSpectra X`: the ∞-category `Sp^X`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed

/-- The ∞-category `Sp^X = Fun(X, Sp)` of parametrized spectra over a space `X`: the simplicial
set of maps from the singular simplicial set of `X` to the ∞-category `Sp` of spectra. Its vertices,
the parametrized spectra over `X`, are the functors from `X` to `Sp`.

See more: nikolaus-scholze-tc p.108
See more: nikolaus-scholze-tc p.108
Convention: the space `X` is a topological space, regarded as an ∞-groupoid through its singular simplicial set, and lies one universe above the spaces of which `Sp` is the stabilisation, so that any small space may be lifted. -/
noncomputable def TopCat.parametrizedSpectra (X : TopCat.{u + 1}) : SSet.{u + 1} :=
  (ihom (TopCat.toSSet.obj X)).obj SSet.infinityCategoryOfSpectra.{u}
