import Canon.HigherCat.ModelObject

/-!
# Symmetric monoidal functors formed in an ∞-category

A symmetric monoidal object of an ∞-category `C` is a diagram in `C` indexed by Segal's category
`Γ`.  A symmetric monoidal functor between two such objects is a morphism of these diagrams.

## Main definition

* `FurtherNotions.GammaFunctor X Y`: the morphisms from `X` to `Y` of `Γ`-diagrams in `C`.
-/

universe v

open HigherCat

namespace FurtherNotions

/-- A **morphism of `Γ`-diagrams** in an ∞-category `C`, from `X` to `Y`: a 1-morphism from `X` to
`Y` in the ∞-category of functors from Segal's category `Γ` to `C`.  When `C` is the ∞-category of
(∞,n)-categories and `X` and `Y` are symmetric monoidal, this is a **symmetric monoidal functor**
from `X` to `Y`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: C is any simplicial set, the source's being the ∞-category of complete n-fold Segal spaces; nothing is asked of X and Y, since the symmetric monoidal diagrams span a full sub-∞-category. -/
abbrev GammaFunctor {C : SSet.{v}} (X Y : SegalGamma.liftedNerve.{v} ⟶ C) : Type v :=
  SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve.{v} C) (SSet.diagramVertex X)
    (SSet.diagramVertex Y)

end FurtherNotions
