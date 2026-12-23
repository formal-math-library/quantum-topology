import Canon.Geometry.Manifold.Analytic.StandardSheaf
import Canon.Geometry.Manifold.MorseTheory.AInfinity

universe w u

open CategoryTheory Topology TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace OpenWithDefiningFunction

variable {S : AnalyticManifoldSetSystem.{u}} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M] (R : Type u) [Ring R]
  [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]
  [∀ Y : Set M, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]

/-- The value `P(U) = i_*R_U` of the dg functor `P : Open(X) → Sh(X)` on an object `U = (U, m)` of
`Open(X)` relative to a set system `S` (`OpenWithDefiningFunction S I M`; the source's `Open(X)`
relative to an analytic-geometric category `C` has the objects of
`OpenWithDefiningFunction C.sets I M`): the standard object `Ri_*(R_U[0])` of the constant sheaf
`R_U` (`ℂ_U` in the source), `i : U ↪ M` the inclusion. It depends on `U` only, not on `m`. The
action of `P` on morphisms is not defined here.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
def standardSheaf (U : OpenWithDefiningFunction S I M) :
    DerivedCategory.Plus ((TopCat.of M).Sheaf (ModuleCat.{u} R)) :=
  (TopCat.Sheaf.standardSheaf R U.carrier).obj
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of U.carrier)) (ModuleCat.{u} R)).obj
      (ModuleCat.of R R))

end OpenWithDefiningFunction

end Manifold
