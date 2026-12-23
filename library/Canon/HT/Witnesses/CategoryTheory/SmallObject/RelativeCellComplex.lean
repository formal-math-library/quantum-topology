import Canon.CategoryTheory.SmallObject.RelativeCellComplex
import Canon.CategoryTheory.SmallObject.RelativeCellComplex.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

namespace HT.Witnesses.CategoryTheory.SmallObject.RelativeCellComplex

open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty _root_.SSet Simplicial

/-- The anodyne extensions of simplicial sets, `ᴸ(Jᴿ)` for `J` the horn inclusions, form a left
saturated class (coproducts and transfinite composites indexed in `Type`). -/
theorem anodyneExtensions_isLeftSaturated : anodyneExtensions.{0}.IsLeftSaturated.{0} :=
  _root_.CategoryTheory.llp_isLeftSaturated _

/-- Non-degeneracy: the horn inclusion `Λ[1, 0] ⟶ Δ[1]` is an anodyne extension. -/
theorem anodyneExtensions_horn_one_zero : anodyneExtensions.{0} Λ[1, 0].ι :=
  anodyneExtensions.horn_ι 0

end HT.Witnesses.CategoryTheory.SmallObject.RelativeCellComplex

