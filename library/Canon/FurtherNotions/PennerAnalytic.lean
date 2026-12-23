/-
Functions on decorated Teichmüller space that are real-analytic in lambda lengths.
-/
import Canon.Surface.IdealTriangulation
import Canon.Teichmuller.LambdaLength
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Penner's real-analytic structure

On a punctured surface the lambda lengths `λ e = exp (δ e / 2)` of the edges `e` of an ideal
triangulation are coordinates on decorated Teichmüller space: together they form a bijection `Λ`
onto the open orthant of positive numbers.  These coordinate systems, one for each ideal
triangulation, are the charts of Penner's real-analytic structure.

## Main definitions

* `ComparisonTheorems.PennerAnalytic.IsRealAnalyticIn T f`: the function `f ∘ Λ⁻¹` of the lambda lengths
  on `T` is real-analytic on the open orthant.
-/

noncomputable section

namespace ComparisonTheorems.PennerAnalytic

open Teichmuller DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F E : Type*} [Fintype E]

/-- **Real-analytic functions in Penner's coordinates.**  The function `f` on decorated Teichmüller
space is real-analytic in the lambda lengths of the ideal triangulation `T`: it is a function `G`
of the lambda lengths of the edges of `T`, and `G` is real-analytic at every point of the open
orthant.  On a punctured surface the lambda lengths are a bijection `Λ` onto this orthant, and so
`G` is `f ∘ Λ⁻¹` there.

See more: penner-cell-decomposition-compactification p.8
Convention: lambda lengths are `exp (δ / 2)`; the factor `√2` of the cited paper is a dilation of the coordinates and changes no function from analytic to not analytic; `ι` is the inclusion of a punctured surface in the closed one, and for other maps the same words define it. -/
def IsRealAnalyticIn (T : Surface.IdealTriangulation S F E) (f : DecoratedSpace ι → ℝ) : Prop :=
  ∃ G : (E → ℝ) → ℝ, AnalyticOnNhd ℝ G {v | ∀ e, 0 < v e} ∧
    ∀ x, f x = G fun e => pennerCoordinate x (T.edgeSet e)

end ComparisonTheorems.PennerAnalytic
