import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Geometry.Manifold.RiemannSurface.Differential

open Filter Topology Manifold

namespace TopologicalRecursion

/-- The pointwise one-form `η : X → ℂ` represents the meromorphic one-form `α` on `X`: for every
point `P`, the coefficient `chartCoeff η P` of `η` in the chart at `P` agrees with the coefficient
of the local form of `α` in that chart on a punctured neighbourhood of the centre `ζ_P(P)`.
Neither side is read at the centre, where the value of `η` and the value of a coefficient of `α`
carry no meaning; so the relation is unchanged when `η` is changed at one point, and it holds of
a term `α` whenever it holds of a term with the same coefficients off a discrete subset.
A standard treatment describes a form through its local expressions in the charts. It gives no pointwise
function and no passage to one: the relation is a convention of this library, not settled by
the usual definition. A function `η` representing a given `α`, and a form `α` represented by a
given meromorphic `η`, are not constructed here.
Original citation: Milne, Modular Functions and Modular Forms, p. 18.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 2, Definition 1.2.
Catalogue: none. -/
def Represents {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (η : X → ℂ)
    (α : RiemannSurface.MeromorphicOneForm X) : Prop :=
  ∀ P, chartCoeff η P =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ) P P)]
    (α.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).coeff

end TopologicalRecursion
