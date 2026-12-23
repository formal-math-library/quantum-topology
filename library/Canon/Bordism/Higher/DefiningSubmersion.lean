import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Local defining submersions of a subset of a real vector space

A smooth submanifold of a real normed space is, near each of its points, the zero set of a
submersion.  In a space of infinite dimension the submersion takes its values in a normed space
and is asked to split: its derivative at the point has a continuous linear right inverse, so
that the kernel of the derivative has a closed complement.  This file holds the condition on the
map; `Canon.Bordism.Higher.TangentSpace` takes the kernels of the derivatives.
-/

open scoped ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F : E → G` is a local defining submersion of the set `M` at the point `x`: on some open
neighbourhood of `x` the map `F` is smooth and `M` is exactly its zero set, and the derivative of
`F` at `x` is a split surjection, that is, it has a continuous linear right inverse. -/
def IsLocalDefiningSubmersion (M : Set E) (x : E) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (F : E → G) : Prop :=
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ M ∩ U = F ⁻¹' {0} ∩ U ∧
    ∃ s : G →L[ℝ] E, (fderiv ℝ F x).comp s = ContinuousLinearMap.id ℝ G

end HigherBord
