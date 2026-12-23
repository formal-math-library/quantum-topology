import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.ClusterPt

/-!
# The limit set of a group of hyperbolic isometries

Hyperbolic space is taken in the Poincaré ball model: the open unit ball of a real inner product
space `E` (hyperbolic `n`-space for `E = EuclideanSpace ℝ (Fin n)`), with the distance
`PoincareBall.hyperbolicDist`. Its sphere at infinity is the unit sphere of `E`. The limit set of
a group `Γ` of isometries is the set of points of that sphere at which an orbit of `Γ`
accumulates.
-/

noncomputable section

open Filter Topology

namespace PoincareBall

/-- The hyperbolic distance of the Poincaré ball model between two points `u`, `v` of the open
unit ball: `arcosh (1 + 2 ‖u - v‖² / ((1 - ‖u‖²) (1 - ‖v‖²)))`. -/
def hyperbolicDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Metric.ball (0 : E) 1) : ℝ :=
  Real.arcosh (1 + 2 * ‖(u : E) - v‖ ^ 2 / ((1 - ‖(u : E)‖ ^ 2) * (1 - ‖(v : E)‖ ^ 2)))

/-- The group of hyperbolic isometries of the Poincaré ball: the bijections of the open unit ball
onto itself that preserve `hyperbolicDist`. Orientation-reversing isometries are included. -/
def isometryGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup (Equiv.Perm (Metric.ball (0 : E) 1)) where
  carrier := {f | ∀ u v, hyperbolicDist (f u) (f v) = hyperbolicDist u v}
  one_mem' _ _ := rfl
  mul_mem' hf hg u v := by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, hg]
  inv_mem' {f} hf u v := by
    rw [← hf (f⁻¹ u) (f⁻¹ v), Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The *limit set* of a group `Γ` of isometries of hyperbolic space, computed from the point `x`:
the points `p` of the sphere at infinity (`‖p‖ = 1`) that are accumulation points, in the ambient
space `E`, of the orbit `Γ x` in the Poincaré ball. `Γ` is any subgroup of the isometry group; it
need not be discrete, nor consist of orientation-preserving maps.
See more: standard textbooks -/
def limitSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : Subgroup (isometryGroup E)) (x : Metric.ball (0 : E) 1) : Set E :=
  {p | ‖p‖ = 1 ∧ AccPt p (𝓟 (Set.range fun γ : Γ =>
    (((γ : isometryGroup E) : Equiv.Perm (Metric.ball (0 : E) 1)) x : E)))}

end PoincareBall
