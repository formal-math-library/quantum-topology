/-
The limit set of a group of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.IdealVertex
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The limit set

The sphere at infinity of the upper half-space is `OnePoint ℂ`, and `Hyperbolic.idealNhds p` says
when points of the upper half-space come near its point `p`.

## Main definitions

* `Hyperbolic.limitSet Γ`: the limit set of a group `Γ` of isometries of the upper half-space.
* `Hyperbolic.pslLimitSet G`: the limit set of a subgroup `G` of `PSL(2, ℂ)`.
-/

noncomputable section

namespace Hyperbolic

/-- The *limit set* of a group `Γ` of isometries of hyperbolic 3-space: the points of the sphere
at infinity `ℂ ∪ {∞}` at which the orbit of the point `(0, 1)` of the upper half-space
accumulates, that is, near which orbit points lie in every neighbourhood.

See more: thurston-gt3m-notes p.186
Convention: only dimension three, in the upper half-space model instead of the ball; `(0, 1)` is the base point, on which the set does not depend; `Γ` may be any subgroup of the isometry group, discrete or not, orientation preserving or not. -/
def limitSet (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Set (OnePoint ℂ) :=
  {p | ∃ᶠ x in idealNhds p, ∃ γ ∈ Γ, γ (UpperHalfSpace.mk 0 1 one_pos) = x}

/-- The limit set of a subgroup `G` of `PSL(2, ℂ)`: that of the group of isometries of hyperbolic
3-space by which `G` acts, the Poincaré extensions of the matrices whose classes lie in `G`.

See more: thurston-gt3m-notes p.186
Convention: `PSL(2, ℂ)` is read as the group of orientation preserving isometries through Poincaré extension, both matrices above a class giving one isometry; `G` need not be discrete. -/
def pslLimitSet (G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    Set (OnePoint ℂ) :=
  limitSet ((G.comap (QuotientGroup.mk' _)).map moebius)

end Hyperbolic

end
