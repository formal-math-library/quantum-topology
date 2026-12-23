/-
The structure of a bounded open box and its set of points.
-/
import Mathlib.Analysis.Convex.Topology

/-!
# The set of points of a box in Euclidean space

A box is given by a centre and positive half sides; its points are the product of the open
intervals with these centres and half lengths.

## Main definitions and results

* `FactorizationHomology.RnBox n`, with `RnBox.lo`, `RnBox.hi` and `RnBox.set`.
* `FactorizationHomology.RnBox.mem_set`: membership in coordinates.
-/

noncomputable section

namespace FactorizationHomology

/-- A bounded open box in `ℝⁿ` with sides parallel to the axes, the product of the intervals
`(cᵢ - rᵢ, cᵢ + rᵢ)`, given by its centre `c` and its positive half sides `r`. -/
structure RnBox (n : ℕ) : Type where
  /-- The centre of the box. -/
  center : Fin n → ℝ
  /-- The half sides of the box. -/
  radius : Fin n → ℝ
  /-- The half sides are positive. -/
  radius_pos : ∀ i, 0 < radius i

namespace RnBox

variable {n : ℕ}

/-- The lower end of a box in each coordinate. -/
def lo (a : RnBox n) (i : Fin n) : ℝ := a.center i - a.radius i

/-- The upper end of a box in each coordinate. -/
def hi (a : RnBox n) (i : Fin n) : ℝ := a.center i + a.radius i

/-- The set of points of a box. -/
def set (a : RnBox n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (a.lo i) (a.hi i)

/-- Membership in a box in coordinates. -/
theorem mem_set {a : RnBox n} {x : Fin n → ℝ} :
    x ∈ a.set ↔ ∀ i, a.lo i < x i ∧ x i < a.hi i := by
  simp [set, Set.mem_pi]

/-- A box is open. -/
theorem isOpen_set (a : RnBox n) : IsOpen a.set :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- A box is convex. -/
theorem convex_set (a : RnBox n) : Convex ℝ a.set :=
  convex_pi fun _ _ => convex_Ioo _ _

end RnBox

end FactorizationHomology

end
