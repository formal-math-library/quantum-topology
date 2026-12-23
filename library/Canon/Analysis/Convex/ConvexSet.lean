import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Real.Basic

/-!
# Convex subsets of a real vector space

The elementary notion: a subset is convex when it contains, with any two of its points, every
point `(1 - t) x + t y` with `0 ≤ t ≤ 1`. `ConvexSet/Sanity.lean` compares it with Mathlib's
`Convex ℝ` and with the description by segments.
-/

/-- A subset `T` of a real vector space `V` is convex when, for any two points `x` and `y` of `T`
and every real number `t` with `0 ≤ t ≤ 1`, the point `(1 - t) x + t y` lies in `T`.

See more: standard textbooks -/
def IsConvexSet {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ T
