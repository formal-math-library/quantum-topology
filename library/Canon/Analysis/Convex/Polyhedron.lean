/-
Convex polyhedra in real vector spaces.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic

/-!
# Convex polyhedra

A convex polyhedron is cut out of a real vector space by finitely many linear inequalities.  It
need not be bounded: the unit ball of a seminorm with a nonzero null space may be one.

## Main definitions

* `IsConvexPolyhedron s`: the set `s` is an intersection of finitely many closed half-spaces.
-/

/-- The set `s` is a **convex polyhedron**, possibly unbounded: for finitely many linear
functionals `ℓ` and real numbers `c` it is the intersection of the closed half-spaces
`{x | ℓ x ≤ c}`.  The empty family gives the whole space.

See more: brady-mccammond-braids-posets-orthoschemes p.4, friedl-vidussi-twisted-alexander-fibered p.26
Convention: the polytopes of the first source are the bounded ones among these; boundedness is not asked for, as the norm balls of the second may be non-compact.  The functional `0` is allowed, so the empty set is a polyhedron. -/
def IsConvexPolyhedron {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) : Prop :=
  ∃ F : Finset ((E →ₗ[ℝ] ℝ) × ℝ), s = {x | ∀ q ∈ F, q.1 x ≤ q.2}
