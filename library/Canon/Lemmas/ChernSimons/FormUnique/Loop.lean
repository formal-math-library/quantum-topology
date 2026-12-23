/-
One-parameter loops in a Lie group.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# One-parameter loops

A one-parameter loop is a smooth one-parameter subgroup with period `1`.  It turns the fibres of a
principal bundle over a torus, and its velocity is a period of the exponential.

## Main definitions

* `ChernSimons.FormUnique.Loop`, `ChernSimons.FormUnique.Loop.velocity`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.FormUnique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- A smooth one-parameter subgroup with period one. -/
structure Loop where
  /-- The curve. -/
  toFun : ℝ → G
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ toFun
  /-- It is a homomorphism. -/
  map_add : ∀ s t, toFun (s + t) = toFun s * toFun t
  /-- It closes up at one. -/
  map_one : toFun 1 = 1

namespace Loop

variable {I G}

instance : CoeFun (Loop I G) fun _ => ℝ → G :=
  ⟨Loop.toFun⟩

variable (σ : Loop I G)

/-- A loop starts at the identity. -/
theorem map_zero : σ 0 = 1 :=
  mul_eq_left.1 (show σ 0 * σ 0 = σ 0 by rw [← σ.map_add, add_zero])

/-- A loop is one at the integers. -/
theorem map_int (k : ℤ) : σ k = 1 := by
  induction k with
  | zero => rw [Int.cast_zero, σ.map_zero]
  | succ k hk => push_cast at hk ⊢; rw [σ.map_add, hk, σ.map_one, one_mul]
  | pred k hk =>
    push_cast at hk ⊢
    have h := σ.map_add (-(k : ℝ) - 1) 1
    rw [sub_add_cancel, hk, σ.map_one, mul_one] at h
    exact h.symm

/-- The velocity of a loop at the identity. -/
def velocity : GroupLieAlgebra I G :=
  mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)

end Loop

end ChernSimons.FormUnique
