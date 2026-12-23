/-
The twisted structure of a manifold with an `Hₙ`-structure.
-/
import Canon.Geometry.Manifold.Bordism.Reflection
import Mathlib.Algebra.Order.Star.Real

/-!
# The composite of `φ` with itself

This file concerns the composite `φ_trans_φ` for the data `(φ, σ, k₀)` of the bar involution.
-/

open Bundle Set Function Topology Manifold MulOpposite Bordism
open scoped ContDiff HnManifold

noncomputable section

universe u

namespace ComplementaryLemmas.BarTwist

variable {n : ℕ} [NeZero n] {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} (B : BarData ρ)

/-- The automorphism is an involution. -/
theorem φ_trans_φ : B.φ.trans B.φ = .refl G := ContinuousMulEquiv.ext B.φ_φ

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}

variable {ψ : G ≃ₜ* G} {τ : Matrix.orthogonalGroup (Fin n) ℝ} {X : HnManifold.{u} I ρ}
  {X' : HnManifold.{u} I' ρ} {f : X.carrier → X'.carrier}
  {F : X.hnStructure.bundle.E → X'.hnStructure.bundle.E} {V : Set X.carrier}

end ComplementaryLemmas.BarTwist
