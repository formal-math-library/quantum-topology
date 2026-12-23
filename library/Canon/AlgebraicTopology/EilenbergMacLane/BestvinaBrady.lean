import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Instances.AddCircle.Real

open Set

noncomputable section

namespace BestvinaBrady

/-- The angle-sum map `f : T^{2n} → S¹`, `f(θ₁, …, θ₂ₙ) = θ₁ + ⋯ + θ₂ₙ`, with the torus
`T^{2n}` the product of the `2n` circles `S¹ = ℝ/ℤ` indexed by `Fin n × Fin 2`. On `π₁` it sends
the generator of every circle factor to `1 ∈ ℤ = π₁(S¹)`.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def angleSum (n : ℕ) : C(UnitAddTorus (Fin n × Fin 2), UnitAddCircle) where
  toFun θ := ∑ j, θ j
  continuous_toFun := continuous_finsetSum _ fun j _ => continuous_apply j

/-- The product `X = (S¹ ∨ S¹)ⁿ` of `n` wedges of two circles, as a subspace of `T^{2n}`: each
`S¹ ∨ S¹ ⊆ T²` is the `1`-skeleton `{(a, b) | a = 0 ∨ b = 0}` of the usual CW structure on
`T² = S¹ × S¹` (one vertex, two edges, one square), wedged at the vertex `0`.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def wedgeProduct (n : ℕ) : Set (UnitAddTorus (Fin n × Fin 2)) :=
  {θ | ∀ i, θ (i, 0) = 0 ∨ θ (i, 1) = 0}

/-- The Stallings–Bestvina–Brady complex `Z = X ∩ f⁻¹(0)`: the points of the product of wedges
of circles `X ⊆ T^{2n}` at which the angle sum `f` vanishes. For `n = 1` it is the vertex.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def levelComplex (n : ℕ) : Set (UnitAddTorus (Fin n × Fin 2)) :=
  wedgeProduct n ∩ angleSum n ⁻¹' {0}

/-- The covering space `X̃ → X` with deck group `ℤ`, realised as the pullback of the universal
cover `ℝ → S¹` along
`f|X`: the pairs `(θ, t) ∈ X × ℝ` with `t ≡ f(θ) mod 1`. The deck group `ℤ` acts by
`(θ, t) ↦ (θ, t + k)`. For `n ≥ 1`, `(f|X)_* : π₁(X) → π₁(S¹) = ℤ` is onto and `X̃` is the
connected covering corresponding to its kernel. For `n = 0`, `X` is a point and `X̃` is the
trivial `ℤ`-cover, a discrete `ℤ`, with the deck action unchanged.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def cover (n : ℕ) : Set (UnitAddTorus (Fin n × Fin 2) × ℝ) :=
  {p | p.1 ∈ wedgeProduct n ∧ ((p.2 : ℝ) : UnitAddCircle) = angleSum n p.1}

/-- The covering projection `X̃ → X`, `(θ, t) ↦ θ`.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def coverProj (n : ℕ) : C(cover n, wedgeProduct n) where
  toFun p := ⟨p.1.1, p.2.1⟩
  continuous_toFun := by fun_prop

/-- The lift `f̃ : X̃ → ℝ` of the angle sum `f` to the cover, `(θ, t) ↦ t`; it satisfies
`f̃(p) mod 1 = f(coverProj p)`, and `Z` lifts homeomorphically to `f̃⁻¹(0)`.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
def liftedAngleSum (n : ℕ) : C(cover n, ℝ) where
  toFun p := p.1.2
  continuous_toFun := by fun_prop

/-- The angle sum evaluates as the sum of the coordinates.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
@[simp]
theorem angleSum_apply (n : ℕ) (θ : UnitAddTorus (Fin n × Fin 2)) :
    angleSum n θ = ∑ j, θ j :=
  rfl

/-- Membership in the product of wedges `X`: in every factor one of the two angles vanishes.

See more: Friedl, Algebraic topology I-VI; Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
@[simp]
theorem mem_wedgeProduct (n : ℕ) (θ : UnitAddTorus (Fin n × Fin 2)) :
    θ ∈ wedgeProduct n ↔ ∀ i, θ (i, 0) = 0 ∨ θ (i, 1) = 0 :=
  Iff.rfl

end BestvinaBrady
