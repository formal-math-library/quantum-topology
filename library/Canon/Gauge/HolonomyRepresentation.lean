/-
The holonomy of a connection on the trivial bundle along paths, and the representation of the
fundamental group given by it.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Canon.Gauge.Connection

/-!
# The holonomy representation of a connection

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`, for a group `G`
of matrices (`Gauge.Connection`).  The holonomy of `A` along a smooth path `Γ` is the path ordered
exponential `P exp ∫ A`: the value at the end of the solution of `k' = k A (Γ')` with `k 0 = 1`.
For a pure gauge `A = u⁻¹ du` it is `u (Γ 0)⁻¹ u (Γ 1)`, and along a path followed by another it
is the product of the two holonomies in the same order.  When `A` is flat it depends on the
homotopy class of the path alone.  Mathlib's `FundamentalGroup` multiplies loops in the opposite
order, so the homomorphism on it given by the holonomy of a flat connection takes the class of a
loop to the holonomy along the loop run backwards, the inverse of that along the loop.

## Main definitions

* `Gauge.Connection.HasHolonomyAlong A Γ g`: the holonomy of `A` along the path `Γ` on `[0, 1]`
  is `g`.
* `Gauge.Connection.HasHolonomy A x₀ ρ`: the homomorphism `ρ` on the fundamental group at `x₀`
  is the holonomy representation of `A`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Gauge.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The element `g` is the holonomy `P exp ∫ A` of the connection `A` along the smooth path
`Γ : [0, 1] → M`: the value at `1` of the map `k` with `k 0 = 1` and
`k' t = k t * A (Γ' t)` on `[0, 1]`, when exactly one map has these two properties.  To first
order it is `1 + ∫ A`, and for `A = u⁻¹ du` it is `u (Γ 0)⁻¹ * u (Γ 1)`.

See more: gukov-a-polynomial p.56
See more: freed-remarks-chern-simons p.7
See more: freed-classical-chern-simons p.32
Convention: path ordering with earlier factors to the left, as `A = u⁻¹ du` and `F = dA + A ∧ A` require; closed interval from 0 to 1; only the end value is kept. It is inverse to the transport `h' = -A (Γ') h` of `d + A`. -/
def HasHolonomyAlong (A : Connection I M G) (Γ : ℝ → M) (g : 𝔸) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1) ∧ ∃ k : ℝ → 𝔸, k 0 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k
      (k t * A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t) ∧
    (∀ k' : ℝ → 𝔸, k' 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k'
        (k' t * A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t) →
      EqOn k' k (Icc 0 1)) ∧
    g = k 1

/-- The homomorphism `ρ` on the fundamental group of `M` at `x₀` is the holonomy representation
of the connection `A`: for every smooth loop `C` at `x₀` the holonomy `P exp ∮ A` along `C` is
`ρ` of the inverse class `C⁻¹`.  So the holonomy along a smooth loop depends on its class alone,
as it does for flat connections.  In the group of classes with `C * D` the loop `C` followed by
`D`, the assignment `C ↦ P exp ∮_C A = ρ C⁻¹` is then a homomorphism, and `ρ` is that
homomorphism read on Mathlib's group.

See more: standard textbooks
See more: standard textbooks
Convention: in Mathlib's π₁, p * q runs q first, so C ↦ P exp ∮_C A reverses products and is no homomorphism there; it is one for path order. ρ is that map composed with inversion of classes, an isomorphism of the two groups: ρ(C⁻¹) = P exp ∮_C A, and ρ(C) is its inverse, the transport of d + A along C. -/
def HasHolonomy (A : Connection I M G) (x₀ : M) (ρ : FundamentalGroup M x₀ →* G) : Prop :=
  ∀ γ : Path x₀ x₀, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) →
    A.HasHolonomyAlong γ.extend
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) : 𝔸)

end Gauge.Connection
