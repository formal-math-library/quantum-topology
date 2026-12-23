/-
The null space of the Thurston seminorm: statement.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.Orientation
import Canon.Manifold3.RealClass
import Canon.Manifold3.ThurstonSeminorm
import Canon.FurtherTheorems.DualSurface
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The null space of the Thurston seminorm

* `FurtherTheorems.DualSurface.preimage_zero_thurstonSeminorm_eq_span`: the classes of norm zero are
  spanned by integral classes dual to surfaces without components of negative Euler characteristic.
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.DualSurface

/-- **The null space of the Thurston seminorm** (Thurston).  Let `M` be a compact, connected,
oriented 3-manifold, with or without boundary, and let `x` be its Thurston seminorm, the one
seminorm on `H¹(M; ℝ)` that extends the Thurston norm.  The set of the classes `v` with `x(v) = 0`
is a linear subspace of `H¹(M; ℝ)`; it is spanned over `ℝ` by the integral classes that are dual
to a properly embedded surface all of whose components have non-negative Euler characteristic.

Catalogue: qt-thm-w-part-thurston-norm-fibred-faces-1
Convention: `M` is connected, as the source's manifolds are (its p.4). -/
theorem preimage_zero_thurstonSeminorm_eq_span
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      p ⁻¹' {0} = Submodule.span ℝ {v | ∃ (φ : IntegralFirstCohomology M x₀) (S : Set M),
        v = realClass φ ∧ IsProperDual φ S ∧
          ∀ s : S, 0 ≤ AlgebraicTopology.eulerCharacteristic (connectedComponent s)} := sorry

end FurtherTheorems.DualSurface
