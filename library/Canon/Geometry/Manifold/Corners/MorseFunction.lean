import Canon.Geometry.Manifold.Corners.NondegenerateCritical

/-!
# Morse functions on a manifold with corners

A smooth function on a manifold with corners is a Morse function when each of its critical points
(in the sense of the inward tangent cone) is non-degenerate.
-/

open scoped Manifold ContDiff

namespace Manifold

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

/-- A *Morse function* on a manifold with corners `M` (charts in `ℝ^n_+`): a smooth `f : M → ℝ`
each of whose critical points `p` is non-degenerate. This asks for a chart `φ` around `p` in
which, with `g = f ∘ φ⁻¹`, the second derivative `D²g(φ(p))` restricted to `K × K` is
non-degenerate: no `v ≠ 0` of `K` pairs to zero with all of `K`. Tangent vectors at `p` are
written in the coordinates of `φ`, where `K` (standing for `dφ_p(K_p)`) is all of `ℝ^n` if
`df_p = 0` and is the tangent space `{u | u_i = 0 whenever φ_i(p) = 0}` of the stratum through
`p` if `df_p ≠ 0`. At a corner whose stratum is a point the second case has `K = 0`. If
`df_p ≠ 0`, each partial derivative `∂g/∂y_i` at `φ(p)` with `φ_i(p) = 0` has to be non-zero.
Convention: critical means `Manifold.IsConeCriticalPoint`; derivatives of `g = f ∘ φ⁻¹` are within the quadrant, `φ` a chart of the atlas; where `df_p ≠ 0`, non-degeneracy also asks that each derivative normal to the stratum is non-zero (the Hessian on the stratum does not see those directions).
See more: lauda-pfeiffer-open-closed-strings p.18
See more: schommer-pries-thesis-2d-extended-tqft p.38
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.6, with the Hessian at a critical
point with `df_p ≠ 0` restricted to the tangent space of the stratum in place of `ker df_p`. -/
def IsCornerMorseFunction [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] (f : M → ℝ) :
    Prop :=
  ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ p : M, IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n) f p →
      IsNondegenerateCornerCriticalPoint n f p

end Manifold
