import Canon.Geometry.Manifold.Corners.CriticalPoint

/-!
# Non-degenerate critical points on a manifold with corners

A critical point of a function on a manifold with corners (in the sense of the inward tangent
cone) is non-degenerate when the Hessian, read in a chart and restricted to the subspace `K_p`
cut out of `ker df_p` by the boundary coordinates along which `f` has a non-zero partial
derivative, is non-degenerate.
-/

open Set
open scoped Manifold

noncomputable section

namespace Manifold

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

/-- A critical point `p` of `f : M → ℝ` on a manifold with corners `M` (charts in `ℝ^n_+`) is
*non-degenerate*: in every chart `φ` of the atlas around `p`, with `g = f ∘ φ⁻¹`, the second
derivative `D²g(φ(p))` restricted to `K × K` is non-degenerate, i.e. no `v ≠ 0` of `K` pairs to
zero with all of `K`. Here `J` is the set of indices `i` with `φ_i(p) = 0` and `∂_i g(φ(p)) ≠ 0`,
and `K` consists of the `v` with `Dg(φ(p)) v = 0` and `v_i = 0` for `i ∈ J`; tangent vectors at
`p` are written in the coordinates of `φ`, so `K` stands for `dφ_p(K_p)`. For the zero subspace
`K` the condition holds (the determinant of the empty matrix being `1`).
Convention: critical means `Manifold.IsConeCriticalPoint`; derivatives of `g = f ∘ φ⁻¹` are taken within the quadrant `ℝ^n_+`, and one that does not exist reads `0`; `M` being a manifold with corners and `f` smooth are not required.
See more: lauda-pfeiffer-open-closed-strings p.18
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.6(1), with the Hessian restricted to
the subspace `K_p` in place of `ker df_p`. -/
def IsNondegenerateCornerCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n) f p ∧
    ∀ φ ∈ atlas (EuclideanQuadrant n) M, p ∈ φ.source →
      let Q : Set (EuclideanSpace ℝ (Fin n)) := range (modelWithCornersEuclideanQuadrant n)
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y => f (φ.symm ((modelWithCornersEuclideanQuadrant n).symm y))
      let x : EuclideanSpace ℝ (Fin n) := (φ p).1
      let J : Set (Fin n) :=
        {i | x i = 0 ∧ fderivWithin ℝ g Q x (EuclideanSpace.single i 1) ≠ 0}
      let K : Set (EuclideanSpace ℝ (Fin n)) :=
        {v | fderivWithin ℝ g Q x v = 0 ∧ ∀ i ∈ J, v i = 0}
      ∀ v ∈ K, (∀ w ∈ K, fderivWithin ℝ (fderivWithin ℝ g Q) Q x v w = 0) → v = 0

end Manifold
