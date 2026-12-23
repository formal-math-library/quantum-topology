import Canon.Geometry.Orbifold.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Nodes of a three-dimensional orbifold

The suborbifolds of a three-dimensional orbifold with boundary along which a Kleinian structure can
degenerate: a short one-suborbifold becomes a cusp, and the orbifold is cut open along a node.
-/

open Set Metric

universe u

variable {X : Type u} [TopologicalSpace X]

namespace ComplementaryLemmas.OrbifoldNode

/-- The boundary of the 3-orbifold `A`: the points that a chart puts on the plane that bounds the
half-space. -/
def boundary (A : OrbifoldWithBoundary 3 X) : Set X :=
  {x | ∃ c ∈ A.atlas, ∃ y : c.source, c.proj y = x ∧ (y : EuclideanHalfSpace 3).1 0 = 0}

/-- The set `T` is a suborbifold of the 3-orbifold `A`, and `c` presents it as the quotient of the
space `M` by a finite group. Suitable charts of `A` turn `T` into the subset `L` of the half-space,
the isotropy groups of its points are those in `A`, and `Q` is the part of `M` over the boundary of
`A`. -/
def IsPresentedBy (A : OrbifoldWithBoundary 3 X) {T : Set X} {M : Type*} [TopologicalSpace M]
    (c : OrbifoldChart (continuousGroupoid M) T) (L : Set (EuclideanHalfSpace 3)) (Q : Set M) :
    Prop :=
  (∀ x ∈ T, ∃ d, A.IsChart d ∧ x ∈ range d.proj ∧
    d.proj ⁻¹' T = {y : d.source | (y : EuclideanHalfSpace 3) ∈ L}) ∧
  c.source = ⊤ ∧ Function.Surjective c.proj ∧ ∀ y,
    Nonempty (c.isotropy y ≃* A.isotropyGroup (c.proj y)) ∧
      ((c.proj y : X) ∈ boundary A ↔ (y : M) ∈ Q)

/-- No elliptic two-suborbifold `D²/Γ` of the 3-orbifold `A`, where `Γ` is a finite group of linear
isometries, is bounded by a component of the part of `T` on the boundary of `A`. -/
def IsIncompressible (A : OrbifoldWithBoundary 3 X) (T : Set X) : Prop :=
  ∀ (D : Set X) (c : OrbifoldChart (continuousGroupoid (closedBall (0 : ℂ) 1)) D),
    IsPresentedBy A c {y | y.1 1 = 0} {z | ‖(z : ℂ)‖ = 1} →
    (∀ g ∈ c.group, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, ((g z : closedBall (0 : ℂ) 1) : ℂ) = L z) →
    ∀ x ∈ T ∩ boundary A, D ∩ boundary A ≠ connectedComponentIn (T ∩ boundary A) x

/-- The subset `T` of the 3-orbifold `A` is a *node*: a compact suborbifold of one of three types.

* An incompressible one-suborbifold of the boundary of `A`.
* An incompressible two-suborbifold of `A` that has Euler characteristic zero and a nonempty
  boundary, which lies on the boundary of `A`.
* A three-suborbifold modelled on `P × ℝ`, where `P` is a polygon with `2 k` sides and `k > 2`. The
  sides of `P` lie alternately on the boundary and in the interior of `A`.

The three types are the compact quotients of `P × ℝ` where `P` is a point, an interval or a polygon.
So they are the quotients of `P × S¹` by finite groups, and this is how they are given here.

See more: thurston-gt3m-notes p.368; thurston-gt3m-notes p.369
Convention: nodes are compact, so an orbifold modelled on `P × ℝ` is given as the quotient of `P × S¹` by a finite group; the polygon `P` is the unit disc, and its sides on the boundary of `A` are the `k` arcs of the unit circle where the imaginary part of `z ^ k` is not negative. -/
def IsNode (A : OrbifoldWithBoundary 3 X) (T : Set X) : Prop :=
  (IsIncompressible A T ∧ ∃ c : OrbifoldChart (continuousGroupoid Circle) T,
    IsPresentedBy A c {y | y.1 0 = 0 ∧ y.1 1 = 0} univ) ∨
  (IsIncompressible A T ∧ ∃ c : OrbifoldChart (continuousGroupoid (unitInterval × Circle)) T,
    IsPresentedBy A c {y | y.1 1 = 0} {p | p.1 = 0 ∨ p.1 = 1}) ∨
  ∃ k > 2, ∃ c : OrbifoldChart (continuousGroupoid (closedBall (0 : ℂ) 1 × Circle)) T,
    IsPresentedBy A c {y | 0 ≤ y.1 1} {p | ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ k).im}

end ComplementaryLemmas.OrbifoldNode
