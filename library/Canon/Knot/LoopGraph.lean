/-
The knot of an element of the fundamental group in the product of a manifold and the circle.
-/
import Canon.Knot.Tube
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The knot of an element of the fundamental group in `Σ × S¹`

A loop `c : S¹ → Σ` in a manifold `Σ` has a graph, the knot `t ↦ (c(t), t)` of the product
`Σ × S¹`: it runs once around the circle factor, and its projection to `Σ` is the loop.  For an
element `γ` of the fundamental group of `Σ`, the knot `γ̂` of `γ` is the graph of a loop that
represents `γ`.  Marché and Santharoubane study the quantum representations of surface groups
through the traces of these knots, with a banded structure and a colour.

## Main definition

* `Knot.Tube.IsGraphOf TK J φ γ`: the banded knot given by the tube `TK`, in a 3-manifold `M`
  which `φ` identifies with `S × S¹`, is a banded knot `γ̂` of the element `γ` of the fundamental
  group of `S`.  The condition on the knot alone is `Knot.Link.IsGraphOf`, in every dimension.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-- The knot `K` is a knot of the element `γ` of the fundamental group of `S`, in the manifold
`M` that the map `φ` identifies with the product `S × S¹`: the map `φ` is a diffeomorphism of `M`
onto `S × Circle`, where `S` is a manifold for the model `J`, and it carries `K` to the graph
`t ↦ (c(t), t)` of a closed curve `c` in `S` that represents `γ`.  With the circle `ℝ / 2πℤ` that
parametrises a knot, the point of `K` with the parameter `t` goes to `(c (e^{it}), e^{it})`. -/
def IsGraphOf (K : Link I M 1) (J : ModelWithCorners ℝ F G) (φ : M → S × Circle) {x₀ : S}
    (γ : FundamentalGroup S x₀) : Prop :=
  (∃ ψ : M ≃ₘ^∞⟮I, J.prod (𝓡 1)⟯ S × Circle, ⇑ψ = φ) ∧
    ∃ c : C(Circle, S), FundamentalGroup.RepresentsLoop γ c ∧
      ∀ t : ℝ, φ (K 0 t) = (c (Circle.exp t), Circle.exp t)

end Link

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-- The banded knot given by the tube `TK` of a knot `K` is a **banded knot of the element** `γ`
of the fundamental group of `S`, in the 3-manifold `M` that the map `φ` identifies with the
product `S × S¹`: the map `φ` is a diffeomorphism of `M` onto `S × Circle`, and it carries `K` to
the graph `t ↦ (c(t), t)` of a closed curve `c` in `S` that represents `γ`, the point of `K` with
the parameter `t` going to `(c (e^{it}), e^{it})`.  The banded structure is arbitrary: the
condition is on the knot, and every tube of such a knot gives a banded knot of `γ`.  This is the
banded knot `γ̂` of Marché and Santharoubane.

See more: marche-santharoubane-asymptotics p.5
Convention: a banded knot is a knot with a tube, the band swept by the radius from the knot to its parallel; `S` is any manifold, the source's a closed surface; `Σ × S¹` is a 3-manifold `M` with a diffeomorphism `φ` onto `S × Circle`, as in `Manifold.Orientation.IsProduct`; the loop represents `γ` up to free homotopy. -/
def IsGraphOf {K : Link (𝓡 3) M 1} (_TK : Tube K) (J : ModelWithCorners ℝ F G)
    (φ : M → S × Circle) {x₀ : S} (γ : FundamentalGroup S x₀) : Prop :=
  K.IsGraphOf J φ γ

end Tube

end Knot
