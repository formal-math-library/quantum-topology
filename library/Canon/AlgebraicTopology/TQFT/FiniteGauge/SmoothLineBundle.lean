import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Line bundles with a product over a Lie group

A central extension of a Lie group `G` by the group of unit complex numbers can be described by
linear data. Take the hermitian line bundle `K` associated with the extension, viewed as a
principal circle bundle. The group law of the extension turns into a smooth family `θ` of unitary
isomorphisms `K_a ⊗ K_b → K_{ab}`, and associativity of the group law becomes associativity of
`θ`. Conversely, the unit vectors of such a `K` form a group under `θ`, and this group is the
extension.

## Main definitions

* `SmoothMultiplicativeLineBundle J L`: the pairs `(K, θ)` over a Lie group `L` with model `J`.

## Implementation notes

The total space of `K` carries no manifold structure here. The smooth structure is encoded by a
set of sections, declared to be the smooth ones. This set must equal the set of sections that pair
smoothly with all of its elements, and at every point some element must be nonzero. Near such a
point that element is a frame, and the smooth sections are its multiples by smooth functions. The
map `θ` is called smooth if its matrix coefficients in smooth sections are smooth functions.
-/

open scoped Manifold ContDiff
open scoped InnerProductSpace TensorProduct

universe v w

/-- A smooth hermitian line bundle `K` on a Lie group `L` (the group called `G` in the convention
below), together with an associative smooth unitary product `θ` on its fibres. Such data are
equivalent to a central extension of the group by the circle. The fibres of `K` are the lines
`line a`, its smooth sections are the elements of `smoothSections`, and the product
`K_a ⊗ K_b ≃ K_{ab}` is `mul`.

See more: fhlt-tqft-compact-lie-groups p.5
See more: fhlt-tqft-compact-lie-groups p.6
See more: fhlt-tqft-compact-lie-groups p.5
Convention: `G` is any Lie group, compact or not; the smooth structure of `K` is its set of smooth sections, with local frames, a section being smooth iff its hermitian products with them are smooth; `θ` is smooth when its coefficients in smooth sections are smooth; `mul h`, `h : x * y = z`, is `θ_{x,y}`. -/
structure SmoothMultiplicativeLineBundle
    {V M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M]
    (J : ModelWithCorners ℝ V M)
    (L : Type v) [TopologicalSpace L] [ChartedSpace M L]
    [Group L] [LieGroup J ∞ L] where
  /-- The fibre of `K` at a point of the group, a hermitian line. -/
  line : L → MetrizedLine.{w}
  /-- The sections of `K` that count as smooth. -/
  smoothSections : Set ((a : L) → line a)
  /-- A section is smooth exactly when its hermitian product with every smooth section is a smooth
  function. This makes the metric smooth and the set of smooth sections as large as possible. -/
  mem_smoothSections_iff (e : (a : L) → line a) :
    e ∈ smoothSections ↔
      ∀ f ∈ smoothSections, ContMDiff J 𝓘(ℝ, ℂ) ∞ fun a => ⟪f a, e a⟫_ℂ
  /-- No point is a common zero of the smooth sections, so that `K` has local frames. -/
  exists_ne_zero (a : L) : ∃ e ∈ smoothSections, e a ≠ 0
  /-- The product `θ_{a,b}`, as a linear equivalence onto the fibre at `c = ab`. -/
  mul {a b c : L} (h : a * b = c) : line a ⊗[ℂ] line b ≃ₗ[ℂ] line c
  /-- The product is unitary, that is, norms multiply. -/
  norm_mul {a b c : L} (h : a * b = c) (p : line a) (q : line b) :
    ‖mul h (p ⊗ₜ q)‖ = ‖p‖ * ‖q‖
  /-- The product is smooth: its matrix coefficients with respect to any three smooth sections are
  smooth functions of the pair of points. -/
  contMDiff_mul :
    ∀ e ∈ smoothSections, ∀ f ∈ smoothSections, ∀ d ∈ smoothSections,
      ContMDiff (J.prod J) 𝓘(ℝ, ℂ) ∞
        fun p : L × L => ⟪d (p.1 * p.2), mul rfl (e p.1 ⊗ₜ f p.2)⟫_ℂ
  /-- The product is associative: three vectors may be multiplied starting from the left or from
  the right. -/
  mul_assoc {a b c ab bc abc : L} (hab : a * b = ab) (hbc : b * c = bc)
    (hleft : ab * c = abc) (hright : a * bc = abc)
    (p : line a) (q : line b) (r : line c) :
    mul hleft (mul hab (p ⊗ₜ q) ⊗ₜ r) = mul hright (p ⊗ₜ mul hbc (q ⊗ₜ r))
