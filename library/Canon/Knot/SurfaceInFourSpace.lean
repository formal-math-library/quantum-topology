/-
Surfaces in four-space: oriented cobordisms between links of Euclidean 3-space.
-/
import Canon.Knot.Cobordism

/-!
# Surfaces in `ℝ⁴`

A surface in `ℝ⁴` is a compact oriented smooth surface with boundary, smoothly and properly
embedded in `ℝ³ × [0, 1]`: exactly its boundary lies at the heights `0` and `1`.  Nothing is
asked of the way in which it reaches the two levels; it may be tilted against them or tangent to
them.  Its boundary at the height `0`, with the boundary orientation, is the link `L₀`, and its
boundary at the height `1`, with the opposite orientation, is the link `L₁`.

The surface is a subset of `ℝ³ × ℝ`.  It is covered by parametrizations by open subsets of the
closed half plane `{q | 0 ≤ q.2}`, whose edge goes to the boundary.  A link cobordism in the
sense of `Knot.LinkCobordism` is the same with product collars at both ends; its part between
the heights `0` and `1` is a surface in `ℝ⁴`, as is proved with the tests.

## Main definitions

* `Knot.IsHalfPlaneChart S c U φ`: `φ` parametrizes a piece of `S` by a piece of the half plane.
* `Knot.SurfaceInFourSpace L₀ L₁`: the surfaces in `ℝ⁴` from `L₀` to `L₁`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The map `φ`, on the part of the open subset `U` of the plane in the closed half plane
`{q | 0 ≤ q.2}`, is a smooth parametrization of a piece of the subset `S` of `ℝ³ × ℝ`, positive
for the pair of forms `c`: it is smooth on `U`, injective on that part, maps relatively open
parts of it onto relatively open parts of `S`, the exterior product of `c` is positive on its
two partial derivatives there, and it sends exactly the edge `q.2 = 0` to the levels `0` and
`1`. -/
def IsHalfPlaneChart (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ φ U ∧ Set.InjOn φ (U ∩ {q | 0 ≤ q.2}) ∧
    (∀ U' ⊆ U, IsOpen U' →
      ∃ W : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen W ∧
        φ '' (U' ∩ {q | 0 ≤ q.2}) = S ∩ W) ∧
    ∀ q ∈ U, 0 ≤ q.2 →
      0 < wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) ∧
        ((φ q).2 = 0 ∨ (φ q).2 = 1 ↔ q.2 = 0)

/-- A surface in `ℝ⁴` from the oriented link `L₀` to the oriented link `L₁` of `ℝ³`, also called
an oriented link cobordism: a compact oriented smooth surface `S`, possibly with boundary,
smoothly and properly embedded in `ℝ³ × [0, 1]`, so that `∂S` is the part of `S` at the heights
`0` and `1`, with `∂S = ∂₀S ⊔ -∂₁S`, `∂₀S = L₀` and `∂₁S = L₁` as oriented links.

* `surface` is the image of the embedding, a compact subset of the slab `0 ≤ t ≤ 1`.
* Each of its points lies in a piece parametrized by an open subset of the half plane
  `{q | 0 ≤ q.2}` whose edge is exactly the part at the heights `0` and `1`.  So `surface` is a
  smooth surface with boundary, properly embedded.
* `coframe` is a pair of fields of linear forms; the parametrizations on which its exterior
  product is positive orient the surface, and only its sign on the surface counts.
* In such a parametrization the first partial derivative along the edge is the direction of the
  boundary orientation, outward normal first.  It points along `L₀` at the height `0` and
  against `L₁` at the height `1`.

The surface may be empty, closed or disconnected, and either link may be empty.

See more: rasmussen-slice-genus p.9
Convention: boundaries are oriented outward normal first; the orientation is presented by a coframe of which only the sign counts; the surface is given by its image; the two boundary links are arguments and come with their parametrizations. -/
structure SurfaceInFourSpace {n₀ n₁ : ℕ}
    (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁) where
  /-- The set of points of the surface. -/
  surface : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- Two fields of linear forms whose exterior product orients the surface. -/
  coframe :
    EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
  /-- The surface is compact. -/
  isCompact : IsCompact surface
  /-- The surface lies between the heights `0` and `1`. -/
  subset_slab : surface ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}
  /-- Every point lies in a parametrized piece of the surface. -/
  exists_chart : ∀ p ∈ surface, ∃ U φ, IsHalfPlaneChart surface coframe U φ ∧
    ∃ q ∈ U, 0 ≤ q.2 ∧ φ q = p
  /-- The points at height `0` are those of `L₀`. -/
  bottom : ∀ x, (x, (0 : ℝ)) ∈ surface ↔ x ∈ L₀.carrier
  /-- The points at height `1` are those of `L₁`. -/
  top : ∀ x, (x, (1 : ℝ)) ∈ surface ↔ x ∈ L₁.carrier
  /-- The boundary orientation at height `0` is that of `L₀`. -/
  bottom_oriented : ∀ U φ, IsHalfPlaneChart surface coframe U φ →
    ∀ q ∈ U, q.2 = 0 → ∀ i s, φ q = (L₀ i s, (0 : ℝ)) →
      0 < inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L₀ i) s)
  /-- The boundary orientation at height `1` is opposite to that of `L₁`. -/
  top_oriented : ∀ U φ, IsHalfPlaneChart surface coframe U φ →
    ∀ q ∈ U, q.2 = 0 → ∀ i s, φ q = (L₁ i s, (1 : ℝ)) →
      inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L₁ i) s) < 0

end Knot
