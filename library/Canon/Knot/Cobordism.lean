/-
Link cobordisms in Euclidean 3-space times an interval, and their isotopies.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Link cobordisms

A link cobordism from a link `L₀` to a link `L₁` of `ℝ³ = EuclideanSpace ℝ (Fin 3)` is a compact
oriented smooth surface in `ℝ³ × [0, 1]` whose boundary is `L₀` at height `0` and `L₁` at height
`1`.  Here the surface is a subset of `ℝ³ × ℝ`; it is a product over `L₀` near height `0` and over
`L₁` near height `1`, and it is recorded together with the two half-infinite cylinders that
prolong it below height `0` and above height `1`.  It is oriented so that the pair (velocity of
the link, upward vector) is a positive frame at both ends: with boundaries oriented outward normal
first, the link `L₀` carries the orientation of the boundary and the link `L₁` the opposite one.

## Main definitions

* `Knot.LinkCobordism L₀ L₁`: oriented link cobordisms from `L₀` to `L₁`.
* `Knot.LinkCobordism.surface`: the compact surface of a cobordism, its part in `ℝ³ × [0, 1]`.
* `Knot.LinkCobordism.IsotopicB`: isotopy of link cobordisms relative to the boundary.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The exterior product of two linear forms `a` and `b`, evaluated on the pair `(u, w)`. -/
def wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ))
    (u w : E) : ℝ :=
  ab.1 u * ab.2 w - ab.1 w * ab.2 u

/-- The map `φ`, restricted to the open subset `V` of the plane, is a smooth parametrization of a
piece of the subset `S` of `E` on which the pair of linear forms `c` is positive: `φ` is smooth
and injective on `V`, it maps each open subset of `V` onto the part of `S` in an open subset of
`E`, and the exterior product of the two forms `c (φ q)` is positive on the pair of partial
derivatives of `φ` at each `q ∈ V`.  In particular these partial derivatives are linearly
independent. -/
def IsPositiveChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E)
    (c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → E) : Prop :=
  IsOpen V ∧ ContDiffOn ℝ ∞ φ V ∧ Set.InjOn φ V ∧
    (∀ V' ⊆ V, IsOpen V' → ∃ U : Set E, IsOpen U ∧ φ '' V' = S ∩ U) ∧
    ∀ q ∈ V, 0 < wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))

/-- The pair of linear forms on `ℝ³ × ℝ` that orients a cylinder over a curve with velocity `v`:
the form `(x, t) ↦ ⟪v, x⟫` and the height form `(x, t) ↦ t`.  Their exterior product is positive
on the pair (`v`, upward unit vector). -/
noncomputable def collarCoframe (v : EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  ((innerSL ℝ v).coprod (0 : ℝ →L[ℝ] ℝ),
    (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).coprod (ContinuousLinearMap.id ℝ ℝ))

/-- The pair of linear forms `ab` on `ℝ³ × ℝ` pulled back by the map `(x, t) ↦ (x, a * t)`, with
the second form divided by `a`.  For `a ≠ 0` this operation keeps the pair of forms of a collar,
and for `a > 0` it turns a pair that orients a surface into one that orients the preimage of the
surface under `(x, t) ↦ (x, a * t)`. -/
noncomputable def rescaleCoframe (a : ℝ)
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  (ab.1.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
      (a • ContinuousLinearMap.id ℝ ℝ)),
    a⁻¹ • ab.2.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
      (a • ContinuousLinearMap.id ℝ ℝ)))

/-- An oriented link cobordism from the link `L₀` to the link `L₁` of `ℝ³`: a compact oriented
smooth surface `S` in `ℝ³ × [0, 1]` with boundary `L₀ × {0}` and `L₁ × {1}`, oriented so that its
boundary is `L₀` minus `L₁`: in symbols `∂S = ∂₀S ⊔ -∂₁S` with `∂₀S = L₀` and `∂₁S = L₁`.

* `carrier` is the surface together with the cylinders `L₀ × (-∞, 0]` and `L₁ × [1, ∞)`.
* `coframe` is a pair of fields of linear forms; their exterior product orients the surface.
  It presents the orientation and is no further datum: only the sign of the product on the
  tangent planes of the surface counts, and isotopy compares nothing else.
* Every point of `carrier` lies in a smooth parametrized piece of `carrier` on which `coframe` is
  positive.  So `carrier` is a smoothly embedded surface, and the parametrizations on which
  `coframe` is positive form an orientation of it.
* The part of `carrier` in `ℝ³ × [0, 1]` is compact.
* Below some positive height `carrier` is the cylinder over `L₀`, and above some height less
  than `1` it is the cylinder over `L₁`; there `coframe` is the pair (inner product with the
  velocity of the link, height form), so that the pair (velocity of the link, upward vector) is
  positively oriented.  The product of a link with the interval is thus oriented by the
  velocity of the link followed by the direction of the interval.

The number of components of either link may be zero, and the surface may have closed components.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: clark-morrison-walker-functoriality p.3
Convention: the surface is a product near both ends, prolonged by cylinders beyond them; its orientation is presented by a coframe, of which only the sign on the surface counts; (direction of the link, upward vector) is a positive frame at both ends: the boundary is `L₀` minus `L₁`, outward normal first. -/
structure LinkCobordism {n₀ n₁ : ℕ}
    (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁) where
  /-- The surface, prolonged by cylinders below height `0` and above height `1`. -/
  carrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- Two fields of linear forms whose exterior product orients the surface. -/
  coframe :
    EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
  /-- Every point lies in a parametrized piece of the surface on which `coframe` is positive. -/
  exists_chart' : ∀ p ∈ carrier, ∃ V φ, IsPositiveChart carrier coframe V φ ∧ p ∈ φ '' V
  /-- The part of the surface between heights `0` and `1` is compact. -/
  isCompact' : IsCompact (carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
  /-- Near and below height `0` the surface is the cylinder over `L₀`, with its orientation. -/
  bottom' : ∃ ε > 0, ∀ t < ε, (∀ x, (x, t) ∈ carrier ↔ x ∈ L₀.carrier) ∧
    ∀ i s, coframe (L₀ i s, t) = collarCoframe (deriv (L₀ i) s)
  /-- Near and above height `1` the surface is the cylinder over `L₁`, with its orientation. -/
  top' : ∃ ε > 0, ∀ t > 1 - ε, (∀ x, (x, t) ∈ carrier ↔ x ∈ L₁.carrier) ∧
    ∀ i s, coframe (L₁ i s, t) = collarCoframe (deriv (L₁ i) s)

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The surface of a link cobordism as a set of points: the part of its carrier in `ℝ³ × [0, 1]`,
a compact surface with boundary `L₀ × {0}` and `L₁ × {1}`.  The Euler characteristic of the
cobordism is the Euler characteristic of this space.

See more: khovanov-rozansky-matrix-factorizations-i p.101
Convention: the value is the set of points of the surface, to be taken with the topology of a subspace; the orientation is given by the coframe of the structure and is not part of the value. -/
def surface (S : LinkCobordism L₀ L₁) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Two link cobordisms from `L₀` to `L₁` are isotopic relative to the boundary: there are
diffeomorphisms `ψ u` of `ℝ³ × ℝ`, one for each real `u`, such that `(u, p) ↦ ψ u p` is smooth,
`ψ 0` is the identity, every `ψ u` fixes each point of height at most `0` and each point of height
at least `1`, and `ψ 1` maps the first surface onto the second one and each positive parametrized
piece of the first surface to a positive parametrized piece of the second one.

See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: the isotopy is an ambient one, it is stationary outside the open slab between the heights `0` and `1`, and its parameter runs over the whole real line. -/
def IsotopicB (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧
      (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧
      ψ 1 '' S.carrier = S'.carrier ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)

end LinkCobordism

end Knot
