/-
Links of a marked surface in normal position with respect to an ideal triangulation.
-/
import Canon.Skein.MarkedSkeinModule
import Canon.Surface.IdealTriangulation
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Marked links in normal position

A link of a marked surface is in normal position with respect to an ideal triangulation when it
lies flat over a diagram without crossings which runs through the triangles in arcs between
different sides.

## Main definition

* `Export.IsNormalLink Δ L n`: the link `L` lies flat over a normal multicurve for `Δ` which
  meets the edge `e` in `n e` points.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {B : Set S}

/-- The projected middle curves of bands: for an annulus the line `s = 0`, for a rectangle the
straight line between the parameters `(0, (σ j).1)` and `(1, (σ j).2)`. -/
def linkCurve {p q : ℕ} (c : Fin p → ℝ × ℝ → S × ℝ) (a : Fin q → ℝ × ℝ → S × ℝ)
    (σ : Fin q → ℝ × ℝ) : Fin p ⊕ Fin q → ℝ → S
  | .inl i => fun t => (c i (t, 0)).1
  | .inr j => fun t => (a j (t, (1 - t) * (σ j).1 + t * (σ j).2)).1

/-- The parameters of a middle curve: the line for an annulus, `[0, 1]` for a rectangle. -/
def linkCurveDomain {p q : ℕ} : Fin p ⊕ Fin q → Set ℝ :=
  Sum.elim (fun _ => univ) fun _ => Icc 0 1

/-- The velocity of a curve, as a vector of the model plane. -/
def planeVelocity (γ : ℝ → S) (D : Set ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ D t (1 : ℝ)

/-- The marked link `L` is **in normal position** with respect to the ideal triangulation `Δ` and
**meets the edge `e` in `n e` points**: it lies flat over a normal multicurve, that is, a general
embedded multicurve without turn-backs inside any triangle, so it has bands with the following
properties.

* The bands are flat, so the link has the blackboard framing of its diagram.
* The middle curves, each arc running from its marked point to its marked point, form a diagram
  without crossings: they are simple and disjoint, save that ends may share a marked point, where
  they leave in different directions.
* No middle curve is tangent to an edge where it meets it, so the ends leave the boundary
  transversely.
* Every closed curve meets an edge, and no piece of a curve inside a triangle returns to the side
  that it left.
* Every curve meets each edge in the least number of parameters among all curves homotopic to
  it, an arc with its ends fixed and a closed curve freely: this number is the geometric
  intersection number of the curve with the edge.
* `n e` counts the parameters, one period for each closed curve, at which the curves lie on `e`;
  in particular there are finitely many, and `n e` is the geometric intersection number of the
  multicurve with `e`.

See more: moon-wong-roger-yang-skein p.8
See more: fkl-unicity p.16
See more: fkl-unicity p.17
See more: standard textbooks
Convention: marked points lie on boundary edges, an end counts once, ends over one point have free heights; the loop meets some edge, so is not null; both senses of normal are asked, no turn-back in a triangle and least numbers of points, the least taken up to homotopy, which for simple curves is up to isotopy. -/
def IsNormalLink {F E : Type*} (Δ : Surface.IdealTriangulation S F E)
    (L : Skein.MarkedLink (𝓡∂ 2) B) (n : E → ℕ) : Prop :=
  ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → S × ℝ) (a : Fin q → ℝ × ℝ → S × ℝ) (σ : Fin q → ℝ × ℝ),
    Skein.IsMarkedLinkParam (𝓡∂ 2) B c a ∧ L.1 = Skein.bandSystemSet c a ∧
    (∀ i, ∀ z : ℝ × ℝ, |z.2| ≤ 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => (c i w).1) z)) ∧
    (∀ j, Skein.IsFlatBand (𝓡∂ 2) (a j)) ∧
    (∀ j, |(σ j).1| ≤ 1 ∧ |(σ j).2| ≤ 1 ∧ (a j (0, (σ j).1)).1 ∈ B ∧ (a j (1, (σ j).2)).1 ∈ B) ∧
    (∀ x y, ∀ s ∈ linkCurveDomain x, ∀ t ∈ linkCurveDomain y,
      linkCurve c a σ x s = linkCurve c a σ y t →
        (x = y ∧ (s = t ∨ x.isLeft ∧ ∃ k : ℤ, t = s + k)) ∨
          linkCurve c a σ x s ∈ B ∧ ∀ r : ℝ,
            planeVelocity (linkCurve c a σ x) (linkCurveDomain x) s ≠
              r • planeVelocity (linkCurve c a σ y) (linkCurveDomain y) t) ∧
    (∀ x, ∀ t ∈ linkCurveDomain x, ∀ e, linkCurve c a σ x t ∈ Δ.edgeSet e →
      ¬∃ γ : ℝ → S, γ 0 = linkCurve c a σ x t ∧ (∀ u, γ u ∈ Δ.edgeSet e) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 ∧
        planeVelocity γ univ 0 = planeVelocity (linkCurve c a σ x) (linkCurveDomain x) t) ∧
    (∀ i, ∃ t e, linkCurve c a σ (.inl i) t ∈ Δ.edgeSet e) ∧
    (∀ f x (u v : ℝ) (η : unitInterval → Surface.idealTriangle) (k l : Fin 3),
      u < v → Icc u v ⊆ linkCurveDomain x → Continuous η →
      (∀ τ, τ ≠ 0 → τ ≠ 1 → ∀ i, 0 < (η τ : Fin 3 → ℝ) i) →
      (∀ τ : unitInterval, Δ.faceMap f (η τ) = linkCurve c a σ x (u + τ * (v - u))) →
      (η 0 : Fin 3 → ℝ) (k + 2) = 0 → (η 1 : Fin 3 → ℝ) (l + 2) = 0 → k ≠ l) ∧
    (∀ x (H : ℝ × ℝ → S), ContinuousOn H (Icc 0 1 ×ˢ linkCurveDomain x) →
      (∀ t ∈ linkCurveDomain x, H (0, t) = linkCurve c a σ x t) →
      (∀ u ∈ Icc (0 : ℝ) 1, (x.isLeft → ∀ t, H (u, t + 1) = H (u, t)) ∧
        (x.isRight → H (u, 0) = H (0, 0) ∧ H (u, 1) = H (0, 1))) →
      ∀ e, {t | t ∈ linkCurveDomain x ∧ (x.isLeft → t < 1 ∧ 0 ≤ t) ∧
          linkCurve c a σ x t ∈ Δ.edgeSet e}.encard ≤
        {t | t ∈ linkCurveDomain x ∧ (x.isLeft → t < 1 ∧ 0 ≤ t) ∧ H (1, t) ∈ Δ.edgeSet e}.encard) ∧
    ∀ e, (n e : ℕ∞) = {z : (Fin p ⊕ Fin q) × ℝ | z.2 ∈ linkCurveDomain z.1 ∧
      (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧ linkCurve c a σ z.1 z.2 ∈ Δ.edgeSet e}.encard

end Export
