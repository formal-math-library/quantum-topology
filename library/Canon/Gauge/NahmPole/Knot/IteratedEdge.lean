/-
Elliptic iterated-edge operators of first order along a knot in the boundary.
-/
import Canon.Gauge.NahmPole.Linearisation

/-!
# Elliptic iterated-edge operators

Let `W` be a four-manifold with boundary and `K` a link in the boundary.  In a chart in which `K`
is the axis `x¹ = x² = y = 0`, the real blow-up of `W` along `K` has the coordinates
`(x⁰, R, ω)`, with `R ≥ 0` and `ω` in the closed hemisphere `|ω| = 1`, `ω³ ≥ 0`, over the point
`(x⁰, R ω)`.  Its faces are `R = 0`, fibred by hemispheres over `K`, and `s = ω³ = 0`.  The
iterated-edge fields `s R ∂_R`, `s R ∂₀`, `s ∂_ω` are the combinations of the `y ∂_μ` with
coefficients on the blow-up, so an iterated-edge operator of first order is `∑ aᵘ (y ∂ᵤ u) + b u`
with coefficients there.

## Main definitions

* `KapustinWitten.IsEllipticIteratedEdgeOn φ L`: the operator `L` is elliptic iterated-edge along
  the axis of the chart `φ`.
* `KapustinWitten.IsEllipticIteratedEdge P o K L₀`: an operator between the bundles of the
  linearisation is elliptic in the iterated-edge calculus of `(W, K)`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

universe w

namespace KapustinWitten

/-- The blow-down map `(x⁰, R, ω) ↦ (x⁰, R ω)`, the normal coordinate last. -/
def knotBlowDown (p : ℝ × ℝ × (Fin 3 → ℝ)) : Coord :=
  ![p.1, p.2.1 * p.2.2 0, p.2.1 * p.2.2 1, p.2.1 * p.2.2 2]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The points `(x⁰, R, ω)` of the blow-up of the chart `φ` along its axis `x¹ = x² = y = 0`:
`R ≥ 0`, `|ω| = 1`, `ω³ ≥ 0`, over a point of the chart. -/
def knotBlowUp (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    Set (ℝ × ℝ × (Fin 3 → ℝ)) :=
  {p | 0 ≤ p.2.1 ∧ ∑ a, p.2.2 a ^ 2 = 1 ∧ 0 ≤ p.2.2 2 ∧ knotBlowDown p ∈ domain φ}

/-- In the chart `φ` the set `K` is the axis `x¹ = x² = y = 0`. -/
def IsStraightAlong (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (K : Set W) : Prop :=
  ∀ x ∈ φ.source, x ∈ K ↔ coords φ x 1 = 0 ∧ coords φ x 2 = 0 ∧ coords φ x 3 = 0

variable [IsManifold (𝓡∂ 4) ∞ W] {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the chart `φ` of a four-manifold with boundary, with a knot along the axis `x¹ = x² = y = 0`,
the operator `L` from functions with values in `V` to functions with values in `F` is an **elliptic
iterated-edge differential operator** of first order: at the points with `y > 0` it sends a
differentiable `u` to `∑ aᵘ (y ∂ᵤ u) + b u`, where the `aᵘ` are smooth on the whole blow-up of the
chart along the axis and `b` is smooth on it where `y > 0` and continuous up to its faces; and at
every point of the blow-up, those of the front face `R = 0`, of the face `s = 0` and of their corner
included, the symbol `∑ ξᵤ aᵘ` with `ξ ≠ 0` is an invertible map from `V` to `F`. That `b` need only
be continuous at the faces makes no difference at a Nahm pole with knots: there are always fields
with the same condition at which `y L` has smooth coefficients, and the two operators are Fredholm
on the same doubly weighted spaces
(`KapustinWitten.exists_smooth_comparison_isFredholm_of_isKnotPole`).

Convention: first order, dimension four; the `y ∂ᵤ`, `y = R s`, span the edge fields `R s ∂_t`, `R s ∂_R` and `s` times those of the hemisphere; `b` need only be continuous at the faces, as at fields known up to `O(y^{ε-1})`; `L` is not looked at where `y = 0`; ellipticity asks nothing of normal operators. 

When `b` is smooth up to the faces too, these operators are the combinations of the iterated-edge
vector fields of the blow-up, with smooth coefficients and an invertible symbol
(`KapustinWitten.isEllipticIteratedEdgeOn_iff_fields`).

See more: standard textbooks -/
def IsEllipticIteratedEdgeOn (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (L : (Coord → V) → Coord → F) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
  ∃ (a : Fin 4 → ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F) (b : ℝ × ℝ × (Fin 3 → ℝ) → V →L[ℝ] F),
    (∀ μ, ContDiffOn ℝ ∞ (a μ) (knotBlowUp φ)) ∧ ContinuousOn b (knotBlowUp φ) ∧
    ContDiffOn ℝ ∞ b (knotBlowUp φ ∩ {p | 0 < knotBlowDown p 3}) ∧
    (∀ u : Coord → V, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
      DifferentiableAt ℝ u (knotBlowDown p) →
        L u (knotBlowDown p) =
          ∑ μ, a μ p (knotBlowDown p 3 • fderiv ℝ u (knotBlowDown p) (Pi.single μ 1)) +
            b p (u (knotBlowDown p))) ∧
    ∀ p ∈ knotBlowUp φ, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
      Function.Bijective fun v => ∑ μ, ξ μ • a μ p v

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- An operator `D` on the sections over the interior of a four-manifold, from pairs of one-forms
with values in the adjoint bundle to two-forms and two scalars with values there, is given by the
expressions `L₀ φ i` of `y D` in charts `φ`, with normal coordinate `y`, and trivialisations `i`.
Let `K` be a link in the boundary: a closed set that is, round each of its points, the axis of an
oriented chart in a member of the trivialising cover. Then `y D` is **elliptic in the iterated-edge
calculus** of `(W, K)` if, where `y > 0`, it is elliptic iterated-edge along the axis in every
oriented chart in a member of the cover that meets `K` and has `K` as its axis, and elliptic
uniformly degenerate in every such chart that misses `K`. Up to the faces of the blow-up, and up to
`y = 0` off `K`, the coefficients of the derivatives are smooth and that of order zero is of class
`C^k`. Smooth coefficients are the case `k = ∞`. By default `k = 0`, which makes no difference at a
Nahm pole with knots: there `y L` has smooth coefficients up to a compact operator on the doubly
weighted spaces (`KapustinWitten.exists_smooth_comparison_isFredholm_of_isKnotPole`).

See more: standard textbooks
Convention: smooth coefficients: `k = ∞`; by default zero order terms need only be continuous at `y = 0`; first order, these bundles; the expressions are `y D` for one operator `D` of sections; oriented charts straighten `K`, closed in the boundary; `y` is each chart's; only differentiable `u` count, at `y > 0`. -/
def IsEllipticIteratedEdge (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) (K : Set W)
    (L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
      (Coord → fieldValues G) → Coord → Target 𝔸) (k : ℕ∞ω := 0) : Prop :=
  IsClosed K ∧
  (∀ x ∈ K, ∃ φ, IsOrientedChart o φ ∧ x ∈ φ.source ∧ (∃ i : P.ι, φ.source ⊆ P.baseSet i) ∧
      IsStraightAlong φ K) ∧
  (∃ D : (interiorBundle P).adjointForms 1 × (interiorBundle P).adjointForms 1 →
      (interiorBundle P).adjointForms 2 × (interiorBundle P).adjointForms 0 ×
        (interiorBundle P).adjointForms 0,
    ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ η (u : Coord → fieldValues G),
      (∀ z, (u z).1 = (component φ (η.1.1 i) z, component φ (η.2.1 i) z)) →
      ∀ z ∈ domain φ, ∀ h : param φ z ∈ interiorOpens W, L₀ φ i u z =
        z 3 • (fun μ ν => (D η).1.1 i ⟨param φ z, h⟩ ![frame φ z μ, frame φ z ν],
          (D η).2.1.1 i ⟨param φ z, h⟩ ![], (D η).2.2.1 i ⟨param φ z, h⟩ ![])) ∧
  ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
    (Disjoint φ.source K → ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn φ L k ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = L₀ φ i u z) ∧
    (¬ Disjoint φ.source K → IsStraightAlong φ K →
      ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
        IsEllipticIteratedEdgeOn φ L ∧
        (∃ b : ℝ × ℝ × (Fin 3 → ℝ) → fieldValues G →L[ℝ] equationValues G,
          ContDiffOn ℝ k b (knotBlowUp φ) ∧ ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 →
            L (fun _ => v) (knotBlowDown p) = b p v) ∧
        ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
          (L u z : Target 𝔸) = L₀ φ i u z)

end KapustinWitten

end
