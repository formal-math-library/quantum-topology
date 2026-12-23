import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Canon.Geometry.Hyperbolic.Kleinian.ConvexCore

noncomputable section

open MeasureTheory Matrix
open scoped MatrixGroups

namespace Hyperboloid

variable {n : ℕ}

/-- The translate `γ P` of `P ⊆ ℝⁿ⁺¹` by an isometry `γ` of `Hⁿ`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182, prose).
Catalogue: qt-def-fundamental-polyhedron. -/
def translate (γ : isometryGroup n) (P : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  (((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ ·) '' P

/-- The interior in `Hⁿ` of `P ⊆ Hⁿ`: the points of `P` whose Klein image is interior to that of
`P`.
`P` is any set of vectors of `ℝⁿ⁺¹`; the definition is meant for `P ⊆ Hⁿ`,
and for other `P` it is read through the total formula `kleinProjection`, with its conventional
value where `x₀ = 0`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182, prose).
Catalogue: qt-def-fundamental-polyhedron. -/
def sheetInterior (P : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ P ∧ kleinProjection x ∈ interior (kleinProjection '' P)}

/-- A polyhedron in `Hⁿ`, not necessarily finite-sided: a region `Hⁿ ∩ ⋂_{v ∈ S} {⟪x, v⟫ ≥ 0}` with
nonempty interior, cut out by a locally finite family of planes `v^⊥` (`v` spacelike).
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182, prose).
Catalogue: qt-def-fundamental-polyhedron. -/
def IsPolyhedron (P : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∃ S : Set (Fin (n + 1) → ℝ), (∀ v ∈ S, 0 < minkowskiForm v v) ∧
    (∀ x ∈ upperSheet n, ∃ r > 0, (S ∩ {v | ∃ y ∈ upperSheet n,
      hyperbolicDist x y < r ∧ minkowskiForm y v = 0}).Finite) ∧
    P = upperSheet n ∩ (⋂ v ∈ S, halfSpace v) ∧ (sheetInterior P).Nonempty

/-- A fundamental polyhedron for `Γ`: a polyhedron whose `Γ`-translates cover `Hⁿ` and the
translates of whose interior are pairwise disjoint.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182, prose).
Catalogue: qt-def-fundamental-polyhedron. -/
def IsFundamentalPolyhedron (Γ : Subgroup (isometryGroup n)) (P : Set (Fin (n + 1) → ℝ)) : Prop :=
  IsPolyhedron P ∧ (∀ x ∈ upperSheet n, ∃ γ ∈ Γ, x ∈ translate γ P) ∧
    ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' →
      Disjoint (translate γ (sheetInterior P)) (translate γ' (sheetInterior P))

/-- A finite-sided polyhedron: a region of `Hⁿ` with nonempty interior bounded by finitely many
planes, `Hⁿ ∩ ⋂_{v ∈ S} {⟪x, v⟫ ≥ 0}` for a finite set `S` of spacelike `v`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 181, prose).
Catalogue: qt-def-finite-sided-polyhedron. -/
def IsFiniteSided (P : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∃ S : Finset (Fin (n + 1) → ℝ), (∀ v ∈ S, 0 < minkowskiForm v v) ∧
    P = upperSheet n ∩ (⋂ v ∈ S, halfSpace v) ∧ (sheetInterior P).Nonempty

/-- For a finite-sided fundamental polyhedron `P` of `Γ`, a point `ξ ∈ P̄ ∩ S_∞` is regular if it is
interior to `P̄ ∩ S_∞` in `S_∞`, or interior in `Hⁿ ∪ S_∞` to the closure of a finite union of
translates of `P`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 184, within the proof of Proposition 8.4.3,
(c)⇒(a)).
Catalogue: qt-def-regular-point-relative-to-a-fundamental-polyhedron. -/
def IsRegularPoint (Γ : Subgroup (isometryGroup n)) (P : Set (Fin (n + 1) → ℝ))
    (ξ : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFundamentalPolyhedron Γ P ∧ IsFiniteSided P ∧ ξ ∈ Metric.sphere 0 1 ∧
    ξ ∈ closure (kleinProjection '' P) ∧
    ((∃ ε > 0, Metric.sphere 0 1 ∩ Metric.ball ξ ε ⊆ closure (kleinProjection '' P)) ∨
      ∃ F : Finset (isometryGroup n), (∀ γ ∈ F, γ ∈ Γ) ∧ ∃ ε > 0,
        Metric.closedBall 0 1 ∩ Metric.ball ξ ε ⊆
          closure (kleinProjection '' ⋃ γ ∈ F, translate γ P))

variable (n) in
/-- Hyperbolic volume on `Hⁿ` in Klein coordinates: density `(1 - ‖y‖²)^{-(n+1)/2}` on the open
ball.
See more: thurston-gt3m-notes, Definition 8.4.1.
Catalogue: qt-def-geometrically-finite-kleinian-group. -/
def kleinVolume : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Metric.ball 0 1)).withDensity fun y =>
    ENNReal.ofReal ((1 - ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))

/-- The `ε`-neighbourhood in `Hⁿ` of `H(L_Γ) ∩ Hⁿ`, whose quotient by `Γ` is `N_ε(M_Γ)`.
See more: thurston-gt3m-notes, Definition 8.4.1.
Catalogue: qt-def-geometrically-finite-kleinian-group. -/
def hullNeighborhood (Γ : Subgroup (isometryGroup n)) (ε : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ upperSheet n ∧ ∃ c ∈ upperSheet n,
    kleinProjection c ∈ convexHull ℝ (limitSet Γ) ∧ hyperbolicDist x c < ε}

/-- `Γ` is geometrically finite: it is discrete and, for some `ε > 0`, `N_ε(M_Γ)` has finite volume,
i.e. the `ε`-neighbourhood of `H(L_Γ) ∩ Hⁿ` is covered by the translates of a set of finite volume.
See more: thurston-gt3m-notes, Definition 8.4.1.
Catalogue: qt-def-geometrically-finite-kleinian-group. -/
def IsGeometricallyFinite (Γ : Subgroup (isometryGroup n)) : Prop :=
  DiscreteTopology Γ ∧ ∃ ε > 0, ∃ D ⊆ upperSheet n,
    hullNeighborhood Γ ε ⊆ (⋃ γ ∈ Γ, translate γ D) ∧ kleinVolume n (kleinProjection '' D) < ⊤

/-- The unit tangent vector at `x` which the boost `B_x` (carrying `e₀` to `x`) makes of the unit
vector `(0, ξ)` at `e₀`: `(⟨x', ξ⟩, ξ + ⟨x', ξ⟩ / (1 + x₀) · x')`.
Range and convention: the print has `x ∈ Hⁿ` (p. 180), where `1 + x₀ ≥ 2`; the formula, which is
the library's, is total on `ℝⁿ⁺¹`, off `Hⁿ` its value is no object of the print, and at `x₀ = -1`
the quotient is `0`, by the convention `a / 0 = 0`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 180, within the proof of Theorem 8.4.2).
Catalogue: qt-def-visual-measure. -/
def rayDirection (x : Fin (n + 1) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons (∑ i, x i.succ * ξ i) fun i => ξ i + (∑ j, x j.succ * ξ j) / (1 + x 0) * x i.succ

/-- The endpoint on `S_∞` of the ray from `x` in the direction `u = rayDirection x ξ`: `[x + u]`.
Range and convention: the print has `x ∈ Hⁿ` (p. 180); the formula is total on `ℝⁿ⁺¹`, off `Hⁿ`
its value is no object of the print, and where the first coordinate of `x + u` is `0` it is `0`,
the centre of the ball, by the convention `a / 0 = 0` of `kleinProjection`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 180, within the proof of Theorem 8.4.2).
Catalogue: qt-def-visual-measure. -/
def rayEndpoint (x : Fin (n + 1) → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  kleinProjection (x + rayDirection x ξ)

/-- The visual measure `V_x` on `S_∞` based at `x ∈ Hⁿ`: the round measure on the unit tangent
sphere at `x`, pushed to `S_∞` through the bijection of unit vectors with endpoints of rays.
The base point is a point of `Hⁿ`, as in the source (p. 180): `_hx` is a deliberately unused
hypothesis; it keeps the measure from being formed at a vector off `Hⁿ`, where the value of
`rayEndpoint` has no meaning in the source.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 180, within the proof of Theorem 8.4.2).
Catalogue: qt-def-visual-measure. -/
def visualMeasure (x : Fin (n + 1) → ℝ) (_hx : x ∈ upperSheet n) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
    fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => rayEndpoint x ξ

/-- The harmonic measure based at `x`: the normalised visual measure `V_x / V_x(S_∞)`. The base
point is a point of `Hⁿ`, as for `visualMeasure` (p. 180); the body passes `hx` on to it.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 180-181, within the proof of Theorem 8.4.2).
Catalogue: qt-def-harmonic-measure. -/
def harmonicMeasure (x : Fin (n + 1) → ℝ) (hx : x ∈ upperSheet n) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (visualMeasure x hx Set.univ)⁻¹ • visualMeasure x hx

end Hyperboloid

namespace UpperHalfSpace

/-- `p ∈ ℂ̂` is a parabolic fixed point of `Γ`: some parabolic `γ ∈ Γ` fixes it.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182-183, within the discussion before
Proposition 8.4.3).
Catalogue: qt-def-rank-of-a-cusp. -/
def IsParabolicFixedPoint (Γ : Subgroup SL(2, ℂ)) (p : OnePoint ℂ) : Prop :=
  ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ SpecialLinearGroup.toGL γ • p = p

/-- The stabiliser `π ≤ Γ` of `p ∈ ℂ̂`.
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182-183, within the discussion before
Proposition 8.4.3).
Catalogue: qt-def-rank-of-a-cusp. -/
def cuspStabilizer (Γ : Subgroup SL(2, ℂ)) (p : OnePoint ℂ) : Subgroup SL(2, ℂ) :=
  Γ ⊓ (MulAction.stabilizer (GL (Fin 2) ℂ) p).comap SpecialLinearGroup.toGL

/-- `p` is a cusp of rank `k` of `Γ`: a parabolic fixed point whose stabiliser contains `ℤᵏ` but not
`ℤᵏ⁺¹` (rank one: a `ℤ`-cusp; rank two: a `ℤ ⊕ ℤ`-cusp).
See more: thurston-gt3m-notes, §8.4, unnumbered (p. 182-183, within the discussion before
Proposition 8.4.3).
Catalogue: qt-def-rank-of-a-cusp. -/
def IsCuspOfRank (Γ : Subgroup SL(2, ℂ)) (p : OnePoint ℂ) (k : ℕ) : Prop :=
  IsParabolicFixedPoint Γ p ∧
    (∃ f : Multiplicative (Fin k → ℤ) →* cuspStabilizer Γ p, Function.Injective f) ∧
    ¬ ∃ f : Multiplicative (Fin (k + 1) → ℤ) →* cuspStabilizer Γ p, Function.Injective f

end UpperHalfSpace
