/-
Gauge fixings of abelian BF theory: representatives of residual fields and propagators.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Gauge fixings of abelian BF theory

A gauge fixing of abelian BF theory on a polarised manifold `M` chooses closed representatives of
the residual fields and a propagator `η`, the kernel of a contraction of the forms vanishing on
`∂₁M` onto these representatives.  The perturbative state depends on these data alone.

The properties of `η` that enter are: it is a smooth form of degree `d - 1` on the two-point space
blown up along the diagonal, it vanishes when the first point lies on `∂₁M` or the second on `∂₂M`,
its differential is the kernel of the projection onto the residual fields, and its integral over a
small sphere of first points about a second point in the interior is `1`.

## Main definitions

* `BVBFV.IsSmoothOnTwoPoints η`: smoothness on the blown-up two-point space of a manifold with
  boundary.
* `BVBFV.IsPropagator P repA repB η`: the propagator for given representatives.
* `BVBFV.GaugeFixing P`: representatives and a propagator.
-/

open scoped Manifold ContDiff Topology
open Module Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- The forms of degree `q` on the pairs of points of the manifold, given pointwise. -/
abbrev PolarisedManifold.PairForm (q : ℕ) : Type :=
  (x : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ

/-- The value on `w` of `π₁*a ∧ π₂*b` at a pair of points, for forms `a` and `b` at these
points. -/
def crossValue {p q N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  wedgeValue
    [⟨p, a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩,
      ⟨q, b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩] w

/-- Coordinates `(h, t, p, r, w)` for two nearby points of the half space: a point `h` of the
boundary hyperplane, the distance scale `t` from it, a position `p` relative to it, the scale `r` of
the separation and its direction `w`. -/
abbrev NearbyPair (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) × ℝ ×
    EuclideanSpace ℝ (Fin (n + 1))

/-- The points `h + t p` and `h + t (p + r w)`. -/
def nearbyPairMap (c : NearbyPair n) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  let h : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons 0 fun i => c.1 i)
  (h + c.2.1 • c.2.2.1, h + c.2.1 • (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2))

/-- The coordinates, scales zero allowed, of the blown-up two-point space over the chart at `x₀`:
the scales are non-negative, the direction is not zero, both relative positions lie in the closed
half space, not both on its boundary with `r = 0`, and both points lie in the chart. -/
def nearbyPairDomain (x₀ : P.M) : Set (NearbyPair n) :=
  {c | 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.2.1 ∧ c.2.2.2.2 ≠ 0 ∧ 0 ≤ c.2.2.1 0 ∧
    0 ≤ (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 ∧ (0 < c.2.2.1 0 ∨ 0 < c.2.2.2.1) ∧
    (nearbyPairMap c).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
    (nearbyPairMap c).2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target}

/-- The form `η`, given at pairs of points, is a smooth form on the two-point configuration space
`C₂(M)` of the manifold with boundary `M`: it extends smoothly from the pairs of distinct points to
the compactification of their space, the manifold with corners `BVBFV.TwoPointSpace`.  This is the
theorem `BVBFV.isSmoothOnTwoPoints_iff_exists_isSmoothForm`.

The definition says it in coordinates: `η` is smooth at the pairs of distinct points, and in every
chart its pull-back by `(h, t, p, r, w) ↦ (h + t p, h + t (p + r w))` extends smoothly to vanishing
scales.

See more: cmr-perturbative-quantum-gauge p.40
Convention: near the diagonal the compactified space is covered by these coordinates, whether the points meet in the interior (`r = 0`), on the boundary (`t = 0`) or both; smoothness up to a face is differentiability on the closed side; the values on the diagonal play no part. -/
def IsSmoothOnTwoPoints {q : ℕ} (η : P.PairForm q) : Prop :=
  (∀ x₀ : P.M × P.M,
    ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀ η)
      ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).target ∩
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm ⁻¹' {x | x.1 ≠ x.2})) ∧
  ∀ x₀ : P.M, ∃ F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ F (nearbyPairDomain P x₀) ∧
      ∀ c ∈ nearbyPairDomain P x₀, 0 < c.2.1 → 0 < c.2.2.2.1 →
        F c = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
          (nearbyPairMap c)).compContinuousLinearMap (fderiv ℝ nearbyPairMap c)

/-- The map that sends `u` on the unit sphere to the pair of the point with coordinates
`φ y + r u` in the chart `φ` at `y`, and of `y`. -/
def spherePair (y : P.M) (r : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : P.M × P.M :=
  ((extChartAt (𝓡∂ (n + 1)) y).symm
    (extChartAt (𝓡∂ (n + 1)) y y + r • (u : EuclideanSpace ℝ (Fin (n + 1)))), y)

/-- The sign of the chart at `y` for the orientation of the manifold. -/
def chartSign (y : P.M) : ℝ :=
  Manifold.frameSign (P.orientation.toFun y) fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))

/-- The form `η` is a **propagator** of abelian BF theory on `M` for the representatives `repA` of
`H(M, ∂₁M)` and `repB` of `H(M, ∂₂M)`, where `d = n + 1`:

* it has degree `d - 1` and is smooth on the two-point configuration space;
* it restricts to zero where the first point is on `∂₁M` or the second is on `∂₂M`;
* for `p ≤ d` there are dual bases of `H^p(M, ∂₁M)` and of `H^(d-p)(M, ∂₂M)`, `∫ χⁱ ∧ χⱼ = δ` on
  representatives, with `dη = (-1) ^ (d - 1) ∑ (-1) ^ (d p) π₁*χᵢ ∧ π₂*χⁱ` off the diagonal;
* for an interior point `y` its integral over the sphere of radius `r` about `y` of first points,
  in the chart at `y`, tends to `1` as `r` tends to `0`.

The source asks on p. 37 only that `η` is smooth on pairs of distinct points.  Here it also has to
extend smoothly to the compactified two-point space, as on p. 40.  In even dimension from four on,
the Hodge propagator of p. 37, as we read it, can differ from this, because of logarithmic terms.

A form that is smooth on the two-point configuration space is a propagator if and only if it is the
kernel of a homotopy between the identity and the projection on the residual fields:
`BVBFV.isPropagator_iff_kernelPairing`.

See more: cmr-perturbative-quantum-gauge p.39
See more: cmr-perturbative-quantum-gauge p.37
Convention: the case `k = 1`; the normalisation is the source's footnote one, second point fixed, as a limit, as the integral depends on the radius if the right side has a term of top degree in the first point; of the kernel only the listed properties are asked, not symmetry nor `K² = 0`, as in the source. -/
def IsPropagator (repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p)
    (repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p) (η : P.PairForm n) : Prop :=
  IsSmoothOnTwoPoints P η ∧
  (∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
    η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0) ∧
  (∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
    η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0) ∧
  (∃ (r : Fin (n + 2) → ℕ) (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))),
    (∀ p i j,
      P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 = if i = j then 1 else 0) ∧
    ∀ x : P.M × P.M, x.1 ≠ x.2 → ∀ w,
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
        ∑ p : Fin (n + 2), (-1) ^ (n + (n + 1) * (p : ℕ)) * ∑ i,
          crossValue ((repA _ (eA p i)).1.1 x.1) ((repB _ (eB p i)).1.1 x.2) w) ∧
  ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 1)

/-- A **gauge fixing** of abelian BF theory on a polarised manifold: linear choices of closed
representatives of the two kinds of residual fields, and a propagator `η` for them.  The
perturbative state depends on these data alone.  Every polarised manifold has one
(`BVBFV.nonempty_gaugeFixing`).  In dimension at least two any two of them differ by exact changes
of the representatives, by the terms that these bring into `η`, and by the differential of a form on
pairs of points (`FieldTheoryResults.BV.nonempty_gaugeChange`).

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.40
Convention: representatives of a basis, extended linearly, and `η`, as on p. 51; `η` determines the Lagrangian, the forms fixed by `K d` or `K* d` for the contraction `K` with kernel `η`: `im K ⊕ im K*` if `K² = 0` and `K χ = 0`, which is not asked, as soft propagators (p. 40) need not have it. 

The propagator is the kernel of a contraction `K` of the forms that vanish on `∂₁M` onto the
representatives `χ`.  It determines the gauge-fixing Lagrangian: the forms `a` with `K d a = a` and
`b` with `K* d b = b`, on which `d` has no kernel, are their own orthogonal among the fields
orthogonal to the representatives (`BVBFV.GaugeFixing.wedgeIntegral_fixedB_fixedA`,
`BVBFV.GaugeFixing.mem_fixedA`, `BVBFV.GaugeFixing.mem_fixedB`).  If `K ∘ K = 0` and `K χ = 0`, they
are the images of `K` and `K*` (`BVBFV.GaugeFixing.mem_fixedA_iff_exists_isImage`,
`BVBFV.GaugeFixing.mem_fixedB_iff_exists_isAdjointImage`). -/
structure GaugeFixing where
  /-- Representatives of `H(M, ∂₁M)`. -/
  repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p
  /-- They represent their classes. -/
  classA_repA : ∀ p x, P.classA p (repA p x) = x
  /-- Representatives of `H(M, ∂₂M)`. -/
  repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p
  /-- They represent their classes. -/
  classB_repB : ∀ p x, P.classB p (repB p x) = x
  /-- The propagator. -/
  propagator : P.PairForm n
  /-- It is a propagator for the representatives. -/
  isPropagator : IsPropagator P repA repB propagator

end BVBFV
