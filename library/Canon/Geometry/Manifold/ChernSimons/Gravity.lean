import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Riemannian.VolumeMeasure
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

open MeasureTheory Complex Set
open scoped Manifold ContDiff Real MatrixGroups

noncomputable section

namespace ChernSimons

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] (tr : GaugeTrace 𝔤 ι)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

variable (S) in
/-- A filling of the surface `Σ` (written `S`): a boundaryless 3-manifold `M`, the interior of a
3-manifold `M̄` with `∂M̄ = Σ`, with a collar `Σ × (0, 1) → M` of its end (`Σ × {0}` is `∂M̄`): an
injective immersion (hence, in equal dimensions, a diffeomorphism onto an open set) such that the
image of `Σ × (0, ½]` is closed (`M ∪ Σ × {0}` is Hausdorff) and the complement of the image of
`Σ × (0, ½)` is compact (`M̄` is compact, so `Σ` is closed and is all of `∂M̄`).
`collar` is a function on all of `S × ℝ`. Every field speaks of it on `S × (0, 1)` only, so its
values at `(x, ε)` with `ε ∉ (0, 1)` are not constrained and mean nothing.
See more: gukov-a-polynomial, Eq. (1.10).
Catalogue: qt-def-hartle-hawking-wave-function. -/
structure Filling (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Type _ where
  /-- The collar `(x, ε) ↦ c(x, ε)`, `ε ∈ (0, 1)` the distance parameter from `Σ`. -/
  collar : S × ℝ → M
  contMDiffOn : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar (univ ×ˢ Ioo 0 1)
  injOn : InjOn collar (univ ×ˢ Ioo 0 1)
  mfderiv_injective : ∀ p ∈ (univ : Set S) ×ˢ Ioo (0 : ℝ) 1,
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) collar p)
  isClosed_image : IsClosed (collar '' (univ ×ˢ Ioc 0 (1 / 2)))
  isCompact_compl : IsCompact (collar '' (univ ×ˢ Ioo 0 (1 / 2)))ᶜ

/-- Smooth Riemannian metrics `h` on the surface `S`. -/
local notation "Met" S => Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
  (TangentSpace (𝓡 2) : S → Type _)

section BoundaryCondition

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

variable (N) in
/-- The smooth Riemannian metrics on the 3-manifold `N`. -/
abbrev _root_.ComplementaryLemmas.EuclideanGravity.Metric : Type _ :=
  Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (TangentSpace (𝓡 3) : N → Type _)

/-- The Riemannian metric `g` on a filling of `Σ` induces the metric `h` on `Σ`: the restriction of
`g` to the collar slice `Σ × {ε}`, `(u, v) ↦ g(dc(u, 0), dc(v, 0))` at `x ∈ Σ` for `c = F.collar` at
`(x, ε)`, tends to `h` as `ε → 0⁺`, at every `x ∈ Σ` and on every pair of tangent vectors.
See more: gukov-a-polynomial, Eq. (1.10). -/
def _root_.ComplementaryLemmas.EuclideanGravity.InducesMetric (F : Filling S N) (h : Met S)
    (g : ComplementaryLemmas.EuclideanGravity.Metric N) : Prop :=
  ∀ x u v, Filter.Tendsto (fun ε ↦ g.inner (F.collar (x, ε))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε) ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε) ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)))
    (nhdsWithin 0 (Ioi 0)) (nhds (h.inner x u v))

/-- The Euclidean gravity action `I_grav = -(1/4π) ∫ d³x √g (R + 2)` of a Riemannian metric `g` on a
3-manifold, `R` its scalar curvature: the Einstein–Hilbert action with cosmological constant `-1`.
The value is `0` if the integral does not converge absolutely.
See more: gukov-a-polynomial, Eq. (1.6). -/
def _root_.ComplementaryLemmas.EuclideanGravity.action [MeasurableSpace N] [BorelSpace N]
    (g : ComplementaryLemmas.EuclideanGravity.Metric N) : ℝ :=
  -(1 / (4 * π)) * ∫ x, (Published3.Riemannian.scalarCurvatureAt g x + 2)
    ∂Riemannian.volumeMeasure g

/-- The metric that the vielbein `e = Im A` of a gauge field induces on the collar slice `Σ × {ε}`
of a filling: `(u, v) ↦ Σ_a e^a(dc(u, 0)) e^a(dc(v, 0))` at `x ∈ Σ`, for `c = F.collar` at `(x, ε)`.
The components `e^a` belong to generators `T_a` that the source takes orthonormal,
`Tr(T_a T_b) = δ_ab`. On `su(2)`, the real form of the source, the matrix trace of a `GaugeTrace`
has `Tr(T_a T_b) = -δ_ab` instead, and the metric is `-Tr(e(dc(u, 0)) e(dc(v, 0)))`.
See more: gukov-a-polynomial, Eq. (1.12).
Catalogue: qt-con-wave-functional-as-a-sum-of-chern-simons-path-integrals-over. -/
def Filling.inducedMetric (F : Filling S N) (A : GaugeField ι N) (ε : ℝ) (x : S)
    (u v : TangentSpace (𝓡 2) x) : ℝ :=
  ∑ a, A.im (F.collar (x, ε)) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε)
      ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) a *
    A.im (F.collar (x, ε)) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε)
      ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) a

/-- The boundary condition `h` on a gauge field: the metric `F.inducedMetric A ε` that its vielbein
induces on the collar slice `Σ × {ε}` tends to `h` as `ε → 0⁺`, at every `x ∈ Σ` and on every pair of
tangent vectors.
See more: gukov-a-polynomial, Eq. (1.12).
Catalogue: qt-con-wave-functional-as-a-sum-of-chern-simons-path-integrals-over. -/
def Filling.InducesMetric (F : Filling S N) (h : Met S) (A : GaugeField ι N) : Prop :=
  ∀ x u v, Filter.Tendsto (fun ε ↦ F.inducedMetric A ε x u v) (nhdsWithin 0 (Ioi 0))
    (nhds (h.inner x u v))

end BoundaryCondition

variable {T : Type*} {M : T → Type*} [∀ t, TopologicalSpace (M t)]
  [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)] [∀ t, IsManifold (𝓡 3) ∞ (M t)]
  [∀ t, MeasurableSpace (M t)]

/-- The Hartle–Hawking wave function `Ψ_Σ(h) = Σ_M ∫ Dg exp(-σ I_grav)` of pure 2+1 gravity with
cosmological constant `-1`, `h` a metric on `Σ`: the sum over the fillings `F t` of `Σ` (one per
topology) of the path integral over the Riemannian metrics `g` on `M t`, `I_grav` being
`ComplementaryLemmas.EuclideanGravity.action`.
No path-integral measure is constructed: the measures `Dg t h` are supplied, and by the hypothesis
`_hDg` each is carried by metrics that induce `h` on `Σ = ∂M̄` through the collar of `F t`. That `Σ`
is totally geodesic, which the source needs for a smooth continuation to Lorentzian metrics across
`Σ`, is not asked; the measures may be taken on such metrics only.
A non-summable family or a non-integrable integrand gives `0`.
See more: gukov-a-polynomial, Eq. (1.10).
Catalogue: qt-def-hartle-hawking-wave-function. -/
def hartleHawkingWaveFunction [∀ t, BorelSpace (M t)]
    [∀ t, MeasurableSpace (ComplementaryLemmas.EuclideanGravity.Metric (M t))] (F : ∀ t, Filling S (M t))
    (Dg : ∀ t, (Met S) → Measure (ComplementaryLemmas.EuclideanGravity.Metric (M t)))
    (_hDg : ∀ t h, ∀ᵐ g ∂Dg t h, ComplementaryLemmas.EuclideanGravity.InducesMetric (F t) h g)
    (σ : ℝ) (h : Met S) : ℂ :=
  ∑' t, ∫ g, exp (-(σ : ℂ) * ComplementaryLemmas.EuclideanGravity.action g) ∂Dg t h

/-- The wave functional as a sum of Chern–Simons path integrals, `Ψ_Σ(h) = Σ_M Z(M; Σ)`: the sum
over the fillings `F t` of `Σ`, a union of `n` tori (`Σ ≃ₜ Fin n × T²`, `T² = (ℝ/ℤ)²`), of
`Z = ∫ DA exp(i I(A))` against the measure `DA t h` on fields with boundary condition `h` (a metric
on `Σ`): by the hypothesis `_hDA`, `DA t h` is carried by fields whose vielbein induces `h` on `Σ`
through the collar of `F t` (`Filling.InducesMetric`).
The source's gravity has the couplings `t = -t̄ = σ` for a trace with `Tr(T_a T_b) = δ_ab`. The matrix
trace of `su(2)` has the opposite sign, and with it gravity is `t = -t̄ = -σ`, i.e. `k = 0`, `s = iσ`.
The metric has the source's unit of length when `[T_a, T_b] = ±ε_abc T_c`.
See more: gukov-a-polynomial, Eq. (1.12).
Catalogue: qt-con-wave-functional-as-a-sum-of-chern-simons-path-integrals-over. -/
def chernSimonsWaveFunctional {o : ∀ t, HQFT.ManifoldOrientation (𝓡 3) (M t)}
    (V : ∀ t, OrientedVolume (M t) (o t)) [∀ t, MeasurableSpace (GaugeField ι (M t))] (n : ℕ)
    (_hS : Nonempty (S ≃ₜ Fin n × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
    (F : ∀ t, Filling S (M t)) (DA : ∀ t, (Met S) → Measure (GaugeField ι (M t)))
    (_hDA : ∀ t h, ∀ᵐ A ∂DA t h, (F t).InducesMetric h A) (k : ℤ) (s : ℂ) (h : Met S) : ℂ :=
  ∑' t, partitionFunction tr (V t) (DA t h) k s

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [MeasurableSpace X]

variable (ι) in
/-- Worldline fields of a particle on a loop parametrised by `s ∈ [0, 1]`: position `x^a(s)` and
momentum `p_a(s)` in `ℂ^ι` (on which `SL(2, ℂ)` acts) and the Lagrange multiplier `λ(s)`.
See more: gukov-a-polynomial, Eqs. (1.8)-(1.9).
Catalogue: qt-con-wilson-line-operator-for-a-spinless-particle-coupled-to-grav. -/
structure WorldlineField where
  /-- The position `x^a(s)`. -/ pos : ℝ → ι → ℂ
  /-- The momentum `p_a(s)`. -/ mom : ℝ → ι → ℂ
  /-- The Lagrange multiplier `λ(s)`. -/ mult : ℝ → ℝ

/-- The worldline action `I_W = ∫_γ ds [p_a Dx^a/Ds − λ(p² − m²)]` of a spinless particle of mass
`m`, with `Dx^a/Ds = dx^a/ds + (w_s)^a_b x^b + i e_s^a`, `w_s x = [w(γ'), x]` in the basis `T_a`
and `e_s = e(γ')`, for `A = w + i e`, and `p² = Σ_a p_a²`: the square for which the generators `T_a`
are orthonormal, as in the source. On `su(2)` it is the inverse of the form `-Tr`, not of the matrix
trace of `tr`, which is negative there.
See more: gukov-a-polynomial, Eqs. (1.8)-(1.9).
Catalogue: qt-con-wilson-line-operator-for-a-spinless-particle-coupled-to-grav. -/
def worldlineAction (A : GaugeField ι X) (γ : SmoothLoop X) (m : ℝ) (f : WorldlineField ι) : ℂ :=
  ∫ s in (0 : ℝ)..1, (∑ a, f.mom s a * (deriv (fun s' ↦ f.pos s' a) s +
    ∑ c, ∑ b, (A.re (γ.toFun s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun s (1 : ℝ)) c : ℂ) *
      (tr.basis.repr ⁅tr.basis c, tr.basis b⁆ a : ℂ) * f.pos s b +
    I * A.im (γ.toFun s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun s (1 : ℝ)) a)) -
    f.mult s * (∑ a, f.mom s a ^ 2 - m ^ 2)

/-- The Wilson line of a spinless particle, `W_R(γ) = ∫ Dx Dp Dλ exp(i I_W)` against `D`.
See more: gukov-a-polynomial, Eqs. (1.8)-(1.9).
Catalogue: qt-con-wilson-line-operator-for-a-spinless-particle-coupled-to-grav. -/
def spinlessWilsonLine [MeasurableSpace (WorldlineField ι)] (D : Measure (WorldlineField ι))
    (A : GaugeField ι X) (γ : SmoothLoop X) (m : ℝ) : ℂ :=
  ∫ f, exp (I * worldlineAction tr A γ m f) ∂D

namespace BTZ

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
open EuclideanSpace (proj)

/-- The Euclidean lapse `N² = r² − M − J²/(4r²)` of the rotating BTZ black hole.
The formula is printed on p. 52, inside (A.3), with no range of `r`, `M`, `J`. Domain of
the formula: `r ≠ 0`. This declaration is a function of every real `r`: at `r = 0` Lean's
`x / 0 = 0` makes the value `-M`, which is not a value of the printed formula.
See more: gukov-a-polynomial, eq. (A.1)-(A.3), Appendix A.
Catalogue: qt-con-btz-black-hole-metric. -/
def lapseSq (M J r : ℝ) : ℝ := r ^ 2 - M - J ^ 2 / (4 * r ^ 2)

/-- Euclidean BTZ metric `N² dτ² + N⁻² dr² + r²(dφ + N^φ dτ)²`, `N^φ = −J/(2r²)`, at `(τ, r, φ)`.
The formula is printed on p. 52 as (A.3), together with `N^φ = −J/(2r²)` (the square on `dφ`
inside the bracket is as printed), with no range of the coordinates. Chart domain: the points
with `r ≠ 0` and `N² > 0`, where the matrix is positive definite (its `(τ, φ)` block has
determinant `N² r²`). This declaration is the matrix of the formula at every point of `ℝ³`.
At `r = 0` the quotients by `r²` are `0`, so the matrix is `diag(-M, (-M)⁻¹, 0)`; where
`N² = 0` (the horizon) the entry `N⁻²` is `0`; where `N² < 0` the matrix is not positive
definite. None of these is a value of the source's metric.
See more: gukov-a-polynomial, eq. (A.1)-(A.3), Appendix A.
Catalogue: qt-con-btz-black-hole-metric. -/
def metric (M J : ℝ) (x : 𝔼) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := x 1
  !![lapseSq M J r + r ^ 2 * (-J / (2 * r ^ 2)) ^ 2, 0, r ^ 2 * (-J / (2 * r ^ 2)); 0,
    (lapseSq M J r)⁻¹, 0; r ^ 2 * (-J / (2 * r ^ 2)), 0, r ^ 2]

/-- The Lorentzian static BTZ metric `−(r² − M) dt² + (r² − M)⁻¹ dr² + r² dφ²` at `(t, r, φ)`.
The formula is printed on p. 52 with no range of `r` or `M`. Chart domain: the points with
`r² > M` and `r ≠ 0`, where the matrix has signature `(−, +, +)`. This declaration is the
matrix of the formula at every point of `ℝ³`: where `r² = M` the entry `(r² − M)⁻¹` is `0`
(Lean's `0⁻¹ = 0`), where `r² < M` the first two signs are exchanged, and at `r = 0` the last
entry is `0`.
See more: gukov-a-polynomial, eq. (A.1)-(A.3), Appendix A.
Catalogue: qt-con-btz-black-hole-metric. -/
def lorentzianMetric (M : ℝ) (x : 𝔼) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(x 1 ^ 2 - M), 0, 0; 0, (x 1 ^ 2 - M)⁻¹, 0; 0, 0, x 1 ^ 2]

/-- The horizon radii `(r₊, |r₋|)`, `r₊², r₋² = (M ± √(M² + J²))/2` the roots of `r²N²`
(`r₋² ≤ 0`).
The source (p. 52, (A.3)) writes these roots with `(M/2)√(1 + (J/M)²)`. The form taken here is
the printed one for `M > 0` (then `(M/2)√(1 + (J/M)²) = √(M² + J²)/2`). At `M = 0` the printed
formula has no value (`J/M`), and for `M < 0` its two signs give the two roots in the other order.
Here the roots `(M ± √(M² + J²))/2` are taken for every real `M` and `J`; the second component is
`|r₋| = √(−r₋²)`. The source's setting is `M > 0`.
See more: gukov-a-polynomial, eq. (A.1)-(A.3), Appendix A.
Catalogue: qt-con-btz-black-hole-metric. -/
def horizonRadii (M J : ℝ) : ℝ × ℝ :=
  (√((M + √(M ^ 2 + J ^ 2)) / 2), √((√(M ^ 2 + J ^ 2) - M) / 2))

/-- The chart `(τ, r, φ) ↦ (x, y, z)` into `H³ ⊆ ℝ³` with `rp = r₊`, `rm = |r₋|`:
`x + iy = √((r² − r₊²)/(r² + |r₋|²)) e^{i(r₊τ + |r₋|φ)} e^{r₊φ − |r₋|τ}`,
`z = √((r₊² + |r₋|²)/(r² + |r₋|²)) e^{r₊φ − |r₋|τ}`.
The source (p. 53, (A.4)) gives `x`, `y` (the same with `sin`) and `z` separately, with no range
of the coordinates; `r₋² ≤ 0` is written `−|r₋|²` here. Chart domain: `r > rp > 0`, where both
square roots are of positive numbers and `z > 0`. This declaration is a map of all of `ℝ³` into
`ℝ³`, not into `UpperHalfSpace`, and `rp`, `rm` are any two reals, not asked to be
`horizonRadii M J`. For `r² ≤ rp²` the first square root is `0` (Lean's `√` of a negative number
is `0`), so the point lies on the axis `x = y = 0`; where `r² + rm² = 0` both quotients are `0`
and the point is `0`.
See more: gukov-a-polynomial, eq. (A.4)-(A.7).
Catalogue: qt-con-coordinate-change-realizing-the-btz-black-hole-as-a-quotient. -/
def hyperbolicChart (rp rm : ℝ) (x : 𝔼) : 𝔼 :=
  let u := Real.exp (rp * x 2 - rm * x 0)
  let a := √((x 1 ^ 2 - rp ^ 2) / (x 1 ^ 2 + rm ^ 2))
  !₂[a * Real.cos (rp * x 0 + rm * x 2) * u, a * Real.sin (rp * x 0 + rm * x 2) * u,
    √((rp ^ 2 + rm ^ 2) / (x 1 ^ 2 + rm ^ 2)) * u]

/-- Spherical coordinates `(R, θ, χ) ↦ (R cos θ cos χ, R sin θ cos χ, R sin χ)`.
See more: gukov-a-polynomial, eq. (A.4)-(A.7).
Catalogue: qt-con-coordinate-change-realizing-the-btz-black-hole-as-a-quotient. -/
def ofSpherical (y : 𝔼) : 𝔼 :=
  !₂[y 0 * Real.cos (y 1) * Real.cos (y 2), y 0 * Real.sin (y 1) * Real.cos (y 2),
    y 0 * Real.sin (y 2)]

/-- The metric of `H³` in spherical coordinates, `(dR/R)²/sin²χ + cot²χ dθ² + dχ²/sin²χ`.
The source (p. 53) gives this metric with no range of `R`, `θ`, `χ`. Chart domain:
`sphericalDomain` (`R > 0`, `0 < χ < π/2`), where the matrix is positive definite. This
declaration is the matrix of the formula at every point of `ℝ³`. Where `sin χ = 0` all three
entries are `0` (Lean's `0⁻¹ = 0`, `x / 0 = 0`); at `R = 0` the first entry is `0`; at the core
`χ = π/2` the entry of `dθ²` is `0`, so the matrix is degenerate there: the coordinate `θ` is not
a coordinate at the core.
See more: gukov-a-polynomial, eq. (A.4)-(A.7).
Catalogue: qt-con-coordinate-change-realizing-the-btz-black-hole-as-a-quotient. -/
def sphericalMetric (y : 𝔼) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(y 0 ^ 2 * Real.sin (y 2) ^ 2)⁻¹, Real.cos (y 2) ^ 2 / Real.sin (y 2) ^ 2,
    (Real.sin (y 2) ^ 2)⁻¹]

/-- `w ↦ diag(e^{w/2}, e^{−w/2})`, a homomorphism `(ℂ, +) → SL(2, ℂ)`.
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def diagExp : Multiplicative ℂ →* SL(2, ℂ) where
  toFun w := ⟨!![exp (w.toAdd / 2), 0; 0, exp (-(w.toAdd / 2))], by
    rw [Matrix.det_fin_two_of, ← Complex.exp_add, add_neg_cancel, mul_zero, sub_zero, exp_zero]⟩
  map_one' := Subtype.ext <| by
    simp only [toAdd_one, zero_div, neg_zero, exp_zero, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_fin_two]
  map_mul' w v := Subtype.ext <| by
    change _ = !![exp (w.toAdd / 2), 0; 0, exp (-(w.toAdd / 2))] *
      !![exp (v.toAdd / 2), 0; 0, exp (-(v.toAdd / 2))]
    simp only [Matrix.mul_fin_two, toAdd_mul, mul_zero, zero_mul, add_zero, zero_add,
      ← Complex.exp_add]; ring_nf

/-- The holonomy of the off-shell BTZ black hole `OffShellBTZ` on `π₁(T²) = ℤ a ⊕ ℤ b'`:
`ρ(a) = diag(e^{π(r₊+i|r₋|)}, e^{−π(r₊+i|r₋|)})`, `ρ(b') = diag(e^{(Σ+iΘ)/2}, e^{−(Σ+iΘ)/2})`,
realising (a) and `(b') : (R, θ, χ) ~ (e^Σ R, θ + Θ, χ)`; `S` is `Σ`. It does not determine the
geometry: it forgets `Θ mod 4π`, and its range need not be discrete.

The range of the parameters. The page (printed p. 54, (A.10)) prints `ρ(a)` as the diagonal
matrix with entries ⸤e^{π(r₊+i|r₋|)}⸥ and ⸤e^{−π(r₊+i|r₋|)}⸥, and `ρ(b′)` with ⸤e^{(Σ+iΘ)/2}⸥ and
⸤e^{−(Σ+iΘ)/2}⸥: the second radius stands between bars, `|r₋|`, a number `≥ 0`. Here `rm` stands
in the place of `|r₋|` and `rp` in the place of `r₊` as bare real parameters: neither is asked
to be `≥ 0` or to be a value of `horizonRadii`, and `S`, `Θ` are any reals. This is a
parametrisation of this library, WIDER than the page: for `rm < 0` the map is the printed
formula with `rm` written where the page has `|r₋|`, a case no `r₋` of the page gives.
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def offShellHolonomy (rp rm S Θ : ℝ) : Multiplicative (ℤ × ℤ) →* SL(2, ℂ) :=
  diagExp.comp (AddMonoidHom.toMultiplicative ((zmultiplesHom ℂ (2 * π * (rp + rm * I))).coprod
    (zmultiplesHom ℂ (S + Θ * I))))

/-- The domain `(0, ∞) × ℝ × (0, π/2)` of the spherical coordinates `y = (R, θ, χ)`, with `θ ∈ ℝ`
not reduced mod `2π`: `ofSpherical` maps it onto `H³` minus the core `x = y = 0` (`χ = π/2`),
`θ ↦ θ + 2π` acting trivially there; `χ → 0` is the conformal boundary.
The set leaves out the core circle `χ = π/2`, which the source counts as part of its solid torus
`M`: see p. 55, and Fig. 12 on p. 53, where this circle is labelled as the horizon.
No declaration of this module gives the solid torus, core included.
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def sphericalDomain : Set 𝔼 := {y | 0 < y 0 ∧ 0 < y 2 ∧ y 2 < π / 2}

/-- The identification `m (a) + n (b')`, `k = (m, n) ∈ ℤ²`, on spherical coordinates:
`(R, θ, χ) ↦ (e^{2πm r₊ + nΣ} R, θ + 2πm|r₋| + nΘ, χ)`, the `ℤ²`-action generated by
(a) `(R, θ, χ) ↦ (e^{2πr₊} R, θ + 2π|r₋|, χ)` of (A.7) and (b') `(R, θ, χ) ↦ (e^Σ R, θ + Θ, χ)`
of (A.9); each is an isometry of `sphericalMetric` (`dR/R`, `dθ` and `χ` are invariant).
As in `offShellHolonomy`, `rp` and `rm` are bare real parameters standing for the page's `r₊`
and `|r₋|`; they are not asked to be `≥ 0` (wider than the page, where `|r₋| ≥ 0`).
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def offShellMap (rp rm S Θ : ℝ) (k : ℤ × ℤ) (y : 𝔼) : 𝔼 :=
  !₂[Real.exp (2 * π * k.1 * rp + k.2 * S) * y 0, y 1 + (2 * π * k.1 * rm + k.2 * Θ), y 2]

/-- Points `y, y'` of `sphericalDomain` are identified in the off-shell BTZ black hole when
`y' = offShellMap k y` for some `k ∈ ℤ²`.
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def OffShellRel (rp rm S Θ : ℝ) (y y' : sphericalDomain) : Prop :=
  ∃ k : ℤ × ℤ, offShellMap rp rm S Θ k y = y'

/-- The off-shell BTZ black hole of (A.9) off its core: the quotient of `sphericalDomain`, with the
metric `sphericalMetric`, by the identifications (a), (b') of `offShellMap`. Its metric completion
adds the core `χ = π/2`; for `Σ = 0`, `Θ > 0` (and `r₊ ≠ 0`) the loop (b') goes once around the
core, with cone angle `Θ`. This is the geometry itself, not `H³/range(offShellHolonomy)`, which
forgets `Θ mod 4π` (the source's `IH³/Γ` is literal only for discrete `Γ`).
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
def OffShellBTZ (rp rm S Θ : ℝ) : Type := Quot (OffShellRel rp rm S Θ)

/-- The quotient topology on the off-shell BTZ black hole.
See more: gukov-a-polynomial, eq. (A.9)-(A.10).
Catalogue: qt-con-the-off-shell-btz-black-hole-and-its-sl-2-c-holonomy-represe. -/
instance (rp rm S Θ : ℝ) : TopologicalSpace (OffShellBTZ rp rm S Θ) := instTopologicalSpaceQuot

/-- The mass-shell condition `Σ = 0`, `Θ = 2π` of the off-shell BTZ black hole.
See more: gukov-a-polynomial, eq. (A.11).
Catalogue: qt-def-mass-shell-condition. -/
def IsMassShell (S Θ : ℝ) : Prop := S = 0 ∧ Θ = 2 * π

/-- The holonomy group `Γ ≤ SL(2, ℂ)` of the BTZ black hole, generated by (a) and (b) of (A.7).
See more: gukov-a-polynomial, eq. (A.4)-(A.7).
Catalogue: qt-con-coordinate-change-realizing-the-btz-black-hole-as-a-quotient. -/
def holonomyGroup (rp rm : ℝ) : Subgroup SL(2, ℂ) := (offShellHolonomy rp rm 0 (2 * π)).range

/-- The flat connection `A^a = w^a + i e^a` of (A.14) in the coordinates `y = (R, θ, χ)`:
`e = ((1/sin χ) dR/R, (1/sin χ) dχ, cot χ dθ)`, `w = (−(1/sin χ) dθ, 0, cot χ dR/R)`.
The source (p. 55, (A.14)) gives these formulas with no range, and then remarks that the
connection is singular at the core, where it is ill-defined and `w¹ ≈ −dθ`. Chart domain:
`sphericalDomain` (`R > 0`, `0 < χ < π/2`). This declaration is the field of the formulas at every
point of `ℝ³`: where `sin χ = 0` or `R = 0` the coefficients with that denominator are `0`
(Lean's `0⁻¹ = 0`, `x / 0 = 0`); on the plane `χ = π/2` the formulas have the values `w¹ = −dθ`,
`w³ = 0`, `e³ = 0`, in coordinates that are not coordinates of the source's solid torus there.
The singularity at the core that the page speaks of is a property of the solid torus with its
core, which is not declared.
See more: gukov-a-polynomial, eq. (A.14).
Catalogue: qt-con-a-singular-vielbein-spin-connection-choice-on-the-btz-solid. -/
def singularGaugeField : GaugeField (Fin 3) 𝔼 where
  re y := ContinuousLinearMap.pi ![-(Real.sin (y 2))⁻¹ • proj 1, 0,
    (Real.cos (y 2) / Real.sin (y 2) / y 0) • proj 0]
  im y := ContinuousLinearMap.pi ![(Real.sin (y 2) * y 0)⁻¹ • proj 0,
    (Real.sin (y 2))⁻¹ • proj 2, (Real.cos (y 2) / Real.sin (y 2)) • proj 1]

/-- Conformal coordinates `(ϱ, ξ, η) = (log R, f(χ) cos θ, f(χ) sin θ)`,
`f(χ) = cos χ/(1 + sin χ)`.
The source (p. 56) introduces these coordinates with no range. Chart domain: `sphericalDomain`
(`R > 0`, `0 < χ < π/2`), which it maps into `0 < ξ² + η² < 1`; the core `χ = π/2` goes to
`ξ = η = 0`. This declaration is a map of all of `ℝ³`: for `R ≤ 0` the first coordinate is Lean's
`Real.log` (`log 0 = 0`, `log R = log (-R)` for `R < 0`), and where `1 + sin χ = 0` the quotient
is `0`.
See more: gukov-a-polynomial, eq. (A.17)-(A.19).
Catalogue: qt-con-conformal-coordinates-on-the-btz-solid-torus. -/
def toConformal (y : 𝔼) : 𝔼 :=
  !₂[Real.log (y 0), Real.cos (y 2) / (1 + Real.sin (y 2)) * Real.cos (y 1),
    Real.cos (y 2) / (1 + Real.sin (y 2)) * Real.sin (y 1)]

/-- The metric of `H³` in the coordinates `z = (ϱ, ξ, η)`, `f² = ξ² + η²`:
`((1 + f²)/(1 − f²))² dϱ² + 4/(1 − f²)² (dξ² + dη²)`.
The source prints this metric on p. 56 as (A.19). The formula above is (A.19) with the bracket
multiplied out, `((1 + f²)/(1 − f²))² · 4/(1 + f²)² = 4/(1 − f²)²`, and with `f²` written as
`ξ² + η²` (by (A.17)); it is not printed in that form. Chart domain: the open disc
`ξ² + η² < 1` with every `ϱ`, the centre `ξ = η = 0` (the core) included. This declaration is the
matrix of the formula at every point of `ℝ³`: on `ξ² + η² = 1` every entry is `0`
(Lean's `x / 0 = 0`), and for `ξ² + η² > 1` the formula has values the source does not speak of.
See more: gukov-a-polynomial, eq. (A.17)-(A.19).
Catalogue: qt-con-conformal-coordinates-on-the-btz-solid-torus. -/
def conformalMetric (z : 𝔼) : Matrix (Fin 3) (Fin 3) ℝ :=
  let f2 := z 1 ^ 2 + z 2 ^ 2
  Matrix.diagonal ![((1 + f2) / (1 - f2)) ^ 2, 4 / (1 - f2) ^ 2, 4 / (1 - f2) ^ 2]

/-- The flat connection `A^a = w^a + i e^a` of (A.20)-(A.21) in the coordinates `z = (ϱ, ξ, η)`:
`e = ((1+f²)/(1−f²) dϱ, 2/(1−f²) dξ, 2/(1−f²) dη)`,
`w = (ξe³ − ηe², 2η/(1+f²) e¹, −2ξ/(1+f²) e¹)`.
The source (p. 56, (A.20)) gives these formulas as the flat connection it sets out to construct
on the solid torus. Chart domain: the open disc `ξ² + η² < 1` with every `ϱ`, the centre
`ξ = η = 0` (the core) included; `f²` is `ξ² + η²`. This declaration is the field of the formulas
at every point of `ℝ³`: on `ξ² + η² = 1` every coefficient is `0` (Lean's `x / 0 = 0`), and for
`ξ² + η² > 1` the formulas have values the source does not speak of.
See more: gukov-a-polynomial, eq. (A.20)-(A.21).
Catalogue: qt-con-a-non-singular-flat-sl-2-c-connection-on-the-btz-solid-torus. -/
def nonsingularGaugeField : GaugeField (Fin 3) 𝔼 where
  re z := let f2 := z 1 ^ 2 + z 2 ^ 2
    ContinuousLinearMap.pi ![(2 / (1 - f2)) • (z 1 • proj 2 - z 2 • proj 1),
      (2 * z 2 / (1 + f2) * ((1 + f2) / (1 - f2))) • proj 0,
      (-(2 * z 1) / (1 + f2) * ((1 + f2) / (1 - f2))) • proj 0]
  im z := let f2 := z 1 ^ 2 + z 2 ^ 2
    ContinuousLinearMap.pi ![((1 + f2) / (1 - f2)) • proj 0,
      (2 / (1 - f2)) • proj 1, (2 / (1 - f2)) • proj 2]

end BTZ

end ChernSimons
