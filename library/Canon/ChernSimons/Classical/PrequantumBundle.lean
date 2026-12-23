/-
Connections, gauge actions and quotients of the Chern–Simons line bundle of a surface bundle.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.ChernSimons.Classical.Prequantum
import Canon.Geometry.Manifold.HermitianLineConnection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The prequantum line bundle: connection, curvature and quotient

A connection on a Hermitian line bundle over the connections of a surface bundle is given by
relations between maps of lines and paths of connections, a lift of the gauge action by relations
between maps of lines and gauge transformations; the Chern–Simons lines are the case of interest.
The quotient of the flat connections on which the gauge group acts freely carries the descended
line bundle, whose curvature is the induced two-form.

## Main definitions

* `ChernSimons.IsNondegenerateForm`: a nondegenerate invariant form on the Lie algebra.
* `ChernSimons.IsUnitaryConnection`: parallel transports that make a unitary connection on the
  lines.
* `ChernSimons.IsInvariantLift`: lifts of the gauge action that preserve the metric and the
  connection of a line bundle over the connections.
* `ChernSimons.HasCurvatureForm`: `i/2π` times the curvature of the connection is `w`.
* `ChernSimons.IsPrequantumQuotient`: the manifold of classes with the descended line bundle.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The invariant form `⟨·, ·⟩` is nondegenerate: no nonzero element of the Lie algebra pairs to
zero with every element.

See more: freed-classical-chern-simons p.22 -/
def IsNondegenerateForm (pol : LieGroup.InvariantQuadraticForm I G) : Prop :=
  ∀ x : GroupLieAlgebra I G, (∀ y, pol.1 ![x, y] = 0) → x = 0

variable (D : UniversalData I G ξ lam) (P : SurfaceBundle I G)

section Bundle

variable (L : P.Connection → Type) [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  (unit : ∀ A, Set (L A))
  (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop)

/-- The lines `L` with their unit vectors and smooth sections are a smooth Hermitian line bundle
over the space of connections, and the maps of lines that `R` relates to the smooth paths of
connections and their intervals are the parallel transports of a unitary connection `∇` on it. The
connection is given by its form in a smooth unit section `e`: there is a smooth real one-form `θ`
with `∇e = 2πi θ ⊗ e`, and parallel transport along `γ` from `a` to `b` takes `e` at `γ a` to
`exp (-2πi ∫ θ(γ'))` times `e` at `γ b`.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.23
Convention: the space of connections is affine, so one section `e` trivialises the line bundle over all of it; smooth means smooth along families with finite-dimensional parameters; the bundle may be any Hermitian line bundle on the connections, the Chern–Simons lines in the source. -/
def IsUnitaryConnection
    (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop) : Prop :=
  P.IsSmoothHermitianLineBundle L unit smooth ∧
  ∃ (e : ∀ A, L A) (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ),
    (∀ A, e A ∈ unit A) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection) (d : V → V → P.Variation), P.IsSmoothFamily γ →
      (∀ v u, P.HasVariation γ v u (d v u)) →
        smooth V γ (fun v => e (γ v)) ∧ ∀ u, ContDiff ℝ ∞ fun v => θ (γ v) (d v u)) ∧
    ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ a b T, R γ a b T ↔
      ∃ d : ℝ → P.Variation, (∀ t, P.HasVariation γ t 1 (d t)) ∧
        T (e (γ a)) = Complex.exp (-2 * Real.pi * Complex.I *
          ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) • e (γ b)

/-- The maps of lines that `Q` relates to the gauge transformations are a lift of the action of
the gauge group on connections to the Hermitian line bundle `L` that preserves the metric and the
unitary connection with transports `R`: every connection has a pullback, each pullback has exactly
one lift, which is bijective and keeps unit vectors, lifts compose contravariantly and commute with
transport, and the action is smooth: smooth families of gauge transformations carry smooth sections
to smooth sections.

See more: freed-classical-chern-simons p.22
See more: standard notion (lift of a group action to a Hermitian line bundle with connection)
Convention: the action of `𝒢` is by pullback, and a lift for `A' = φ^*A` maps the line of `A` to that of `A'`, as in (2.21), so lifts compose in the other order; lifts and transports are given as relations. -/
def IsInvariantLift
    (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop)
    (Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop) : Prop :=
  IsUnitaryConnection P L unit smooth R ∧
  (∀ (φ : P.Gauge) A, ∃ A', P.IsPullback φ A' A) ∧
  (∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A →
    ∃ Ψ, Q φ A' A Ψ ∧ (∀ Ψ' : L A →ₗ[ℂ] L A', Q φ A' A Ψ' → Ψ' = Ψ) ∧
      Function.Bijective Ψ ∧ MapsTo Ψ (unit A) (unit A')) ∧
  (∀ (φ ψ χ : P.Gauge) A'' A' A,
    (∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
    P.IsPullback φ A' A → P.IsPullback ψ A'' A' → P.IsPullback χ A'' A ∧
      ∀ (Ψ : L A →ₗ[ℂ] L A') (Ψ' : L A' →ₗ[ℂ] L A'') (Ψ'' : L A →ₗ[ℂ] L A''),
        Q φ A' A Ψ → Q ψ A'' A' Ψ' → Q χ A'' A Ψ'' → Ψ'' = Ψ'.comp Ψ) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (φ : V → P.Gauge) (γ' γ : V → P.Connection) (σ' : ∀ v, L (γ' v)) (σ : ∀ v, L (γ v)),
    ContMDiff (𝓘(ℝ, V).prod P.IQ) P.IQ ∞
      (fun z : V × P.bundle.E => (φ z.1).toDiffeomorph z.2) →
    P.IsSmoothFamily γ' → P.IsSmoothFamily γ → (∀ v, P.IsPullback (φ v) (γ' v) (γ v)) →
    (∀ v (Ψ : L (γ v) →ₗ[ℂ] L (γ' v)), Q (φ v) (γ' v) (γ v) Ψ → Ψ (σ v) = σ' v) →
    smooth V γ σ → smooth V γ' σ') ∧
  ∀ (φ : P.Gauge) (γ' γ : ℝ → P.Connection), P.IsSmoothFamily γ' → P.IsSmoothFamily γ →
    (∀ t, P.IsPullback φ (γ' t) (γ t)) → ∀ a b T T'
      (Ψa : L (γ a) →ₗ[ℂ] L (γ' a)) (Ψb : L (γ b) →ₗ[ℂ] L (γ' b)),
      R γ a b T → R γ' a b T' → Q φ (γ' a) (γ a) Ψa →
      Q φ (γ' b) (γ b) Ψb → Ψb.comp T = T'.comp Ψa

/-- `R` is a unitary connection on the Hermitian line bundle `L` over the connections and `i/2π`
times its curvature is the closed two-form `Ω`: in every smooth square of connections, transport
along the lower and right sides is `exp (2πi ∫∫ Ω)` times transport along the left and upper
sides, `Ω` being evaluated on the derivatives of the square.

See more: freed-classical-chern-simons p.22
Convention: the curvature of a connection on the infinite-dimensional space of connections is read on squares; with transport `exp (-∫θ)` for `∇ = d + θ` the curvature `dθ = -2πi Ω` gives this holonomy; any Hermitian line bundle, the Chern–Simons lines in the source. -/
def HasCurvatureForm
    (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop)
    (Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) : Prop :=
  IsUnitaryConnection P L unit smooth R ∧ P.IsClosedTwoForm Ω ∧
  ∀ Γ : ℝ × ℝ → P.Connection, P.IsSmoothFamily Γ → ∃ a b : ℝ × ℝ → P.Variation,
    (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
    ∀ Tb Tr Tl Tt, R (fun s => Γ (s, 0)) 0 1 Tb → R (fun t => Γ (1, t)) 0 1 Tr →
      R (fun t => Γ (0, t)) 0 1 Tl → R (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
        Tr (Tb σ) = Complex.exp (2 * Real.pi * Complex.I *
          ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            Ω (Γ (s, t)) (a (s, t)) (b (s, t)) : ℝ) : ℂ)) • Tt (Tl σ)

end Bundle

variable {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]

/-- The smooth structure on the orbits `M_*` of `𝒜♭_*`, the differential `dπ` of the projection,
the two-form `ωbar` and the Hermitian line bundle `B` with connection and the isometries `Φ` to
its fibres make `M_*` the symplectic quotient with the induced prequantum line bundle.

* The quotient manifold: smooth families have smooth classes, there are local smooth choices of
  representatives, and `dπ` takes the flat variations onto the tangent spaces with the exact ones
  as kernel, so that these are `H¹(Σ; ad A)`.
* The induced form: `ωbar` is closed, pulls back to the form (3.18) and is symplectic for a
  nondegenerate `⟨·, ·⟩`.
* The induced line bundle: `Φ` is smooth, invariant under the gauge lifts `IsGaugeLift` and takes
  the Chern–Simons connection, by the cylinder transports `IsTransport`, to that of `B`, of which
  `i/2π` times the curvature is `ωbar`.

See more: freed-classical-chern-simons p.22
See more: standard notion (descent of an equivariant line bundle with connection to a quotient manifold)
Convention: only the last part of 3.17; the connection on all of `L_Q` is `IsTransport`, its properties other notions, (3.19) is omitted and `μ = 0` read as flat; flat variations have `d_A a = 0`, exact ones are `d_A ξ`; such a smooth structure is unique, not asked Hausdorff; `Φ` is tested smooth on curves. -/
def IsPrequantumQuotient
    (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A))
    (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
    (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
        B.Line (StarModuli.mk D P A))
    (ωbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ((∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
      ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v)) ∧
    (∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
      m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
    (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
      P.HasVariation (fun t => (γ t).1) 0 1 a →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a) ∧
    ∀ A : flatStar D P,
      (∀ v, ∃ a : P.Variation,
        a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
      ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        (dπ A a = 0 ↔ P.IsExactVariation A.1 a)) ∧
  (∀ (A : flatStar D P) σ F y, ‖Φ A σ‖ = ‖σ.1 F y‖) ∧
  (∀ (A' A : flatStar D P) (φ : P.Gauge)
    (Ψ : D.line (P.field A.1).surface.orientation (P.field A.1).connection →ₗ[ℂ] D.line (P.field
        A'.1).surface.orientation (P.field A'.1).connection),
    P.IsPullback φ A'.1 A.1 → IsGaugeLift D P φ Ψ → ∀ σ,
      (⟨StarModuli.mk D P A', Φ A' (Ψ σ)⟩ : Σ m, B.Line m) =
        ⟨StarModuli.mk D P A, Φ A σ⟩) ∧
  (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
    IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
      ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
        u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ)) ∧
  (∀ (γ : ℝ → flatStar D P) (σ : ∀ t, D.line (P.field (γ t).1).surface.orientation (P.field (γ
      t).1).connection),
    IsSmoothSection D P (fun t => (γ t).1) σ → ∀ i, ContDiffOn ℝ ∞
      (fun t => inner ℂ (B.frame i (StarModuli.mk D P (γ t))) (Φ (γ t) (σ t)))
      {t | StarModuli.mk D P (γ t) ∈ B.domain i}) ∧
  (Manifold.IsSmoothForm (𝓡 n) ωbar ∧ Manifold.extDeriv (𝓡 n) ωbar = 0 ∧
    (∃ w, IsAtiyahBottForm P D.form w ∧ ∀ (A : flatStar D P) (a b : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        ωbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
    (IsNondegenerateForm D.form → ∀ m v, (∀ u, ωbar m ![v, u] = 0) → v = 0)) ∧
  B.HasCurvature ωbar

end ChernSimons
