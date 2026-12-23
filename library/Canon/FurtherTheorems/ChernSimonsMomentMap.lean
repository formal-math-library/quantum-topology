/-
The moment map of the gauge action on the connections of a surface bundle and its symplectic
quotient.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.Geometry.Diffeology.Basic

/-!
# The moment map of the gauge group and the symplectic quotient

The gauge group of a bundle over a closed oriented surface acts on the space of connections.  A lift
of this action to a Hermitian line bundle with connection, such as the Chern–Simons lines, induces a
moment map: the vertical part of the lifted infinitesimal action.  For the Chern–Simons lines it is
the curvature of the connections, so that the symplectic quotient consists of classes of flat
connections.

## Main definitions

* `FurtherTheorems.ChernSimonsMomentMap.infinitesimalGauge P`: the sections of the adjoint bundle.
* `FurtherTheorems.ChernSimonsMomentMap.IsInducedMomentMap`: the moment map induced by a lift.
* `FurtherTheorems.ChernSimonsMomentMap.IsCurvatureMomentMap`: the function `2 ∫ ⟨Ω(A) ∧ ζ⟩`.
* `FurtherTheorems.ChernSimonsMomentMap.ActsFreelyOn`: sets of connections with a free gauge action.
* `FurtherTheorems.ChernSimonsMomentMap.IsMomentMap`: moment maps of the gauge action.
* `FurtherTheorems.ChernSimonsMomentMap.SymplecticQuotient`: the zeros of a moment map up to gauge
  transformations.
* `FurtherTheorems.ChernSimonsMomentMap.IsSymplecticManifold`: they are a symplectic manifold.
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (P : SurfaceBundle I G)

/-- The infinitesimal gauge transformations `Ω⁰(Σ; ad P)`: the smooth sections of the adjoint
bundle, read as equivariant functions on the total space with values in the Lie algebra.

See more: freed-classical-chern-simons p.22 -/
def infinitesimalGauge : Submodule ℝ (P.bundle.E → GroupLieAlgebra I G) where
  carrier := {ζ | ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ζ q)) ∧
    ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)}
  add_mem' h h' := ⟨h.1.add h'.1, fun g q => by simp [h.2, h'.2]⟩
  zero_mem' := ⟨contMDiff_const, fun g q => by simp⟩
  smul_mem' r _ h := ⟨(contDiff_const_smul (F := E) r).contMDiff.comp h.1,
    fun g q => by simp [h.2]⟩

/-- The path `Φ` of gauge transformations acts on the connection `γ 0` by the path `γ`, and it is
smooth and starts at the identity with the velocity `ζ`: at every point `q` of the total space the
derivative of `Φ_t q` at `t = 0` is the vertical vector `ζ(q)`. -/
def IsGaugePath (ζ : infinitesimalGauge P) (Φ : ℝ → P.Gauge) (γ : ℝ → P.Connection) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      (fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2) ∧
    (∀ q, (Φ 0).toDiffeomorph q = q) ∧
    (∀ q, @id P.EQ (mfderiv 𝓘(ℝ, ℝ) P.IQ (fun t => (Φ t).toDiffeomorph q) 0 (1 : ℝ)) =
      @id P.EQ (mfderiv I P.IQ (fun g : G => op g • q) 1 (ζ.1 q))) ∧
    ∀ t, P.IsPullback (Φ t) (γ t) (γ 0)

section Lift

variable (L : P.Connection → Type) [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  (unit : ∀ A, Set (L A))
  (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop)
  (R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop)
  (Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop)

/-- The moment map `μ` of the gauge action on the connections is the one **induced by the lift** `Q`
of this action to the Hermitian line bundle `L` with the connection of the transports `R`: the lift
preserves the metric and the connection, and `μ_ζ` is `-i/2π` times the vertical part of the
infinitesimal action of `ζ` on `L`.  So along a path `Φ` of gauge transformations from the identity
with velocity `ζ` the lift of `Φ_t` to the line of `A` is `c(t)` times the transport along the path
`Φ_t^*A`, where `c` has the derivative `2πi μ_ζ(A)` at `t = 0`.

See more: freed-classical-chern-simons p.24
See more: freed-classical-chern-simons p.22 -/
def IsInducedMomentMap (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ) : Prop :=
  IsInvariantLift P L unit smooth R Q ∧
  ∀ (ζ : infinitesimalGauge P) (Φ : ℝ → P.Gauge) (γ : ℝ → P.Connection), IsGaugePath P ζ Φ γ →
    ∀ Ψ T : ∀ t, L (γ 0) →ₗ[ℂ] L (γ t), (∀ t, Q (Φ t) (γ t) (γ 0) (Ψ t)) → (∀ t, R γ 0 t (T t)) →
      ∃ c : ℝ → ℂ, (∀ t, Ψ t = c t • T t) ∧
        HasDerivAt c (2 * Real.pi * Complex.I * (μ (γ 0) ζ : ℂ)) 0

end Lift

/-- The function `μ_ζ(A) = 2 ∫_Σ ⟨Ω(A) ∧ ζ⟩` of (3.19), where `Ω(A)` is the curvature of the
connection `A`: the two-form `⟨Ω(A) ∧ ζ⟩` of the total space is the pullback of a smooth two-form of
`Σ`, and `μ_ζ(A)` is twice its integral over fundamental cycles.

See more: freed-classical-chern-simons p.22 -/
def IsCurvatureMomentMap (pol : LieGroup.InvariantQuadraticForm I G)
    (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ) : Prop :=
  ∀ (A : P.Connection) (ζ : infinitesimalGauge P),
    ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) β ∧
      (∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
        β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
            mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
          pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ.1 q]) ∧
      ∀ y : Manifold.SmoothFundamentalCycle P.surface.orientation 2,
        μ A ζ = 2 * Manifold.chainIntegral (𝓡 2) β y.chain

/-- The gauge group **acts freely** over the subset `S` of the space of connections: `S` is
invariant, and the stabilisers of its members are as small as possible.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.25
Convention: the locally constant central gauge transformations fix every connection, so freely is read modulo these. -/
def ActsFreelyOn (S : Set P.Connection) : Prop :=
  (∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ S → A' ∈ S) ∧
    ∀ A ∈ S, P.HasSmallestStabiliser A

variable {P}

/-- The function `μ` is a **moment map** of the gauge action for the two-form `w` on the space of
connections: the differential of `μ_ζ` is the contraction of `w` with the vector field by which the
infinitesimal gauge transformation `ζ` acts, and `μ` is equivariant.

See more: freed-classical-chern-simons p.24
See more: standard notion (moment map)
Convention: the sign is that of `dμ_ζ = w(X_ζ, ·)`, where `X_ζ` is the vector field of `ζ`; gauge transformations act by pullback, so equivariance is `μ_{ζ ∘ φ}(φ^*A) = μ_ζ(A)`; vector fields and differentials are read along paths. -/
def IsMomentMap (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
    (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ) : Prop :=
  (∀ (ζ : infinitesimalGauge P) (Φ : ℝ → P.Gauge) (γ δ : ℝ → P.Connection) (c d : P.Variation),
    IsGaugePath P ζ Φ γ → P.HasVariation γ 0 1 c → P.IsSmoothFamily δ → P.HasVariation δ 0 1 d →
      δ 0 = γ 0 → HasDerivAt (fun t => μ (δ t) ζ) (w c d) 0) ∧
  ∀ (φ : P.Gauge) (A' A : P.Connection) (ζ' ζ : infinitesimalGauge P), P.IsPullback φ A' A →
    (∀ q, ζ'.1 q = ζ.1 (φ.toDiffeomorph q)) → μ A' ζ' = μ A ζ

/-- The **symplectic quotient** `μ⁻¹(0)/𝒢` over the set `S` of connections: the zeros of the moment
map `μ` in `S` up to gauge transformations.

See more: freed-classical-chern-simons p.22
See more: standard notion (symplectic quotient) -/
def SymplecticQuotient (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ) (S : Set P.Connection) :
    Type :=
  P.GaugeClasses {A ∈ S | μ A = 0}

namespace SymplecticQuotient

variable {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} {S : Set P.Connection}

/-- The class of a zero of the moment map. -/
def mk (A : {A ∈ S | μ A = 0}) : SymplecticQuotient μ S :=
  SurfaceBundle.GaugeClasses.mk P A

/-- The smooth structure of the symplectic quotient is that of a quotient: the smallest diffeology
with the classes of the smooth families of zeros as plots. -/
instance : DiffeologicalSpace (SymplecticQuotient μ S) :=
  .generateFrom {p | ∃ γ : EuclideanSpace ℝ (Fin p.1) → {A ∈ S | μ A = 0},
    P.IsSmoothFamily (fun v => (γ v).1) ∧ p.2 = fun v => mk (γ v)}

/-- The topology of the symplectic quotient: the finest one in which the plots are continuous. -/
instance : TopologicalSpace (SymplecticQuotient μ S) :=
  Diffeology.dTopology

/-- The two-form `β` on the symplectic quotient is **induced by** the two-form `w` on the space of
connections: the pullback of `β` to the zeros of `μ` is the restriction of `w`. -/
def IsInducedForm {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ S)]
    (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
    (β : (m : SymplecticQuotient μ S) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → {A ∈ S | μ A = 0}),
    P.IsSmoothFamily (fun v => (γ v).1) →
      ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : P.Variation),
        P.HasVariation (fun v => (γ v).1) v x a → P.HasVariation (fun v => (γ v).1) v y b →
          β (mk (γ v)) ![mfderiv (𝓡 k) (𝓡 n) (fun v => mk (γ v)) v x,
            mfderiv (𝓡 k) (𝓡 n) (fun v => mk (γ v)) v y] = w a b

end SymplecticQuotient

/-- The symplectic quotient `μ⁻¹(0)/𝒢` over `S` **is a symplectic manifold** with the two-form
induced by `w`: the topology and the smooth structure of the quotient are those of a manifold, whose
smooth maps from vector spaces are the plots, and this manifold has a symplectic form induced by
`w`.

See more: freed-classical-chern-simons p.22
See more: standard notion (symplectic quotient)
Convention: forms on the zeros of `μ`, a subset of an infinite-dimensional space, are compared along smooth families with finite-dimensional parameters. -/
def IsSymplecticManifold (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
    (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ) (S : Set P.Connection) : Prop :=
  T2Space (SymplecticQuotient μ S) ∧ SecondCountableTopology (SymplecticQuotient μ S) ∧
  ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ S))
    (_ : IsManifold (𝓡 n) ∞ (SymplecticQuotient μ S))
    (σ : SymplecticForm (𝓡 n) (SymplecticQuotient μ S)),
    (∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ S),
      ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p) ∧
    SymplecticQuotient.IsInducedForm w σ.toFun

end FurtherTheorems.ChernSimonsMomentMap
