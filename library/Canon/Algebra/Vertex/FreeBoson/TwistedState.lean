import Canon.Algebra.Vertex.FreeFermion.ChiralState
import Canon.Algebra.Vertex.FreeBoson.Prym
import Canon.Algebra.Vertex.FreeBoson.TwistCorrelator
import Canon.Algebra.Vertex.Orbifold.Basic

open Complex Set TopologicalRecursion ConformalFieldTheory
open scoped Real ContDiff Manifold Topology

noncomputable section

namespace RiemannSurface

variable {X H : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [RiemannSurface X] [AddCommGroup H]

/-- `η` is the differential `dg_C` of a cycle function: a meromorphic one-form, holomorphic on
`Σ - Q`, with `∮_D η = #(D, C)` for every `D ∈ H₁(Σ, ℤ)`, `#(D, C) = Σ_k C_k ι(D, k)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.104), p. 142.
Catalogue: qt-con-the-function-g-c-z-attached-to-a-homology-cycle-c-via-the-in. -/
def IsCycleForm (Q : X) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X) (C : H →₀ ℂ) (η : X → ℂ) : Prop :=
  IsMeromorphicForm η ∧
    (∀ p ≠ Q, 0 ≤ meromorphicOrderAt (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) ∧
    ∀ D, integralAlong η (loop D) = C.sum fun k a => a * ι D k

/-- The modes `g_C` of a cycle `C`, well defined modulo `H⁰(Σ - Q)`: the Laurent series `G` in `t`
at `Q` whose derivative is the expansion in `t` of a form `dg_C` of `IsCycleForm`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.104), p. 142.
Catalogue: qt-con-the-function-g-c-z-attached-to-a-homology-cycle-c-via-the-in. -/
def cycleModes (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X)
    (C : H →₀ ℂ) : Set (LaurentSeries ℂ) :=
  {G | ∃ η, IsCycleForm (c.point 0) ι loop C η ∧ HasLaurentSeriesAt
    (fun w => η ((c.coord 0).symm w) *
      deriv (extChartAt 𝓘(ℂ) ((c.coord 0).symm w) ∘ (c.coord 0).symm) w)
    (LaurentSeries.derivative ℂ G) 0}

/-- The modes `g_C` of an integral cycle `C ∈ H₁(Σ, ℤ)`: `exp(2πi g_C)` extends to a nowhere
vanishing single-valued holomorphic `u` on `Σ - Q` whose form `du / (2πi u)` is a `dg_C`.
With `A_i, B_i` a canonical basis (`IsSymplecticBasis ι`), `f_i`, `g_i` are the modes of `B_i`,
`A_i` (Eq. (7.108)-(7.109); Eq. (7.111) pairs them the other way round).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 143, prose.
Catalogue: qt-con-refinement-of-the-cycle-mode-correspondence-to-integral-homo. -/
def integralCycleModes (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X)
    (C : H) : Set (LaurentSeries ℂ) :=
  {G | ∃ (u : X → ℂ) (g : ℂ → ℂ), (∀ p ≠ c.point 0, u p ≠ 0 ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u p) ∧
    IsCycleForm (c.point 0) ι loop (Finsupp.single C 1) (fun p =>
      deriv (u ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) / (2 * π * I * u p)) ∧
    HasLaurentSeriesAt g G 0 ∧ ∀ᶠ w in 𝓝[≠] 0, u ((c.coord 0).symm w) = cexp (2 * π * I * g w)}

end RiemannSurface

namespace VertexOperator

variable {V X H : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [RiemannSurface X] [AddCommGroup H] {g : ℕ}

/-- The chiral states `|Σ; p⟩`: annihilated by every `a[f_-]`, `f_- ∈ H⁰(Σ - Q)`, and with
`a[g_i]|Σ; p⟩ = p_i |Σ; p⟩` for every mode `g_i` of the `A`-cycle `A_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.108), p. 143.
Catalogue: qt-def-chiral-state-sigma-p-with-prescribed-loop-momenta. -/
def chiralStates (J : VertexOperator ℂ V) (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ)
    (loop : H → ℝ → X) (A : Fin g → H) (p : Fin g → ℂ) : Submodule ℂ (Module.Dual ℂ V) :=
  vacuumSpace J c ⊓ ⨅ (i) (G ∈ RiemannSurface.integralCycleModes c ι loop (A i)),
    Module.End.eigenspace (smear J G).dualMap (p i)

/-- The antiholomorphic chiral states `|Σ; p̄⟩` of `J̄` (acting on the right bras `V`), with the
conjugate modes `ā[f̄] = smear J̄ f̄`, `f̄` the Laurent series with conjugated coefficients:
annihilated by every `ā[f̄_-]`, `f_- ∈ H⁰(Σ - Q)`, and with `ā[ḡ_i]|Σ; p̄⟩ = p̄_i |Σ; p̄⟩` for
every mode `g_i` of `A_i`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.110), p. 143.
Catalogue: qt-def-final-modular-invariant-state-sigma-as-a-sum-over-left-right. -/
def antichiralStates (Jb : VertexOperator ℂ V) (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ)
    (loop : H → ℝ → X) (A : Fin g → H) (p : Fin g → ℂ) : Submodule ℂ (Module.Dual ℂ V) :=
  (⨅ f ∈ RiemannSurface.laurentSubspace c,
      LinearMap.ker (smear Jb (f.map (starRingEnd ℂ))).dualMap) ⊓
    ⨅ (i) (G ∈ RiemannSurface.integralCycleModes c ι loop (A i)),
      Module.End.eigenspace (smear Jb (G.map (starRingEnd ℂ))).dualMap (p i)

end VertexOperator

namespace FreeBoson

variable {g : ℕ}

section PathIntegral

variable {ι : Type} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The path integral over the configurations in `S` only.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 144, prose.
Catalogue: qt-con-decomposition-of-the-twisted-scalar-operator-state-into-2-2g. -/
def restrictPathIntegral (P : PathIntegral ι X) (S : Set P.Config) : PathIntegral ι X :=
  ⟨P.Config, P.measure.restrict S, P.vertex⟩

/-- The states `|Σ⟩_{ε,δ}` of the `2^{2g}` twist structures: for each `s = [δ; ε]`, the state of the
orbifold path integral over the double-valued fields of monodromy `twist φ = s`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 144, prose.
Catalogue: qt-con-decomposition-of-the-twisted-scalar-operator-state-into-2-2g. -/
abbrev TwistStructureStates (P : PathIntegral ι X) (twist : P.Config → TwistStructure g)
    (c : BoundaryCoordinates X 1) (R : CFT.RadialQuantization ι K) : Type _ :=
  ∀ s, CFT.SurfaceState (restrictPathIntegral P (twist ⁻¹' {s})) c R

/-- The orbifold state `|Σ⟩ = Σ_{[δ; ε]} |Σ⟩_{ε,δ}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, p. 144, prose.
Catalogue: qt-con-decomposition-of-the-twisted-scalar-operator-state-into-2-2g. -/
def TwistStructureStates.total {P : PathIntegral ι X} {twist : P.Config → TwistStructure g}
    {c : BoundaryCoordinates X 1} {R : CFT.RadialQuantization ι K}
    (S : TwistStructureStates P twist c R) : R.capBras →ₗ[ℂ] ℂ :=
  ∑ s, (S s).state

/-- The configurations with twist fields `σ_{i_k + 1}` exactly at the `z_k` (`twistAt` as in
`OrbifoldPathIntegral`) and none elsewhere.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.118), p. 145.
Catalogue: qt-def-state-sigma-sigma-n-attached-to-a-punctured-surface-with-n-t. -/
def twistInsertionConfigs {C : Type} (twistAt : C → X → Option (Fin 2)) {N : ℕ} (i : Fin N → Fin 2)
    (z : Fin N → X) : Set C :=
  {φ | (∀ j, twistAt φ (z j) = some (i j)) ∧ ∀ x, (∀ j, z j ≠ x) → twistAt φ x = none}

/-- The state `|Σ; σ_N⟩ = ∏_k σ(z_k, z̄_k) |Σ⟩` of `Σ - Q` with `N` twist fields, for `N` even:
the state whose pairing with `⟨0| ∏ O` is `⟨∏ O ∏_k σ_{i_k + 1}(z_k, z̄_k)⟩_Σ`, the `z_k` lying
off the closed coordinate disc of `c`. For `N` odd the state lies in the twisted sector and pairs
with twisted cap bras `⟨0| σ_j ∏ O`, which the radial quantization does not provide.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.118), p. 145.
Catalogue: qt-def-state-sigma-sigma-n-attached-to-a-punctured-surface-with-n-t. -/
structure TwistInsertedState (P : PathIntegral ι X) (twistAt : P.Config → X → Option (Fin 2))
    {N : ℕ} (i : Fin N → Fin 2) (z : Fin N → X) (c : BoundaryCoordinates X 1)
    (R : CFT.RadialQuantization ι K) where
  /-- `N` is even: `|Σ; σ_N⟩` lies in the untwisted sector. -/
  even : Even N
  /-- The insertion points lie on `Σ - Q` outside the closed coordinate disc of `c`. -/
  notMem_disc : ∀ k, z k ∉ (c.coord 0).symm '' Metric.closedBall 0 1
  /-- The state. -/
  toSurfaceState : CFT.SurfaceState (restrictPathIntegral P (twistInsertionConfigs twistAt i z)) c R

/-- The wavefunctional `Φ^i[λ, λ̄] = ⟨0| σ_i exp[∮ (dz/2πi) λ(z) i∂φ(z) + c.c.] |Φ⟩` of a twisted
state `|Φ⟩ = Σ_i Φ_i[φ⁺, φ̄⁺] σ_i |0⟩`, `λ (inl k)`, `λ (inr k)` the coefficients of `z^{k+1/2}` in
`λ`, `λ̄`: as `a_{k+1/2} = (k + 1/2) ∂/∂a_{-(k+1/2)}`, it is `Φ_i` at
`a_{-(k+1/2)} = (k + 1/2) λ_{k+1/2}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.119)-(7.120), p. 146.
Catalogue: qt-def-general-element-of-the-twisted-hilbert-space-and-its-wavefun. -/
def ZTwoOrbifold.twistedWavefunctional (Φ : ZTwoOrbifold.TwistedStateSpace) (i : Fin 2)
    (l : ℕ ⊕ ℕ → ℂ) : ℂ :=
  MvPolynomial.eval (fun k => ((Sum.elim id id k : ℕ) + 1 / 2 : ℂ) * l k) (Φ i)

end PathIntegral

/-- The twisted chiral propagator `E_t(z, w) = E(z, w) / E(z, ι w)`, `E` the prime form of the
double cover `Σ̃` and `ι` its covering involution.
Dijkgraaf (p. 146) writes it as this quotient of prime forms on the cover, with hats marking the
prime form and the points of the cover. Here `ι` is any map `Y → Y`: that it is the covering
involution is not asked.

The range. The quotient is formed from `PrimeFormData.primeForm` and inherits its range (see
there). That prime form is the printed quotient `θ_z(u(p) − u(q)) / √(dh_z(p) dh_z(q))` taken as
a total function, so it is `0` wherever `E.sqrtDh` vanishes at one of its two points (a zero of
`dh_z`). Hence this propagator is `0` whenever `z`, `w` or `ι w` is such a point; at such a `z`
it is `0/0 = 0` for every `w` (read off from the definitions). In the printed sense the quotient
is finite there: by the description of the prime form in Eynard–Orantin (p. 14), at a zero `z`
of `dh_z` the printed `E(z, w)` and `E(z, ι w)` are finite, and neither is zero when `w ≠ z` and
`ι w ≠ z`. This declaration is therefore the printed propagator only off the zeros of `dh_z`.
Where `z = ι w` and `w ≠ z` the printed quotient has a pole; this one is `0` there.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.121), p. 146.
Catalogue: qt-def-twisted-chiral-propagator-e-t-z-w. -/
def twistedChiralPropagator {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {n : ℕ} (E : PrimeFormData Y n) (ι : Y → Y) (z w : Y) : ℂ :=
  E.primeForm z w / E.primeForm z (ι w)

end FreeBoson

namespace RationalCFT

/-- A holomorphic orbifold: a holomorphic theory `C` (the chiral algebra is its only
representation), a finite symmetry group `G` of it, and the twisted sectors `W = ⊕_g H_g` of `C/G`
whose untwisted sector `H_1` is `C`'s Hilbert space, `G`-equivariantly, and whose every twisted
sector `H_g` is nonzero (for a holomorphic theory each `g`-twisted module exists); its Hilbert
space is `sectors.hilbertSpace`. `H_g` is not tied to the `g`-twisted modules of the chiral algebra
beyond this.
See more: dijkgraaf-witten-topological-gauge-theories, p. 33, prose.
Catalogue: qt-def-holomorphic-orbifold-conformal-field-theory. -/
structure HolomorphicOrbifold (k ι H G W : Type*) [Field k] [Finite ι] [AddCommGroup H]
    [Module k H] [Group G] [Finite G] [DecidableEq G] [AddCommGroup W] [Module k W] where
  /-- The holomorphic theory. -/ theory : RationalCFT k ι H
  /-- It is holomorphic. -/ isHolomorphic : theory.IsHolomorphic
  /-- The symmetry modded out. -/ symmetry : theory.Symmetry G
  /-- The twisted sectors of the orbifold. -/ sectors : Orbifold.TwistedSectors k G W
  /-- Every twisted sector is nonzero. -/ sector_ne_bot : ∀ g, sectors.sector g ≠ ⊥
  /-- `H ≅ H_1`. -/ untwisted : H ≃ₗ[k] sectors.sector 1
  /-- The identification is `G`-equivariant. -/ untwisted_map : ∀ (g : G) (x : H),
    (untwisted (symmetry.ρ g x) : W) = sectors.ρ g (untwisted x)

end RationalCFT
