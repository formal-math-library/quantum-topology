/-
The Chern–Simons line bundle over the connections of a surface bundle and its moduli space.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.ChernSimons.Classical.SurfaceBundle

/-!
# The Chern–Simons line bundle over connections

For a bundle over a closed oriented surface the Chern–Simons lines form a line bundle over the
space of connections. The exponentiated action of a cylinder, with a path of connections on it, is
the parallel transport of its connection, and the curvature is given by the two-form
`2 ∫ ⟨a ∧ b⟩`: multiplied by `i/2π` it is the two-form `-2 ∫ ⟨a ∧ b⟩`.

## Main definitions

* `ChernSimons.SurfaceBundle.IsClassifyingFamily`: classifying maps of a path of connections.
* `ChernSimons.IsTransport`: the parallel transport along a path of connections.
* `ChernSimons.IsSmoothSection`: smooth sections along families of connections.
* `ChernSimons.IsGaugeLift`, `ChernSimons.ActsTrivially`: the lifted gauge action.
* `ChernSimons.IsAtiyahBottForm`: the two-form `-2 ∫ ⟨a ∧ b⟩`.
* `ChernSimons.flatStar`, `ChernSimons.StarModuli`: the flat connections with the smallest
  stabiliser acting trivially, and their classes.
* `ChernSimons.SurfaceBundle.HasSmallestStabiliser`, `ChernSimons.SurfaceBundle.GaugeClasses`:
  the two notions of the gauge action that enter them, which do not depend on the universal data.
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
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (P : SurfaceBundle I G)

/-- The one-simplex of the line from `a` to `b`. -/
def segmentPath (a b : ℝ) : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 :=
  Manifold.SmoothSimplex.unitPath.map (f := fun s : ℝ => a + s * (b - a))
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff

/-- The map `K : ℝ × P → E` classifies the path `γ` of connections on `P`: it is a smooth bundle
map that pulls the universal connection back to the connection of the path, the connection on
`ℝ × P` that is `γ_t` on the slice at `t` and has no component along the parameter.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.21
See more: freed-quinn-finite-gauge-group p.6
Convention: a path of connections is read as the connection on the cylinder without component along the parameter, and paths are given for all real parameters. -/
def SurfaceBundle.IsClassifyingFamily (γ : ℝ → P.Connection)
    (K : ℝ × P.bundle.E → D.bundle.E) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ K ∧ (∀ (g : G) t q, K (t, op g • q) = op g • K (t, q)) ∧
    ∀ z : ℝ × P.bundle.E, D.connection (K z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K z =
      (γ z.1).1 z.2 ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd z

/-- The linear map `T : L_{γ(a)} → L_{γ(b)}` is the exponentiated action of the cylinder with the
path `γ` of connections from `a` to `b`, read as parallel transport: for a classifying family `K`
it multiplies the value at `(K_a, y)` by `exp (2πi h(K_*(i × y)))`, with `i` the simplex from `a`
to `b`, and puts it at `(K_b, y)`. The path is smooth.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.23
See more: freed-classical-chern-simons p.18
Convention: the action of the cylinder over the closed segment from `a` to `b` lies in `L_{γ(b)} ⊗ conj L_{γ(a)}`, as its boundary is the end at `b` less the end at `a`; a path is smooth on the whole line, and only smooth paths have transports. -/
def IsTransport (γ : ℝ → P.Connection) (a b : ℝ)
    (T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
        (γ b)).surface.orientation (P.field (γ b)).connection) : Prop :=
  P.IsSmoothFamily γ ∧ ∀ (σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection)
      (K : ℝ × P.bundle.E → D.bundle.E)
    (k : ℝ × P.surface.carrier → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k),
    P.IsClassifyingFamily D γ K → (∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q))) →
    ∀ (Fa : PrincipalBundle.connectionMaps D.connection (γ a).1)
      (Fb : PrincipalBundle.connectionMaps D.connection (γ b).1),
      (∀ q, Fa.1 q = K (a, q)) → (∀ q, Fb.1 q = K (b, q)) →
      ∀ y : Manifold.SmoothFundamentalCycle P.surface.orientation 2,
        (T σ).1 Fb y = D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Fa y

/-- A section of the Chern–Simons lines along a smooth family of connections with
finite-dimensional parameters is smooth for the smooth structure of the line bundle that they
form: over every smooth curve `c` of parameters, a classifying family `K` of the connections on it
trivialises the lines by the values at `(K_t, y)` divided by the phase of the cylinder over the
segment from `0` to `t`, the action of that cylinder, and in these trivialisations the section is a
smooth function of `t`.

See more: freed-classical-chern-simons p.17
See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.23
Convention: parameters form a vector space, as every manifold does locally; a bundle may have no section `q`, so the trivialisation by it is replaced, along each smooth curve (enough by Boman), by a classifying family's, its phase divided out as the cochain need not be continuous in chains. -/
def IsSmoothSection {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection) (σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ
        v)).connection) : Prop :=
  P.IsSmoothFamily γ ∧ ∀ c : ℝ → V, ContDiff ℝ ∞ c → ∀ (K : ℝ × P.bundle.E → D.bundle.E)
    (k : ℝ × P.surface.carrier → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k),
    P.IsClassifyingFamily D (fun t => γ (c t)) K →
    (∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q))) →
    ∀ F : ∀ t, PrincipalBundle.connectionMaps D.connection (γ (c t)).1,
      (∀ t q, (F t).1 q = K (t, q)) →
      ∀ y : Manifold.SmoothFundamentalCycle P.surface.orientation 2,
        ContDiff ℝ ∞ fun t =>
          (σ (c t)).1 (F t) y / D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain

/-- The gauge transformation `φ` takes `A` to `A' = φ^*A`, and `Ψ : L_A → L_{A'}` is the lift
`φ^*` of its action to the lines, the isometry (2.21): the map of lines of the bundle map `φ⁻¹`,
which pulls `A'` back to `A`, so that its value at `(F ∘ φ, y)` is the value at `(F, y)`.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.18
See more: freed-quinn-finite-gauge-group p.7
Convention: the bundle maps are the gauge transformations, which cover the identity; for a bundle map `ψ` the isometry `ψ^*` is the inverse of Freed–Quinn's `ψ_*`, that is the `ψ_*` of `ψ⁻¹`. -/
def IsGaugeLift (φ : P.Gauge) {A' A : P.Connection}
    (Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection) : Prop :=
  P.IsPullback φ A' A ∧ D.IsPushforward (φ.toDiffeomorph.symm : P.bundle.E → P.bundle.E)
    (Diffeomorph.refl (𝓡 2) P.surface.carrier ∞) Ψ

/-- The gauge transformation `φ` lies in the stabiliser of `A` and acts trivially on the line of
`A`: its lift `φ^* : L_A → L_A` is the identity. A transformation may fix `A` and act by another
number of modulus one.

See more: freed-classical-chern-simons p.22
See more: freed-classical-chern-simons p.18
See more: freed-quinn-finite-gauge-group p.7 -/
def ActsTrivially (φ : P.Gauge) (A : P.Connection) : Prop :=
  IsGaugeLift D P φ (A' := A) (A := A) LinearMap.id

/-- The bilinear form `w` is the form `w(a, b) = -2 ∫_Σ ⟨a ∧ b⟩` of (3.18): the two-form
`⟨a ∧ b⟩` of the total space is the pullback of a smooth two-form of `Σ`, and `w(a, b)` is minus
twice its integral over fundamental cycles.

See more: freed-classical-chern-simons p.22
Convention: `⟨a ∧ b⟩(v, w) = ⟨a v, b w⟩ - ⟨a w, b v⟩`. -/
def IsAtiyahBottForm (pol : LieGroup.InvariantQuadraticForm I G)
    (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) : Prop :=
  ∀ a b : P.Variation,
    ∃ β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 2) β ∧
      (∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
        β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
            mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
          pol.1 ![a.1 q u, b.1 q v] - pol.1 ![a.1 q v, b.1 q u]) ∧
      ∀ y : Manifold.SmoothFundamentalCycle P.surface.orientation 2,
        w a b = -(2 * Manifold.chainIntegral (𝓡 2) β y.chain)

/-- The stabiliser of `A` in the gauge group is the subgroup `Z` of the locally constant central
gauge transformations, and no more. -/
def SurfaceBundle.HasSmallestStabiliser (A : P.Connection) : Prop :=
  ∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ

/-- The connections in a set `S` up to gauge transformations. -/
def SurfaceBundle.GaugeClasses (S : Set P.Connection) : Type :=
  Quot fun A A' : S => ∃ φ, P.IsPullback φ A'.1 A.1

/-- The class of a connection of `S` under the gauge transformations. -/
def SurfaceBundle.GaugeClasses.mk {S : Set P.Connection} (A : S) : P.GaugeClasses S :=
  Quot.mk _ A

/-- The subset `𝒜♭_*` of the flat connections over which the gauge group acts freely on the
line bundle, so that the lines descend to the quotient. The locally constant central
transformations `Z` fix every connection, so freely means freely modulo `Z`, on connections and on
lines alike: the stabiliser of a connection of the subset is `Z`, and `Z` acts trivially on its
line.

See more: freed-classical-chern-simons p.22
Convention: the central transformations fix every connection, so freeness is read modulo `Z`, and `Z` is to act trivially on the line so that lines descend; it does so when `G` is simply connected. For a general compact `G` the subset need not contain every flat connection whose stabiliser is `Z`. -/
def flatStar : Set P.Connection :=
  {A | A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧ P.HasSmallestStabiliser A ∧
    ∀ φ, P.IsPullback φ A A → ActsTrivially D P φ A}

/-- The quotient `M_* = 𝒜♭_*/𝒢`, as a set: the quotient of the subset on which the gauge group
acts freely modulo `Z`, a subset of the moduli space of flat connections.

See more: freed-classical-chern-simons p.22
Convention: only the classes of `𝒜♭_*`, a subset of all classes of flat connections: the stabiliser is the smallest and acts trivially on the line, which is automatic for simply connected `G` (Freed's case, test `flatStar_eq_of_simplyConnectedSpace`) and is what lets the lines descend for any compact `G`. -/
def StarModuli : Type :=
  P.GaugeClasses (flatStar D P)

/-- The class in `M_*` of a connection of `𝒜♭_*`: the projection to the quotient.

See more: freed-classical-chern-simons p.22
Convention: it is defined on `𝒜♭_*` only, over which the lines descend: flat connections with the smallest stabiliser, acting trivially on the line, the latter automatic for simply connected `G`, Freed's case. -/
def StarModuli.mk (A : flatStar D P) : StarModuli D P :=
  SurfaceBundle.GaugeClasses.mk P A

end ChernSimons
