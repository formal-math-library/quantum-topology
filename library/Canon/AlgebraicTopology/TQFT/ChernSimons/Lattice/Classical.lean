import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MvPolynomial TensorProduct MeasureTheory
open scoped Kronecker

/-- A graph given by its oriented links `L`: the reversal `i ↦ -i`, a fixed-point-free involution,
and the target map `t : L → V` (`t(i) = x`: `i` points towards `x`). Any graph, not only the graph
of a triangulation. Finiteness of `V` and `L` and three-link plaquettes are not imposed here;
statements that need them must assume them.
See more: alekseev-grosse-schomerus-i, §3.1, prose.
Catalogue: qt-def-graph-oriented-links-and-target-map-of-a-triangulated-surfac. -/
structure LinkGraph (V : Type*) (L : Type*) where
  /-- The reversal `i ↦ -i` of oriented links. -/
  reverse : L → L
  reverse_reverse : ∀ i, reverse (reverse i) = i
  reverse_ne : ∀ i, reverse i ≠ i
  /-- The target map `t : L → V`. -/
  target : L → V

namespace LinkGraph
variable {V : Type*} {L : Type*} (Γ : LinkGraph V L)

/-- The source `s(i) = t(-i)` of a link `i`, defined as the target of the reversed link. See AGS
§2.3, p. 7; the identity `s(i) = t(-i)` is ours.
See more: alekseev-grosse-schomerus-i, §3.1, prose.
Catalogue: qt-def-graph-oriented-links-and-target-map-of-a-triangulated-surfac. -/
def source (i : L) : V := Γ.target (Γ.reverse i)

/-- Link variables `U : L → G` in a monoid obey orientation reversal `U(i)U(-i) = U(-i)U(i) = 1`.
See more: alekseev-grosse-schomerus-i, eq. (2.43).
Catalogue: qt-not-orientation-reversal-convention-for-link-variables. -/
def IsGraphConnection {G : Type*} [Monoid G] (U : L → G) : Prop :=
  ∀ i, U i * U (Γ.reverse i) = 1 ∧ U (Γ.reverse i) * U i = 1

/-- The gauge transformation `U(i)^h = h(s(i))⁻¹ U(i) h(t(i))` of link variables by `h : V → G`,
a right action of the vertex group `G^V` on `G^L`.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.29).
See more: fock-goncharov-moduli-local-systems, p. 190, equation (12.27).
Catalogue: qt-con-gauge-transformation-action-on-edge-variables-of-a-graph. -/
def gaugeTransform {G : Type*} [Group G] (h : V → G) (U : L → G) : L → G :=
  fun i => (h (Γ.source i))⁻¹ * U i * h (Γ.target i)

end LinkGraph

/-- The link variable `U^I(i) = ρ(U(i))` in a matrix representation `ρ`, as a function of `U`.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.27)-(2.28).
Catalogue: qt-def-edge-holonomy-link-variable. -/
def linkVariable {L G R n : Type*} [Monoid G] [Semiring R] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n R) (i : L) (U : L → G) : Matrix n n R := ρ (U i)

/-- The matrix `U(i)` of matrix-element coordinate functions `X (i, a, b)` of the link `i`.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.27)-(2.28).
Catalogue: qt-def-edge-holonomy-link-variable. -/
def linkMatrix {L n : Type*} (R : Type*) [CommSemiring R] (i : L) :
    Matrix n n (MvPolynomial (L × n × n) R) :=
  Matrix.of fun a b => X (i, a, b)

namespace LinkGraph
open scoped Manifold ContDiff
variable {V L : Type*} (Γ : LinkGraph V L) {EG : Type*} [NormedAddCommGroup EG]
  [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG] {HG : Type*}
  [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I (minSmoothness ℝ 3) G] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- `U` is the configuration of link variables `U(i) = P exp ∫_{s(i)}^{t(i)} A` of the gauge field
`A` (a `𝔤`-valued 1-form, trivial bundle) on `Γ` drawn in `M`: vertex `x` sits at `p x`, link `i`
runs along the smooth path `c i` from `p(s(i))` to `p(t(i))`, `-i` along the reversed path, and
`U i = g 1` for a parallel transport `g` of `A` along `c i` (`LieGroup.IsParallelTransport`).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.27)-(2.28).
Catalogue: qt-def-edge-holonomy-link-variable. -/
def IsLinkHolonomy (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (p : V → M)
    (c : L → ℝ → M) (U : L → G) : Prop :=
  ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (c i) ∧ c i 0 = p (Γ.source i) ∧ c i 1 = p (Γ.target i) ∧
    (∀ t, c (Γ.reverse i) t = c i (1 - t)) ∧
    ∃ g, LieGroup.IsParallelTransport I I' A (c i) g ∧ U i = g 1

end LinkGraph

/-- A fat graph (ribbon graph), recorded as a rotation system: finitely many vertices and
oriented links with their reversal and targets, at each vertex the cyclic order `next` of the
links pointing to it, in which they are met clockwise on the oriented surface, and the choice of
the plaquettes that contain a marked point, so a plaquette has one marked point or none. A
component with links has as its plaquettes the cycles of `facePerm` (`i ↦ -(next i)`), whose
marked ones are given by the set `marked` of their links. A vertex without links is a component of
its own, a point on a sphere, and has one plaquette, the complement of the point; `markedVertices`
holds the vertices of this kind whose plaquette is marked.

See more: alekseev-grosse-schomerus-i p.8
See more: alekseev-grosse-schomerus-i p.8
Convention: rotation system on link ends: `next` is the clockwise successor (inverse of the positive one), plaquettes are cycles of i ↦ -(next i) and one for each linkless vertex; connectedness is not asked, the graph of a connected surface being the case `FatGraph.IsFiniteConnected`. -/
structure FatGraph (V : Type*) (L : Type*) extends LinkGraph V L where
  /-- The clockwise successor of a link among the links with the same target. -/
  next : Equiv.Perm L
  target_next : ∀ i, target (next i) = target i
  sameCycle : ∀ i j, target i = target j → next.SameCycle i j
  finite_links : Finite L
  finite_vertices : Finite V
  /-- The links bounding a plaquette that contains a marked point. -/
  marked : Set L
  marked_face : ∀ i, reverse (next i) ∈ marked ↔ i ∈ marked
  /-- The linkless vertices whose plaquette contains a marked point. -/
  markedVertices : Set V
  target_ne_markedVertices : ∀ i, ∀ x ∈ markedVertices, target i ≠ x

namespace FatGraph
variable {V L : Type*} (Γ : FatGraph V L)

/-- The face permutation `i ↦ -(next i)` (arrive along `i`, leave along the next link).
See more: alekseev-grosse-schomerus-i, §2.3, prose.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
def facePerm : Equiv.Perm L :=
  Γ.next.trans (Function.Involutive.toPerm Γ.reverse Γ.reverse_reverse)

/-- The plaquettes of a fat graph: the cycles of the face permutation, and one plaquette for each
vertex without links.
Combinatorial encoding: the print's plaquettes are the regions into which the graph divides the
surface. Not claimed: for a finite connected graph cellularly drawn, with `next` the induced
rotation, the regions correspond bijectively to the cycles of `facePerm`, each cycle being its
region's boundary walk (Heffter–Edmonds). With
`next` clockwise the plaquette lies left of its links (not proved here; the source fixes no side).
See more: alekseev-grosse-schomerus-i, §2.3, prose.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
def Plaquette : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm) ⊕ {x : V // ∀ i, Γ.target i ≠ x}

/-- The plaquette bounded by a link, the one on its left. -/
def plaquetteOf (i : L) : Γ.Plaquette := Sum.inl (Quotient.mk _ i)

/-- The plaquettes carrying a marked point: those of the marked links (`marked` is a union of
cycles of `facePerm`, by `marked_face`) and those of the marked vertices without links.
See more: alekseev-grosse-schomerus-i, §2.3, prose.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
def markedPlaquette : Set Γ.Plaquette :=
  {p | Sum.elim (fun q => ∃ i ∈ Γ.marked, Quotient.mk _ i = q)
    (fun x => x.1 ∈ Γ.markedVertices) p}

/-- The fat graph is finite, has a vertex and is connected: any two vertices are joined by a path
of links. This is the regime of a graph drawn on a closed connected surface of genus `g`; the
one vertex without links, drawn on the sphere, belongs to it.
See more: alekseev-grosse-schomerus-i, §2.3, prose.
Catalogue: qt-def-ribbon-graph-fat-graph. -/
def IsFiniteConnected : Prop :=
  Finite L ∧ Nonempty V ∧
    ∀ x y, Relation.ReflTransGen (fun a b => ∃ i, Γ.source i = a ∧ Γ.target i = b) x y

/-- The Euler characteristic `V - E + F`: `E = |L| / 2` edges (a link and its reversal), `F` the
plaquettes, all three finite, counted by `Nat.card`.
For a finite connected fat graph it is the Euler characteristic `2 - 2g` of the closed surface
obtained by gluing a disc to each face cycle (the source's characterisation; AGS print neither).
See more: qt-def-ribbon-graph-fat-graph, characterisation (`#V - #E + #Plaquette = 2 - 2g`).
Catalogue: qt-def-ribbon-graph-fat-graph. -/
def eulerChar : ℤ :=
  (Nat.card V : ℤ) - ((Nat.card L / 2 : ℕ) : ℤ) + (Nat.card Γ.Plaquette : ℤ)

/-- The genus read off `V - E + F = 2 - 2g`, as `(2 - χ) / 2` in integer division (rounded down).
It is meant only under `IsFiniteConnected`; elsewhere it is a number without meaning (the empty
graph gives `1`, two disjoint segments give `-1`). `FatGraph.even_two_sub_eulerChar`: under
`IsFiniteConnected`, `2 - χ` is even. Not claimed: that `g` is the genus of a closed
surface in which the graph is cellularly embedded (Heffter–Edmonds).
See more: qt-def-ribbon-graph-fat-graph, characterisation (`#V - #E + #Plaquette = 2 - 2g`).
Catalogue: qt-def-ribbon-graph-fat-graph.
Convention: for a finite connected fat graph (`FatGraph.IsFiniteConnected`) this is the genus; on other graphs, outside the source's domain, it is the same formula with the half rounded down, a default without meaning. -/
def genus : ℤ := (2 - Γ.eulerChar) / 2

end FatGraph

/-- A ciliated graph: a fat graph without marked points, that is a finite graph with a cyclic
order of the links at each vertex, together with a cilium at each vertex, recorded as the set of
the links first met clockwise after the cilia, one at each vertex that meets a link.

See more: alekseev-grosse-schomerus-i p.21
See more: alekseev-grosse-schomerus-i p.21
Convention: any finite rotation system, not only that of a triangulation, with next the clockwise successor around a vertex; the surface carries no marked point; a cilium is recorded by the first link met clockwise after it, and there is nothing to record at a vertex without links. -/
structure CiliatedGraph (V : Type*) (L : Type*) extends FatGraph V L where
  marked_eq_empty : marked = ∅
  markedVertices_eq_empty : markedVertices = ∅
  /-- The first link clockwise after the cilium at each vertex. -/
  cilium : Set L
  exists_cilium : ∀ i, ∃ c ∈ cilium, target c = target i
  cilium_unique : ∀ c ∈ cilium, ∀ c' ∈ cilium, target c = target c' → c = c'

/-- The canonical bracket `{A_i^a(z₁), A_j^b(z₂)} = -(2π/k) δ^{ab} ε_{ij} δ²(z₁ - z₂)` of the 2D
gauge field, on the smeared fields `A(f) = ∫ f_a^i A_i^a dμ` (`f z i a = f_a^i(z)`, `ε₀₁ = 1`).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.25).
Catalogue: qt-def-canonical-poisson-bracket-of-the-2d-gauge-field. -/
def gaugeFieldBracket {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] (μ : Measure Z) (k : ℝ)
    (f g : Z → Fin 2 → ι → ℝ) : ℝ :=
  -(2 * Real.pi / k) * ∫ z, ∑ a, (f z 0 a * g z 1 a - f z 1 a * g z 0 a) ∂μ

/-- Auxiliary: `φ` intertwines the brackets `bU` and `bA` on a subalgebra `S` given by the caller.
The printed consistency, at the gauge-invariant functions, is `ConsistentBracketsGauge`.
See more: alekseev-grosse-schomerus-i, §2.3, prose (auxiliary; the printed notion is
`ConsistentBracketsGauge`).
Catalogue: qt-def-consistency-of-the-a-bracket-and-the-u-bracket. -/
def ConsistentBrackets {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (bA : A →ₗ[R] A →ₗ[R] A) (bU : B →ₗ[R] B →ₗ[R] B) (φ : B →ₐ[R] A)
    (S : Subalgebra R B) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, φ (bU f g) = bA (φ f) (φ g)

/-- The gauge-invariant functions of the link variables: the polynomials in the matrix elements
`X (i, a, b)` fixed by every gauge transformation `U(i) ↦ h(s(i))⁻¹ U(i) h(t(i))`, `h : V → G`,
acting through the representation `ρ` (so the values of `h` lie in `ρ(G)`).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.29).
Catalogue: qt-def-consistency-of-the-a-bracket-and-the-u-bracket. -/
def LinkGraph.gaugeInvariants {V L G R n : Type*} [Group G] [CommRing R] [Fintype n]
    [DecidableEq n] (Γ : LinkGraph V L) (ρ : G →* Matrix n n R) :
    Subalgebra R (MvPolynomial (L × n × n) R) :=
  ⨅ h : V → G, AlgHom.equalizer
    (aeval fun p : L × n × n => (((ρ (h (Γ.source p.1))⁻¹).map C * linkMatrix R p.1 *
      (ρ (h (Γ.target p.1))).map C : Matrix n n (MvPolynomial (L × n × n) R)) p.2.1 p.2.2))
    (AlgHom.id R _)

/-- The two brackets are consistent: the map `φ` (link functions to functionals of the gauge
field) intertwines the `U`-bracket `bU` and the `A`-bracket `bA` on the gauge-invariant functions
of the link variables of `Γ` (gauge group `G` in the representation `ρ`).
The functions of the link variables are the polynomials in the matrix elements `X (i, a, b)`
(ours; the page does not fix the class of functions).
Not claimed: that `φ` is the pullback along `U(i) = P exp ∫ A`, nor that `bA`, `bU` are Poisson
brackets: both are parameters here.
See more: alekseev-grosse-schomerus-i, §2.3, prose.
Catalogue: qt-def-consistency-of-the-a-bracket-and-the-u-bracket. -/
def ConsistentBracketsGauge {V L G R A n : Type*} [Group G] [CommRing R] [Fintype n]
    [DecidableEq n] [CommRing A] [Algebra R A] (Γ : LinkGraph V L) (ρ : G →* Matrix n n R)
    (bA : A →ₗ[R] A →ₗ[R] A)
    (bU : MvPolynomial (L × n × n) R →ₗ[R] MvPolynomial (L × n × n) R →ₗ[R]
      MvPolynomial (L × n × n) R)
    (φ : MvPolynomial (L × n × n) R →ₐ[R] A) : Prop :=
  ConsistentBrackets bA bU φ (Γ.gaugeInvariants ρ)

namespace MvPolynomial
/-- The biderivation `{f, g} = Σ_{v,w} ∂_v f ∂_w g P(v, w)` with values `P` on the variables.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.30)-(2.31).
Catalogue: qt-def-r-matrix-poisson-bracket-sklyanin-bracket. -/
def bracketOfGenerators {σ R : Type*} [CommRing R] [Fintype σ] (P : σ → σ → MvPolynomial σ R)
    (f g : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ v, ∑ w, pderiv v f * pderiv w g * P v w

/-- The r-matrix bracket (Sklyanin bracket) of polynomials in the matrix elements `X (a, b)` of `U`:
the biderivation with `{U₁, U₂} = U₁ U₂ r - r U₁ U₂`, where `U₁ = U ⊗ 1` and `U₂ = 1 ⊗ U`. It is a
Poisson bracket if `r` solves the classical Yang–Baxter equation and its symmetric part is a
combination of the identity and the flip. On the functions of an affine group the same bracket is
`HopfAlgebra.sklyaninBracket`. The source's (2.30) has the first term alone, which is a Poisson
bracket for a skew solution `r`, but not for the standard r-matrix.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.30)-(2.31).
Catalogue: qt-def-r-matrix-poisson-bracket-sklyanin-bracket. -/
def rMatrixBracket {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (r : Matrix (n × n) (n × n) R) (f g : MvPolynomial (n × n) R) : MvPolynomial (n × n) R :=
  let U : Matrix n n (MvPolynomial (n × n) R) := Matrix.of fun a b => X (a, b)
  let P : Matrix (n × n) (n × n) (MvPolynomial (n × n) R) :=
    (U ⊗ₖ 1) * (1 ⊗ₖ U) * r.map C - r.map C * (U ⊗ₖ 1) * (1 ⊗ₖ U)
  bracketOfGenerators (fun v w => P (v.1, w.1) (v.2, w.2)) f g

end MvPolynomial

/-- Auxiliary: the formula `Σ_i h_i ⊗ h_i + 2 Σ_α e α ⊗ f α` on families given by the caller. It
is the standard r-matrix `r = Σ_i h_i ⊗ h_i + 2 Σ_{α > 0} t_α ⊗ t_{-α}` on Cartan–Weyl data
(`CartanWeylData.rMatrix`): `h_i` orthonormal Cartan elements, `e α = t_α`, `f α = t_{-α}` for
positive roots `α`, `⟨t_α, t_{-α}⟩ = 1` for the same invariant form. Orthonormal `h_i`
and `⟨t_α, t_{-α}⟩ = 1` are the library's reading, not the print's (the symmetric part
`(r + r')/2` is then the Casimir element of the form). On arbitrary families the formula need not
solve (2.32) (not proved here).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.33)-(2.34) (auxiliary; the printed notion is
`CartanWeylData.rMatrix`).
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
def LieAlgebra.standardRMatrix (R : Type*) {L ι Φ : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Fintype ι] [Fintype Φ] (h : ι → L) (e f : Φ → L) : L ⊗[R] L :=
  ∑ i, h i ⊗ₜ h i + (2 : R) • ∑ α, e α ⊗ₜ f α

/-- Auxiliary: the formula `Σ_i h_i ⊗ h_i + 2 Σ_α f α ⊗ e α` on families given by the caller. It
is the second standard r-matrix `r' = Σ_i h_i ⊗ h_i + 2 Σ_{α > 0} t_{-α} ⊗ t_α` on Cartan–Weyl
data (`CartanWeylData.rMatrix'`).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.33)-(2.34) (auxiliary; the printed notion is
`CartanWeylData.rMatrix'`).
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
def LieAlgebra.standardRMatrix' (R : Type*) {L ι Φ : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Fintype ι] [Fintype Φ] (h : ι → L) (e f : Φ → L) : L ⊗[R] L :=
  ∑ i, h i ⊗ₜ h i + (2 : R) • ∑ α, f α ⊗ₜ e α

namespace LieAlgebra
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- Cartan–Weyl data of a Killing Lie algebra `L` with splitting Cartan subalgebra `H` and a base
`b` of its roots (the positive roots are those with `b.IsPos`): an invariant form `B`, Cartan
elements `h i` orthonormal for `B` and spanning `H`, and for each positive root `α` vectors
`e α = t_α` in the root space of `α` and `f α = t_{-α}` in that of `-α` with `B (e α) (f α) = 1`.
The normalisation (orthonormal `h i`, `⟨t_α, t_{-α}⟩ = 1`) is chosen so that `sl₂` with the trace
form gives Korinman's `r⁺ = ½ H ⊗ H + 2 E ⊗ F` (survey, p. 24); that is not proved here. The
r-matrix is fixed only up to the scale of `B`.
AGS print ⸤simple⸥; Killing is wider: there `B` has one scale per simple ideal.
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.33)-(2.34).
See more: korinman-stated-skein-survey, p. 24.
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
structure CartanWeylData (b : (IsKilling.rootSystem H).Base) (ι : Type*) where
  /-- The invariant form. -/
  B : LinearMap.BilinForm K L
  invariant : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆
  /-- The Cartan elements `h_i`. -/
  h : ι → L
  h_mem : ∀ i, h i ∈ H
  h_self : ∀ i, B (h i) (h i) = 1
  h_ne : ∀ i j, i ≠ j → B (h i) (h j) = 0
  h_span : Submodule.span K (Set.range h) = H.toSubmodule
  /-- The root vector `t_α` of the positive root `α`. -/
  e : {α : H.root // b.IsPos α} → L
  /-- The root vector `t_{-α}` of the positive root `α`. -/
  f : {α : H.root // b.IsPos α} → L
  e_mem : ∀ α, e α ∈ rootSpace H (α.1.1 : H → K)
  f_mem : ∀ α, f α ∈ rootSpace H (-(α.1.1 : H → K))
  pairing : ∀ α, B (e α) (f α) = 1

variable {H} {b : (IsKilling.rootSystem H).Base} {ι : Type*} [Fintype ι]

/-- The standard r-matrix `r = Σ_i h_i ⊗ h_i + 2 Σ_{α > 0} t_α ⊗ t_{-α}` of Cartan–Weyl data.
Not claimed: that it solves the classical Yang–Baxter equation (2.32).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.33)-(2.34).
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
def CartanWeylData.rMatrix (d : CartanWeylData H b ι) : L ⊗[K] L :=
  letI : Fintype {α : H.root // b.IsPos α} := Fintype.ofFinite _
  standardRMatrix K d.h d.e d.f

/-- The second standard r-matrix `r' = Σ_i h_i ⊗ h_i + 2 Σ_{α > 0} t_{-α} ⊗ t_α` of Cartan–Weyl
data. Not claimed: that it solves (2.32).
See more: alekseev-grosse-schomerus-i, §2.3, eq. (2.33)-(2.34).
Catalogue: qt-con-standard-drinfeld-classical-r-matrix. -/
def CartanWeylData.rMatrix' (d : CartanWeylData H b ι) : L ⊗[K] L :=
  letI : Fintype {α : H.root // b.IsPos α} := Fintype.ofFinite _
  standardRMatrix' K d.h d.e d.f

end LieAlgebra

namespace CiliatedGraph
variable {V L : Type*} (Γ : CiliatedGraph V L) {R n : Type*} [CommRing R] [Fintype n]
  [DecidableEq n]

/-- The linear order at a vertex: `i ≤ j` when `(c_x, i, j)` is clockwise, that is `i` and `j` are
reached from the link `c` after the cilium by `m ≤ n` steps of `next`, with no full turn.

See more: alekseev-grosse-schomerus-i p.21
See more: alekseev-grosse-schomerus-i p.21
Convention: next is the clockwise successor around a vertex, so i ≤ j when, going clockwise from the cilium, i is met no later than j; links with different targets are not comparable. -/
def linkLE (i j : L) : Prop :=
  ∃ c ∈ Γ.cilium, ∃ m n : ℕ, m ≤ n ∧ (Γ.next ^ m) c = i ∧ (Γ.next ^ n) c = j ∧
    ∀ k ≤ n, 0 < k → (Γ.next ^ k) c ≠ c

open Classical in
/-- `{U(i)₁, U(j)₂}` (`κ = 2π/k`): one term per shared end, by rules (1)-(3) for links at a
common vertex (`κ U₁U₂ r` if the first is elder, else `-κ U₁U₂ r'`), by (2.43) for links leaving it.
See more: alekseev-grosse-schomerus-i, §2, unnumbered (eqs. 2.39-2.42).
Catalogue: qt-def-poisson-algebra-of-graph-connections. -/
def linkBracket (κ : R) (r : Matrix (n × n) (n × n) R) (i j : L) :
    Matrix (n × n) (n × n) (MvPolynomial (L × n × n) R) :=
  let U₁ := fun a => linkMatrix (n := n) R a ⊗ₖ 1
  let U₂ := fun a => 1 ⊗ₖ linkMatrix (n := n) R a
  let ρ := fun p : Prop =>
    if p then (κ • r).map C else -(κ • r.submatrix Prod.swap Prod.swap).map C
  let δ := fun (x y : V) (M : Matrix (n × n) (n × n) (MvPolynomial (L × n × n) R)) =>
    if x = y then M else 0
  let t := Γ.target; let s := Γ.toLinkGraph.source; let o := Γ.reverse
  δ (t i) (t j) (U₁ i * U₂ j * ρ (Γ.linkLE i j ∧ i ≠ j)) -
    δ (t i) (s j) (U₁ i * ρ (Γ.linkLE i (o j) ∧ i ≠ o j) * U₂ j) -
    δ (s i) (t j) (U₂ j * ρ (Γ.linkLE (o i) j) * U₁ i) +
    δ (s i) (s j) (ρ (Γ.linkLE (o i) (o j)) * U₁ i * U₂ j)

/-- The bracket of graph connections on generators: the biderivation of the free polynomial
algebra in the link matrix elements `X (i, a, b)` with the values `linkBracket` on the variables.
It is not a Poisson bracket on this free algebra (in general not even antisymmetric); it induces
the Poisson algebra of graph connections on a quotient of this algebra, by relations given in the
source and by the defining ideal of `ρ(G)` in each link's `Mat_n`.
See more: alekseev-grosse-schomerus-i, §2, unnumbered (eqs. 2.39-2.42).
Catalogue: qt-def-poisson-algebra-of-graph-connections. -/
def graphConnectionBracket [Fintype L] (κ : R) (r : Matrix (n × n) (n × n) R)
    (f g : MvPolynomial (L × n × n) R) : MvPolynomial (L × n × n) R :=
  bracketOfGenerators (fun v w => Γ.linkBracket κ r v.1 w.1 (v.2.1, w.2.1) (v.2.2, w.2.2)) f g

end CiliatedGraph
