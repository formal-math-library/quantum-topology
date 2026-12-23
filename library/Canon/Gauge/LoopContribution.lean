/-
The perturbative Chern-Simons graph integrals around an acyclic flat connection.
-/
import Canon.Gauge.AdjointForm
import Canon.Jacobi.Connected
import Canon.Jacobi.ConfigurationSeries
import Canon.Manifold.ConfigurationExtension
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Graph integrals of perturbative Chern–Simons theory

Let `Θ` be an acyclic flat connection on a bundle `P` over a three-manifold `M`, and let `L` be
the propagator kernel of `Θ`, a two-form on pairs of distinct points of `M` with values in
`ad P ⊠ ad P` and `B` an invariant inner product on the Lie algebra.  For a trivalent graph `Γ`
the form `ω_Γ` on configurations puts `L` on every edge and contracts the three factors at every
vertex with `(x, y, z) ↦ B x [y, z]`.  In an orthonormal basis `b`, over a colouring of the
half-edges by basis vectors, this is the sum of the products of the structure constants times
the wedge products of the components of `L`.

The contribution of order `l` is `Σ_Γ Z_Γ / |Aut Γ|` over the connected graphs with `2l` vertices,
which is the sum over the graphs with named vertices and slots divided by their number of namings.
Here `Z_Γ` is the integral of `ω_Γ` with the sign of Axelrod–Singer, which is `(-1)^l` in the
orientation of the configurations by the vertex orientations and the edges.  An edge may join a
vertex to itself.  There `L` is singular, but its singular part is symmetric in the indices of the
Lie algebra and does not contribute, so the edge carries the smooth part of `L` on the diagonal.

## Main definitions

* `Gauge.graphForm`: the form `ω_Γ`.
* `Gauge.IsGraphIntegral`: the integral of `ω_Γ`.
* `Gauge.HasDiagonalValue`: at pairs of equal points the kernel is its smooth part.
* `Gauge.IsLoopContribution`: the number `I_l`.
-/

open Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {P : PrincipalBundle G M}

/-- The two-form on pairs of points that is the component along `ξ ⊗ ζ` of `L`, read at the
points `q x` of the fibres. -/
def kernelComponent
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) (ξ ζ : E) :
    (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ :=
  fun z => ((ContinuousLinearMap.apply ℝ ℝ ζ).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)).compContinuousAlternatingMap (L (q z.1) (q z.2))

/-- The structure constant `B b_i [b_j, b_k]` of the Lie algebra of `G`. -/
def structureConstant (B : LinearMap.BilinForm ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (i j k : Fin (finrank ℝ E)) : ℝ :=
  let y : GroupLieAlgebra I G := b j
  let z : GroupLieAlgebra I G := b k
  let a : GroupLieAlgebra I G := ⁅y, z⁆
  B (b i) a

/-- The value at the configuration `x` on the vectors `w` of the form `ω_Γ` of the trivalent graph
`D` for the kernel `L`: one copy of `L` for each edge, pulled back from the pair of points at its
ends, contracted at each vertex, in the cyclic order of its slots, by `(x, y, z) ↦ B x [y, z]`.
It is written out in the basis `b` of the Lie algebra, at the points `q` of the fibres: the sum
over the colourings of the half-edges by `b` of the products of the structure constants
`B b_i [b_j, b_k]` times the wedge products of the components of `L`.

See more: ohtsuki-problems-invariants p.104
Convention: the integrand of Z_Γ, contracted in a basis b and read at points q of the fibres; b is meant orthonormal for B and L equivariant, when neither choice matters, but any bilinear B, basis, choice of points and trivalent graph, loops included, is admitted. -/
def graphForm [LieGroup I ∞ G] {m : ℕ} (D : Jacobi.Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E),
    (∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1)) (c (v, 2))) *
      D.edgeWedge (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x w

variable [LieGroup I ∞ G]

/-- The number `r` is the integral over the configurations of distinct points of the form `ω_Γ` of
the graph `D`, in the orientation by the vertex orientations and the edges; the form does not depend
on the orthonormal basis or, for an equivariant `L`, on the points chosen in the fibres, and every
such choice must give `r`. -/
def IsGraphIntegral [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) {m : ℕ}
    (D : Jacobi.Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (r : ℝ) : Prop :=
  (∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧
  ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
    ∀ q : M → P.E, (∀ x, P.proj (q x) = x) →
      Jacobi.Diagram.IsIntegralOverConfigurations o
        (fun x u => graphForm I D B b L q x fun a t => Jacobi.Diagram.slotVector t u a) r

/-- The number `r` is the sum `Σ_Γ Z_Γ / |Aut Γ|` for the kernel `L` over the connected trivalent
graphs with `2l` vertices, written as the sum over these graphs with named vertices and slots
divided by the number `(2l)! 6^(2l)` of namings.  Here `Z_Γ` is `(-1)^l` times the integral of `ω_Γ`
in the orientation by the vertex orientations and the edges: this is its sign in Axelrod–Singer,
where the configurations are oriented as a product and the indices are contracted at one vertex
after another. -/
def IsKernelLoopSum [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (l : ℕ) (r : ℝ) : Prop :=
  ∃ J : Jacobi.Diagram (Fin (2 * l)) Empty → ℝ,
    (∀ D : Jacobi.Diagram (Fin (2 * l)) Empty, D.Connected → IsGraphIntegral I o D B L (J D)) ∧
    r = (-1) ^ l / Jacobi.Diagram.namingCount l *
      ∑ᶠ D ∈ {D : Jacobi.Diagram (Fin (2 * l)) Empty | D.Connected}, J D

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The kernel `L` carries at every pair of equal points the value of its **smooth part on the
diagonal**: on vectors tangent to the diagonal `L (x, x)` is the limit, as `y` tends to `x`, of the
part of `L (x, y)` that is antisymmetric in the indices of the Lie algebra.  The singular part of a
propagator is symmetric in the indices and makes no contribution, so on an edge from a vertex of a
graph to itself `L` is its smooth part.

See more: axelrod-singer-chern-simons-perturbation p.10
See more: axelrod-singer-chern-simons-perturbation p.8
Convention: the smooth part `ρ` of the source counts only in `ρ_ab j^a ∧ j^b`, so its part antisymmetric in `a` and `b` is the value; limits are taken in parallel sections of `Θ`, vectors at `x` and `y` being compared in the chart at `x`; a condition on any kernel `L`, in the source on the propagator. -/
def HasDiagonalValue {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
    ∀ (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      Tendsto (fun y =>
          let u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
            ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)]
          (L (s x) (s y) u ξ ζ - L (s x) (s y) u ζ ξ) / 2)
        (𝓝[≠] x) (𝓝 (L (s x) (s x) ![(v, v), (w, w)] ξ ζ))

/-- The number `r` is the **contribution of order `l`** `I_l = Σ_Γ Z_Γ (M, A) / |Aut Γ|` of
perturbative Chern–Simons theory around the flat connection `Θ` for the metric `g`: the form `B` is
an inner product on the Lie algebra invariant under the adjoint action, `Θ` is
acyclic, the propagator exists, and every propagator `L`, the Schwartz kernel of `d* Δ⁻¹` of
`Θ` inverse to the quadratic part of the Chern–Simons functional at `Θ`, gives this number, with
`Z_Γ` the integral over the configurations of distinct points of the wedge product of a copy of the
two-form `L` for each edge, contracted at each vertex with `(x, y, z) ↦ B x [y, z]`; the sum runs
over the isomorphism classes of connected trivalent graphs with `2l` vertices, Euler characteristic
`-l`.  As in Axelrod–Singer an edge from a vertex to itself carries the value on the diagonal of the
smooth part of `L`.  The source is silent on such edges and others treat them differently:
Cattaneo–Mnev–Reshetikhin leave them out when the Euler characteristic of `M` is zero.

The signs are those of Axelrod–Singer, and `I_l` is their amplitude of the connected graphs with
`l + 1` loops: `Z_Γ` is `(-1)^l` times the integral in the orientation of the space of
configurations by the vertex orientations and the edges.

See more: ohtsuki-problems-invariants p.104
Convention: Z_Γ has its sign in Axelrod–Singer, (-1)ˡ times the integral over configurations oriented by vertex orientations and edges; self-loops, for which we read no convention on p.104, carry the smooth part of L; no prefactor cˡk⁻ˡ/((2l)!(3l)!) in I_l; acyclic case only, since the claim as we formalise it fails otherwise; integrals converge absolutely. -/
def IsLoopContribution [T2Space M] [CompactSpace M]
    {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ E) (l : ℕ) (r : ℝ) : Prop :=
  (B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) ∧ IsAcyclic Θ ∧
    (∃ L, IsPropagatorKernel Θ g o B L ∧ HasDiagonalValue Θ L) ∧
      ∀ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
          (E →L[ℝ] E →L[ℝ] ℝ),
        IsPropagatorKernel Θ g o B L → HasDiagonalValue Θ L → IsKernelLoopSum I o B L l r

end Gauge

end
