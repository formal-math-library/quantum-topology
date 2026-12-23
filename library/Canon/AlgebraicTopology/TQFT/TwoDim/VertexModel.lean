import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.TensorPower.Basic

open Finset
open scoped TensorProduct

noncomputable section

namespace VertexModel

/-- The local weights of the vertex model: `n` colours `J = {1, …, n}` (here `Fin n`) and
positive numbers `N_1, …, N_n`, not necessarily distinct.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, prose preceding eq. (37).
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
structure Weights (n : ℕ) where
  /-- The number `N_i` attached to the colour `i`. -/
  N : Fin n → ℝ
  pos : ∀ i, 0 < N i

end VertexModel

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite)

/-- The vertex set `V(S)` of a finite complex: the points of its faces.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, prose preceding eq. (37).
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
def vertexFinset : Finset ι := hK.toFinset.biUnion id

/-- The set `T(S)` of triangles of a finite complex: its faces with three vertices.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, prose preceding eq. (37).
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
def triangleFinset : Finset (Finset ι) := hK.toFinset.filter (·.card = 3)

/-- The boundary edges of a finite complex: edges contained in exactly one triangle.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, eq. (39).
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
def boundaryEdgeFinset : Finset (Finset ι) :=
  hK.toFinset.filter fun e => e.card = 2 ∧ ((K.triangleFinset hK).filter (e ⊆ ·)).card = 1

/-- The boundary vertices `∂S` of a finite complex: the vertices of its boundary edges.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, eq. (39).
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
def boundaryVertexFinset : Finset ι := (K.boundaryEdgeFinset hK).biUnion id

/-- The number `b` of boundary components: the connected components of the graph on the boundary
vertices whose edges are the boundary edges (the boundary circles of a triangulated surface).
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
pp. 9–10, eq. (40).
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
def boundaryComponentCount : ℕ :=
  Nat.card (SimpleGraph.fromRel fun v w : K.boundaryVertexFinset hK =>
    ({(v : ι), (w : ι)} : Finset ι) ∈ K.boundaryEdgeFinset hK).ConnectedComponent

/-- A colouring of a triangulated surface with `n` colours: a map `φ : V(S) → J = Fin n`; `φ v` is
the colour of `v`, and the vertex `v` has weight `N_{φ v}`.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, prose preceding eq. (37).
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
abbrev Coloring (n : ℕ) : Type _ := K.vertexFinset hK → Fin n

/-- The weight `w_Δ` of a triangle `Δ` under a colouring `φ`: `N_i^{-1/2}` if every corner of `Δ`
has colour `i`, and `0` if two corners have different colours.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, prose preceding eq. (37).
Catalogue: qt-def-colouring-of-a-triangulated-surface-and-vertex-triangle-weig. -/
def triangleWeight {n : ℕ} (w : VertexModel.Weights n) (φ : K.Coloring hK n) (Δ : Finset ι) :
    ℝ :=
  ∑ i, if ∀ v : K.vertexFinset hK, (v : ι) ∈ Δ → φ v = i then (Real.sqrt (w.N i))⁻¹ else 0

/-- The Boltzmann weight of a colouring: `∏_{v ∈ V(S)} N_{φ v} · ∏_{Δ ∈ T(S)} w_Δ`.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, eq. (37).
Catalogue: qt-def-partition-function-of-the-vertex-model-on-a-closed-triangula. -/
def coloringWeight {n : ℕ} (w : VertexModel.Weights n) (φ : K.Coloring hK n) : ℝ :=
  (∏ v, w.N (φ v)) * ∏ Δ ∈ K.triangleFinset hK, K.triangleWeight hK w φ Δ

/-- The vertex-model partition function of a closed complex:
`Z(S) = ∑_φ ∏_{v ∈ V(S)} N_{φ v} ∏_{Δ ∈ T(S)} w_Δ`, over all colourings `φ : V(S) → J`.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, eq. (37).
Catalogue: qt-def-partition-function-of-the-vertex-model-on-a-closed-triangula. -/
def vertexModelPartitionFunction {n : ℕ} (w : VertexModel.Weights n) : ℝ :=
  ∑ φ : K.Coloring hK n, K.coloringWeight hK w φ

/-- The boundary-coloured sum `ζ_i(S) = N_i^{-|∂S|/2} ∑_{φ|∂S = i} ∏_v N_{φ v} ∏_Δ w_Δ`, over the
colourings equal to `i` on every boundary vertex; `|∂S|` is the number of boundary vertices.

The source defines `ζ_i(S)` only for a connected surface (p. 9, eq. (39)).
This declaration is the same sum on every finite complex and asks no connectedness. On a complex
that is not connected it puts the one colour `i` on the boundary vertices of every component; the
colourings, the vertex and triangle weights and `|∂S|` all split over the components, so the sum
is the product of the `ζ_i` of the components with boundary and of the closed values (37) of the
components without boundary. That value is not printed in the source and is not `N_i^{χ(S)}` in
general.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
p. 9, eq. (39).
Catalogue: qt-def-zeta-i-s-the-vertex-model-sum-with-boundary-colour-i. -/
def vertexModelZeta {n : ℕ} (w : VertexModel.Weights n) (i : Fin n) : ℝ :=
  (Real.sqrt (w.N i))⁻¹ ^ (K.boundaryVertexFinset hK).card *
    ∑ φ ∈ univ.filter fun φ : K.Coloring hK n =>
      ∀ v : K.vertexFinset hK, (v : ι) ∈ K.boundaryVertexFinset hK → φ v = i,
      K.coloringWeight hK w φ

/-- The vertex-model partition function with boundary, a vector of `H^{⊗b}` for the Hilbert space
`H = ℂⁿ` (`EuclideanSpace ℂ (Fin n)`, orthonormal basis `x_i = EuclideanSpace.basisFun`, real
so `x_i* = x_i`): `Z(S) = ∑_i ζ_i(S) x_i^{⊗b}`. With no boundary (`b = 0`) it is the closed
partition function `Z(S)` times the empty tensor `1 ∈ H^{⊗0}`.

The complex is connected. The source prints (39) and (40) only for a connected surface (p. 9 and
pp. 9–10). The argument `_hconn` asks it of the complex: the graph on `V(S)` whose
edges are the two-point faces is connected (so `V(S)` is nonempty). The body does not use it. The
state of a surface that is not connected is not printed and is not declared here: the formula
(40) there would put one colour on all boundary circles of all components, which is not the
tensor product of the components' states.
See more: Durhuus–Jonsson, Classification and construction of unitary TFTs in two dimensions, §4,
pp. 9–10, eq. (40).
Catalogue: qt-def-vertex-model-hilbert-space-and-partition-function-with-bound. -/
def vertexModelBoundaryState {n : ℕ} (w : VertexModel.Weights n)
    (_hconn : (SimpleGraph.fromRel fun u v : K.vertexFinset hK =>
      ({(u : ι), (v : ι)} : Finset ι) ∈ K.faces).Connected) :
    ⨂[ℂ]^(K.boundaryComponentCount hK) (EuclideanSpace ℂ (Fin n)) :=
  if h : K.boundaryComponentCount hK = 0 then
    (K.vertexModelPartitionFunction hK w : ℂ) • ⨂ₜ[ℂ] k, (Fin.cast h k).elim0
  else ∑ i, (K.vertexModelZeta hK w i : ℂ) • ⨂ₜ[ℂ] _, EuclideanSpace.basisFun (Fin n) ℂ i

end PreAbstractSimplicialComplex
