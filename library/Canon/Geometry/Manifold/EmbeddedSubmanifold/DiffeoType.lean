import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

section DiffeoType

variable (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] (N : Type*) [TopologicalSpace N] [ChartedSpace H N]

/-- `ψ_d^M(N)`: the embedded submanifolds `W ∈ ψ_d(N)` diffeomorphic to the fixed `d`-manifold
`M` (no diffeomorphism is specified), i.e. the images `W = e(M)` of smooth embeddings `e : M → N`.
`M` need not be compact here: for `N = D^p` every `W ∈ ψ_d(D^p)` is closed, so compact. With the
subspace topology of `ψ_d(N)`.
See more: Schommer-Pries, Invertible topological field theories, Appendix B, p. 68, prose
(unnumbered).
Catalogue: qt-def-psi-d-m-d-p-embedded-manifolds-diffeomorphic-to-a-fixed-m. -/
def diffeoTypeSubmanifolds : Set (embeddedSubmanifolds I N d) :=
  {W | ∃ e : M → N, IsSmoothEmbedding (𝓡 d) I ∞ e ∧ range e = (W : Set N)}

end DiffeoType

section Embeddings

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) (M : Type*) [TopologicalSpace M] [ChartedSpace G M]
  (N : Type*) [TopologicalSpace N] [ChartedSpace H N]

/-- `Emb(M, N)`: a smooth embedding `e : M → N` whose image is disjoint from the boundary `∂N`.
A structure, not a `Set (M → N)`: a subtype of `M → N` would also carry the restricted product
topology (pointwise convergence), and the only topology on `Emb(M, N)` is the plot topology below.
See more: Schommer-Pries, Invertible topological field theories, Definition B.2.
Catalogue: qt-def-space-of-embeddings-2. -/
structure InteriorEmbedding where
  /-- The underlying map `e : M → N`. -/
  toFun : M → N
  /-- `e` is a `C^∞` smooth embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding J I ∞ toFun
  /-- The image of `e` misses the boundary `∂N`. -/
  disjoint_boundary : Disjoint (range toFun) (I.boundary N)

/-- A plot `p : U → Emb(M, N)`: the map `φ : U × M → U × N`, `φ (u, m) = (u, p u m)`, over `U`,
is a smooth embedding.
See more: Schommer-Pries, Invertible topological field theories, Definition B.2.
Catalogue: qt-def-space-of-embeddings-2. -/
def IsEmbeddingPlot {k : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] (p : U → InteriorEmbedding I J M N) : Prop :=
  IsSmoothEmbedding ((𝓡 k).prod J) ((𝓡 k).prod I) ∞ fun q : U × M => (q.1, (p q.1).toFun q.2)

/-- A plot of `Emb(M, N)` out of a boundaryless smooth manifold `U` modelled on some `ℝ^k`.
See more: Schommer-Pries, Invertible topological field theories, Definition B.2.
Catalogue: qt-def-space-of-embeddings-2. -/
structure EmbeddingPlot where
  /-- The dimension `k` of the parameter manifold. -/
  dim : ℕ
  /-- The parameter manifold `U`. -/
  Dom : Type
  /-- The topology of `U`. -/
  [top : TopologicalSpace Dom]
  /-- The atlas of `U`, modelled on `ℝ^k`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Dom]
  /-- `U` is a boundaryless `C^∞` manifold. -/
  [manifold : IsManifold (𝓡 dim) ∞ Dom]
  /-- The underlying map `p : U → Emb(M, N)`. -/
  toFun : Dom → InteriorEmbedding I J M N
  /-- `(u, m) ↦ (u, p u m)` is a smooth embedding `U × M → U × N`. -/
  isPlot : IsEmbeddingPlot I J M N (k := dim) toFun

attribute [instance] EmbeddingPlot.top EmbeddingPlot.charted EmbeddingPlot.manifold

/-- The plot topology on `Emb(M, N)`: the finest topology making every plot continuous.
See more: Schommer-Pries, Invertible topological field theories, Definition B.2.
Catalogue: qt-def-space-of-embeddings-2. -/
instance instTopologicalSpaceInteriorEmbedding : TopologicalSpace (InteriorEmbedding I J M N) :=
  TopologicalSpace.plotTopology fun p : EmbeddingPlot I J M N => p.toFun

end Embeddings

end Manifold
