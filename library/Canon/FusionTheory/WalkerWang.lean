/-
The Walker–Wang Hamiltonian of a braided fusion theory.
-/
import Canon.CombinatorialMap.PlaquetteSystem
import Canon.FusionTheory.Braiding
import Canon.FusionTheory.LevinWen.HilbertSpace
import Mathlib.Data.Complex.BigOperators

/-!
# The Walker–Wang model

The Walker–Wang model of a unitary premodular category, here a fusion theory `T` with a braiding
`B`, lives on the framed trivalent one-skeleton of a cellulated three-manifold. Its space and its
vertex projections are those of the Levin–Wen model on the ribbon graph `Γ`. For a plaquette
with loop `γ` on the boundary of the thickened graph, `B_p^s` lays a string with label `s` along
`γ` and fuses it into the edges.

The string is laid by moving its open end along `γ`, the part already laid being pushed into the
graph. The moving end hangs from a junction on one leg of the current vertex, on one side of it.
A junction on an edge with labels `U` before it and `D` after it, along the branching, is a basis
vector of `T.V s D U` when the end points to the left and of `T.V D s U` when it points to the
right. Three kinds of step occur.

* The end slides round the corner from a leg to the next one counterclockwise
  (`FusionTheory.slideMatrix`): one F-move. At a fusion vertex, whose state stands for the
  adjoint of a splitting, the matrix carries a ratio of square roots of quantum dimensions.
* The end swings over or under a leg (`FusionTheory.crossMatrix`): one exchange, with a factor
  `θ_s` or its conjugate where the end swings round the upstream segment of the edge.
* The end passes the middle of an edge: nothing changes.

When the end is back at its start it is joined to the junction that it left there, so a matrix
entry of `B_p^s` is a partial trace of the product of the steps.

## Main definitions

* `FusionTheory.walkerWangPlaquette`: `B_p = D⁻² ∑_s d_s B_p^s`.
* `FusionTheory.walkerWangHamiltonian`: `H = -∑_v A_v - ∑_p B_p`, with `A_v` the projection
  `FusionTheory.vertexProj`.
-/

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The change of a vertex state and a junction when the end of a string with label `s` slides
round the corner from the dart `d` to the next dart counterclockwise. The six cases are the three
corners of a splitting and of a fusion vertex; the entry is at (new state, old state). -/
noncomputable def slideMatrix (s : M) (d : D) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  if Γ.IsRoot b.1 d then
    if b.1 (Γ.edge d) = d then
      ∑ a₁ : M, ∑ b₀ : M, ∑ c₀ : M, ∑ l : (Σ a₀, T.V s a₁ a₀ × T.V a₀ b₀ c₀),
        ∑ r : (Σ c, T.V s c c₀ × T.V a₁ b₀ c),
          Matrix.single (⟨a₁, b₀, r.1, r.2.2⟩, ⟨s, a₁, l.1, l.2.1⟩)
            (⟨l.1, b₀, c₀, l.2.2⟩, ⟨s, r.1, c₀, r.2.1⟩)
            ((Real.sqrt (T.qdim a₁ * T.qdim c₀ / (T.qdim l.1 * T.qdim r.1)) : ℝ) *
              star (T.F s a₁ b₀ c₀ l r))
    else
      ∑ a₀ : M, ∑ b₀ : M, ∑ c₀ : M, ∑ l : (Σ c₁, T.V a₀ b₀ c₁ × T.V c₁ s c₀),
        ∑ r : (Σ b₁, T.V a₀ b₁ c₀ × T.V b₀ s b₁),
          Matrix.single (⟨a₀, r.1, c₀, r.2.1⟩, ⟨b₀, s, r.1, r.2.2⟩)
            (⟨a₀, b₀, l.1, l.2.1⟩, ⟨l.1, s, c₀, l.2.2⟩) (T.F a₀ b₀ s c₀ l r)
  else if Γ.IsRoot b.1 (Γ.rot d) then
    if b.1 (Γ.edge d) = d then
      ∑ a₀ : M, ∑ b₀ : M, ∑ c₀ : M, ∑ l : (Σ a₁, T.V s a₀ a₁ × T.V a₁ b₀ c₀),
        ∑ r : (Σ c₁, T.V s c₁ c₀ × T.V a₀ b₀ c₁),
          Matrix.single (⟨a₀, b₀, r.1, r.2.2⟩, ⟨s, r.1, c₀, r.2.1⟩)
            (⟨l.1, b₀, c₀, l.2.2⟩, ⟨s, a₀, l.1, l.2.1⟩) (T.F s a₀ b₀ c₀ l r)
    else
      ∑ a₀ : M, ∑ b₀ : M, ∑ c₁ : M, ∑ l : (Σ c₀, T.V a₀ b₀ c₀ × T.V c₀ s c₁),
        ∑ r : (Σ b₁, T.V a₀ b₁ c₁ × T.V b₀ s b₁),
          Matrix.single (⟨a₀, r.1, c₁, r.2.1⟩, ⟨l.1, s, c₁, l.2.2⟩)
            (⟨a₀, b₀, l.1, l.2.1⟩, ⟨b₀, s, r.1, r.2.2⟩)
            ((Real.sqrt (T.qdim b₀ * T.qdim c₁ / (T.qdim r.1 * T.qdim l.1)) : ℝ) *
              star (T.F a₀ b₀ s c₁ l r))
  else if b.1 (Γ.edge d) = d then
    ∑ a₀ : M, ∑ b₀ : M, ∑ c : M, ∑ l : (Σ a₁, T.V a₀ s a₁ × T.V a₁ b₀ c),
      ∑ r : (Σ b₁, T.V a₀ b₁ c × T.V s b₀ b₁),
        Matrix.single (⟨l.1, b₀, c, l.2.2⟩, ⟨a₀, s, l.1, l.2.1⟩)
          (⟨a₀, r.1, c, r.2.1⟩, ⟨s, b₀, r.1, r.2.2⟩) (star (T.F a₀ s b₀ c l r))
  else
    ∑ a₁ : M, ∑ b₀ : M, ∑ c : M, ∑ l : (Σ a₀, T.V a₁ s a₀ × T.V a₀ b₀ c),
      ∑ r : (Σ b₁, T.V a₁ b₁ c × T.V s b₀ b₁),
        Matrix.single (⟨l.1, b₀, c, l.2.2⟩, ⟨s, b₀, r.1, r.2.2⟩)
          (⟨a₁, r.1, c, r.2.1⟩, ⟨a₁, s, l.1, l.2.1⟩)
          ((Real.sqrt (T.qdim a₁ * T.qdim b₀ / (T.qdim l.1 * T.qdim r.1)) : ℝ) *
            T.F a₁ s b₀ c l r)

/-- The change of a junction when the end of a string with label `s` swings from the right of
the dart `d` to its left, seen from its vertex, over (`top`) or under it. The exchange
`B.R a c u` passes the left strand over the right one. On an edge that comes in, an end that
turns back round the far segment (`back`) gets the twist `θ_s`, over, or its conjugate, under. -/
noncomputable def crossMatrix (s : M) (d : D) (top back : Bool) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  if b.1 (Γ.edge d) = d then
    ∑ x : M, ∑ u : M, ∑ ψ : T.V x s u, ∑ ψ' : T.V s x u,
      Matrix.single ⟨s, x, u, ψ'⟩ ⟨x, s, u, ψ⟩
        (if top then star (B.R s x u ψ' ψ) else B.R x s u ψ ψ')
  else
    ∑ x : M, ∑ u : M, ∑ ψ : T.V s x u, ∑ ψ' : T.V x s u,
      Matrix.single ⟨x, s, u, ψ'⟩ ⟨s, x, u, ψ⟩
        ((if top then B.R s x u ψ ψ' else star (B.R x s u ψ' ψ)) *
          (if back then if top then T.topologicalSpin B s else star (T.topologicalSpin B s)
            else 1))

variable {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The steps of the end along the chord from `x` to `y`, counterclockwise round the hexagon: a
slide is given by the dart that it leaves, a swing by its dart, its sheet and whether it turns
back. A point on the middle of an edge stands to the left of the edge. -/
def chordSteps (x y : Γ.SidePoint L.mid L.corner) : List (D ⊕ (D × Bool × Bool)) :=
  (if x.2.1 = false ∧ b.1 (Γ.edge x.1) ≠ x.1 then [Sum.inr (x.1, x.2.2.1, false)] else []) ++
    (List.range (legsPassed x y)).flatMap fun j =>
      Sum.inl ((Γ.rot ^ j) x.1) ::
        if j + 1 = legsPassed x y ∧ y.2.1 = false then
          if b.1 (Γ.edge y.1) = y.1 then [Sum.inr (y.1, x.2.2.1, false)] else []
        else [Sum.inr ((Γ.rot ^ (j + 1)) x.1, x.2.2.1, true)]

/-- The vertices that the loop of the plaquette `p` passes. -/
noncomputable def plaquetteVertices (p : P) : Finset V :=
  ((L.loop p).map fun x => Γ.vert x.1).toFinset

/-- The matrix of one step on the states of the vertices of the plaquette `p` and the junction:
a slide changes the state of its vertex and the junction, a swing the junction alone. -/
noncomputable def stepMatrix (p : P) (s : M) :
    D ⊕ (D × Bool × Bool) →
      Matrix ((plaquetteVertices Γ L p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
        ((plaquetteVertices Γ L p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ
  | Sum.inl d => Matrix.of fun X' X =>
      if h : Γ.vert d ∈ plaquetteVertices Γ L p then
        if ∀ w, w ≠ ⟨Γ.vert d, h⟩ → X'.1 w = X.1 w then
          T.slideMatrix Γ b s d (X'.1 ⟨Γ.vert d, h⟩, X'.2) (X.1 ⟨Γ.vert d, h⟩, X.2)
        else 0
      else 0
  | Sum.inr (d, top, back) => Matrix.of fun X' X =>
      if X'.1 = X.1 then T.crossMatrix B Γ b s d top back X'.2 X.2 else 0

/-- The product of all steps along the loop of the plaquette `p`, the first one on the right. -/
noncomputable def transferMatrix (p : P) (s : M) :
    Matrix ((plaquetteVertices Γ L p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((plaquetteVertices Γ L p → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  ((((L.loop p).flatMap fun x => chordSteps Γ b L x (L.chord x)).map
    (T.stepMatrix B Γ b L p s)).reverse).prod

/-- The operator `B_p^s`: it lays a string with label `s` along the loop of the plaquette `p`
and fuses it into the edges. Its entry from the configuration `c` to `c'` vanishes unless the two
agree at the edges that the loop does not run along and at the vertices that it does not pass;
then it is the sum, over the states `X` of `c` and `X'` of `c'` at the vertices of the loop and
over the first junctions `ψ`, of the entries of the transfer matrix from `(X, ψ)` to `(X', ψ)`.
It is zero on a configuration that is not admissible at some vertex of the loop. -/
noncomputable def walkerWangLoopOp (p : P) (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
            T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
          ∀ v, v ∉ plaquetteVertices Γ L p → c' (Sum.inr v) = c (Sum.inr v) then
        let e := Γ.edge (L.start p).1
        let old := T.dartLabel Γ c (b.1 e)
        let new := T.dartLabel Γ c' (b.1 e)
        let out : Bool := decide (b.1 e = (L.start p).1)
        ∑ X' : plaquetteVertices Γ L p → Σ a b c, T.V a b c,
          ∑ X : plaquetteVertices Γ L p → Σ a b c, T.V a b c,
            ∑ ψ : T.V s (bif out then new else old) (bif out then old else new),
              if ∀ (w : plaquetteVertices Γ L p) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
                  T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
                T.transferMatrix B Γ b L p s (X', ⟨s, _, _, ψ⟩) (X, ⟨s, _, _, ψ⟩)
              else 0
      else 0)

/-- The plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` of the Walker–Wang model of the fusion
theory `T` with braiding `B` on a ribbon graph `Γ` with a branching and a plaquette system: the
sum runs over all labels, `d_s` is the quantum dimension and `D² = ∑_s d_s²`. Strings of the top
sheet pass over the edges, by the exchange `B.R`, strings of the bottom sheet under.

See more: kbs-three-dimensional-topological p.31 ; kbs-three-dimensional-topological p.30
Convention: the plaquette's string lies on the boundary of the thickened graph, top over (exchange R), bottom under, framed by that surface; b directs edges; orthonormal vertex vectors for multiplicities; zero unless the vertices of the loop are admissible. -/
noncomputable def walkerWangPlaquette (p : P) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
    ∑ s : M, (T.qdim s : ℂ) • T.walkerWangLoopOp B Γ b L p s

/-- The Walker–Wang Hamiltonian `H = -∑_v A_v - ∑_p B_p`: the vertex projections and the
plaquette operators, summed over all vertices and all plaquettes.

See more: kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.31
Convention: A_v is the projection onto the configurations admissible at v, on the space with one factor for each edge and, for fusion multiplicities, each vertex. -/
noncomputable def walkerWangHamiltonian [Fintype P] :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  -(∑ v, T.vertexProj Γ b v) - ∑ p, T.walkerWangPlaquette B Γ b L p

end FusionTheory
