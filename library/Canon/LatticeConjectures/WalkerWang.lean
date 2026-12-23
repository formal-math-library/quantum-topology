/-
The Walker–Wang model on an arbitrary cellulation.
-/
import Canon.FusionTheory.WalkerWang
import Canon.LatticeConjectures.PlaquetteCurves

/-!
# The Walker–Wang model on an arbitrary cellulation

The Walker–Wang model of a fusion theory `T` with a braiding `B` lives on the resolved and framed
one-skeleton `Γ` of a cellulation of a three-manifold, with the curves `L` of its two-cells. Its
space and its vertex projections are those of the Levin–Wen model on `Γ`: a configuration gives
each edge a label in both directions, dual to each other, and each vertex a splitting vector. An
orientation of the edges therefore only says which of the two labels is written down; the
branching `b` that is chosen here fixes the bases of the vertex spaces.

`B_p^s` lays a string with label `s` along the curve of `p` and fuses it into the edges. The
string is laid by moving its open end along the curve, as in `Canon.FusionTheory.WalkerWang`:
the end hangs from a junction on one leg of a vertex, slides round corners by F-moves and swings
over or under legs by exchanges. On an edge it stands to the left of the edge, as seen along the
branching, and the junction is a basis vector of `T.V s D U`, with `U` the label before it and
`D` the label after it. The other end stays where it started, on the middle of the first edge:
it hangs from a junction that receives the string from the left and fuses it into the edge, the
adjoint of a basis vector of `T.V s U D`.

Two further steps occur when the cellulation is not regular.

* The curve may turn back on the middle of an edge: then the junction stays and the string gets a
  twist where this happens at the head of the edge.
* The moving end may come past the middle of the first edge again: then it changes places with
  the junction that waits there, by two F-moves and one exchange, in which the end at the higher
  of the two points passes over. In the top sheet the point further to the right along the edge is
  the higher one, in the bottom sheet the point further to the left, and the top sheet is above
  the bottom one.

At the end of the curve the two ends are joined.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.loopOp`: the operator `B_p^s`.
* `LatticeConjectures.PlaquetteCurves.plaquetteOp`: `B_p = D⁻² ∑_s d_s B_p^s`.
* `LatticeConjectures.PlaquetteCurves.groundSpace`: the states fixed by all `A_v` and all `B_p`.
-/

open CombinatorialMapB

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures

universe u

/-- The steps by which the moving end of a string proceeds along a curve: a slide round the
corner after the dart `d` (`inl (inl d)`) or a swing over (`top`) or under the dart `d`, round its
far segment when `back` (`inl (inr (d, top, back))`), both as in `Canon.FusionTheory.WalkerWang`;
a turn on the middle of an edge in one sheet (`inr (inl top)`); the passage past the waiting
junction, against the branching when `down`, with the waiting end above when `above`
(`inr (inr (down, above))`). -/
abbrev LoopStep (D : Type u) : Type u :=
  (D ⊕ (D × Bool × Bool)) ⊕ (Bool ⊕ (Bool × Bool))

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The matrix by which the moving end, with label `s`, passes the waiting junction on its edge.
With the labels `U`, `X`, `W` on the three segments of the edge along the branching and the
moving junction first, the pair `(ψ, ψ₀)` in `V s X U × V s X W` goes to the pairs `(ψ', ψ₀')`
in `V s W X' × V s U X'`, in which the waiting junction comes first: the two strings are
exchanged in the channel `e` of their product, the waiting one over when `above`. Against the
branching (`down`) the matrix is the inverse one, whose weights are the ratios of the quantum
dimensions of the segments. -/
noncomputable def passMatrix (T : FusionTheory M) (B : T.Braiding) (s : M) (down above : Bool) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  ∑ U : M, ∑ X : M, ∑ W : M, ∑ X' : M, ∑ ψ : T.V s X U, ∑ ψ₀ : T.V s X W, ∑ ψ' : T.V s W X',
    ∑ ψ₀' : T.V s U X',
      let k : ℂ := ∑ e : M, ∑ ξ : T.V s s e, ∑ ξ' : T.V s s e, ∑ η : T.V e X X',
        star (T.F s s X X' ⟨e, ξ, η⟩ ⟨U, ψ₀', ψ⟩) *
          (if above then B.R s s e ξ ξ' else star (B.R s s e ξ' ξ)) *
            T.F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩
      if down then
        Matrix.single (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩) (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩)
          (((T.qdim X * T.qdim X' / (T.qdim U * T.qdim W) : ℝ) : ℂ) * star k)
      else Matrix.single (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩) (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩) k

namespace PlaquetteCurves

variable (L : PlaquetteCurves Γ P) (T : FusionTheory M) (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The position of a point on the middle of an edge among the points of its sheet, counted from
the right of the edge as seen along the branching. -/
def rankFromRight (x : Γ.SidePoint L.mid L.corner) : ℕ :=
  if b.1 (Γ.edge x.1) = x.1 then x.2.2.2 else L.mid (Γ.edge x.1) x.2.2.1 - (x.2.2.2 + 1)

/-- Whether, of two points on the middle of one edge, the first is higher after both are combed
to the left of the edge: the top sheet is above the bottom one, in the top sheet the point further
to the right is higher and in the bottom sheet the point further to the left. -/
def isHigher (x y : Γ.SidePoint L.mid L.corner) : Bool :=
  if x.2.2.1 = y.2.2.1 then
    if x.2.2.1 then decide (L.rankFromRight b x < L.rankFromRight b y)
    else decide (L.rankFromRight b y < L.rankFromRight b x)
  else x.2.2.1

/-- The steps of the end along the chord from `x` to `y`, counterclockwise round the hexagon. A
chord between two points of one middle that passes no leg is a turn, which costs a twist where
the edge comes in. -/
def chordSteps (x y : Γ.SidePoint L.mid L.corner) : List (LoopStep D) :=
  if legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false then
    if b.1 (Γ.edge x.1) = x.1 then [] else [Sum.inr (Sum.inl x.2.2.1)]
  else
    (if x.2.1 = false ∧ b.1 (Γ.edge x.1) ≠ x.1 then [Sum.inl (Sum.inr (x.1, x.2.2.1, false))] else []) ++
      (List.range (legsPassed x y)).flatMap fun j =>
        Sum.inl (Sum.inl ((Γ.rot ^ j) x.1)) ::
          if j + 1 = legsPassed x y ∧ y.2.1 = false then
            if b.1 (Γ.edge y.1) = y.1 then [Sum.inl (Sum.inr (y.1, x.2.2.1, false))] else []
          else [Sum.inl (Sum.inr ((Γ.rot ^ (j + 1)) x.1, x.2.2.1, true))]

/-- The steps along the whole curve of the plaquette `p`: before each chord that leaves the
middle of the first edge at a later time, the end passes the waiting junction. -/
noncomputable def loopSteps (p : P) : List (LoopStep D) :=
  (L.loop p).flatMap fun x =>
    (if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
      [Sum.inr (Sum.inr (decide (b.1 (Γ.edge x.1) = x.1), L.isHigher b (L.start p) x))]
    else []) ++ L.chordSteps b x (L.chord x)

/-- The vertices that the curve of the plaquette `p` passes. -/
noncomputable def plaquetteVertices (p : P) : Finset V :=
  ((L.loop p).map fun x => Γ.vert x.1).toFinset

/-- The matrix of one step on the states of the vertices of the curve, the moving junction and
the waiting junction: a slide changes the state of its vertex and the moving junction, a swing
the moving junction, a passage the two junctions; a turn multiplies by the conjugate of the
twist in the top sheet and by the twist in the bottom one. -/
noncomputable def stepMatrix (p : P) (s : M) :
    LoopStep D →
      Matrix ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
          ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)))
        ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
          ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ℂ
  | Sum.inl (Sum.inl d) => Matrix.of fun X' X =>
      if h : Γ.vert d ∈ L.plaquetteVertices p then
        if (∀ w, w ≠ ⟨Γ.vert d, h⟩ → X'.1 w = X.1 w) ∧ X'.2.2 = X.2.2 then
          T.slideMatrix Γ b s d (X'.1 ⟨Γ.vert d, h⟩, X'.2.1) (X.1 ⟨Γ.vert d, h⟩, X.2.1)
        else 0
      else 0
  | Sum.inl (Sum.inr (d, top, back)) => Matrix.of fun X' X =>
      if X'.1 = X.1 ∧ X'.2.2 = X.2.2 then T.crossMatrix B Γ b s d top back X'.2.1 X.2.1 else 0
  | Sum.inr (Sum.inl top) => (if top then star (T.topologicalSpin B s) else T.topologicalSpin B s) • 1
  | Sum.inr (Sum.inr (down, above)) => Matrix.of fun X' X =>
      if X'.1 = X.1 then passMatrix T B s down above X'.2 X.2 else 0

/-- The product of all steps along the curve of the plaquette `p`, the first one on the right. -/
noncomputable def transferMatrix (p : P) (s : M) :
    Matrix ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)))
      ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ℂ :=
  (((L.loopSteps b p).map (L.stepMatrix T B b p s)).reverse).prod

/-- The weight with which the string is cut at the first edge, whose label is `old` before and
`new` after, by the junctions `ψ` at the beginning and `ψ'` at the end. The junctions carry `s`
and the labels of the segments: the segment between them is free, the outer one has the label
of the edge. A curve that sets out against the branching (`out`) is cut by a bent pair, which
brings the ratios of quantum dimensions. -/
noncomputable def endWeight (s old new : M) (out : Bool) (ψ ψ' : Σ a b c, T.V a b c) : ℂ :=
  if out then
    if ψ.1 = s ∧ ψ'.1 = s ∧ ψ.2.2.1 = old ∧ ψ'.2.1 = new then
      ((T.qdim ψ.2.1 * T.qdim ψ'.2.2.1 / (T.qdim old * T.qdim new) : ℝ) : ℂ)
    else 0
  else if ψ.1 = s ∧ ψ'.1 = s ∧ ψ.2.1 = old ∧ ψ'.2.2.1 = new then 1 else 0

/-- The operator `B_p^s`: it lays a string with label `s` along the curve of `p` and fuses it
into the edges. Its entry from the configuration `c` to `c'` vanishes unless they agree at the
edges that the curve does not run along and at the vertices that it does not pass. Then it is the
sum, over the states of `c` and of `c'` at the vertices of the curve and over the pairs of
junctions that cut the string at its start and at its end, of the entries of the transfer
matrix. It is zero on configurations that are not admissible at some vertex of the curve. -/
noncomputable def loopOp (p : P) (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
            T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
          ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v) then
        let e := Γ.edge (L.start p).1
        let out : Bool := decide (b.1 e = (L.start p).1)
        ∑ X' : L.plaquetteVertices p → Σ a b c, T.V a b c,
          ∑ X : L.plaquetteVertices p → Σ a b c, T.V a b c,
            if ∀ (w : L.plaquetteVertices p) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
                T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
              ∑ ψ : Σ a b c, T.V a b c, ∑ ψ' : Σ a b c, T.V a b c,
                endWeight T s (T.dartLabel Γ c (b.1 e)) (T.dartLabel Γ c' (b.1 e)) out ψ ψ' *
                  L.transferMatrix T B b p s (X', (ψ', ψ')) (X, (ψ, ψ))
            else 0
      else 0)

/-- The plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` of the Walker–Wang model of the fusion
theory `T` with braiding `B`, on the resolved and framed one-skeleton `Γ` with the curves `L` of
the two-cells: the sum runs over all labels, `d_s` is the quantum dimension and
`D² = ∑_s d_s²`. A two-cell may run along an edge several times. Strings of the top sheet pass
over the edges, those of the bottom sheet under.

See more: kbs-three-dimensional-topological p.31 ; walker-wang-3-1-tqfts p.10 ; kbs-three-dimensional-topological p.30
Convention: strings on the boundary of the thickened graph, top over (exchange R), bottom under, framed by it; repeated edges allowed; b gives vertex bases, orthonormal for multiplicities; zero unless the vertices of the curve are admissible, as in the 6j formula; d_s > 0, so the semion's sign -1 sits in B^s. -/
noncomputable def plaquetteOp (p : P) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
    ∑ s : M, (T.qdim s : ℂ) • L.loopOp T B b p s

/-- The ground space of the Walker–Wang model: the vectors `w` with `A_v w = w` for every vertex
`v` and `B_p w = w` for every plaquette `p`, where `A_v` projects onto the configurations that
are admissible at `v`.

See more: kbs-three-dimensional-topological p.30
Convention: the common fixed space of the projectors A_v and B_p; the branching b gives the bases of the vertex spaces, the labels of the edges being recorded in both directions. -/
noncomputable def groundSpace :
    Submodule ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
  (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)) ⊓
    ⨅ p, LinearMap.ker ((L.plaquetteOp T B b p).toLinearMap - 1)

end PlaquetteCurves

end LatticeConjectures
