/-
String operators of the Walker–Wang model along paths.
-/
import Canon.LatticeConjectures.WalkerWang

/-!
# String operators along paths

A string operator of the Walker–Wang model lays a string along a path and fuses it into the edges.
The path runs on the boundary surface of the thickened one-skeleton, from the middle of one edge to
the middle of another, or back to where it starts.

The string is laid as for a plaquette operator, by moving its open end along the path, see
`Canon.FusionTheory.WalkerWang`: the end hangs from a junction on an edge, slides round the corners
of the vertices by F-moves and swings over or under their legs by exchanges. Where an open string
begins and ends, in the middle of two edges, the junctions stay. Each of these edges takes the label
that it has on the side of the string, so the vertex on its other side sees a new label on one leg.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath`: the paths of strings.
* `FurtherNotions.BoundaryStrings.StringPath.endOp`: the string operator with prescribed junctions.
* `FurtherNotions.BoundaryStrings.StringPath.op`: the string operator `W^s` of a path.
-/

open CombinatorialMapB LatticeConjectures

-- the steps act on states and junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.BoundaryStrings

universe u

/-- The point of the boundary surface lies on the middle of an edge, not on a corner. -/
abbrev IsMid {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
    {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner) : Prop :=
  x.2.1 = false

/-- A path along which a string can be laid, on the boundary surface of the thickened one-skeleton.
It is drawn with the help of a family `K` of disjoint closed curves on this surface: it crosses each
hexagon along a curve of `K`, and on the middle of an edge it may step sideways, in the same sheet,
to another point, over the curves of `K` that lie between. If no two-cell runs along an edge twice,
a string with a label other than the unit, laid along an open path, makes excitations at its two
ends and nowhere else (`FurtherNotions.BoundaryStrings.StringPath.createsExcitations_op`).

The path starts and ends on the middle of an edge and runs along no edge twice. Either it ends where
it starts, or it is open: then its source and its target, the vertices beyond its two ends, are not
among the vertices that it passes. A string can be laid so along every path on the lattice with
these properties, over or under each edge as one likes
(`FurtherNotions.BoundaryStrings.StringPath.exists_edges_eq_iff`).

See more: kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.32
Convention: a path on the lattice with its over- and under-crossings is drawn on the boundary of the thickened one-skeleton, upper sheet over, lower under; it begins and ends on the middle of an edge, runs along no edge twice and, if open, does not pass the vertices beyond its ends. -/
structure StringPath {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {Q : Type*} (K : PlaquetteCurves Γ Q) where
  /-- The point at which the path starts. -/
  start : Γ.SidePoint K.mid K.corner
  /-- The points at which it then enters a hexagon, in order. -/
  inner : List (Γ.SidePoint K.mid K.corner)
  /-- The point at which it ends, on the way into one more hexagon. -/
  stop : Γ.SidePoint K.mid K.corner
  /-- The vertex behind the start. -/
  source : V
  /-- The vertex ahead of the end. -/
  target : V
  ends_mid : IsMid start ∧ IsMid stop
  source_eq : source = Γ.vert (Γ.flip start.1)
  target_eq : target = Γ.vert stop.1
  isChain : (start :: (inner ++ [stop])).IsChain fun x y =>
    y = K.next x ∨ ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩
  once : (start :: inner).Pairwise fun x y =>
    x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1
  closed_or_open : stop = start ∨ ∀ x ∈ start :: inner,
    (x.2.1 = false → Γ.edge x.1 ≠ Γ.edge stop.1) ∧ Γ.vert x.1 ≠ source ∧ Γ.vert x.1 ≠ target

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- The junctions from which a string with label `s` hangs from an edge: the basis vectors of the
spaces `V s d u`, where the edge has the label `u` before the junction and `d` after it. -/
abbrev Junction (T : FusionTheory M) (s : M) :=
  Σ d u, T.V s d u

namespace StringPath

variable (C : StringPath K)

/-- The vertices that the string passes. -/
def vertices : Finset V := ((C.start :: C.inner).map fun x => Γ.vert x.1).toFinset

variable (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The matrix of one step on the states of the vertices of the string and the junction at its
moving end: a slide changes the state of its vertex and the junction, a swing the junction alone.
There are no other steps, as the string runs along each edge at most once. -/
noncomputable def stepMatrix (s : M) : LoopStep D →
    Matrix ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ
  | Sum.inl (Sum.inl d) => Matrix.of fun X' X =>
      if h : Γ.vert d ∈ C.vertices then
        if ∀ w, w ≠ ⟨Γ.vert d, h⟩ → X'.1 w = X.1 w then
          T.slideMatrix Γ b s d (X'.1 ⟨Γ.vert d, h⟩, X'.2) (X.1 ⟨Γ.vert d, h⟩, X.2)
        else 0
      else 0
  | Sum.inl (Sum.inr (d, top, back)) => Matrix.of fun X' X =>
      if X'.1 = X.1 then T.crossMatrix B Γ b s d top back X'.2 X.2 else 0
  | Sum.inr _ => 1

/-- The product of all steps along the path, the first one on the right. -/
noncomputable def transferMatrix (s : M) :
    Matrix ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((C.vertices → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  ((((C.start :: C.inner).flatMap fun x => K.chordSteps b x (K.chord x)).map
    (C.stepMatrix T B b s)).reverse).prod

/-- The part of the string operator with prescribed junctions, `ψ` at the start of the path and `ψ'`
at its end: the string operator `op` is the sum of these parts. Summed over the junctions at the
end, the parts with one junction `ψ` at the start preserve the norm of a configuration that `ψ` fits
(`FurtherNotions.BoundaryStrings.StringPath.sum_norm_endOp`). The entry from the configuration `c` to
`c'` vanishes unless they agree at the edges that the string does not run along and at the vertices
that it does not pass. Then it is the sum, over the states of `c` and of `c'` at the vertices of the
string, of the entries of the transfer matrix.

See more: kbs-three-dimensional-topological p.32 ; kbs-three-dimensional-topological p.30
Convention: the part of the string operator with junctions ψ, ψ' in V s D U (labels U before, D after it along b) at its ends: `op` sums the parts; framed by the surface, top over (exchange R), bottom under; an edge at an open end gets the label of the string's side; zero if a vertex passed is not admissible. -/
noncomputable def endOp (s : M) (ψ' ψ : Junction T s) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if (∀ e, (∀ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false → Γ.edge x.1 ≠ e) →
            T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
          ∀ v, v ∉ C.vertices → c' (Sum.inr v) = c (Sum.inr v) then
        ∑ X' : C.vertices → Σ a b c, T.V a b c, ∑ X : C.vertices → Σ a b c, T.V a b c,
          if ∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
              T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
            C.transferMatrix T B b s (X', ⟨s, ψ'⟩) (X, ⟨s, ψ⟩)
          else 0
      else 0)

/-- The string operator `W^s` of a path: it lays a string with label `s` along the path and fuses it
into the edges. It is the sum over the junctions from which the two ends of the string hang. If the
path is closed, the ends are joined, so their junctions agree. Just above the boundary surface it is
then the string of the plaquette operators (`FurtherNotions.BoundaryStrings.SurfacePath.op_eq_loopOp`).
Two strings along one open path fuse into the sum over their channels
(`FurtherNotions.BoundaryStrings.StringPath.layOp_mul_layOp`), and if the braiding is nondegenerate, a
string with a label other than the unit violates every plaquette that it threads
(`FurtherTheorems.WalkerWang.BulkPath.plaquetteOp_op_eq_zero`). The operator is zero on configurations
that are not admissible at some vertex of the string. In the toric code the string with the label
`-1` along an open path is the product of the operators `σ^x` of its edges, on the states without
defects at the vertices of the path (`FurtherNotions.BoundaryStrings.StringPath.op_toric_apply`).

See more: kbs-three-dimensional-topological p.32 ; kbs-three-dimensional-topological p.30 ; kbs-three-dimensional-topological p.35
Convention: framed by the surface, top over (exchange R), bottom under; an edge at an open end gets the label of the side that the string covers, and the end is the sum of the basis junctions, one without multiplicities; b gives the vertex bases; the fusion rules need admissible vertices: elsewhere it is zero. -/
noncomputable def op (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  if C.stop = C.start then ∑ ψ : Junction T s, C.endOp T B b s ψ ψ
  else ∑ ψ' : Junction T s, ∑ ψ : Junction T s, C.endOp T B b s ψ' ψ

end StringPath

end FurtherNotions.BoundaryStrings
