/-
The Walker–Wang model on the half space with its smooth boundary.
-/
import Canon.HigherFusion.WalkerWang.Patch
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Quantum.Lattice.Interaction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# The Walker–Wang model on the half space

The half space `ℝ² × [0, ∞)` has the cubic cellulation with vertices the points of `ℤ × ℤ × ℕ`,
and its boundary plane belongs to it: this is the smooth boundary. A framing direction `f` splits
each vertex of the lattice into a short segment along `f`, with four trivalent nodes in the bulk
and three on the boundary. The ends of the cubic edges are pulled along `f`: they attach to the
nodes in the order of their components along `f`, two at the first node and two at the last.
The resulting graph is framed by its projection along `n`, which points away from the viewer, so
the viewer looks at the boundary from the side of the half space.

The loop of a plaquette is its boundary pushed slightly into the plaquette: near a corner between
the directions `u` and `w` it is translated by a small multiple of `u + w`. Where this loop passes
behind one of the edges at a node it runs under it, in the lower sheet of the thickened graph, and
elsewhere over.

## Main definitions

* `HigherFusion.WalkerWang.HalfSpaceLattice`: the directions of splitting and of projection, and
  the directions of the edges.
* `HigherFusion.WalkerWang.localDim`: the dimensions of the spaces at the edges and the nodes.
* `HigherFusion.WalkerWang.vertexTerm`: the projection onto the configurations admissible at a
  node.
* `HigherFusion.WalkerWang.plaquetteLoop`: the loop of a plaquette, over or under its legs.
* `HigherFusion.WalkerWang.plaquetteTerm`: the operator of a plaquette.
-/

open CombinatorialMapB LatticeConjectures Quantum.Lattice

namespace HigherFusion.WalkerWang

/-- A vertex of the cubic lattice of the half space `ℝ² × [0, ∞)`: two integers and a height, which
is zero on the boundary plane.

See more: kbs-three-dimensional-topological p.20 ; kbs-three-dimensional-topological p.13
Convention: the smooth boundary: the lattice has the points, edges and squares of the boundary plane and nothing beyond it. -/
abbrev Point : Type := ℤ × ℤ × ℕ

/-- The number of trivalent nodes into which a vertex is split. -/
def nodeCount (p : Point) : ℕ := if p.2.2 = 0 then 3 else 4

/-- Every vertex is split into at least three nodes. -/
theorem two_lt_nodeCount (p : Point) : 2 < nodeCount p := by
  unfold nodeCount
  split_ifs <;> omega

/-- A node of the resolved lattice: a vertex of the cubic lattice and a position on its
segment, counted along `f`. -/
abbrev Node : Type := Σ p : Point, Fin (nodeCount p)

/-- An edge of the resolved lattice: the cubic edge from a vertex in the direction of an axis, or
a piece of the segment at a vertex. -/
abbrev Edge : Type := (Point × Fin 3) ⊕ (Σ p : Point, Fin (nodeCount p - 1))

/-- A site of the spin system: an edge of the resolved lattice, which is a cubic edge or one of
the pieces into which a vertex is split, or a node, one of the trivalent vertices so made.

See more: kbs-three-dimensional-topological p.13 ; kbs-three-dimensional-topological p.30 ; kitaev-kong-models-gapped-boundaries p.7
Convention: nodes carry spins as well as edges, as in Kitaev–Kong; a vertex in the bulk is split into four nodes and three pieces, one on the boundary plane into three nodes and two pieces. -/
abbrev Site : Type := Edge ⊕ Node

set_option synthInstance.maxSize 2000 in
/-- Sites are told apart by their coordinates. -/
instance instDecidableEqSite : DecidableEq Site := inferInstance

/-- A plaquette: a cubic square, given by its least corner and its normal axis. -/
abbrev Plaquette : Type := Point × Fin 3

/-- An end of an edge at a node: along an axis, forwards or backwards, or along the segment. -/
abbrev End : Type := (Fin 3 × Bool) ⊕ Bool

/-- The integer vector of an axis with a sign. -/
def axisVec (d : Fin 3 × Bool) (i : Fin 3) : ℤ := if i = d.1 then (if d.2 then 1 else -1) else 0

/-- The determinant of three vectors of space. -/
def det3 (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The data of the lattice of the half space `ℝ² × [0, ∞)` with smooth boundary, the cubic
lattice on `ℤ × ℤ × ℕ`, resolved and projected: `f`, along which the vertices are split, `n`,
along which the lattice is projected, away from the viewer, and a direction of every edge,
forwards along `f` where `forward e`.

* `n` points out of the half space and is parallel to no lattice plane, edge or diagonal: no
  nonzero integer vector is orthogonal to it;
* the components of `f` are nonzero and of pairwise different absolute value, so the six ends at
  a vertex have a strict order along `f` and the segment lies in no diagonal plane;
* the plane of `n` and `f` contains no axis and no face diagonal, so the segment is seen
  transverse to all of them.

See more: kbs-three-dimensional-topological p.13 ; kbs-three-dimensional-topological p.31 ; kbs-three-dimensional-topological p.20 ; walker-wang-3-1-tqfts p.7
Convention: the figures fix one splitting and projection, on a torus; here is the half space cut smoothly as on p.20, any generic linear splitting f, a chain of nodes, one of the equivalent resolutions (Walker–Wang p.7), and n in no lattice plane, n₂ < 0, viewed from the bulk side; oriented edges. -/
structure HalfSpaceLattice where
  /-- The direction of splitting. -/
  f : Fin 3 → ℝ
  /-- The direction of projection, away from the viewer. -/
  n : Fin 3 → ℝ
  n_neg : n 2 < 0
  n_generic : ∀ v : Fin 3 → ℤ, v ≠ 0 → ∑ i, (v i : ℝ) * n i ≠ 0
  f_ne_zero : ∀ i, f i ≠ 0
  f_abs_injective : Function.Injective fun i => |f i|
  f_transverse : ∀ d : Fin 3 × Bool, det3 n f (fun i => axisVec d i) ≠ 0
  f_transverse_diagonal : ∀ d d' : Fin 3 × Bool, d.1 ≠ d'.1 →
    det3 n f (fun i => axisVec d i + axisVec d' i) ≠ 0
  /-- Whether the chosen direction of an edge is forwards along `f`. -/
  forward : Edge → Bool

/-- The edge of an end at a node. -/
def endEdge (x : Node) : End → Edge
  | Sum.inl (i, s) =>
    let p := x.1
    Sum.inl (if s then p else
      (if i = 0 then p.1 - 1 else p.1, if i = 1 then p.2.1 - 1 else p.2.1,
        if i = 2 then p.2.2 - 1 else p.2.2), i)
  | Sum.inr s =>
    Sum.inr ⟨x.1, ⟨min (if s then x.2.1 else x.2.1 - 1) (nodeCount x.1 - 2), by
      have := two_lt_nodeCount x.1; omega⟩⟩

namespace HalfSpaceLattice

variable (S : HalfSpaceLattice)

/-- The vector of an end, away from its node. -/
noncomputable def endVec : End → Fin 3 → ℝ
  | Sum.inl d => fun i => axisVec d i
  | Sum.inr s => fun i => if s then S.f i else -S.f i

/-- An end leaves its node when it points forwards along `f`; this orients every edge. -/
noncomputable def leaves (e : End) : Bool := decide (0 < ∑ i, S.endVec e i * S.f i)

/-- Whether the vertex `p` has a cubic edge in the direction `d`. -/
def HasAxis (p : Point) (d : Fin 3 × Bool) : Prop := ¬(d = (2, false) ∧ p.2.2 = 0)

open scoped Classical in
/-- The node at which the cubic edge in the direction `d` attaches: its rank along `f` among
the ends at `p`, less one, kept within the segment. -/
noncomputable def nodeOf (p : Point) (d : Fin 3 × Bool) : Fin (nodeCount p) :=
  ⟨min ((Finset.univ.filter fun d' : Fin 3 × Bool =>
      HasAxis p d' ∧ ∑ i, S.endVec (Sum.inl d') i * S.f i < ∑ i, S.endVec (Sum.inl d) i * S.f i).card - 1)
    (nodeCount p - 1), by have := two_lt_nodeCount p; omega⟩

/-- Whether an end is present at a node. -/
def IsEndAt (x : Node) : End → Prop
  | Sum.inl d => HasAxis x.1 d ∧ S.nodeOf x.1 d = x.2
  | Sum.inr true => x.2.1 + 1 < nodeCount x.1
  | Sum.inr false => 0 < x.2.1

open scoped Classical in
/-- The three ends at a node. -/
noncomputable def ends (x : Node) : Finset End := Finset.univ.filter (S.IsEndAt x)

/-- The three vectors follow each other counterclockwise round their common point, as seen by
the viewer: at least two of the three turns are counterclockwise. -/
def IsCounterclockwise (x y z : Fin 3 → ℝ) : Prop :=
  (0 < det3 x y (-S.n) ∧ 0 < det3 y z (-S.n)) ∨ (0 < det3 y z (-S.n) ∧ 0 < det3 z x (-S.n)) ∨
    (0 < det3 z x (-S.n) ∧ 0 < det3 x y (-S.n))

/-- The vector `q` lies inside the cone spanned by `x`, `y`, `z`, by Cramer's rule. -/
def InCone (q x y z : Fin 3 → ℝ) : Prop :=
  0 < det3 q y z * det3 x y z ∧ 0 < det3 x q z * det3 x y z ∧ 0 < det3 x y q * det3 x y z

end HalfSpaceLattice

/-- The moment at which the loop of a plaquette is at a node: the node, the end by which it
comes, the end by which it goes, and the vector into the plaquette at this corner. -/
abbrev Visit : Type := Node × End × End × (Fin 3 → ℝ)

/-- The node of a visit. -/
abbrev Visit.node (v : Visit) : Node := v.1

/-- The end of a visit towards the previous node. -/
abbrev Visit.back (v : Visit) : End := v.2.1

/-- The end of a visit towards the next node. -/
abbrev Visit.forth (v : Visit) : End := v.2.2.1

/-- The vector into the plaquette at a visit. -/
abbrev Visit.inward (v : Visit) : Fin 3 → ℝ := v.2.2.2

namespace HalfSpaceLattice

variable (S : HalfSpaceLattice)

open scoped Classical in
/-- The leg of a visit: the end at its node off the loop. -/
noncomputable def leg (v : Visit) : End :=
  if h : ∃ e ∈ S.ends v.node, e ≠ v.back ∧ e ≠ v.forth then h.choose else v.back

/-- The corner of a plaquette at the vertex `p`, between the edges in the directions `u` and
`w`: the nodes of the segment from the attachment of the first to that of the second. -/
noncomputable def cornerVisits (p : Point) (u w : Fin 3 × Bool) : List Visit :=
  let i := (S.nodeOf p u).1
  let j := (S.nodeOf p w).1
  (List.range ((i - j) + (j - i) + 1)).map fun t =>
    let q := if i ≤ j then i + t else i - t
    (⟨p, ⟨min q (nodeCount p - 1), by have := two_lt_nodeCount p; omega⟩⟩,
      if q = i then Sum.inl u else Sum.inr (!decide (i ≤ j)),
      if q = j then Sum.inl w else Sum.inr (decide (i ≤ j)),
      fun l => axisVec u l + axisVec w l)

/-- The neighbour of a vertex along an axis. -/
def step (p : Point) (i : Fin 3) : Point :=
  (if i = 0 then p.1 + 1 else p.1, if i = 1 then p.2.1 + 1 else p.2.1,
    if i = 2 then p.2.2 + 1 else p.2.2)

/-- The visits of the loop of a plaquette, round the square from its least corner. -/
noncomputable def visits (P : Plaquette) : List Visit :=
  let i := P.2 + 1
  let j := P.2 + 2
  S.cornerVisits P.1 (j, true) (i, true) ++
    S.cornerVisits (step P.1 i) (i, false) (j, true) ++
    S.cornerVisits (step (step P.1 i) j) (j, false) (i, false) ++
    S.cornerVisits (step P.1 j) (i, true) (j, false)

/-- A loop visits at least one node at each corner. -/
theorem visits_length_ne_zero (P : Plaquette) : (S.visits P).length ≠ 0 := by
  simp [visits, cornerVisits]

open scoped Classical in
/-- What the loop passes under at a visit: the edges whose direction lies in one of the two
triangles swept from the loop to the viewer, with the sense of the sweep. -/
noncomputable def route (v : Visit) : Option (Fin 3 × Bool) :=
  let a := S.endVec v.back
  let b := S.endVec v.forth
  let l := S.endVec (S.leg v)
  let m := v.inward
  let P := -S.n
  let c := decide (0 < det3 a m P)
  let c' := decide (0 < det3 m b P)
  if InCone b a m P ∧ InCone l a m P then some (0, !c)
  else if InCone b a m P then some (1, c)
  else if InCone l a m P then some (2, c)
  else if InCone a m b P ∧ InCone l m b P then some (1, !c')
  else if InCone a m b P then some (0, c')
  else if InCone l m b P then some (2, c')
  else none

end HalfSpaceLattice

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The basis of the space at a site: the labels at an edge, and at a node the basis vectors of
all spaces of splittings. -/
def SiteState (T : FusionTheory M) : Site → Type
  | Sum.inl _ => M
  | Sum.inr _ => Σ a b c, T.V a b c

instance instFintypeSiteState (T : FusionTheory M) (x : Site) : Fintype (SiteState T x) := by
  cases x <;> (dsimp only [SiteState]; infer_instance)

/-- The dimension of the space at a site: the number of labels at an edge, and at a node the
dimension of the sum over all triples of labels of their spaces of splittings.

See more: kbs-three-dimensional-topological p.30 ; walker-wang-3-1-tqfts p.14 ; kitaev-kong-models-gapped-boundaries p.7
Convention: where kbs has edge labels alone, save for fusion multiplicities, every node has the vertex spin of Kitaev–Kong: any three labels and a basis vector; without multiplicities admissible configurations are those of the edge labels; Hom(1, x⊗y⊗z) is read by bending as splittings of one label into two. -/
def localDim (T : FusionTheory M) (x : Site) : ℕ := Fintype.card (SiteState T x)

/-- The basis state at a site of a configuration of a finite volume. -/
noncomputable def stateOn (T : FusionTheory M) {X : Finset Site}
    (c : ∀ x : X, Fin (localDim T x)) (x : Site) (h : x ∈ X) : SiteState T x :=
  (Fintype.equivFin (SiteState T x)).symm (c ⟨x, h⟩)

variable (S : HalfSpaceLattice) (T : FusionTheory M)

open scoped Classical in
/-- The label of an edge read forwards along `f`, from the label read in the chosen direction
of the edge, which is forwards when `S.forward e`; the vacuum outside the volume. -/
noncomputable def flowLabel {X : Finset Site} (c : ∀ x : X, Fin (localDim T x)) (e : Edge) : M :=
  if h : Sum.inl e ∈ X then
    if S.forward e then stateOn T c (Sum.inl e) h else T.dual (stateOn T c (Sum.inl e) h)
  else T.one

open scoped Classical in
/-- The state of a node of a configuration, if the node lies in the volume. -/
noncomputable def nodeState {X : Finset Site} (c : ∀ x : X, Fin (localDim T x)) (x : Node) :
    Option (Σ a b c, T.V a b c) :=
  if h : Sum.inr x ∈ X then some (stateOn T c (Sum.inr x) h) else none

/-- A configuration is admissible at the node `x`: the node holds a splitting of the label of
the odd end out of the labels of the two others, read along `f`, in the order in which they
follow the odd end, counterclockwise when the two are fused into it, clockwise when it is split
into them. -/
def IsAdmissibleAt {X : Finset Site} (c : ∀ x : X, Fin (localDim T x)) (x : Node) : Prop :=
  ∃ s, nodeState T c x = some s ∧ ∀ r a b : End, r ∈ S.ends x → a ∈ S.ends x → b ∈ S.ends x →
    S.IsCounterclockwise (S.endVec r) (S.endVec a) (S.endVec b) →
    S.leaves a = S.leaves b → S.leaves r ≠ S.leaves a →
      (s.1, s.2.1, s.2.2.1) =
        if S.leaves r then (flowLabel S T c (endEdge x a), flowLabel S T c (endEdge x b),
          flowLabel S T c (endEdge x r))
        else (flowLabel S T c (endEdge x b), flowLabel S T c (endEdge x a),
          flowLabel S T c (endEdge x r))

/-- The sites of a node: the node and its three edges. -/
noncomputable def nodeSites (x : Node) : Finset Site :=
  insert (Sum.inr x) ((S.ends x).image fun e => Sum.inl (endEdge x e))

open scoped Classical in
/-- The vertex term `A_v` at a node `v` of the resolved lattice: the projection, in the algebra
of the node and its three edges, onto the configurations that are admissible at the node.

See more: kbs-three-dimensional-topological p.30 ; walker-wang-3-1-tqfts p.14 ; kitaev-kong-models-gapped-boundaries p.7
Convention: admissible is stable in Kitaev–Kong's sense, the spin's triple matching the edges; the spin is read as a splitting of the odd label into the two others, edges oriented along f, which is Hom(1, x⊗y⊗z) up to bending; the chosen direction of an edge says which of two dual labels is written. -/
noncomputable def vertexTerm (x : Node) : VolumeOp (localDim T) (nodeSites S x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if IsAdmissibleAt S T c x then 1 else 0)

/-- The number of nodes on the boundary of a plaquette. -/
noncomputable def loopLength (P : Plaquette) : ℕ := (S.visits P).length

instance instNeZeroLoopLength (P : Plaquette) : NeZero (loopLength S P) :=
  ⟨S.visits_length_ne_zero P⟩

/-- The visit number `i` of the loop of a plaquette. -/
noncomputable def visit (P : Plaquette) (i : Fin (loopLength S P)) : Visit := (S.visits P).get i

open scoped Classical in
/-- Whether the ends back, forth and leg of each visit follow each other counterclockwise. -/
noncomputable def visitOri (P : Plaquette) (i : Fin (loopLength S P)) : Bool :=
  let v := visit S P i
  decide (S.IsCounterclockwise (S.endVec v.back) (S.endVec v.forth) (S.endVec (S.leg v)))

/-- Whether the edge from a visit to the next is directed along the loop. -/
noncomputable def visitFwd (P : Plaquette) (i : Fin (loopLength S P)) : Bool :=
  S.leaves (visit S P i).forth

/-- Whether the leg of a visit leaves the loop. Where the two edges of the loop both leave or
both enter, the leg does the opposite, so that the node is no source or sink. -/
noncomputable def visitOut (P : Plaquette) (i : Fin (loopLength S P)) : Bool :=
  if visitFwd S P ((finRotate _).symm i) = visitFwd S P i then S.leaves (S.leg (visit S P i))
  else !visitFwd S P i

/-- The branching of the patch of a plaquette. -/
noncomputable def patchBranching (P : Plaquette) :
    {dir : Patch.Edge (loopLength S P) → Patch.Dart (loopLength S P) //
      (Patch.prism (visitOri S P)).IsBranching dir} :=
  Patch.prismBranching (visitOri S P) (visitFwd S P) (visitOut S P) fun i h => by
    obtain ⟨h₁, h₂⟩ := h
    rw [visitOut, h₁, if_neg (by cases visitFwd S P i <;> decide)] at h₂
    cases hi : visitFwd S P i <;> simp [hi] at h₂

/-- The loop of a plaquette, pushed slightly into it, on the thickened ribbon graph made of the
nodes on its boundary with their edges: seen along `n` it runs over its edges, and at each node
under exactly those edges that lie between it and the viewer. Where the projected boundary crosses
itself the loop crosses with it, and its dips under the boundary at the nodes wind back as often, so
that its framing by the surface is still that of the plaquette.

See more: kbs-three-dimensional-topological p.31 ; walker-wang-3-1-tqfts p.9
Convention: at a corner between the directions u and w the loop is the boundary translated by a small multiple of u + w, framed by the surface of the thickened graph, which is the normal of the plaquette; the ribbon graph is closed up by a copy of the boundary, which the loop never meets. -/
noncomputable def plaquetteLoop (P : Plaquette) :
    PlaquetteCurves (Patch.prism (visitOri S P)) Unit :=
  Patch.loopCurves (visitOri S P) fun i => S.route (visit S P i)

/-- The sites of a plaquette: those of the nodes on its boundary. -/
noncomputable def plaquetteSites (P : Plaquette) : Finset Site :=
  Finset.univ.biUnion fun i : Fin (loopLength S P) => nodeSites S (visit S P i).node

/-- The label of an edge of the patch, read along its orientation: those of the edges of the
loop and of the legs, and the vacuum on the copy. -/
noncomputable def patchLabel (P : Plaquette)
    (c : ∀ x : plaquetteSites S P, Fin (localDim T x)) : Patch.Edge (loopLength S P) → M
  | Sum.inl (false, i) => flowLabel S T c (endEdge (visit S P i).node (visit S P i).forth)
  | Sum.inl (true, _) => T.one
  | Sum.inr i => flowLabel S T c (endEdge (visit S P i).node (S.leg (visit S P i)))

open scoped Classical in
/-- The configuration of the patch of a plaquette given by one of the sites of the plaquette. -/
noncomputable def patchConfig (P : Plaquette) (c : ∀ x : plaquetteSites S P, Fin (localDim T x)) :
    (y : Patch.Edge (loopLength S P) ⊕ (Bool × Fin (loopLength S P))) →
      T.SiteBasis (Patch.prism (visitOri S P)) y
  | Sum.inl e =>
    ⟨fun d => if d.1 = (patchBranching S P).1 e then patchLabel S T P c e
      else T.dual (patchLabel S T P c e), by
      intro d
      beta_reduce
      have hd := (patchBranching S P).2.1 e
      have hne := (Patch.prism (visitOri S P)).flip_ne d.1
      rcases ((Patch.prism (visitOri S P)).edge_eq_iff d.1 _).1 (d.2.trans hd.symm) with h | h
      · rw [if_neg (fun h' => hne (h'.trans h)), if_pos h.symm]
      · rw [if_pos h.symm, if_neg (fun h' => hne (h.symm.trans h'.symm)), T.dual_dual]⟩
  | Sum.inr (false, i) =>
    match nodeState T c (visit S P i).node with
    | some s => if h : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1) then some ⟨s, h⟩ else none
    | none => none
  | Sum.inr (true, _) => none

/-- The braiding whose exchange is the other crossing: `R a b c` is the conjugate transpose of
`B.R b a c`. -/
def mirrorBraiding {T : FusionTheory M} (B : T.Braiding) : T.Braiding where
  R a b c := (B.R b a c).conjTranspose
  R_mul_conjTranspose a b c := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact B.conjTranspose_mul_R b a c
  conjTranspose_mul_R a b c := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact B.R_mul_conjTranspose b a c
  hexagon := B.hexagon_clockwise
  hexagon_clockwise := by
    simp only [Matrix.conjTranspose_conjTranspose]
    exact B.hexagon

open scoped Classical in
/-- The plaquette term `B_P = D⁻² ∑_s d_s B_P^s` of the Walker–Wang model of the fusion theory
`T` with braiding `B` on the half space: the operator, in the algebra of the nodes on the
boundary of the plaquette and their edges, which vanishes on the configurations that are not
admissible at all these nodes and otherwise lays the loop just inside the plaquette and fuses it
into its edges, over or under the legs as the projection shows. It is computed on the patch of
the plaquette, a closed ribbon graph that agrees with the lattice at these nodes.

See more: kbs-three-dimensional-topological p.31 ; walker-wang-3-1-tqfts p.10 ; kbs-three-dimensional-topological p.22
Convention: nearer is over; R is the crossing whose lower-left strand is under (the source fixes no handedness; counterclockwise exchange at the boundary is then R), so the patch, where lower-left over counts as R, gets the mirror braiding; other crossings are the graph's own and are not recorded. -/
noncomputable def plaquetteTerm (B : T.Braiding) (P : Plaquette) :
    VolumeOp (localDim T) (plaquetteSites S P) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) <| Matrix.of fun c' c =>
    if ∀ i : Fin (loopLength S P), IsAdmissibleAt S T c' (visit S P i).node ∧
        IsAdmissibleAt S T c (visit S P i).node then
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B)
          (patchBranching S P) ()) (patchConfig S T P c') (patchConfig S T P c)
    else 0

end HigherFusion.WalkerWang
