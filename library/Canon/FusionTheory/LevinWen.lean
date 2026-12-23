/-
The Levin–Wen string-net Hamiltonian of a fusion theory on a trivalent combinatorial map.
-/
import Canon.FusionTheory.Basic
import Canon.CombinatorialMap.Branching
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basis

/-!
# The Levin–Wen model

The Levin–Wen string-net model takes a unitary fusion category, here a fusion theory `T` with
label set `M`, and a trivalent cell decomposition of a closed oriented surface, here a
combinatorial map `Γ` with darts `D`, vertices `V`, edges `E` and faces `F`, together with a
branching `b` of `Γ`: an orientation `dir : E → D` of the edges without sources and sinks.

The Hilbert space is the tensor product of one local space for each edge and each vertex. A
basis state of an edge gives a label to each of its two darts, that is to the edge with each of
its two directions, and the two labels are dual to each other; so the local space of an edge has
the labels as a basis, once a direction is chosen. A basis state of a vertex is blank, or it is a
basis vector of the splitting space of three labels that has more than one: a vertex records a
splitting vector only where there is a fusion multiplicity. For a theory without fusion
multiplicities the local space of a vertex is `ℂ`, and the Hilbert space is the tensor product of
the local spaces of the edges. A basis vector of the whole space is a configuration, an element
of `(x : E ⊕ V) → T.SiteBasis Γ x`.

In a branching every vertex of a trivalent map has one edge in and two out (a splitting vertex)
or two in and one out (a fusion vertex). The odd dart is called the root of the vertex. A vertex
state is three labels `a b c` with a basis vector of `T.V a b c`. It is the state of a
configuration at a root when `c` is the label of the edge of the root and `a`, `b` are the labels
of the other two edges, all read along the branching, in the order in which they follow the root
clockwise at a splitting vertex and counterclockwise at a fusion vertex, and the vertex holds
this basis vector, or is blank while `T.V a b c` has no other basis vector. The state is a basis
vector of the splittings of `c` into `a b`, read at a fusion vertex as the adjoint fusion
operator. A configuration is admissible at a vertex when it has a state at its root.

## Main definitions

* `FusionTheory.SiteBasis`: the basis of the local space of an edge or a vertex.
* `FusionTheory.vertexProj`: the projection `Q_v` onto the configurations admissible at `v`.
* `FusionTheory.loopOp`: the operator `B_p^s` that inserts a loop with label `s` in the face `p`
  and fuses it into the boundary of `p`.
* `FusionTheory.plaquetteOp`: the plaquette operator `B_p = D⁻² ∑_s d_s B_p^s`.
* `FusionTheory.levinWenHamiltonian`: the Hamiltonian `-∑_v Q_v - ∑_p B_p`.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- A dart `r` is a root for the orientation `dir` when it is the odd one among the three darts
at its vertex: it leaves the vertex exactly when the next two darts around the vertex enter it. -/
def IsRoot (M : CombinatorialMapB D V E F) (dir : E → D) (r : D) : Prop :=
  (dir (M.edge r) = r ↔ dir (M.edge (M.rot r)) ≠ M.rot r) ∧
    (dir (M.edge r) = r ↔ dir (M.edge (M.rot (M.rot r))) ≠ M.rot (M.rot r))

instance instDecidableIsRoot [DecidableEq D] (M : CombinatorialMapB D V E F) (dir : E → D)
    (r : D) : Decidable (M.IsRoot dir r) := by
  unfold IsRoot
  infer_instance

/-- The dart at the vertex of a root `r` that carries the first label `a` of the state of that
vertex: the dart after `r` at a fusion vertex (where `r` leaves), the dart before `r` at a
splitting vertex. -/
def firstLeg [DecidableEq D] (M : CombinatorialMapB D V E F) (dir : E → D) (r : D) : D :=
  if dir (M.edge r) = r then M.rot r else M.rot (M.rot r)

/-- The dart at the vertex of a root `r` that carries the second label `b` of the state of that
vertex: the dart before `r` at a fusion vertex, the dart after `r` at a splitting vertex. -/
def secondLeg [DecidableEq D] (M : CombinatorialMapB D V E F) (dir : E → D) (r : D) : D :=
  if dir (M.edge r) = r then M.rot (M.rot r) else M.rot r

end CombinatorialMapB

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}

/-- The basis of the local Hilbert space of the Levin–Wen model at a site of the lattice, an edge
or a vertex of the map `Γ`.

At an edge it is the set of labellings of the edge: a labelling gives a label to each of the two
darts of the edge, that is to the edge with each of its two directions, and the two labels are
dual to each other. A labelling is determined by the label of either dart, so the local space of
an edge has the labels as a basis.

At a vertex it records a fusion multiplicity: a basis state is either the blank state, or three
labels `a b c` with a basis vector of the splitting space `T.V a b c`, where this space has more
than one basis vector. For a theory without fusion multiplicities the blank state is the only
one, the local space of a vertex is `ℂ`, and the Hilbert space of the model, the tensor product
of the local spaces `EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)`, is the tensor product of
the spaces of the edges.

See more: koenig-kuperberg-reichardt-tv-codes p.31 ; koenig-kuperberg-reichardt-tv-codes p.26
Convention: the source's boundary labels are on virtual edges without qudits: no part of this space. No multiplicities: a vertex is blank and the space is the source's. Else its triangles (our vertices) need qudits: a vertex holds the splitting vector of its labels if several exist. Other valences: no claim. -/
def SiteBasis [Finite D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) : E ⊕ V → Type u
  | Sum.inl e => {l : {d : D // Γ.edge d = e} → M // ∀ d : {d : D // Γ.edge d = e},
      l ⟨Γ.flip d.1, ((Γ.edge_eq_iff d.1 (Γ.flip d.1)).2 (Or.inr rfl)).symm.trans d.2⟩ =
        T.dual (l d)}
  | Sum.inr _ => Option {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}

instance instFintypeSiteBasis [Fintype D] [DecidableEq D] [DecidableEq E] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (x : E ⊕ V) : Fintype (T.SiteBasis Γ x) := by
  cases x <;> (dsimp only [SiteBasis]; infer_instance)

instance instDecidableEqSiteBasis [Fintype D] [DecidableEq D] [DecidableEq E]
    (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (x : E ⊕ V) :
    DecidableEq (T.SiteBasis Γ x) := by
  cases x <;> (dsimp only [SiteBasis]; infer_instance)

/-- The label of the dart `d` in the configuration `c`: the label of the edge of `d`, read in the
direction of `d`. -/
def dartLabel [Finite D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : M :=
  (c (Sum.inl (Γ.edge d))).1 ⟨d, rfl⟩

/-- The three labels `a b c` that a vertex state must have at the dart `r` of a trivalent map,
for the configuration `c` and the orientation `dir`. A root that leaves its vertex along `dir`
is the root of a fusion vertex, where the two other edges are fused into the edge of `r`: then
`a` and `b` are the labels of the next and of the second next dart around the vertex, read
towards the vertex, and `c` is the label of `r`. At every other dart `r` the vertex is read as
splitting the edge of `r`, which comes in, into the two other edges: `a` and `b` are the labels
of the second next and of the next dart around the vertex, and `c` is the label of `r` read
towards the vertex. -/
def stateLabels [Finite D] [DecidableEq D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) : M × M × M :=
  if Γ.IsRoot dir r ∧ dir (Γ.edge r) = r then
    (T.dual (T.dartLabel Γ c (Γ.rot r)), T.dual (T.dartLabel Γ c (Γ.rot (Γ.rot r))),
      T.dartLabel Γ c r)
  else
    (T.dartLabel Γ c (Γ.rot (Γ.rot r)), T.dartLabel Γ c (Γ.rot r), T.dual (T.dartLabel Γ c r))

/-- The vertex state `x`, three labels `a b c` with a basis vector of `T.V a b c`, is the state
at the dart `r` in the configuration `c`, for the orientation `dir`: `a b c` are the labels
`stateLabels` that the edges at the vertex of `r` show at `r`, and either the vertex holds `x`,
or it is blank and `x` is the only basis vector of its splitting space. -/
def IsStateAt [Finite D] [DecidableEq D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) (x : Σ a b c, T.V a b c) : Prop :=
  (x.1, x.2.1, x.2.2.1) = T.stateLabels Γ dir c r ∧
    Option.elim (c (Sum.inr (Γ.vert r))) (Fintype.card (T.V x.1 x.2.1 x.2.2.1) = 1)
      fun y => y.1 = x

instance instDecidableIsStateAt [Fintype D] [DecidableEq D] [DecidableEq E] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D)
    (x : Σ a b c, T.V a b c) : Decidable (T.IsStateAt Γ dir c r x) := by
  unfold IsStateAt
  have : Decidable (Option.elim (c (Sum.inr (Γ.vert r)))
      (Fintype.card (T.V x.1 x.2.1 x.2.2.1) = 1) fun y => y.1 = x) := by
    cases c (Sum.inr (Γ.vert r)) <;> (dsimp only [Option.elim]; infer_instance)
  infer_instance

/-- A configuration `c` is admissible at the vertex `v`, for a map with orientation `dir`: each
root at `v` has a state in `c`; and if `v` has no root, as when its three edges all leave it or
all enter it, each dart at `v` has a state in `c`. -/
def IsAdmissibleAt [Finite D] [DecidableEq D] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    Prop :=
  ∀ r, Γ.vert r = v → (Γ.IsRoot dir r ∨ ∀ r', Γ.vert r' = v → ¬ Γ.IsRoot dir r') →
    ∃ x, T.IsStateAt Γ dir c r x

instance instDecidableIsAdmissibleAt [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
    (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    Decidable (T.IsAdmissibleAt Γ dir c v) := by
  unfold IsAdmissibleAt
  infer_instance

/-- The vertex projection `Q_v` of the Levin–Wen model: the diagonal operator that fixes the
basis vector of a configuration when the configuration is admissible at the vertex `v`, and kills
it otherwise. For a theory without fusion multiplicities, at a vertex of a trivalent map, the
configuration is admissible exactly when the labels of the three edges at `v` may fuse: if `x`,
`y`, `z` are the labels of the darts `r`, `rot r`, `rot (rot r)` at `v`, each read away from `v`,
then the dual of `x` splits into `z` and `y`, that is, `T.V z y (dual x)` is not empty. This is
asked at the root `r` of `v` for the branching `b`, where at a fusion vertex it takes the form
that `x` splits into the duals of `y` and `z`.

See more: koenig-kuperberg-reichardt-tv-codes p.31
Convention: with fusion multiplicities, which the source excludes, Q_v also asks that the vertex hold the splitting vector of its three labels if they have several, and be blank if not; these labels are read at the root of v for the branching b. Other valences: no claim. -/
noncomputable def vertexProj [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (b : {dir : E → D // Γ.IsBranching dir}) (v : V) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if T.IsAdmissibleAt Γ b.1 c v then 1 else 0)

/-- The weight `(d_a d_b / d_c)^(1/4)` of a vertex state with labels `a b c`: the factor by which
the vertex with all three legs on an equal footing differs from the basis vector of norm one. -/
noncomputable def vertexWeight (T : FusionTheory M) (a b c : M) : ℝ :=
  Real.sqrt (Real.sqrt (T.qdim a * T.qdim b / T.qdim c))

/-- The change of a vertex state when a strand with label `s` crosses the corner between the
root and the first leg of a splitting vertex, running along both edges. The strand is fused into
the first leg by `ψa ∈ V s a a'` and into the root by `ψc ∈ V s c c'`; the state `x ∈ V a b c`
becomes a combination of the states `x' ∈ V a' b c'`, with coefficient the conjugate of the
F-symbol between the left tree of `ψa`, `x'` and the right tree of `ψc`, `x`, times the ratio of
the vertex weights. With no strand the state is unchanged. -/
noncomputable def moveL (T : FusionTheory M) (s : M) :
    Option (Σ x x', T.V s x x') → Option (Σ x x', T.V s x x') →
      Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ
  | none, none => 1
  | some ⟨a, a', ψa⟩, some ⟨c, c', ψc⟩ =>
      ∑ b : M, ∑ x : T.V a b c, ∑ x' : T.V a' b c',
        Matrix.single (⟨a', b, c', x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) *
            star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩))
  | _, _ => 0

/-- The change of a vertex state when a strand with label `s` crosses the corner between the
second leg and the root of a splitting vertex, running against both edges, so that it is fused
into them from the other side as a strand with label `dual s`: by `χb ∈ V b (dual s) b'` into the
second leg and by `χc ∈ V c (dual s) c'` into the root. The state `x ∈ V a b c` becomes a
combination of the states `x' ∈ V a b' c'`, with coefficient the F-symbol between the left tree
of `x`, `χc` and the right tree of `x'`, `χb`, times the ratio of the vertex weights. -/
noncomputable def moveR (T : FusionTheory M) (s : M) :
    Option (Σ x x', T.V x (T.dual s) x') → Option (Σ x x', T.V x (T.dual s) x') →
      Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ
  | none, none => 1
  | some ⟨b, b', χb⟩, some ⟨c, c', χc⟩ =>
      ∑ a : M, ∑ x : T.V a b c, ∑ x' : T.V a b' c',
        Matrix.single (⟨a, b', c', x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) *
            T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩)
  | _, _ => 0

/-- The change of a vertex state when a strand with label `s` crosses the corner between the
first and the second leg of a splitting vertex: it runs against the first leg, turns around, and
runs along the second leg. It is fused into the first leg by `χa ∈ V a (dual s) a'` and into the
second leg by `ψb ∈ V s b b'`. The state `x ∈ V a b c` becomes a combination of the states
`x' ∈ V a' b' c`; the coefficient is `√d_s`, for the turn of the strand, times the sum over
`χ ∈ V (dual s) b' b` of the F-symbol that attaches the turn to the second leg and the conjugate
of the F-symbol that moves it to the first leg, times the ratio of the vertex weights. -/
noncomputable def moveMid (T : FusionTheory M) (s : M) :
    Option (Σ x x', T.V x (T.dual s) x') → Option (Σ x x', T.V s x x') →
      Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ
  | none, none => 1
  | some ⟨a, a', χa⟩, some ⟨b, b', ψb⟩ =>
      ∑ c : M, ∑ x : T.V a b c, ∑ x' : T.V a' b' c,
        Matrix.single (⟨a', b', c, x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s) : ℝ) *
            ∑ χ : T.V (T.dual s) b' b,
              T.F (T.dual s) s b b ⟨T.one, T.cupRev s, T.unitR b⟩ ⟨b', χ, ψb⟩ *
                star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩))
  | _, _ => 0

/-- The change of the state of the vertex with root `r` when a loop with label `s` is fused into
the edges as the family `Ψ` prescribes. `Ψ e` holds the two fusions of the loop into the edge
`e`, each of them present or not: on the left of the edge, where the loop runs along it, by a
vector of `V s x x'`; on its right, where the loop runs against it, by a vector of
`V x (dual s) x'`. The three corners at the vertex act one after another: first the corner where
the loop runs along both edges, then the corner between the two like edges, then the corner
where it runs against both. At a splitting vertex these are `moveL`, `moveMid`, `moveR`; at a
fusion vertex, where the state stands for the adjoint operator, the complex conjugates. -/
noncomputable def vertexMove [Finite D] [DecidableEq D] (T : FusionTheory M) (s : M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')) (r : D) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  if dir (Γ.edge r) = r then
    (T.moveR s (Ψ (Γ.edge (Γ.secondLeg dir r))).2 (Ψ (Γ.edge r)).2 *
      T.moveMid s (Ψ (Γ.edge (Γ.firstLeg dir r))).2 (Ψ (Γ.edge (Γ.secondLeg dir r))).1 *
      T.moveL s (Ψ (Γ.edge (Γ.firstLeg dir r))).1 (Ψ (Γ.edge r)).1).map star
  else
    T.moveR s (Ψ (Γ.edge (Γ.secondLeg dir r))).2 (Ψ (Γ.edge r)).2 *
      T.moveMid s (Ψ (Γ.edge (Γ.firstLeg dir r))).2 (Ψ (Γ.edge (Γ.secondLeg dir r))).1 *
      T.moveL s (Ψ (Γ.edge (Γ.firstLeg dir r))).1 (Ψ (Γ.edge r)).1

/-- The labels of an edge before and after a loop is fused into it. With no fusion the label
`l` is kept. A fusion on the left, by a vector of `V s x x'`, takes `l = x` to `x'`; so does a
fusion on the right, by a vector of `V x (dual s) x'`. When both are present the fusion on the
left comes first and the one on the right starts from its result. -/
def FusesTo (T : FusionTheory M) (s : M) :
    Option (Σ x x', T.V s x x') → Option (Σ x x', T.V x (T.dual s) x') → M → M → Prop
  | none, none, l, l' => l = l'
  | some ψ, none, l, l' => ψ.1 = l ∧ ψ.2.1 = l'
  | none, some χ, l, l' => χ.1 = l ∧ χ.2.1 = l'
  | some ψ, some χ, l, l' => ψ.1 = l ∧ ψ.2.1 = χ.1 ∧ χ.2.1 = l'

instance instDecidableFusesTo (T : FusionTheory M) (s : M) (ψ : Option (Σ x x', T.V s x x'))
    (χ : Option (Σ x x', T.V x (T.dual s) x')) (l l' : M) : Decidable (T.FusesTo s ψ χ l l') := by
  unfold FusesTo
  split <;> infer_instance

/-- The operator `B_p^s` of the Levin–Wen model: it inserts a loop with label `s` in the face
`p`, running counterclockwise, and fuses it into the edges around `p`. Its matrix entry from a
configuration `c` to a configuration `c'` vanishes unless `c` is admissible at every vertex of
`p`. Otherwise it is the sum, over all ways `Ψ` of fusing the loop into the sides of `p`, of the
product of one factor for each root `r`. Here `Ψ` has a fusion on the left of an edge exactly
when `p` lies on the left of the edge, and on the right exactly when `p` lies on the right, and
each edge must pass from its label in `c` to its label in `c'`, both read along `dir`, as
`FusesTo` says. The factor of a root at a vertex of `p` is the entry of `vertexMove` between the
state of the root in `c` and its state in `c'`, and zero if `c'` has no state there. The factor
of a root at a vertex away from `p` is one if the vertex holds the same in `c` and `c'`, and zero
otherwise. A vertex without a root, which a branching of a trivalent map does not have,
contributes no factor. -/
noncomputable def loopOp [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (p : F) (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d) then
        ∑ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
          if ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
              ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
                T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e))
                  (T.dartLabel Γ c' (dir e)) then
            ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
              if ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r then
                ∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
                  if T.IsStateAt Γ dir c' r x' ∧ T.IsStateAt Γ dir c r x then
                    T.vertexMove s Γ dir Ψ r x' x
                  else 0
              else if c' (Sum.inr (Γ.vert r)) = c (Sum.inr (Γ.vert r)) then 1 else 0
          else 0
      else 0)

/-- The plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` of the Levin–Wen model of the fusion theory
`T` on a combinatorial map with a branching `b`: the sum runs over all labels `s`, `d_s` is the
quantum dimension of `s`, `D² = ∑_s d_s²`, and `B_p^s` is the operator `loopOp` that inserts a
loop with label `s` in the face `p` and fuses it into the boundary of `p`. It vanishes on the
configurations that are not admissible at some vertex of `p`, and it tests no other vertex. On
the subspace on which the constraints of all vertices hold it adds a vacuum loop around `p`.
The F-symbols of the theory belong to basis vectors of norm one, so each corner of `p` carries,
besides them, the ratio of the weights `(d_a d_b / d_c)^(1/4)` of the old and the new vertex
state, and a factor `√d_s` where the loop turns around.

See more: koenig-kuperberg-reichardt-tv-codes p.34 ; koenig-kuperberg-reichardt-tv-codes p.35
Convention: the local operator of (85), computed in (88): on the labels of the sides and legs of p, identity elsewhere; so zero unless the vertices of p obey fusion. b directs edges; unitary F: weights (d_a d_b/d_c)^(1/4); with multiplicities the vertex vectors are summed over. Not trivalent: default value. -/
noncomputable def plaquetteOp [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ • ∑ s : M, (T.qdim s : ℂ) • T.loopOp Γ b.1 p s

/-- The Levin–Wen Hamiltonian `H = -∑_v Q_v - ∑_p B_p` of the fusion theory `T` on a
combinatorial map with a branching `b`, the sums running over all vertices and all faces. It
acts on the Hilbert space with one tensor factor for each edge and one for each vertex.

See more: koenig-kuperberg-reichardt-tv-codes p.35 ; koenig-kuperberg-reichardt-tv-codes p.34 ; koenig-kuperberg-reichardt-tv-codes p.17
Convention: sum (41) with B_p the operator (85)=(88) of p.34–35, local at p on the whole space as p.35 identifies them; p.17's support clause is read as describing it on the all-vertex subspace. A map is a closed surface, so no boundary labels ℓ; b directs edges. Not trivalent: same formula, no claim. -/
noncomputable def levinWenHamiltonian [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir}) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  -(∑ v, T.vertexProj Γ b v) - ∑ p, T.plaquetteOp Γ b p

end FusionTheory
