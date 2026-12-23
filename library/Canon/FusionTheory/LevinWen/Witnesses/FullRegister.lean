/-
The Levin–Wen model with a register for the vertex state at every vertex.
-/
import Canon.FusionTheory.LevinWen
import Canon.FusionTheory.Basic.Sanity
import Canon.CombinatorialMap.Branching.Sanity
import Canon.Lemmas.FusionTheory.Cyclic
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.LevinWen.GroundSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The Levin–Wen model with full vertex registers

A second form of the Levin–Wen model of a fusion theory `T`, used to compute the model of
`Canon.FusionTheory.LevinWen`. Here an edge carries a label, read along the orientation, and
every vertex carries a full vertex state, three labels `a b c` with a basis vector of `T.V a b c`,
whether or not the theory has fusion multiplicities. The vertex projections and the operators
`B_p^s` are given by the same corner matrices `vertexMove`; they read the state of a vertex from
its register instead of the labels of its edges.

`Canon.FusionTheory.LevinWen.Witnesses.Bridge` embeds the configurations of the model into the
configurations of this form, on a trivalent map with a branching, so that the operators of the
model are the compressions of the operators defined here. The results of this file are carried
over along this embedding in the tests of the model.
-/

namespace FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {D : Type u} {V E F : Type*}

/-- The basis of the local Hilbert space of the Levin–Wen model at a site of the lattice. At an
edge it is the set of labels. At a vertex it is the set of vertex states: a vertex state is three
labels `a b c` together with a basis vector of the splitting space `T.V a b c`. The Hilbert space
of the model on a map with edges `E` and vertices `V` is the tensor product of the local spaces,
`EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x)`; its basis vectors are the configurations,
which give a label to each edge and a vertex state to each vertex. For a theory without fusion
multiplicities the vertex states are the triples that may fuse; in a branching of a trivalent map
a configuration that all the vertex projections fix is then determined by its edge labels. -/
def FullSiteBasis (T : FusionTheory M) : E ⊕ V → Type _
  | Sum.inl _ => M
  | Sum.inr _ => Σ a b c, T.V a b c

instance instFintypeFullSiteBasis (T : FusionTheory M) (x : E ⊕ V) : Fintype
    (T.FullSiteBasis x) := by
  cases x <;> (dsimp only [FullSiteBasis]; infer_instance)

instance instDecidableEqFullSiteBasis (T : FusionTheory M) (x : E ⊕ V) :
    DecidableEq (T.FullSiteBasis x) := by
  cases x <;> (dsimp only [FullSiteBasis]; infer_instance)

/-- The label of the edge `e` in the configuration `c`. -/
def fullEdgeLabel (T : FusionTheory M) (c : (x : E ⊕ V) → T.FullSiteBasis x) (e : E) : M :=
  c (Sum.inl e)

/-- The state of the vertex `v` in the configuration `c`: three labels `a b c` and a basis vector
of `T.V a b c`. -/
def fullVertexState (T : FusionTheory M) (c : (x : E ⊕ V) → T.FullSiteBasis x) (v : V) :
    Σ a b c, T.V a b c :=
  c (Sum.inr v)

/-- A configuration `c` is admissible at the vertex `v`, for a map with orientation `dir`: for
the root `r` at `v`, the state of `v` has the labels `a b c` of the edges of the first leg, of
the second leg and of `r`. -/
def IsFullAdmissibleAt [Finite D] [DecidableEq D] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (c : (x : E ⊕ V) → T.FullSiteBasis x) (v : V) :
    Prop :=
  ∀ r, Γ.vert r = v → Γ.IsRoot dir r →
    (T.fullVertexState c v).1 = T.fullEdgeLabel c (Γ.edge (Γ.firstLeg dir r)) ∧
      (T.fullVertexState c v).2.1 = T.fullEdgeLabel c (Γ.edge (Γ.secondLeg dir r)) ∧
        (T.fullVertexState c v).2.2.1 = T.fullEdgeLabel c (Γ.edge r)

instance instDecidableIsFullAdmissibleAt [Fintype D] [DecidableEq D] [DecidableEq V]
    (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)
    (c : (x : E ⊕ V) → T.FullSiteBasis x) (v : V) :
    Decidable (T.IsFullAdmissibleAt Γ dir c v) := by
  unfold IsFullAdmissibleAt
  infer_instance

/-- The vertex projection `Q_v` of the Levin–Wen model: the diagonal operator that fixes the
basis vector of a configuration when the configuration is admissible at the vertex `v`, that is
when the state of `v` has the labels of the three edges at `v`, and kills it otherwise. In a
branching of a trivalent map every vertex has one root, and the state is compared with the edges
at that root. -/
noncomputable def fullVertexProj [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D) (v : V) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if T.IsFullAdmissibleAt Γ dir c v then 1 else 0)

/-- The operator `B_p^s` of the Levin–Wen model: it inserts a loop with label `s` in the face
`p`, running counterclockwise, and fuses it into the edges around `p`. Its matrix entry from a
configuration `c` to a configuration `c'` vanishes unless `c` is admissible at every vertex of
`p`. Otherwise it is the sum, over all ways `Ψ` of fusing the loop into the sides of `p`, of the
product over the vertices of the entries of `vertexMove` between the old and the new state. Here
`Ψ` has a fusion on the left of an edge exactly when `p` lies on the left of the edge, and on the
right exactly when `p` lies on the right, and each edge must pass from its label in `c` to its
label in `c'` as `FusesTo` says. Edges away from `p` keep their labels, and so do the states of
the vertices away from `p` that have a root; a vertex without a root, which a branching of a
trivalent map does not have, contributes no factor. -/
noncomputable def fullLoopOp [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (p : F) (s : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c =>
      if ∀ d, Γ.face d = p → T.IsFullAdmissibleAt Γ dir c (Γ.vert d) then
        ∑ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
          if ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
              ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
                T.FusesTo s (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel c e) (T.fullEdgeLabel c' e) then
            ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
              T.vertexMove s Γ dir Ψ r (T.fullVertexState c' (Γ.vert r))
                  (T.fullVertexState c (Γ.vert r))
          else 0
      else 0)

/-- The plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` of the Levin–Wen model of the fusion theory
`T` on a combinatorial map with orientation `dir`: the sum runs over all labels `s`, `d_s` is the
quantum dimension of `s`, `D² = ∑_s d_s²`, and `B_p^s` is the operator `fullLoopOp` that inserts a
loop with label `s` in the face `p` and fuses it into the boundary of `p`. It vanishes on the
configurations that are not admissible at some vertex of `p`. The F-symbols of the theory belong
to basis vectors of norm one, so each corner of `p` carries, besides them, the ratio of the
weights `(d_a d_b / d_c)^(1/4)` of the old and the new vertex state, and a factor `√d_s` where
the loop turns around. -/
noncomputable def fullPlaquetteOp [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E]
    [DecidableEq E] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (p : F) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) :=
  ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ • ∑ s : M, (T.qdim s : ℂ) • T.fullLoopOp Γ dir p s

/-- The Levin–Wen Hamiltonian `H = -∑_v Q_v - ∑_p B_p` of the fusion theory `T` on a
combinatorial map with orientation `dir`, the sums running over all vertices and all faces. It
acts on the Hilbert space with one tensor factor for each edge, with the labels as a basis, and
one for each vertex, with the vertex states as a basis. -/
noncomputable def fullHamiltonian [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) :=
  -(∑ v, T.fullVertexProj Γ dir v) - ∑ p, T.fullPlaquetteOp Γ dir p

namespace FullRegister

open CombinatorialMapB hiding star

/-- The operator of a matrix sends a basis vector to the corresponding column of the matrix. -/
theorem toEuclideanCLM_single {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A (EuclideanSpace.single c 1) =
      WithLp.toLp 2 fun c' => A c' c := by
  rw [EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
    Matrix.mulVec_single_one]
  rfl

section General

variable {M : Type u} [Fintype M] [DecidableEq M] {D : Type u} {V E F : Type*} [Fintype D]
  [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The vertex projection fixes the basis vector of a configuration that is admissible at the
vertex and kills the basis vectors of the other configurations. -/
theorem fullVertexProj_single (v : V) (c : (x : E ⊕ V) → T.FullSiteBasis x) :
    T.fullVertexProj Γ dir v (EuclideanSpace.single c 1) =
      if T.IsFullAdmissibleAt Γ dir c v then EuclideanSpace.single c 1 else 0 := by
  unfold fullVertexProj
  rw [toEuclideanCLM_single]
  ext c'
  by_cases hc : c' = c
  · subst hc
    by_cases h : T.IsFullAdmissibleAt Γ dir c' v <;> simp [h]
  · by_cases h : T.IsFullAdmissibleAt Γ dir c v <;> simp [h, hc]

/-- The operator `B_p^s` kills the basis vector of a configuration that is not admissible at
some vertex of the face `p`. -/
theorem fullLoopOp_single_of_not_isFullAdmissibleAt [DecidableEq F] (p : F) (s : M)
    (c : (x : E ⊕ V) → T.FullSiteBasis x) (d : D) (hd : Γ.face d = p)
    (h : ¬ T.IsFullAdmissibleAt Γ dir c (Γ.vert d)) :
    T.fullLoopOp Γ dir p s (EuclideanSpace.single c 1) = 0 := by
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  ext c'
  simp only [Matrix.of_apply]
  rw [if_neg fun hall => h (hall d hd)]
  rfl

/-- The plaquette operator `B_p` kills the basis vector of a configuration that is not
admissible at some vertex of the face `p`: it is supported on the configurations that satisfy
the vertex constraints around `p`. -/
theorem fullPlaquetteOp_single_of_not_isFullAdmissibleAt [DecidableEq F] (p : F)
    (c : (x : E ⊕ V) → T.FullSiteBasis x) (d : D) (hd : Γ.face d = p)
    (h : ¬ T.IsFullAdmissibleAt Γ dir c (Γ.vert d)) :
    T.fullPlaquetteOp Γ dir p (EuclideanSpace.single c 1) = 0 := by
  unfold fullPlaquetteOp
  simp [fullLoopOp_single_of_not_isFullAdmissibleAt T Γ dir p _ c d hd h]

end General

section Trivial

variable {D : Type} {V E F : Type*}

/-- The trivial theory has only one vertex state. -/
theorem subsingleton_fullVertexState_trivial : Subsingleton (Σ a b c, trivial.V a b c) :=
  ⟨fun ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ => rfl⟩

/-- The trivial theory has only one configuration on any map. -/
theorem subsingleton_config_trivial :
    Subsingleton ((x : E ⊕ V) → trivial.FullSiteBasis x) := by
  have : ∀ x : E ⊕ V, Subsingleton (trivial.FullSiteBasis x) := by
    rintro (e | v)
    · exact inferInstanceAs (Subsingleton Unit)
    · exact subsingleton_fullVertexState_trivial
  infer_instance

/-- The F-symbols of the trivial theory are `1`. -/
theorem F_trivial (a b c u : Unit) (l : Σ e, trivial.V a b e × trivial.V e c u)
    (r : Σ f, trivial.V a f u × trivial.V b c f) : trivial.F a b c u l r = 1 :=
  rfl

/-- The vertex weights of the trivial theory are `1`. -/
theorem vertexWeight_trivial (a b c : Unit) : trivial.vertexWeight a b c = 1 := by
  simp [vertexWeight, qdim_trivial]

/-- In the trivial theory a strand across the corner between the root and the first leg does not
change the vertex state. -/
theorem moveL_trivial (o o' : Option (Σ x x', trivial.V () x x')) (h : o.isSome = o'.isSome) :
    trivial.moveL () o o' = 1 := by
  have := subsingleton_fullVertexState_trivial
  rcases o with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> rcases o' with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> simp at h
  · rfl
  · ext i j
    obtain rfl : i = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    obtain rfl : j = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    let _ : ∀ a b c, Unique (trivial.V a b c) := fun _ _ _ => inferInstanceAs (Unique Unit)
    simp only [moveL, Matrix.sum_apply, Fintype.sum_unique, Matrix.single_apply]
    rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    simp [vertexWeight_trivial, F_trivial]

/-- In the trivial theory a strand across the corner between the second leg and the root does not
change the vertex state. -/
theorem moveR_trivial (o o' : Option (Σ x x', trivial.V x (trivial.dual ()) x'))
    (h : o.isSome = o'.isSome) : trivial.moveR () o o' = 1 := by
  have := subsingleton_fullVertexState_trivial
  rcases o with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> rcases o' with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> simp at h
  · rfl
  · ext i j
    obtain rfl : i = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    obtain rfl : j = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    let _ : ∀ a b c, Unique (trivial.V a b c) := fun _ _ _ => inferInstanceAs (Unique Unit)
    simp only [moveR, Matrix.sum_apply, Fintype.sum_unique, Matrix.single_apply]
    rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    simp [vertexWeight_trivial, F_trivial]

/-- In the trivial theory a strand across the corner between the two legs does not change the
vertex state. -/
theorem moveMid_trivial (o : Option (Σ x x', trivial.V x (trivial.dual ()) x'))
    (o' : Option (Σ x x', trivial.V () x x')) (h : o.isSome = o'.isSome) :
    trivial.moveMid () o o' = 1 := by
  have := subsingleton_fullVertexState_trivial
  rcases o with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> rcases o' with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> simp at h
  · rfl
  · ext i j
    obtain rfl : i = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    obtain rfl : j = ⟨(), (), (), ()⟩ := Subsingleton.elim _ _
    let _ : ∀ a b c, Unique (trivial.V a b c) := fun _ _ _ => inferInstanceAs (Unique Unit)
    simp only [moveMid, Matrix.sum_apply, Fintype.sum_unique, Matrix.single_apply]
    rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    simp [vertexWeight_trivial, qdim_trivial, F_trivial]

variable [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- In the trivial theory every configuration is admissible at every vertex. -/
theorem isFullAdmissibleAt_trivial (c : (x : E ⊕ V) → trivial.FullSiteBasis x) (v : V) :
    trivial.IsFullAdmissibleAt Γ dir c v :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

/-- At the root `r` of a vertex of a trivalent map with a branching, a loop in a face passes the
three corners consistently: the face on the left of the first leg is the face on the left of the
root, the face on the right of the first leg is the face on the left of the second leg, and the
face on the right of the second leg is the face on the right of the root. -/
theorem face_legs_of_isRoot {D V E F : Type*} [Fintype D] [DecidableEq D]
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (r : D) (hr : Γ.IsRoot dir r) :
    Γ.face (dir (Γ.edge (Γ.firstLeg dir r))) = Γ.face (dir (Γ.edge r)) ∧
      Γ.face (Γ.flip (dir (Γ.edge (Γ.firstLeg dir r)))) =
        Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) ∧
      Γ.face (Γ.flip (dir (Γ.edge (Γ.secondLeg dir r)))) = Γ.face (Γ.flip (dir (Γ.edge r))) := by
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir.1 (Γ.edge d)).symm
  have hface : ∀ d, Γ.face (Γ.flip (Γ.rot d)) = Γ.face d := fun d => by
    rw [face_flip_eq, Equiv.symm_apply_apply]
  have h3 : Γ.rot (Γ.rot (Γ.rot r)) = r := (hΓ r).1
  unfold firstLeg secondLeg
  by_cases h : dir (Γ.edge r) = r
  · have h1 : dir (Γ.edge (Γ.rot r)) = Γ.flip (Γ.rot r) :=
      (hor _).resolve_left (hr.1.1 h)
    have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.flip (Γ.rot (Γ.rot r)) :=
      (hor _).resolve_left (hr.2.1 h)
    rw [if_pos h, if_pos h, h, h1, h2, Γ.flip_flip, Γ.flip_flip, hface, hface]
    refine ⟨rfl, rfl, ?_⟩
    rw [← hface (Γ.rot (Γ.rot r)), h3]
  · have h0 : dir (Γ.edge r) = Γ.flip r := (hor _).resolve_left h
    have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by
      by_contra hne
      exact h (hr.1.2 hne)
    have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := by
      by_contra hne
      exact h (hr.2.2 hne)
    rw [if_neg h, if_neg h, h0, h1, h2, Γ.flip_flip, hface, hface]
    refine ⟨?_, rfl, rfl⟩
    rw [← hface (Γ.rot (Γ.rot r)), h3]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- In the trivial theory on a trivalent map with a branching, every operator `B_p^s` is the
identity. -/
theorem fullLoopOp_trivial [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) :
    trivial.fullLoopOp Γ dir p () = 1 := by
  have hsub : Subsingleton ((x : E ⊕ V) → trivial.FullSiteBasis x) := subsingleton_config_trivial
  set Ψ₀ : E → Option (Σ x x', trivial.V () x x') ×
      Option (Σ x x', trivial.V x (trivial.dual ()) x') := fun e =>
    (if Γ.face (dir e) = p then some ⟨(), (), ()⟩ else none,
      if Γ.face (Γ.flip (dir e)) = p then some ⟨(), (), ()⟩ else none) with hΨ₀
  have key : ∀ (c c' : (x : E ⊕ V) → trivial.FullSiteBasis x)
      (Ψ : E → Option (Σ x x', trivial.V () x x') ×
        Option (Σ x x', trivial.V x (trivial.dual ()) x')),
      (∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          trivial.FusesTo () (Ψ e).1 (Ψ e).2 (trivial.fullEdgeLabel c e)
              (trivial.fullEdgeLabel c' e)) ↔
        Ψ = Ψ₀ := by
    intro c c' Ψ
    constructor
    · intro h
      funext e
      obtain ⟨h1, h2, -⟩ := h e
      refine Prod.ext ?_ ?_
      · rcases hΨ : (Ψ e).1 with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> simp [hΨ] at h1 <;> simp [hΨ₀, h1]
      · rcases hΨ : (Ψ e).2 with _ | ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> simp [hΨ] at h2 <;> simp [hΨ₀, h2]
    · rintro rfl e
      refine ⟨?_, ?_, ?_⟩
      · simp only [hΨ₀]
        split_ifs <;> simp_all
      · simp only [hΨ₀]
        split_ifs <;> simp_all
      · unfold FusesTo
        split <;> simp
  have hmove : ∀ r, Γ.IsRoot dir r → trivial.vertexMove () Γ dir Ψ₀ r = 1 := by
    intro r hr
    obtain ⟨f1, f2, f3⟩ := face_legs_of_isRoot Γ dir hΓ hdir r hr
    have hL : trivial.moveL () (Ψ₀ (Γ.edge (Γ.firstLeg dir r))).1 (Ψ₀ (Γ.edge r)).1 = 1 := by
      apply moveL_trivial
      simp only [hΨ₀, f1]
    have hM : trivial.moveMid () (Ψ₀ (Γ.edge (Γ.firstLeg dir r))).2
        (Ψ₀ (Γ.edge (Γ.secondLeg dir r))).1 = 1 := by
      apply moveMid_trivial
      simp only [hΨ₀, f2]
    have hR : trivial.moveR () (Ψ₀ (Γ.edge (Γ.secondLeg dir r))).2 (Ψ₀ (Γ.edge r)).2 = 1 := by
      apply moveR_trivial
      simp only [hΨ₀, f3]
    unfold vertexMove
    rw [hL, hM, hR, mul_one, mul_one, Matrix.map_one star (star_zero _) (star_one _), ite_self]
  unfold fullLoopOp
  have hmat : (Matrix.of fun c' c : (x : E ⊕ V) → trivial.FullSiteBasis x =>
      if ∀ d, Γ.face d = p → trivial.IsFullAdmissibleAt Γ dir c (Γ.vert d) then
        ∑ Ψ : E → Option (Σ x x', trivial.V () x x') ×
            Option (Σ x x', trivial.V x (trivial.dual ()) x'),
          if ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
              ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
                trivial.FusesTo () (Ψ e).1 (Ψ e).2 (trivial.fullEdgeLabel c e)
                  (trivial.fullEdgeLabel c' e) then
            ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
              trivial.vertexMove () Γ dir Ψ r (trivial.fullVertexState c' (Γ.vert r))
                (trivial.fullVertexState c (Γ.vert r))
          else 0
      else (0 : ℂ)) = 1 := by
    ext c' c
    obtain rfl : c' = c := Subsingleton.elim _ _
    rw [Matrix.of_apply, Matrix.one_apply_eq,
      if_pos fun d _ => isFullAdmissibleAt_trivial Γ dir c' (Γ.vert d)]
    rw [Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun h => hne ((key c' c' Ψ).1 h)), if_pos ((key c' c' Ψ₀).2 rfl)]
    refine Finset.prod_eq_one fun r hr => ?_
    rw [hmove r (Finset.mem_filter.1 hr).2, Matrix.one_apply_eq]
  rw [hmat, map_one]

end Trivial

section Moves

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The entries of `moveL`: the coefficient of the state `x' ∈ V a' b c'` in the image of the
state `x ∈ V a b c` is the ratio of the vertex weights times the conjugate F-symbol. -/
theorem moveL_apply (s : M) {a a' b c c' : M} (ψa : T.V s a a') (ψc : T.V s c c')
    (x : T.V a b c) (x' : T.V a' b c') :
    T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) ⟨a', b, c', x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) *
        star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) := by
  simp only [moveL, Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x' (Finset.mem_univ _), Matrix.single_apply_same]
  · intro y _ hy
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.1)
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.2)
  · intro b' _ hb
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hb (by simpa using h.2 : b' = b ∧ _).1

/-- The entries of `moveR`: the coefficient of the state `x' ∈ V a b' c'` in the image of the
state `x ∈ V a b c` is the ratio of the vertex weights times the F-symbol. -/
theorem moveR_apply (s : M) {a b b' c c' : M} (χb : T.V b (T.dual s) b')
    (χc : T.V c (T.dual s) c') (x : T.V a b c) (x' : T.V a b' c') :
    T.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) ⟨a, b', c', x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) *
        T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩ := by
  simp only [moveR, Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x' (Finset.mem_univ _), Matrix.single_apply_same]
  · intro y _ hy
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.1)
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.2)
  · intro a' _ ha
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => ha (by simpa using h.2 : a' = a ∧ _).1

/-- The entries of `moveMid`: the coefficient of the state `x' ∈ V a' b' c` in the image of the
state `x ∈ V a b c`. -/
theorem moveMid_apply (s : M) {a a' b b' c : M} (χa : T.V a (T.dual s) a') (ψb : T.V s b b')
    (x : T.V a b c) (x' : T.V a' b' c) :
    T.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) ⟨a', b', c, x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s) : ℝ) *
        ∑ χ : T.V (T.dual s) b' b,
          T.F (T.dual s) s b b ⟨T.one, T.cupRev s, T.unitR b⟩ ⟨b', χ, ψb⟩ *
            star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) := by
  simp only [moveMid, Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x' (Finset.mem_univ _), Matrix.single_apply_same]
  · intro y _ hy
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.1)
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using h.2)
  · intro c' _ hc
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hc (by simpa using h.2 : c' = c ∧ _).1

end Moves

section Support

variable {M : Type u} [Fintype M] [DecidableEq M] {D : Type u} {V E F : Type*} [Fintype D]
  [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The operator `B_p^s` absorbs the vertex projection of every vertex of the face `p`. -/
theorem fullLoopOp_mul_fullVertexProj [DecidableEq F] (p : F) (s : M) (d : D) (hd : Γ.face d = p) :
    T.fullLoopOp Γ dir p s * T.fullVertexProj Γ dir (Γ.vert d) = T.fullLoopOp Γ dir p s := by
  unfold fullLoopOp fullVertexProj
  rw [← map_mul]
  congr 1
  ext c' c
  rw [Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : T.IsFullAdmissibleAt Γ dir c (Γ.vert d)
  · rw [if_pos h, mul_one]
  · rw [if_neg h, mul_zero, if_neg fun hall => h (hall d hd)]

/-- The plaquette operator `B_p` absorbs the vertex projection of every vertex of the face `p`:
it is supported on the subspace on which the vertex constraints around `p` hold. -/
theorem fullPlaquetteOp_mul_fullVertexProj [DecidableEq F] (p : F) (d : D) (hd : Γ.face d = p) :
    T.fullPlaquetteOp Γ dir p * T.fullVertexProj Γ dir (Γ.vert d) = T.fullPlaquetteOp Γ dir p := by
  unfold fullPlaquetteOp
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 2
  funext s
  rw [smul_mul_assoc, fullLoopOp_mul_fullVertexProj T Γ dir p s d hd]

/-- The operator `B_p^s` does not change the label of an edge that has the face `p` on neither
side: its matrix entries between configurations with different labels on such an edge vanish. -/
theorem fullLoopOp_apply_of_fullEdgeLabel_ne [DecidableEq F] (p : F) (s : M)
    (c c' : (x : E ⊕ V) → T.FullSiteBasis x) (e : E) (h1 : Γ.face (dir e) ≠ p)
    (h2 : Γ.face (Γ.flip (dir e)) ≠ p) (hne : T.fullEdgeLabel c e ≠ T.fullEdgeLabel c' e) :
    (T.fullLoopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' = 0 := by
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c' c = 0
  rw [Matrix.of_apply]
  split_ifs
  · refine Finset.sum_eq_zero fun Ψ _ => if_neg fun h => ?_
    obtain ⟨g1, g2, g3⟩ := h e
    have n1 : (Ψ e).1 = none := Option.not_isSome_iff_eq_none.1 fun hs => h1 (g1.1 hs)
    have n2 : (Ψ e).2 = none := Option.not_isSome_iff_eq_none.1 fun hs => h2 (g2.1 hs)
    rw [n1, n2] at g3
    exact hne g3
  · rfl

end Support

section MultiplicityFree

variable {M : Type u} [Fintype M] [DecidableEq M] {D : Type u} {V E F : Type*} [Fintype D]
  [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The basis vector of a configuration is fixed by the vertex projection exactly when the
configuration is admissible at the vertex. -/
theorem fullVertexProj_single_eq_iff (v : V) (c : (x : E ⊕ V) → T.FullSiteBasis x) :
    T.fullVertexProj Γ dir v (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 ↔
      T.IsFullAdmissibleAt Γ dir c v := by
  rw [fullVertexProj_single]
  constructor
  · intro h
    by_contra hn
    rw [if_neg hn] at h
    have h1 := congrArg (fun x => x.ofLp c) h
    simp at h1
  · intro h
    rw [if_pos h]

end MultiplicityFree

section ThetaSphere

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- On the theta graph with the edges `0` and `1` leaving the vertex `0` and the edge `2`
entering it, a configuration is admissible at a vertex exactly when the state of the vertex
splits the label of the edge `2` into the labels of the edges `1` and `0`, in this order. -/
theorem isFullAdmissibleAt_thetaSphere (c : (x : Fin 3 ⊕ Fin 2) → T.FullSiteBasis x) (v : Fin 2) :
    T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v ↔
      (T.fullVertexState c v).1 = T.fullEdgeLabel c 1 ∧ (T.fullVertexState c v).2.1 =
          T.fullEdgeLabel c 0 ∧
        (T.fullVertexState c v).2.2.1 = T.fullEdgeLabel c 2 := by
  unfold IsFullAdmissibleAt
  constructor
  · intro h
    fin_cases v
    · exact h 2 (by decide) (by decide)
    · exact h 5 (by decide) (by decide)
  · intro h r hr hroot
    fin_cases v <;> fin_cases r <;>
      first
        | exact h
        | exact absurd hr (by decide)
        | exact absurd hroot (by decide)

/-- The vacuum configuration of the theta graph: every edge carries the vacuum, and both vertices
are in the vacuum state. -/
def vacuumConfig : (x : Fin 3 ⊕ Fin 2) → T.FullSiteBasis x
  | Sum.inl _ => T.one
  | Sum.inr _ => (⟨T.one, T.one, T.one, T.unitR T.one⟩ : Σ a b c, T.V a b c)

/-- The configuration of the theta graph with a loop with label `s` around the face `1`: the
edges `1` and `2` on the boundary of that face carry `s`, the edge `0` the vacuum, and both
vertices are in the state that splits `s` into `s` and the vacuum. -/
def loopConfig (s : M) : (x : Fin 3 ⊕ Fin 2) → T.FullSiteBasis x
  | Sum.inl e => (![T.one, s, s] e : M)
  | Sum.inr _ => (⟨s, T.one, s, T.unitL s⟩ : Σ a b c, T.V a b c)

/-- The fusion of a loop with label `s` in the face `1` of the theta graph into the vacuum: on the
left of the edges `1` and `2`, each time by the unit vector of `V s one s`. -/
def loopFusion (s : M) :
    Fin 3 → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x') :=
  ![(none, none), (some ⟨T.one, s, T.unitL s⟩, none), (some ⟨T.one, s, T.unitL s⟩, none)]

/-- The vertex weight of a state with the vacuum on the second leg is `1`. -/
theorem vertexWeight_one_right (a : M) : T.vertexWeight a T.one a = 1 := by
  have h : T.qdim a ≠ 0 := (lt_of_lt_of_le one_pos (BasicTest.one_le_qdim T a)).ne'
  unfold vertexWeight
  rw [BasicTest.qdim_one, mul_one, div_self h, Real.sqrt_one, Real.sqrt_one]

/-- On the theta graph, the matrix entry of `B_p^s` for the face `1` from the vacuum
configuration to the configuration with an `s`-loop around that face is `1`: the operator
`B_p^s` creates a loop with label `s`. -/
theorem fullLoopOp_thetaSphere_vacuumConfig (s : M) :
    (T.fullLoopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = 1 := by
  have hguard : ∀ d, thetaSphere.face d = 1 →
      T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] (vacuumConfig T) (thetaSphere.vert d) :=
    fun d _ => (isFullAdmissibleAt_thetaSphere T _ _).2 ⟨rfl, rfl, rfl⟩
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          T.FusesTo s (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel (vacuumConfig T) e)
            (T.fullEdgeLabel (loopConfig T s) e)) → Ψ = loopFusion T s := by
    intro Ψ h
    funext e
    fin_cases e
    · obtain ⟨h1, h2, -⟩ := h 0
      refine Prod.ext ?_ ?_
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    · obtain ⟨h1, h2, h3⟩ := h 1
      have hn : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = T.one ∧ x' = s := h3
      refine Prod.ext (hψ.trans ?_) hn
      rw [T.unitL_unique _ ψ]
      rfl
    · obtain ⟨h1, h2, h3⟩ := h 2
      have hn : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = T.one ∧ x' = s := h3
      refine Prod.ext (hψ.trans ?_) hn
      rw [T.unitL_unique _ ψ]
      rfl
  have hcond : ∀ e, ((loopFusion T s e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
      ((loopFusion T s e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
        T.FusesTo s (loopFusion T s e).1 (loopFusion T s e).2 (T.fullEdgeLabel (vacuumConfig T) e)
          (T.fullEdgeLabel (loopConfig T s) e) := by
    intro e
    fin_cases e
    · exact ⟨iff_of_false (by simp [loopFusion]) (by decide),
        iff_of_false (by simp [loopFusion]) (by decide), rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [loopFusion]) (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [loopFusion]) (by decide),
        rfl, rfl⟩
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hentry : T.moveL s (some ⟨T.one, s, T.unitL s⟩) (some ⟨T.one, s, T.unitL s⟩)
      ⟨s, T.one, s, T.unitL s⟩ ⟨T.one, T.one, T.one, T.unitR T.one⟩ = 1 := by
    rw [moveL_apply, T.triangle s T.one s (T.unitL s), vertexWeight_one_right,
      vertexWeight_one_right]
    simp
  have hmove : T.moveR s none none * T.moveMid s none none *
      T.moveL s (some ⟨T.one, s, T.unitL s⟩) (some ⟨T.one, s, T.unitL s⟩) =
        T.moveL s (some ⟨T.one, s, T.unitL s⟩) (some ⟨T.one, s, T.unitL s⟩) := by
    rw [show T.moveR s none none = 1 from rfl, show T.moveMid s none none = 1 from rfl, one_mul,
      one_mul]
  have h2 : T.vertexMove s thetaSphere ![0, 1, 5] (loopFusion T s) 2
      (T.fullVertexState (loopConfig T s) (thetaSphere.vert 2))
      (T.fullVertexState (vacuumConfig T) (thetaSphere.vert 2)) = 1 := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ =>
      A ⟨s, T.one, s, T.unitL s⟩ ⟨T.one, T.one, T.one, T.unitR T.one⟩) hmove).trans hentry
  have h5 : T.vertexMove s thetaSphere ![0, 1, 5] (loopFusion T s) 5
      (T.fullVertexState (loopConfig T s) (thetaSphere.vert 5))
      (T.fullVertexState (vacuumConfig T) (thetaSphere.vert 5)) = 1 := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    refine (congrArg (fun A : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ =>
      star (A ⟨s, T.one, s, T.unitL s⟩ ⟨T.one, T.one, T.one, T.unitR T.one⟩)) hmove).trans ?_
    rw [hentry, star_one]
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) (loopConfig T s) (vacuumConfig T) = 1
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_eq_single_of_mem (loopFusion T s) (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide), h2, h5, one_mul]

/-- On the theta graph, `B_p^t` for the face `1` has no matrix entry from the vacuum
configuration to the configuration with an `s`-loop for a label `s` other than `t`. -/
theorem fullLoopOp_thetaSphere_vacuumConfig_of_ne (s t : M) (hts : t ≠ s) :
    (T.fullLoopOp thetaSphere ![0, 1, 5] 1 t (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = 0 := by
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) (loopConfig T s) (vacuumConfig T) = 0
  rw [Matrix.of_apply]
  split_ifs
  · refine Finset.sum_eq_zero fun Ψ _ => if_neg fun h => ?_
    obtain ⟨h1, h2, h3⟩ := h 1
    have hn : (Ψ 1).2 = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
    rw [hψ, hn] at h3
    obtain ⟨rfl, rfl⟩ : x = T.one ∧ x' = s := h3
    exact hts (T.vacuum_right t _ ψ)
  · rfl

/-- On the theta graph, the matrix entry of the plaquette operator of the face `1` from the
vacuum configuration to the configuration with an `s`-loop around that face is `d_s / D²`, the
quantum dimension of `s` over the sum of the squares of all quantum dimensions. -/
theorem fullPlaquetteOp_thetaSphere_vacuumConfig (s : M) :
    (T.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) := by
  have hsum : ∑ t, (T.qdim t : ℂ) * (T.fullLoopOp thetaSphere ![0, 1, 5] 1 t
      (EuclideanSpace.single (vacuumConfig T) 1)).ofLp (loopConfig T s) = (T.qdim s : ℂ) := by
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) fun t _ hts => by
      rw [fullLoopOp_thetaSphere_vacuumConfig_of_ne T s t hts, mul_zero],
      fullLoopOp_thetaSphere_vacuumConfig, mul_one]
  unfold fullPlaquetteOp
  simp only [_root_.smul_apply, _root_.sum_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [hsum, Complex.ofReal_div, div_eq_inv_mul]

/-- For the Ising theory on the theta graph, the matrix entry of the plaquette operator from the
vacuum configuration to the configuration with a vortex loop is `√2 / 4`. -/
theorem fullPlaquetteOp_thetaSphere_vacuumConfig_ising :
    (ising.fullPlaquetteOp thetaSphere ![0, 1, 5] 1
      (EuclideanSpace.single (vacuumConfig ising) 1)).ofLp (loopConfig ising Anyon.Ising.σ) =
        ((√2 / 4 : ℝ) : ℂ) := by
  rw [fullPlaquetteOp_thetaSphere_vacuumConfig]
  have h : (∑ t, ising.qdim t * ising.qdim t) = 4 := by
    rw [show (Finset.univ : Finset Anyon.Ising) = {Anyon.Ising.one, Anyon.Ising.ε, Anyon.Ising.σ}
      from rfl]
    simp [qdim_ising]
    norm_num
  rw [h, qdim_ising, if_pos rfl]

/-- The configuration of the Ising theory on the theta graph with the labels `a`, `b`, `c` on the
edges `1`, `0`, `2`, for a fusion channel `c` of `a` and `b`, and with both vertices in the state
that splits `c` into `a` and `b`. -/
def isingConfig (a b c : Anyon.Ising) (h : Anyon.Ising.fusion a b c) :
    (x : Fin 3 ⊕ Fin 2) → ising.FullSiteBasis x
  | Sum.inl e => (![b, a, c] e : Anyon.Ising)
  | Sum.inr _ => (⟨a, b, c, PLift.up h⟩ : Σ a b c, ising.V a b c)

/-- For the Ising theory on the theta graph, start from the configuration with two vortices
fusing to the vacuum, and let `B_p^σ` insert a vortex loop in the face `2`, which lies on the
right of the edges `0` and `2`. The edge `0` then carries the vacuum or the fermion, the edge `2`
a vortex, and either matrix entry is `√2 / 2`: at both vertices the loop crosses the corner
between the second leg and the root. -/
theorem fullLoopOp_thetaSphere_ising_two (b' : Anyon.Ising) (hb : b' ≠ Anyon.Ising.σ)
    (h : Anyon.Ising.fusion Anyon.Ising.σ b' Anyon.Ising.σ) :
    (ising.fullLoopOp thetaSphere ![0, 1, 5] 2 Anyon.Ising.σ
      (EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one
        (by decide)) 1)).ofLp (isingConfig Anyon.Ising.σ b' Anyon.Ising.σ h) =
      ((√2 / 2 : ℝ) : ℂ) := by
  have hσσ : Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ b' := by
    revert hb
    cases b' <;> decide
  set c₀ := isingConfig Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one (by decide) with hc₀
  set c₁ := isingConfig Anyon.Ising.σ b' Anyon.Ising.σ h with hc₁
  set Ψ₀ : Fin 3 → Option (Σ x x', ising.V Anyon.Ising.σ x x') ×
      Option (Σ x x', ising.V x (ising.dual Anyon.Ising.σ) x') :=
    ![(none, some ⟨Anyon.Ising.σ, b', PLift.up hσσ⟩), (none, none),
      (none, some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩)] with hΨ₀
  have hguard : ∀ d, thetaSphere.face d = 2 →
      ising.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c₀ (thetaSphere.vert d) :=
    fun d _ => (isFullAdmissibleAt_thetaSphere ising _ _).2 ⟨rfl, rfl, rfl⟩
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', ising.V Anyon.Ising.σ x x') ×
      Option (Σ x x', ising.V x (ising.dual Anyon.Ising.σ) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
          ising.FusesTo Anyon.Ising.σ (Ψ e).1 (Ψ e).2 (ising.fullEdgeLabel c₀ e)
            (ising.fullEdgeLabel c₁ e)) → Ψ = Ψ₀ := by
    intro Ψ h
    funext e
    fin_cases e
    · obtain ⟨h1, h2, h3⟩ := h 0
      have hn : (Ψ 0).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = Anyon.Ising.σ ∧ x' = b' := h3
      exact Prod.ext hn hχ
    · obtain ⟨h1, h2, -⟩ := h 1
      refine Prod.ext ?_ ?_
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    · obtain ⟨h1, h2, h3⟩ := h 2
      have hn : (Ψ 2).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = Anyon.Ising.one ∧ x' = Anyon.Ising.σ := h3
      exact Prod.ext hn hχ
  have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
      ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
        ising.FusesTo Anyon.Ising.σ (Ψ₀ e).1 (Ψ₀ e).2 (ising.fullEdgeLabel c₀ e)
          (ising.fullEdgeLabel c₁ e) := by
    intro e
    fin_cases e
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
        iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
        rfl, rfl⟩
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hF : ising.F Anyon.Ising.σ Anyon.Ising.σ (ising.dual Anyon.Ising.σ) Anyon.Ising.σ
      ⟨Anyon.Ising.one, PLift.up (by decide), PLift.up (by decide)⟩
      ⟨b', PLift.up h, PLift.up hσσ⟩ = ((1 / √2 : ℝ) : ℂ) := by
    change Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ
      Anyon.Ising.one b' = _
    revert hb
    cases b' <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]
  have hw : ising.vertexWeight Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one /
      ising.vertexWeight Anyon.Ising.σ b' Anyon.Ising.σ = √(√2) := by
    simp [vertexWeight, qdim_ising, hb]
  have hentry : ising.moveR Anyon.Ising.σ (some ⟨Anyon.Ising.σ, b', PLift.up hσσ⟩)
      (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩)
      ⟨Anyon.Ising.σ, b', Anyon.Ising.σ, PLift.up h⟩
      ⟨Anyon.Ising.σ, Anyon.Ising.σ, Anyon.Ising.one, PLift.up (by decide)⟩ =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    refine (moveR_apply ising Anyon.Ising.σ (a := Anyon.Ising.σ) (b := Anyon.Ising.σ)
      (b' := b') (c := Anyon.Ising.one) (c' := Anyon.Ising.σ) (PLift.up hσσ)
      (PLift.up (by decide)) (PLift.up (by decide)) (PLift.up h)).trans ?_
    rw [hF, hw, ← Complex.ofReal_mul]
    congr 1
    ring
  have hmove : ising.moveR Anyon.Ising.σ (some ⟨Anyon.Ising.σ, b', PLift.up hσσ⟩)
        (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩) *
      ising.moveMid Anyon.Ising.σ none none * ising.moveL Anyon.Ising.σ none none =
      ising.moveR Anyon.Ising.σ (some ⟨Anyon.Ising.σ, b', PLift.up hσσ⟩)
        (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩) := by
    rw [show ising.moveL Anyon.Ising.σ none none = 1 from rfl,
      show ising.moveMid Anyon.Ising.σ none none = 1 from rfl, mul_one, mul_one]
  have h2 : ising.vertexMove Anyon.Ising.σ thetaSphere ![0, 1, 5] Ψ₀ 2
      (ising.fullVertexState c₁ (thetaSphere.vert 2))
          (ising.fullVertexState c₀ (thetaSphere.vert 2)) =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ =>
      A ⟨Anyon.Ising.σ, b', Anyon.Ising.σ, PLift.up h⟩
        ⟨Anyon.Ising.σ, Anyon.Ising.σ, Anyon.Ising.one, PLift.up (by decide)⟩) hmove).trans hentry
  have h5 : ising.vertexMove Anyon.Ising.σ thetaSphere ![0, 1, 5] Ψ₀ 5
      (ising.fullVertexState c₁ (thetaSphere.vert 5))
          (ising.fullVertexState c₀ (thetaSphere.vert 5)) =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    refine (congrArg (fun A : Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ =>
      star (A ⟨Anyon.Ising.σ, b', Anyon.Ising.σ, PLift.up h⟩
        ⟨Anyon.Ising.σ, Anyon.Ising.σ, Anyon.Ising.one, PLift.up (by decide)⟩)) hmove).trans ?_
    rw [hentry, Complex.star_def, Complex.conj_ofReal]
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c₁ c₀ = _
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide), h2, h5, ← Complex.ofReal_mul]
  congr 1
  have h1 : √(√2) * √(√2) = √2 := Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ 0 := by positivity
  field_simp
  nlinarith [h1, h2]

/-- For the Ising theory on the theta graph, start from the configuration with a vortex on the
edges `1` and `2` and the vacuum on the edge `0`, and let `B_p^σ` insert a vortex loop in the
face `0`, which lies on the left of the edge `0` and on the right of the edge `1`. The edge `0`
then carries a vortex, the edge `1` the vacuum or the fermion, and either matrix entry is
`√2 / 2`: at both vertices the loop crosses the corner between the two legs, where it turns
around, and the factor `√d_σ` of the turn enters. -/
theorem fullLoopOp_thetaSphere_ising_zero (a' : Anyon.Ising) (ha : a' ≠ Anyon.Ising.σ)
    (h : Anyon.Ising.fusion a' Anyon.Ising.σ Anyon.Ising.σ) :
    (ising.fullLoopOp thetaSphere ![0, 1, 5] 0 Anyon.Ising.σ
      (EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.σ
        (by decide)) 1)).ofLp (isingConfig a' Anyon.Ising.σ Anyon.Ising.σ h) =
      ((√2 / 2 : ℝ) : ℂ) := by
  have hσσ : Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ a' := by
    revert ha
    cases a' <;> decide
  set c₀ := isingConfig Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.σ (by decide) with hc₀
  set c₁ := isingConfig a' Anyon.Ising.σ Anyon.Ising.σ h with hc₁
  set Ψ₀ : Fin 3 → Option (Σ x x', ising.V Anyon.Ising.σ x x') ×
      Option (Σ x x', ising.V x (ising.dual Anyon.Ising.σ) x') :=
    ![(some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩, none),
      (none, some ⟨Anyon.Ising.σ, a', PLift.up hσσ⟩), (none, none)] with hΨ₀
  have hguard : ∀ d, thetaSphere.face d = 0 →
      ising.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c₀ (thetaSphere.vert d) :=
    fun d _ => (isFullAdmissibleAt_thetaSphere ising _ _).2 ⟨rfl, rfl, rfl⟩
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', ising.V Anyon.Ising.σ x x') ×
      Option (Σ x x', ising.V x (ising.dual Anyon.Ising.σ) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
          ising.FusesTo Anyon.Ising.σ (Ψ e).1 (Ψ e).2 (ising.fullEdgeLabel c₀ e)
            (ising.fullEdgeLabel c₁ e)) → Ψ = Ψ₀ := by
    intro Ψ h
    funext e
    fin_cases e
    · obtain ⟨h1, h2, h3⟩ := h 0
      have hn : (Ψ 0).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = Anyon.Ising.one ∧ x' = Anyon.Ising.σ := h3
      exact Prod.ext hψ hn
    · obtain ⟨h1, h2, h3⟩ := h 1
      have hn : (Ψ 1).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = Anyon.Ising.σ ∧ x' = a' := h3
      exact Prod.ext hn hχ
    · obtain ⟨h1, h2, -⟩ := h 2
      refine Prod.ext ?_ ?_
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
  have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
      ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
        ising.FusesTo Anyon.Ising.σ (Ψ₀ e).1 (Ψ₀ e).2 (ising.fullEdgeLabel c₀ e)
          (ising.fullEdgeLabel c₁ e) := by
    intro e
    fin_cases e
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
        iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hsub : Subsingleton (ising.V (ising.dual Anyon.Ising.σ) Anyon.Ising.σ Anyon.Ising.one) :=
    inferInstanceAs (Subsingleton (PLift _))
  have hF1 : ising.F (ising.dual Anyon.Ising.σ) Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.one
      ⟨ising.one, ising.cupRev Anyon.Ising.σ, ising.unitR Anyon.Ising.one⟩
      ⟨Anyon.Ising.σ, PLift.up (by decide), PLift.up (by decide)⟩ = 1 := by
    change Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.one
      Anyon.Ising.one Anyon.Ising.σ = _
    simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]
  have hF2 : ising.F Anyon.Ising.σ (ising.dual Anyon.Ising.σ) Anyon.Ising.σ Anyon.Ising.σ
      ⟨a', PLift.up hσσ, PLift.up h⟩
      ⟨Anyon.Ising.one, PLift.up (by decide), PLift.up (by decide)⟩ = ((1 / √2 : ℝ) : ℂ) := by
    change Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ a'
      Anyon.Ising.one = _
    revert ha
    cases a' <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]
  have hw : ising.vertexWeight Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.σ /
      ising.vertexWeight a' Anyon.Ising.σ Anyon.Ising.σ * √(ising.qdim Anyon.Ising.σ) =
        √(√2) := by
    simp [vertexWeight, qdim_ising, ha]
  have hentry : ising.moveMid Anyon.Ising.σ (some ⟨Anyon.Ising.σ, a', PLift.up hσσ⟩)
      (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩)
      ⟨a', Anyon.Ising.σ, Anyon.Ising.σ, PLift.up h⟩
      ⟨Anyon.Ising.σ, Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩ =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    refine (moveMid_apply ising Anyon.Ising.σ (a := Anyon.Ising.σ) (a' := a')
      (b := Anyon.Ising.one) (b' := Anyon.Ising.σ) (c := Anyon.Ising.σ) (PLift.up hσσ)
      (PLift.up (by decide)) (PLift.up (by decide)) (PLift.up h)).trans ?_
    have hsum : ∀ f : ising.V (ising.dual Anyon.Ising.σ) Anyon.Ising.σ Anyon.Ising.one → ℂ,
        ∑ χ, f χ = f (PLift.up (by decide)) := fun f => Fintype.sum_subsingleton f _
    rw [hsum, hF1, hF2, hw, one_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    ring
  have hmove : ising.moveR Anyon.Ising.σ none none *
      ising.moveMid Anyon.Ising.σ (some ⟨Anyon.Ising.σ, a', PLift.up hσσ⟩)
        (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩) *
      ising.moveL Anyon.Ising.σ none none =
      ising.moveMid Anyon.Ising.σ (some ⟨Anyon.Ising.σ, a', PLift.up hσσ⟩)
        (some ⟨Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩) := by
    rw [show ising.moveL Anyon.Ising.σ none none = 1 from rfl,
      show ising.moveR Anyon.Ising.σ none none = 1 from rfl, one_mul, mul_one]
  have h2 : ising.vertexMove Anyon.Ising.σ thetaSphere ![0, 1, 5] Ψ₀ 2
      (ising.fullVertexState c₁ (thetaSphere.vert 2))
          (ising.fullVertexState c₀ (thetaSphere.vert 2)) =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ =>
      A ⟨a', Anyon.Ising.σ, Anyon.Ising.σ, PLift.up h⟩
        ⟨Anyon.Ising.σ, Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩) hmove).trans hentry
  have h5 : ising.vertexMove Anyon.Ising.σ thetaSphere ![0, 1, 5] Ψ₀ 5
      (ising.fullVertexState c₁ (thetaSphere.vert 5))
          (ising.fullVertexState c₀ (thetaSphere.vert 5)) =
        ((√(√2) / √2 : ℝ) : ℂ) := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    refine (congrArg (fun A : Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ =>
      star (A ⟨a', Anyon.Ising.σ, Anyon.Ising.σ, PLift.up h⟩
        ⟨Anyon.Ising.σ, Anyon.Ising.one, Anyon.Ising.σ, PLift.up (by decide)⟩)) hmove).trans ?_
    rw [hentry, Complex.star_def, Complex.conj_ofReal]
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c₁ c₀ = _
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide), h2, h5, ← Complex.ofReal_mul]
  congr 1
  have h1 : √(√2) * √(√2) = √2 := Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ 0 := by positivity
  field_simp
  nlinarith [h1, h2]

end ThetaSphere

section VacuumLoop

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The sum of the diagonal matrix units at the values of an injective map is the diagonal
projection onto the range of the map. -/
theorem sum_single_eq_diagonal {κ n : Type*} [Fintype κ] [DecidableEq n] (ι : κ → n)
    (hι : Function.Injective ι) (P : n → Prop) [DecidablePred P] (hP : ∀ y, P y ↔ ∃ k, ι k = y) :
    ∑ k, Matrix.single (ι k) (ι k) (1 : ℂ) = Matrix.diagonal fun y => if P y then 1 else 0 := by
  classical
  ext y' y
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.single_apply]
  by_cases hy : y' = y
  · subst hy
    rw [if_pos rfl]
    by_cases hPy : P y'
    · obtain ⟨k, rfl⟩ := (hP y').1 hPy
      rw [if_pos hPy, Finset.sum_eq_single k]
      · rw [if_pos ⟨rfl, rfl⟩]
      · intro k' _ hk'
        rw [if_neg fun h => hk' (hι h.1)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hPy]
      exact Finset.sum_eq_zero fun k _ => if_neg fun h => hPy ((hP y').2 ⟨k, h.1⟩)
  · rw [if_neg hy]
    exact Finset.sum_eq_zero fun k _ => if_neg fun h => hy (h.1.symm.trans h.2)

/-- The weight of a vertex state is not zero. -/
theorem vertexWeight_ne_zero (a b c : M) : T.vertexWeight a b c ≠ 0 := by
  have ha := BasicTest.one_le_qdim T a
  have hb := BasicTest.one_le_qdim T b
  have hc := BasicTest.one_le_qdim T c
  unfold vertexWeight
  have : 0 < T.qdim a * T.qdim b / T.qdim c := by positivity
  exact (Real.sqrt_pos.2 (Real.sqrt_pos.2 this)).ne'

/-- The matrix `moveL` when the strand is fused into both edges. -/
theorem moveL_some (s a a' c c' : M) (ψa : T.V s a a') (ψc : T.V s c c') :
    T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) =
      ∑ b : M, ∑ x : T.V a b c, ∑ x' : T.V a' b c',
        Matrix.single (⟨a', b, c', x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) *
            star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩)) :=
  rfl

/-- A loop with the vacuum label that crosses the corner between the root and the first leg
does nothing: the matrix `moveL` for the units is the projection onto the vertex states whose
first label and whose root label are the labels of the two edges. -/
theorem moveL_one (a c : M) :
    T.moveL T.one (some ⟨a, a, T.unitR a⟩) (some ⟨c, c, T.unitR c⟩) =
      Matrix.diagonal fun y => if y.1 = a ∧ y.2.2.1 = c then 1 else 0 := by
  classical
  rw [moveL_some]
  have h : ∀ (b : M) (x : T.V a b c), ∑ x' : T.V a b c,
      Matrix.single (⟨a, b, c, x'⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        ((T.vertexWeight a b c / T.vertexWeight a b c : ℝ) *
          star (T.F T.one a b c ⟨a, T.unitR a, x'⟩ ⟨c, T.unitR c, x⟩)) =
      Matrix.single (⟨a, b, c, x⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        (1 : ℂ) := by
    intro b x
    rw [Finset.sum_eq_single x]
    · rw [BasicTest.F_vacuum_left, if_pos rfl, div_self (vertexWeight_ne_zero T a b c)]
      simp
    · intro x' _ hx'
      rw [BasicTest.F_vacuum_left, if_neg hx']
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h]
  refine (Fintype.sum_sigma (fun k : Σ b, T.V a b c =>
    Matrix.single (⟨a, k.1, c, k.2⟩ : Σ a b c, T.V a b c)
      (⟨a, k.1, c, k.2⟩ : Σ a b c, T.V a b c) (1 : ℂ))).symm.trans ?_
  refine sum_single_eq_diagonal _ ?_ _ ?_
  · rintro ⟨b, x⟩ ⟨b', x'⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h
    rw [h]
  · rintro ⟨a', b', c', x'⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨b', x'⟩, rfl⟩
    · rintro ⟨⟨b, x⟩, h⟩
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg (fun y : Σ a b c, T.V a b c => y.2.2.1) h
      exact ⟨h1.symm, h2.symm⟩

/-- The matrix `moveR` when the strand is fused into both edges. -/
theorem moveR_some (s b b' c c' : M) (χb : T.V b (T.dual s) b') (χc : T.V c (T.dual s) c') :
    T.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) =
      ∑ a : M, ∑ x : T.V a b c, ∑ x' : T.V a b' c',
        Matrix.single (⟨a, b', c', x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) *
            T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩) :=
  rfl

/-- A loop with the vacuum label that crosses the corner between the second leg and the root
does nothing: the matrix `moveR` is the projection onto the vertex states whose second label
and whose root label are the labels of the two edges. -/
theorem moveR_one (b c : M) (χb : T.V b (T.dual T.one) b) (χc : T.V c (T.dual T.one) c) :
    T.moveR T.one (some ⟨b, b, χb⟩) (some ⟨c, c, χc⟩) =
      Matrix.diagonal fun y => if y.2.1 = b ∧ y.2.2.1 = c then 1 else 0 := by
  classical
  rw [moveR_some]
  have key : ∀ (o : M) (_ : o = T.one) (χb : T.V b o b) (χc : T.V c o c) (a : M)
      (x x' : T.V a b c), T.F a b o c ⟨c, x, χc⟩ ⟨b, x', χb⟩ = if x = x' then 1 else 0 := by
    intro o ho χb χc a x x'
    subst ho
    rw [T.unitL_unique _ χb, T.unitL_unique _ χc]
    exact BasicTest.F_vacuum_right T a b c x x'
  have h : ∀ (a : M) (x : T.V a b c), ∑ x' : T.V a b c,
      Matrix.single (⟨a, b, c, x'⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        ((T.vertexWeight a b c / T.vertexWeight a b c : ℝ) *
          T.F a b (T.dual T.one) c ⟨c, x, χc⟩ ⟨b, x', χb⟩) =
      Matrix.single (⟨a, b, c, x⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        (1 : ℂ) := by
    intro a x
    rw [Finset.sum_eq_single x]
    · rw [key _ (BasicTest.dual_one T), if_pos rfl, div_self (vertexWeight_ne_zero T a b c)]
      simp
    · intro x' _ hx'
      rw [key _ (BasicTest.dual_one T), if_neg (Ne.symm hx')]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h]
  refine (Fintype.sum_sigma (fun k : Σ a, T.V a b c =>
    Matrix.single (⟨k.1, b, c, k.2⟩ : Σ a b c, T.V a b c)
      (⟨k.1, b, c, k.2⟩ : Σ a b c, T.V a b c) (1 : ℂ))).symm.trans ?_
  refine sum_single_eq_diagonal _ ?_ _ ?_
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h
    rw [h]
  · rintro ⟨a', b', c', x'⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨a', x'⟩, rfl⟩
    · rintro ⟨⟨a, x⟩, h⟩
      have h1 := congrArg (fun y : Σ a b c, T.V a b c => y.2.1) h
      have h2 := congrArg (fun y : Σ a b c, T.V a b c => y.2.2.1) h
      exact ⟨h1.symm, h2.symm⟩

/-- The matrix `moveMid` when the strand is fused into both edges. -/
theorem moveMid_some (s a a' b b' : M) (χa : T.V a (T.dual s) a') (ψb : T.V s b b') :
    T.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) =
      ∑ c : M, ∑ x : T.V a b c, ∑ x' : T.V a' b' c,
        Matrix.single (⟨a', b', c, x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s) : ℝ) *
            ∑ χ : T.V (T.dual s) b' b,
              T.F (T.dual s) s b b ⟨T.one, T.cupRev s, T.unitR b⟩ ⟨b', χ, ψb⟩ *
                star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩)) :=
  rfl

/-- A loop with the vacuum label that crosses the corner between the two legs does nothing:
the matrix `moveMid` is the projection onto the vertex states whose first and second labels are
the labels of the two edges. -/
theorem moveMid_one (a b : M) (χa : T.V a (T.dual T.one) a) :
    T.moveMid T.one (some ⟨a, a, χa⟩) (some ⟨b, b, T.unitR b⟩) =
      Matrix.diagonal fun y => if y.1 = a ∧ y.2.1 = b then 1 else 0 := by
  classical
  rw [moveMid_some]
  have key : ∀ (o : M) (_ : o = T.one) (κ : T.V o T.one T.one) (χa : T.V a o a) (c : M)
      (x x' : T.V a b c),
      ∑ χ : T.V o b b, T.F o T.one b b ⟨T.one, κ, T.unitR b⟩ ⟨b, χ, T.unitR b⟩ *
        star (T.F a o b c ⟨a, χa, x'⟩ ⟨b, x, χ⟩) = if x' = x then 1 else 0 := by
    intro o ho κ χa c x x'
    subst ho
    rw [Finset.sum_eq_single (T.unitR b)]
    · rw [T.unitR_unique _ κ, BasicTest.F_vacuum_left, if_pos rfl, T.unitL_unique _ χa,
        BasicTest.F_vacuum_middle, one_mul]
      split_ifs <;> simp
    · intro χ _ hχ
      exact absurd (T.unitR_unique _ χ) hχ
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h : ∀ (c : M) (x : T.V a b c), ∑ x' : T.V a b c,
      Matrix.single (⟨a, b, c, x'⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        ((T.vertexWeight a b c / T.vertexWeight a b c * Real.sqrt (T.qdim T.one) : ℝ) *
          ∑ χ : T.V (T.dual T.one) b b,
            T.F (T.dual T.one) T.one b b ⟨T.one, T.cupRev T.one, T.unitR b⟩ ⟨b, χ, T.unitR b⟩ *
              star (T.F a (T.dual T.one) b c ⟨a, χa, x'⟩ ⟨b, x, χ⟩)) =
      Matrix.single (⟨a, b, c, x⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)
        (1 : ℂ) := by
    intro c x
    rw [Finset.sum_eq_single x]
    · rw [key _ (BasicTest.dual_one T), if_pos rfl, div_self (vertexWeight_ne_zero T a b c),
        BasicTest.qdim_one]
      simp
    · intro x' _ hx'
      rw [key _ (BasicTest.dual_one T), if_neg hx']
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h]
  refine (Fintype.sum_sigma (fun k : Σ c, T.V a b c =>
    Matrix.single (⟨a, b, k.1, k.2⟩ : Σ a b c, T.V a b c)
      (⟨a, b, k.1, k.2⟩ : Σ a b c, T.V a b c) (1 : ℂ))).symm.trans ?_
  refine sum_single_eq_diagonal _ ?_ _ ?_
  · rintro ⟨c, x⟩ ⟨c', x'⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq] at h
    rw [h]
  · rintro ⟨a', b', c', x'⟩
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨c', x'⟩, rfl⟩
    · rintro ⟨⟨c, x⟩, h⟩
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg (fun y : Σ a b c, T.V a b c => y.2.1) h
      exact ⟨h1.symm, h2.symm⟩

/-- `moveL` for a vacuum strand that is fused into both edges exactly when `P` holds. -/
theorem moveL_one_ite (P : Prop) [Decidable P] (a c : M) :
    T.moveL T.one (if P then some ⟨a, a, T.unitR a⟩ else none)
        (if P then some ⟨c, c, T.unitR c⟩ else none) =
      Matrix.diagonal fun y => if P → y.1 = a ∧ y.2.2.1 = c then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, moveL_one]
    simp only [hP, forall_const]
  · rw [if_neg hP, if_neg hP]
    simp only [hP, IsEmpty.forall_iff, if_true, Matrix.diagonal_one]
    rfl

/-- `moveR` for a vacuum strand that is fused into both edges exactly when `P` holds. -/
theorem moveR_one_ite (P : Prop) [Decidable P] (b c : M) (χb : T.V b (T.dual T.one) b)
    (χc : T.V c (T.dual T.one) c) :
    T.moveR T.one (if P then some ⟨b, b, χb⟩ else none) (if P then some ⟨c, c, χc⟩ else none) =
      Matrix.diagonal fun y => if P → y.2.1 = b ∧ y.2.2.1 = c then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, moveR_one]
    simp only [hP, forall_const]
  · rw [if_neg hP, if_neg hP]
    simp only [hP, IsEmpty.forall_iff, if_true, Matrix.diagonal_one]
    rfl

/-- `moveMid` for a vacuum strand that is fused into both edges exactly when `P` holds. -/
theorem moveMid_one_ite (P : Prop) [Decidable P] (a b : M) (χa : T.V a (T.dual T.one) a) :
    T.moveMid T.one (if P then some ⟨a, a, χa⟩ else none)
        (if P then some ⟨b, b, T.unitR b⟩ else none) =
      Matrix.diagonal fun y => if P → y.1 = a ∧ y.2.1 = b then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, moveMid_one]
    simp only [hP, forall_const]
  · rw [if_neg hP, if_neg hP]
    simp only [hP, IsEmpty.forall_iff, if_true, Matrix.diagonal_one]
    rfl

/-- A splitting space with the dual of the vacuum in the middle is empty unless its two other
labels agree. -/
theorem eq_of_V_dual_one {x x' : M} (χ : T.V x (T.dual T.one) x') : x = x' := by
  have key : ∀ o, o = T.one → T.V x o x' → x = x' := by
    rintro o rfl χ
    exact T.vacuum_right x x' χ
  exact key _ (BasicTest.dual_one T) χ

/-- A splitting space with the dual of the vacuum in the middle has at most one basis vector. -/
theorem subsingleton_V_dual_one (x : M) : Subsingleton (T.V x (T.dual T.one) x) := by
  have key : ∀ o, o = T.one → Subsingleton (T.V x o x) := by
    rintro o rfl
    exact ⟨fun a b => (T.unitL_unique x a).trans (T.unitL_unique x b).symm⟩
  exact key _ (BasicTest.dual_one T)

/-- A loop with the vacuum label can be fused into an edge in one way only, and the edge keeps
its label: the conditions of `fullLoopOp` on the two fusions into an edge, the one on the left being
present exactly when `P` holds and the one on the right exactly when `Q` holds, say that the
label is kept and that each fusion that is present is the unit vector. -/
theorem fusesTo_one_iff (ul : ∀ x, T.V x (T.dual T.one) x) (P Q : Prop) [Decidable P]
    [Decidable Q] (ψ : Option (Σ x x', T.V T.one x x'))
    (χ : Option (Σ x x', T.V x (T.dual T.one) x')) (l l' : M) :
    ((ψ.isSome ↔ P) ∧ (χ.isSome ↔ Q) ∧ T.FusesTo T.one ψ χ l l') ↔
      l' = l ∧ ψ = (if P then some ⟨l, l, T.unitR l⟩ else none) ∧
        χ = (if Q then some ⟨l, l, ul l⟩ else none) := by
  have := subsingleton_V_dual_one T
  rcases ψ with _ | ⟨x, x', ψ⟩ <;> rcases χ with _ | ⟨z, z', χ⟩
  · by_cases hP : P <;> by_cases hQ : Q <;> simp [FusesTo, hP, hQ, eq_comm]
  · constructor
    · rintro ⟨hP, hQ, h1, h2⟩
      obtain rfl := eq_of_V_dual_one T χ
      subst h1 h2
      rw [if_neg fun h => Bool.false_ne_true (hP.2 h), if_pos (hQ.1 rfl)]
      exact ⟨rfl, rfl, congrArg some (by rw [Subsingleton.elim χ (ul z)])⟩
    · rintro ⟨rfl, h1, h2⟩
      by_cases hP : P
      · rw [if_pos hP] at h1
        exact (Option.some_ne_none _ h1.symm).elim
      by_cases hQ : Q
      · rw [if_pos hQ] at h2
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Option.some.inj h2)
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq h2)
        exact ⟨by simp [hP], by simp [hQ], rfl, rfl⟩
      · rw [if_neg hQ] at h2
        exact (Option.some_ne_none _ h2).elim
  · constructor
    · rintro ⟨hP, hQ, h1, h2⟩
      obtain rfl := T.vacuum_left x x' ψ
      subst h1 h2
      rw [if_pos (hP.1 rfl), if_neg fun h => Bool.false_ne_true (hQ.2 h)]
      exact ⟨rfl, congrArg some (by rw [T.unitR_unique x ψ]), rfl⟩
    · rintro ⟨rfl, h1, h2⟩
      by_cases hQ : Q
      · rw [if_pos hQ] at h2
        exact (Option.some_ne_none _ h2.symm).elim
      by_cases hP : P
      · rw [if_pos hP] at h1
        obtain ⟨rfl, h1⟩ := Sigma.mk.inj (Option.some.inj h1)
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq h1)
        exact ⟨by simp [hP], by simp [hQ], rfl, rfl⟩
      · rw [if_neg hP] at h1
        exact (Option.some_ne_none _ h1).elim
  · constructor
    · rintro ⟨hP, hQ, h1, h2, h3⟩
      obtain rfl := T.vacuum_left x x' ψ
      obtain rfl := eq_of_V_dual_one T χ
      simp only at h1 h2 h3
      subst h1 h2 h3
      rw [if_pos (hP.1 rfl), if_pos (hQ.1 rfl)]
      exact ⟨rfl, congrArg some (by rw [T.unitR_unique x ψ]),
        congrArg some (by rw [Subsingleton.elim χ (ul x)])⟩
    · rintro ⟨rfl, h1, h2⟩
      by_cases hP : P
      · by_cases hQ : Q
        · rw [if_pos hP] at h1
          rw [if_pos hQ] at h2
          obtain ⟨rfl, h1⟩ := Sigma.mk.inj (Option.some.inj h1)
          obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq h1)
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Option.some.inj h2)
          obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq h2)
          exact ⟨by simp [hP], by simp [hQ], rfl, rfl, rfl⟩
        · rw [if_neg hQ] at h2
          exact (Option.some_ne_none _ h2).elim
      · rw [if_neg hP] at h1
        exact (Option.some_ne_none _ h1).elim

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  (dir : E → D)

omit [DecidableEq D] in
/-- Every vertex of a trivalent map with a branching has exactly one root. -/
theorem existsUnique_isRoot (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V) :
    ∃! r, Γ.vert r = v ∧ Γ.IsRoot dir r :=
  CombinatorialMapB.BranchingTest.existsUnique_odd_dart Γ hΓ hdir v

/-- At a root of a trivalent map with a branching, each of the three faces in which a loop passes
a corner of the vertex is the face of a dart at the vertex: the face on the left of the root, the
face on its right, and the face on the left of the second leg. -/
theorem exists_face_eq_of_isRoot (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) :
    (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = Γ.face (dir (Γ.edge r))) ∧
      (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = Γ.face (Γ.flip (dir (Γ.edge r)))) ∧
        ∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) := by
  have h3 : Γ.rot (Γ.rot (Γ.rot r)) = r := (hΓ r).1
  have hdir' : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir.1 (Γ.edge d)).symm
  have hv1 : Γ.vert (Γ.rot r) = Γ.vert r := vert_rot_eq Γ r
  have hv2 : Γ.vert (Γ.rot (Γ.rot r)) = Γ.vert r := (vert_rot_eq Γ _).trans hv1
  have hface : ∀ d, Γ.face (Γ.flip (Γ.rot d)) = Γ.face d := fun d => by
    rw [face_flip_eq, Equiv.symm_apply_apply]
  have hf1 : Γ.face (Γ.flip r) = Γ.face (Γ.rot (Γ.rot r)) := by
    have := hface (Γ.rot (Γ.rot r))
    rwa [h3] at this
  obtain ⟨hr1, hr2⟩ := hr
  by_cases h : dir (Γ.edge r) = r
  · have h2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.flip (Γ.rot (Γ.rot r)) :=
      (hdir' _).resolve_left (hr2.1 h)
    have hsl : Γ.secondLeg dir r = Γ.rot (Γ.rot r) := if_pos h
    rw [hsl, h, h2]
    exact ⟨⟨r, rfl, rfl⟩, ⟨_, hv2, hf1.symm⟩, ⟨_, hv1, (hface (Γ.rot r)).symm⟩⟩
  · have h0 : dir (Γ.edge r) = Γ.flip r := (hdir' r).resolve_left h
    have h1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by
      by_contra hc
      exact h (hr1.2 hc)
    have hsl : Γ.secondLeg dir r = Γ.rot r := if_neg h
    rw [hsl, h0, h1, Γ.flip_flip]
    exact ⟨⟨_, hv2, hf1.symm⟩, ⟨r, rfl, rfl⟩, ⟨_, hv1, rfl⟩⟩

/-- A loop with the vacuum label does not change the state of a vertex: when the loop is fused
into each side of each edge that borders the face `p`, by the unit vectors, the matrix
`vertexMove` at a root has the entry `1` from a vertex state to itself and `0` to any other
state, as soon as the state carries the labels of the three edges when `p` has a corner at the
vertex. -/
theorem vertexMove_one [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F)
    (l : E → M) (ul : ∀ x, T.V x (T.dual T.one) x) {r : D} (hr : Γ.IsRoot dir r)
    (y y' : Σ a b c, T.V a b c)
    (hy : (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = p) →
      y.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ y.2.1 = l (Γ.edge (Γ.secondLeg dir r)) ∧
        y.2.2.1 = l (Γ.edge r)) :
    T.vertexMove T.one Γ dir
        (fun e => (if Γ.face (dir e) = p then some ⟨l e, l e, T.unitR (l e)⟩ else none,
          if Γ.face (Γ.flip (dir e)) = p then some ⟨l e, l e, ul (l e)⟩ else none)) r y' y =
      if y' = y then 1 else 0 := by
  classical
  obtain ⟨hL, hMid, hR⟩ := face_legs_of_isRoot Γ dir hΓ hdir r hr
  obtain ⟨⟨dL, hvL, hfL⟩, ⟨dR, hvR, hfR⟩, ⟨dM, hvM, hfM⟩⟩ :=
    exists_face_eq_of_isRoot Γ dir hΓ hdir hr
  have key : T.moveR T.one
        (if Γ.face (Γ.flip (dir (Γ.edge (Γ.secondLeg dir r)))) = p then
          some ⟨l (Γ.edge (Γ.secondLeg dir r)), l (Γ.edge (Γ.secondLeg dir r)),
            ul (l (Γ.edge (Γ.secondLeg dir r)))⟩ else none)
        (if Γ.face (Γ.flip (dir (Γ.edge r))) = p then
          some ⟨l (Γ.edge r), l (Γ.edge r), ul (l (Γ.edge r))⟩ else none) *
      T.moveMid T.one
        (if Γ.face (Γ.flip (dir (Γ.edge (Γ.firstLeg dir r)))) = p then
          some ⟨l (Γ.edge (Γ.firstLeg dir r)), l (Γ.edge (Γ.firstLeg dir r)),
            ul (l (Γ.edge (Γ.firstLeg dir r)))⟩ else none)
        (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then
          some ⟨l (Γ.edge (Γ.secondLeg dir r)), l (Γ.edge (Γ.secondLeg dir r)),
            T.unitR (l (Γ.edge (Γ.secondLeg dir r)))⟩ else none) *
      T.moveL T.one
        (if Γ.face (dir (Γ.edge (Γ.firstLeg dir r))) = p then
          some ⟨l (Γ.edge (Γ.firstLeg dir r)), l (Γ.edge (Γ.firstLeg dir r)),
            T.unitR (l (Γ.edge (Γ.firstLeg dir r)))⟩ else none)
        (if Γ.face (dir (Γ.edge r)) = p then
          some ⟨l (Γ.edge r), l (Γ.edge r), T.unitR (l (Γ.edge r))⟩ else none) =
      Matrix.diagonal fun z : Σ a b c, T.V a b c =>
        (if Γ.face (Γ.flip (dir (Γ.edge r))) = p →
            z.2.1 = l (Γ.edge (Γ.secondLeg dir r)) ∧ z.2.2.1 = l (Γ.edge r) then (1 : ℂ) else 0) *
          (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p →
            z.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ z.2.1 = l (Γ.edge (Γ.secondLeg dir r))
            then 1 else 0) *
          (if Γ.face (dir (Γ.edge r)) = p →
            z.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ z.2.2.1 = l (Γ.edge r) then 1 else 0) := by
    rw [hL, hR, hMid, moveR_one_ite, moveMid_one_ite, moveL_one_ite,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hval : (if Γ.face (Γ.flip (dir (Γ.edge r))) = p →
            y.2.1 = l (Γ.edge (Γ.secondLeg dir r)) ∧ y.2.2.1 = l (Γ.edge r) then (1 : ℂ) else 0) *
          (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p →
            y.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ y.2.1 = l (Γ.edge (Γ.secondLeg dir r))
            then 1 else 0) *
          (if Γ.face (dir (Γ.edge r)) = p →
            y.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ y.2.2.1 = l (Γ.edge r) then 1 else 0) = 1 := by
    rw [if_pos, if_pos, if_pos]
    · norm_num
    · intro h
      obtain ⟨h1, -, h3⟩ := hy ⟨dL, hvL, hfL.trans h⟩
      exact ⟨h1, h3⟩
    · intro h
      obtain ⟨h1, h2, -⟩ := hy ⟨dM, hvM, hfM.trans h⟩
      exact ⟨h1, h2⟩
    · intro h
      obtain ⟨-, h2, h3⟩ := hy ⟨dR, hvR, hfR.trans h⟩
      exact ⟨h2, h3⟩
  unfold vertexMove
  by_cases hd : dir (Γ.edge r) = r
  · rw [if_pos hd]
    simp only []
    rw [key, Matrix.diagonal_map (star_zero ℂ), Matrix.diagonal_apply]
    by_cases hyy : y' = y
    · subst hyy
      rw [if_pos rfl, if_pos rfl, hval, star_one]
    · rw [if_neg hyy, if_neg hyy]
  · rw [if_neg hd]
    simp only []
    rw [key, Matrix.diagonal_apply]
    by_cases hyy : y' = y
    · subst hyy
      rw [if_pos rfl, if_pos rfl, hval]
    · rw [if_neg hyy, if_neg hyy]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The operator `B_p^s` for the vacuum label `s = 1` fixes the basis vector of every
configuration that is admissible at the vertices of the face `p`, on any trivalent map with a
branching and for any fusion theory: inserting an invisible loop does nothing. -/
theorem fullLoopOp_one_single [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F)
    (c : (x : E ⊕ V) → T.FullSiteBasis x)
    (hc : ∀ d, Γ.face d = p → T.IsFullAdmissibleAt Γ dir c (Γ.vert d)) :
    T.fullLoopOp Γ dir p T.one (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 := by
  classical
  have ul : ∀ x, T.V x (T.dual T.one) x := fun x => (BasicTest.dual_one T).symm ▸ T.unitL x
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  ext c'
  change (if ∀ d, Γ.face d = p → T.IsFullAdmissibleAt Γ dir c (Γ.vert d) then
      ∑ Ψ : E → Option (Σ x x', T.V T.one x x') × Option (Σ x x', T.V x (T.dual T.one) x'),
        if ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
            ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
              T.FusesTo T.one (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel c e) (T.fullEdgeLabel c' e) then
          ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
            T.vertexMove T.one Γ dir Ψ r (T.fullVertexState c' (Γ.vert r))
              (T.fullVertexState c (Γ.vert r))
        else 0
    else 0) = _
  rw [if_pos hc]
  have key : ∀ Ψ : E → Option (Σ x x', T.V T.one x x') ×
      Option (Σ x x', T.V x (T.dual T.one) x'),
      (∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          T.FusesTo T.one (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel c e) (T.fullEdgeLabel c' e)) ↔
      (∀ e, T.fullEdgeLabel c' e = T.fullEdgeLabel c e) ∧ Ψ = fun e =>
        (if Γ.face (dir e) = p then
            some ⟨T.fullEdgeLabel c e, T.fullEdgeLabel c e, T.unitR (T.fullEdgeLabel c e)⟩ else
                none,
          if Γ.face (Γ.flip (dir e)) = p then
            some ⟨T.fullEdgeLabel c e, T.fullEdgeLabel c e, ul (T.fullEdgeLabel c e)⟩ else
                none) := by
    intro Ψ
    simp only [fusesTo_one_iff T ul]
    constructor
    · intro h
      exact ⟨fun e => (h e).1, funext fun e => Prod.ext (h e).2.1 (h e).2.2⟩
    · rintro ⟨h, rfl⟩ e
      exact ⟨h e, rfl, rfl⟩
  simp only [key]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun Ψ _ hne => if_neg fun h => hne h.2)]
  have hcc : c' = c ↔ (∀ e, T.fullEdgeLabel c' e = T.fullEdgeLabel c e) ∧
      ∀ r ∈ Finset.univ.filter (Γ.IsRoot dir),
        T.fullVertexState c' (Γ.vert r) = T.fullVertexState c (Γ.vert r) := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · rintro ⟨h1, h2⟩
      funext x
      rcases x with e | v
      · exact h1 e
      · obtain ⟨r, ⟨rfl, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir v
        exact h2 r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
  by_cases hA : ∀ e, T.fullEdgeLabel c' e = T.fullEdgeLabel c e
  · rw [if_pos ⟨hA, rfl⟩]
    rw [Finset.prod_congr rfl fun r hr => vertexMove_one T Γ dir hΓ hdir p
      (fun e => T.fullEdgeLabel c e) ul (Finset.mem_filter.1 hr).2 (T.fullVertexState c (Γ.vert r))
      (T.fullVertexState c' (Γ.vert r))
      (by
        rintro ⟨d, hv, hf⟩
        have := hc d hf r hv.symm (Finset.mem_filter.1 hr).2
        rwa [hv] at this)]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    by_cases h : c' = c
    · rw [if_pos (hcc.1 h).2, h]
      simp
    · rw [if_neg fun h2 => h (hcc.2 ⟨hA, h2⟩)]
      simp [h]
  · rw [if_neg fun h => hA h.1]
    have h : c' ≠ c := fun h => hA (hcc.1 h).1
    simp [h]

end VacuumLoop

section Commute

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- A label that passes an edge in two steps, by the fusion on the left and then by the fusion on
the right, ends at the new label of the edge exactly when it starts at the old one. -/
theorem fusesTo_iff {s : M} {o₁ : Option (Σ x x', T.V s x x')}
    {o₂ : Option (Σ x x', T.V x (T.dual s) x')} {a m a' l l' : M}
    (h₁ : T.FusesTo s o₁ none a m) (h₂ : T.FusesTo s none o₂ m a')
    (h : T.FusesTo s o₁ o₂ l l') : a' = l' ↔ a = l := by
  rcases o₁ with _ | ψ <;> rcases o₂ with _ | χ <;> simp only [FusesTo] at h₁ h₂ h
  · subst h₁ h₂ h
    rfl
  · obtain ⟨h1, h2⟩ := h₂
    obtain ⟨h3, h4⟩ := h
    exact ⟨fun _ => h₁.trans (h1.symm.trans h3), fun _ => h2.symm.trans h4⟩
  · obtain ⟨h1, h2⟩ := h₁
    obtain ⟨h3, h4⟩ := h
    exact ⟨fun _ => h1.symm.trans h3, fun _ => h₂.symm.trans (h2.symm.trans h4)⟩
  · obtain ⟨h1, h2⟩ := h₁
    obtain ⟨h3, h4⟩ := h₂
    obtain ⟨h5, h6, h7⟩ := h
    exact ⟨fun _ => h1.symm.trans h5, fun _ => h4.symm.trans h7⟩

/-- A non-zero entry of `moveL` passes the first label and the root label of the vertex state
through the two fusions on the left, and keeps the second label. -/
theorem moveL_apply_ne_zero {s : M} {o₁ o₂ : Option (Σ x x', T.V s x x')}
    {y₁ y : Σ a b c, T.V a b c} (h : T.moveL s o₁ o₂ y₁ y ≠ 0) :
    T.FusesTo s o₁ none y.1 y₁.1 ∧ y₁.2.1 = y.2.1 ∧ T.FusesTo s o₂ none y.2.2.1 y₁.2.2.1 := by
  rcases o₁ with _ | ⟨a, a', ψa⟩ <;> rcases o₂ with _ | ⟨c, c', ψc⟩
  · have hy : y₁ = y := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst hy
    exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [moveL, Matrix.sum_apply] at h
    obtain ⟨b, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    have h' := (ite_ne_right_iff.1 h).1
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩

/-- A non-zero entry of `moveMid` passes the first label of the vertex state through the fusion
on the right of the first leg and the second label through the fusion on the left of the second
leg, and keeps the root label. -/
theorem moveMid_apply_ne_zero {s : M} {o₁ : Option (Σ x x', T.V x (T.dual s) x')}
    {o₂ : Option (Σ x x', T.V s x x')} {y₂ y₁ : Σ a b c, T.V a b c}
    (h : T.moveMid s o₁ o₂ y₂ y₁ ≠ 0) :
    T.FusesTo s none o₁ y₁.1 y₂.1 ∧ T.FusesTo s o₂ none y₁.2.1 y₂.2.1 ∧
      y₂.2.2.1 = y₁.2.2.1 := by
  rcases o₁ with _ | ⟨a, a', χa⟩ <;> rcases o₂ with _ | ⟨b, b', ψb⟩
  · have hy : y₂ = y₁ := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst hy
    exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [moveMid, Matrix.sum_apply] at h
    obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    have h' := (ite_ne_right_iff.1 h).1
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- A non-zero entry of `moveR` passes the second label and the root label of the vertex state
through the two fusions on the right, and keeps the first label. -/
theorem moveR_apply_ne_zero {s : M} {o₁ o₂ : Option (Σ x x', T.V x (T.dual s) x')}
    {y' y₂ : Σ a b c, T.V a b c} (h : T.moveR s o₁ o₂ y' y₂ ≠ 0) :
    y'.1 = y₂.1 ∧ T.FusesTo s none o₁ y₂.2.1 y'.2.1 ∧ T.FusesTo s none o₂ y₂.2.2.1 y'.2.2.1 := by
  rcases o₁ with _ | ⟨b, b', χb⟩ <;> rcases o₂ with _ | ⟨c, c', χc⟩
  · have hy : y' = y₂ := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    subst hy
    exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [moveR, Matrix.sum_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨x', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    have h' := (ite_ne_right_iff.1 h).1
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  (dir : E → D)

/-- A non-zero entry of `vertexMove`, between the states `y` and `y'` of the vertex of `r`, for
fusions under which every edge passes from its label `l` to its label `l'`: each of the three
labels of `y'` is the new label of its edge exactly when the label of `y` is the old one. -/
theorem vertexMove_apply_ne_zero {s : M}
    {Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')} {r : D}
    {y' y : Σ a b c, T.V a b c} (h : T.vertexMove s Γ dir Ψ r y' y ≠ 0) {l l' : E → M}
    (hΨ : ∀ e, T.FusesTo s (Ψ e).1 (Ψ e).2 (l e) (l' e)) :
    (y'.1 = l' (Γ.edge (Γ.firstLeg dir r)) ↔ y.1 = l (Γ.edge (Γ.firstLeg dir r))) ∧
      (y'.2.1 = l' (Γ.edge (Γ.secondLeg dir r)) ↔ y.2.1 = l (Γ.edge (Γ.secondLeg dir r))) ∧
        (y'.2.2.1 = l' (Γ.edge r) ↔ y.2.2.1 = l (Γ.edge r)) := by
  have h' : (T.moveR s (Ψ (Γ.edge (Γ.secondLeg dir r))).2 (Ψ (Γ.edge r)).2 *
      T.moveMid s (Ψ (Γ.edge (Γ.firstLeg dir r))).2 (Ψ (Γ.edge (Γ.secondLeg dir r))).1 *
      T.moveL s (Ψ (Γ.edge (Γ.firstLeg dir r))).1 (Ψ (Γ.edge r)).1) y' y ≠ 0 := by
    unfold vertexMove at h
    split_ifs at h
    · rw [Matrix.map_apply] at h
      exact fun h0 => h (by rw [h0, star_zero])
    · exact h
  rw [Matrix.mul_apply] at h'
  obtain ⟨y₁, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨h', hL⟩ := mul_ne_zero_iff.1 h'
  rw [Matrix.mul_apply] at h'
  obtain ⟨y₂, -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨hR, hMid⟩ := mul_ne_zero_iff.1 h'
  obtain ⟨hL1, hL2, hL3⟩ := moveL_apply_ne_zero T hL
  obtain ⟨hM1, hM2, hM3⟩ := moveMid_apply_ne_zero T hMid
  obtain ⟨hR1, hR2, hR3⟩ := moveR_apply_ne_zero T hR
  refine ⟨?_, ?_, ?_⟩
  · rw [hR1]
    exact fusesTo_iff T hL1 hM1 (hΨ _)
  · rw [← hL2]
    exact fusesTo_iff T hM2 hR2 (hΨ _)
  · rw [← hM3] at hL3
    exact fusesTo_iff T hL3 hR3 (hΨ _)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The operators `B_p^s` commute with the vertex projections, for every fusion theory, every
map and every orientation of its edges: a loop that is fused into the boundary of a face takes
a configuration that is admissible at a vertex to a combination of such configurations, and
one that is not admissible to a combination of configurations that are not admissible. -/
theorem fullLoopOp_comm_fullVertexProj [DecidableEq F] (p : F) (s : M) (v : V) :
    T.fullLoopOp Γ dir p s * T.fullVertexProj Γ dir v = T.fullVertexProj Γ dir v * T.fullLoopOp Γ
        dir p s := by
  unfold fullLoopOp fullVertexProj
  rw [← map_mul, ← map_mul]
  congr 1
  ext c' c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hA : (Matrix.of fun c' c : (x : E ⊕ V) → T.FullSiteBasis x =>
      if ∀ d, Γ.face d = p → T.IsFullAdmissibleAt Γ dir c (Γ.vert d) then
        ∑ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
          if ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
              ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
                T.FusesTo s (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel c e) (T.fullEdgeLabel c' e) then
            ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
              T.vertexMove s Γ dir Ψ r (T.fullVertexState c' (Γ.vert r))
                  (T.fullVertexState c (Γ.vert r))
          else 0
      else (0 : ℂ)) c' c = 0
  · rw [hA, zero_mul, mul_zero]
  · have hiff : T.IsFullAdmissibleAt Γ dir c' v ↔ T.IsFullAdmissibleAt Γ dir c v := by
      rw [Matrix.of_apply] at hA
      have hA' := (ite_ne_right_iff.1 hA).2
      obtain ⟨Ψ, -, hΨ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA'
      obtain ⟨hcons, hprod⟩ := ite_ne_right_iff.1 hΨ
      rw [Finset.prod_ne_zero_iff] at hprod
      unfold IsFullAdmissibleAt
      refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun hroot => ?_
      subst hr
      obtain ⟨h1, h2, h3⟩ := vertexMove_apply_ne_zero T Γ dir
        (hprod r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot⟩)) fun e => (hcons e).2.2
      exact and_congr h1 (and_congr h2 h3)
    rw [if_congr hiff rfl rfl, mul_comm]

/-- The plaquette operators commute with the vertex projections. -/
theorem fullPlaquetteOp_comm_fullVertexProj [DecidableEq F] (p : F) (v : V) :
    T.fullPlaquetteOp Γ dir p * T.fullVertexProj Γ dir v =
      T.fullVertexProj Γ dir v * T.fullPlaquetteOp Γ dir p := by
  unfold fullPlaquetteOp
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, fullLoopOp_comm_fullVertexProj]

end Commute

section SemionTheta

/-- The configuration of the semion theory on the theta graph with the labels `a`, `b` on the
edges `1`, `0`, their product on the edge `2`, and both vertices in the state that splits
`a * b` into `a` and `b`. -/
def semionConfig (a b : ℤˣ) : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x
  | Sum.inl e => (![b, a, a * b] e : ℤˣ)
  | Sum.inr _ => (⟨a, b, a * b, PLift.up rfl⟩ : Σ a b c, semion.V a b c)

/-- A vertex state of the semion theory is determined by its three labels. -/
theorem semion_state_ext {y y' : Σ a b c, semion.V a b c} (h1 : y.1 = y'.1)
    (h2 : y.2.1 = y'.2.1) (h3 : y.2.2.1 = y'.2.2.1) : y = y' := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨a', b', c', ψ'⟩ := y'
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  have : Subsingleton (semion.V a b c) := inferInstanceAs (Subsingleton (PLift (a * b = c)))
  exact congrArg (fun ψ => (⟨_, _, _, ψ⟩ : Σ a b c, semion.V a b c)) (Subsingleton.elim _ _)

/-- The configurations `semionConfig a b` are admissible at both vertices. -/
theorem isFullAdmissibleAt_semionConfig (a b : ℤˣ) (v : Fin 2) :
    semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] (semionConfig a b) v :=
  (isFullAdmissibleAt_thetaSphere semion _ _).2 ⟨rfl, rfl, rfl⟩

/-- Every configuration of the semion theory on the theta graph that is admissible at both
vertices is one of the configurations `semionConfig a b`. -/
theorem eq_semionConfig_of_isFullAdmissibleAt (c : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x)
    (h : ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v) :
    c = semionConfig (semion.fullEdgeLabel c 1) (semion.fullEdgeLabel c 0) := by
  have h' := fun v => (isFullAdmissibleAt_thetaSphere semion c v).1 (h v)
  have h2 : semion.fullEdgeLabel c 2 = semion.fullEdgeLabel c 1 * semion.fullEdgeLabel c 0 := by
    obtain ⟨g1, g2, g3⟩ := h' 0
    rw [← g1, ← g2, ← g3]
    exact ((semion.fullVertexState c 0).2.2.2.down).symm
  funext x
  rcases x with e | v
  · fin_cases e
    · rfl
    · rfl
    · exact h2
  · obtain ⟨g1, g2, g3⟩ := h' v
    exact semion_state_ext g1 g2 (g3.trans h2)

/-- The operators `B_p^s` of the semion theory at the face `1` of the theta graph have no matrix
entry from `semionConfig a b` to a configuration whose label on the edge `0` is not `b` or whose
label on the edge `1` is not `s * a`. -/
theorem fullLoopOp_semionConfig_apply_of_fullEdgeLabel_ne (s a b : ℤˣ)
    (c' : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x)
    (h : semion.fullEdgeLabel c' 0 ≠ b ∨ semion.fullEdgeLabel c' 1 ≠ s * a) :
    (semion.fullLoopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (semionConfig a b) 1)).ofLp c' = 0 := by
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c' (semionConfig a b) = 0
  rw [Matrix.of_apply]
  split_ifs
  · refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => ?_
    rcases h with h | h
    · obtain ⟨g1, g2, g3⟩ := hΨ 0
      have n1 : (Ψ 0).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (g1.1 hs) (by decide)
      have n2 : (Ψ 0).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (g2.1 hs) (by decide)
      rw [n1, n2] at g3
      exact h g3.symm
    · obtain ⟨g1, g2, g3⟩ := hΨ 1
      have n2 : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (g2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (g1.2 (by decide))
      rw [hψ, n2] at g3
      obtain ⟨rfl, rfl⟩ : x = a ∧ x' = semion.fullEdgeLabel c' 1 := g3
      exact h ψ.down.symm
  · rfl

/-- The vertex projection acts on a vector by keeping its components at the configurations that
are admissible at the vertex. -/
theorem fullVertexProj_apply_ofLp {M : Type u} [Fintype M] [DecidableEq M] {D : Type u}
    {V E F : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D) (v : V)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x)) (c : (x : E ⊕ V) → T.FullSiteBasis x) :
    (T.fullVertexProj Γ dir v x).ofLp c = if T.IsFullAdmissibleAt Γ dir c v then x.ofLp c else
        0 := by
  unfold fullVertexProj
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The operators `B_p^s` of the semion theory at the face `1` of the theta graph have no matrix
entry from `semionConfig a b` to a configuration that is not admissible at some vertex. -/
theorem fullLoopOp_semionConfig_apply_of_not_isFullAdmissibleAt (s a b : ℤˣ)
    (c' : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x) (v : Fin 2)
    (h : ¬ semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c' v) :
    (semion.fullLoopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (semionConfig a b) 1)).ofLp c' = 0 := by
  have h1 : semion.fullVertexProj thetaSphere ![0, 1, 5] v
      (EuclideanSpace.single (semionConfig a b) 1) = EuclideanSpace.single (semionConfig a b) 1 :=
    (fullVertexProj_single_eq_iff semion thetaSphere _ v _).2
        (isFullAdmissibleAt_semionConfig a b v)
  have h2 := congrArg (fun A : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x) →L[ℂ]
      EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x) =>
      (A (EuclideanSpace.single (semionConfig a b) 1)).ofLp c')
    (fullLoopOp_comm_fullVertexProj semion thetaSphere ![0, 1, 5] 1 s v)
  simp only [_root_.mul_apply_eq_comp] at h2
  rw [h1, fullVertexProj_apply_ofLp, if_neg h] at h2
  exact h2

/-- The matrix entry of `B_p^s` of the semion theory at the face `1` of the theta graph from
`semionConfig a b` to `semionConfig (s * a) b` is `1`: the two vertices contribute the cocycle
`ω(s, a, b)` and its conjugate. -/
theorem fullLoopOp_semionConfig_apply (s a b : ℤˣ) :
    (semion.fullLoopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (semionConfig a b) 1)).ofLp (semionConfig (s * a) b) = 1 := by
  set c₀ := semionConfig a b with hc₀
  set c₁ := semionConfig (s * a) b with hc₁
  set Ψ₀ : Fin 3 → Option (Σ x x', semion.V s x x') ×
      Option (Σ x x', semion.V x (semion.dual s) x') :=
    ![(none, none), (some ⟨a, s * a, PLift.up rfl⟩, none),
      (some ⟨a * b, s * a * b, PLift.up (mul_assoc s a b).symm⟩, none)] with hΨ₀
  have hguard : ∀ d, thetaSphere.face d = 1 →
      semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c₀ (thetaSphere.vert d) :=
    fun d _ => isFullAdmissibleAt_semionConfig a b _
  have hsub : ∀ x x' : ℤˣ, Subsingleton (semion.V s x x') := fun x x' =>
    inferInstanceAs (Subsingleton (PLift (s * x = x')))
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', semion.V s x x') ×
      Option (Σ x x', semion.V x (semion.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          semion.FusesTo s (Ψ e).1 (Ψ e).2 (semion.fullEdgeLabel c₀ e)
            (semion.fullEdgeLabel c₁ e)) → Ψ = Ψ₀ := by
    intro Ψ h
    funext e
    fin_cases e
    · obtain ⟨h1, h2, -⟩ := h 0
      refine Prod.ext ?_ ?_
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    · obtain ⟨h1, h2, h3⟩ := h 1
      have hn : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = a ∧ x' = s * a := h3
      have := hsub x (s * x)
      refine Prod.ext (hψ.trans ?_) hn
      exact congrArg (fun ψ => some (⟨x, s * x, ψ⟩ : Σ x x', semion.V s x x'))
        (Subsingleton.elim _ _)
    · obtain ⟨h1, h2, h3⟩ := h 2
      have hn : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨rfl, rfl⟩ : x = a * b ∧ x' = s * a * b := h3
      have := hsub (a * b) (s * a * b)
      refine Prod.ext (hψ.trans ?_) hn
      exact congrArg (fun ψ => some (⟨a * b, s * a * b, ψ⟩ : Σ x x', semion.V s x x'))
        (Subsingleton.elim _ _)
  have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
      ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
        semion.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (semion.fullEdgeLabel c₀ e)
          (semion.fullEdgeLabel c₁ e) := by
    intro e
    fin_cases e
    · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
        iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
        rfl, rfl⟩
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hw : ∀ x y z : ℤˣ, semion.vertexWeight x y z = 1 := fun x y z => by
    simp [vertexWeight, qdim_semion]
  have hentry : semion.moveL s (some ⟨a, s * a, PLift.up rfl⟩)
      (some ⟨a * b, s * a * b, PLift.up (mul_assoc s a b).symm⟩)
      ⟨s * a, b, s * a * b, PLift.up rfl⟩ ⟨a, b, a * b, PLift.up rfl⟩ =
        star (semionCocycle s a b) := by
    refine (moveL_apply semion s (a := a) (a' := s * a) (b := b) (c := a * b) (c' := s * a * b)
      (PLift.up rfl) (PLift.up (mul_assoc s a b).symm) (PLift.up rfl) (PLift.up rfl)).trans ?_
    rw [hw, hw, div_one, Complex.ofReal_one, one_mul]
    rfl
  have hmove : semion.moveR s none none * semion.moveMid s none none *
      semion.moveL s (some ⟨a, s * a, PLift.up rfl⟩)
        (some ⟨a * b, s * a * b, PLift.up (mul_assoc s a b).symm⟩) =
      semion.moveL s (some ⟨a, s * a, PLift.up rfl⟩)
        (some ⟨a * b, s * a * b, PLift.up (mul_assoc s a b).symm⟩) := by
    rw [show semion.moveR s none none = 1 from rfl, show semion.moveMid s none none = 1 from rfl,
      one_mul, one_mul]
  have h2 : semion.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 2
      (semion.fullVertexState c₁ (thetaSphere.vert 2))
          (semion.fullVertexState c₀ (thetaSphere.vert 2)) =
        star (semionCocycle s a b) := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, semion.V a b c) (Σ a b c, semion.V a b c) ℂ =>
      A ⟨s * a, b, s * a * b, PLift.up rfl⟩ ⟨a, b, a * b, PLift.up rfl⟩) hmove).trans hentry
  have h5 : semion.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 5
      (semion.fullVertexState c₁ (thetaSphere.vert 5))
          (semion.fullVertexState c₀ (thetaSphere.vert 5)) =
        semionCocycle s a b := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    refine (congrArg (fun A : Matrix (Σ a b c, semion.V a b c) (Σ a b c, semion.V a b c) ℂ =>
      star (A ⟨s * a, b, s * a * b, PLift.up rfl⟩ ⟨a, b, a * b, PLift.up rfl⟩)) hmove).trans ?_
    rw [hentry, star_star]
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c₁ c₀ = _
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide), h2, h5, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_semionCocycle]
  norm_num

/-- The configurations `semionConfig a b` are different for different labels. -/
theorem semionConfig_injective {a b a' b' : ℤˣ} (h : semionConfig a b = semionConfig a' b') :
    a = a' ∧ b = b' :=
  ⟨congrFun h (Sum.inl 1), congrFun h (Sum.inl 0)⟩

/-- For the semion theory on the theta graph, the operator `B_p^s` of the face `1` takes the
basis vector of `semionConfig a b` to the basis vector of `semionConfig (s * a) b`: it multiplies
the labels of the two edges around the face by `s`. -/
theorem fullLoopOp_thetaSphere_semionConfig (s a b : ℤˣ) :
    semion.fullLoopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (semionConfig a b) 1) =
      EuclideanSpace.single (semionConfig (s * a) b) 1 := by
  ext c'
  by_cases hc : c' = semionConfig (s * a) b
  · subst hc
    rw [fullLoopOp_semionConfig_apply]
    simp
  · have hz : (EuclideanSpace.single (semionConfig (s * a) b) (1 : ℂ)).ofLp c' = 0 := by
      simp [hc]
    rw [hz]
    by_cases hadm : ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c' v
    · refine fullLoopOp_semionConfig_apply_of_fullEdgeLabel_ne s a b c' ?_
      by_contra hne
      rw [not_or, not_not, not_not] at hne
      apply hc
      rw [eq_semionConfig_of_isFullAdmissibleAt c' hadm, hne.1, hne.2]
    · obtain ⟨v, hv⟩ := not_forall.1 hadm
      exact fullLoopOp_semionConfig_apply_of_not_isFullAdmissibleAt s a b c' v hv

/-- For the semion theory on the theta graph, the plaquette operator of the face `1` takes the
basis vector of `semionConfig a b` to half the sum of the basis vectors of `semionConfig a b` and
`semionConfig (-a) b`. -/
theorem fullPlaquetteOp_thetaSphere_semionConfig (a b : ℤˣ) :
    semion.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 (EuclideanSpace.single (semionConfig a b) 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single (semionConfig a b) 1 +
        EuclideanSpace.single (semionConfig (-a) b) 1) := by
  unfold fullPlaquetteOp
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  simp only [_root_.smul_apply, _root_.sum_apply, fullLoopOp_thetaSphere_semionConfig, qdim_semion,
    hu]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), one_mul, neg_one_mul]
  norm_num

/-- Two operators that agree on the basis vectors of all configurations are equal. -/
theorem clm_ext_single {n : Type*} [Fintype n] [DecidableEq n]
    {A B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (h : ∀ c, A (EuclideanSpace.single c 1) = B (EuclideanSpace.single c 1)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun n ℂ).toBasis.ext
  intro c
  simpa using h c

/-- An operator whose matrix in the basis of the configurations is hermitian is self-adjoint. -/
theorem star_eq_self_of_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (h : ∀ c c', star ((A (EuclideanSpace.single c' 1)).ofLp c) =
      (A (EuclideanSpace.single c 1)).ofLp c') : star A = A := by
  have hA : A = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm A) :=
    (StarAlgEquiv.apply_symm_apply _ A).symm
  generalize (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm A = N at hA
  subst hA
  rw [← map_star]
  congr 1
  ext c' c
  have h1 := h c c'
  rw [toEuclideanCLM_single, toEuclideanCLM_single] at h1
  exact h1

/-- The components of a vector in the image of the plaquette operator `B_p` vanish at the
configurations that are not admissible at some vertex of `p`: the image lies in the subspace on
which the vertex constraints around `p` hold. -/
theorem fullPlaquetteOp_apply_ofLp_of_not_isFullAdmissibleAt {M : Type u} [Fintype M]
    [DecidableEq M]
    {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (dir : E → D) (p : F) (d : D) (hd : Γ.face d = p)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x)) (c : (x : E ⊕ V) → T.FullSiteBasis x)
    (h : ¬ T.IsFullAdmissibleAt Γ dir c (Γ.vert d)) : (T.fullPlaquetteOp Γ dir p x).ofLp c = 0 := by
  have h1 : T.fullVertexProj Γ dir (Γ.vert d) (T.fullPlaquetteOp Γ dir p x) = T.fullPlaquetteOp Γ
      dir p x := by
    rw [← _root_.mul_apply_eq_comp, ← fullPlaquetteOp_comm_fullVertexProj,
      fullPlaquetteOp_mul_fullVertexProj T Γ dir p d hd]
  rw [← h1, fullVertexProj_apply_ofLp, if_neg h]

/-- For the semion theory on the theta graph, the plaquette operator of the face `1` is
self-adjoint. -/
theorem star_fullPlaquetteOp_thetaSphere_semion :
    star (semion.fullPlaquetteOp thetaSphere ![0, 1, 5] 1) =
      semion.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 := by
  have hdart : ∀ v : Fin 2, ∃ d, thetaSphere.face d = 1 ∧ thetaSphere.vert d = v := by decide
  have hker : ∀ c : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x,
      (¬ ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v) →
        semion.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 (EuclideanSpace.single c 1) = 0 := by
    intro c hc
    obtain ⟨v, hv⟩ := not_forall.1 hc
    obtain ⟨d, hd, rfl⟩ := hdart v
    exact fullPlaquetteOp_single_of_not_isFullAdmissibleAt semion thetaSphere _ 1 c d hd hv
  have himg : ∀ (x : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x))
      (c : (x : Fin 3 ⊕ Fin 2) → semion.FullSiteBasis x),
      (¬ ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v) →
        (semion.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 x).ofLp c = 0 := by
    intro x c hc
    obtain ⟨v, hv⟩ := not_forall.1 hc
    obtain ⟨d, hd, rfl⟩ := hdart v
    exact fullPlaquetteOp_apply_ofLp_of_not_isFullAdmissibleAt semion thetaSphere _ 1 d hd x c hv
  apply star_eq_self_of_apply
  intro c c'
  by_cases hc : ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v
  · by_cases hc' : ∀ v, semion.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c' v
    · rw [eq_semionConfig_of_isFullAdmissibleAt c hc, eq_semionConfig_of_isFullAdmissibleAt c' hc']
      generalize semion.fullEdgeLabel c 1 = a
      generalize semion.fullEdgeLabel c 0 = b
      generalize semion.fullEdgeLabel c' 1 = a'
      generalize semion.fullEdgeLabel c' 0 = b'
      have hinj : ∀ a b a' b' : ℤˣ, semionConfig a b = semionConfig a' b' ↔ a = a' ∧ b = b' :=
        fun a b a' b' => ⟨semionConfig_injective, fun h => by rw [h.1, h.2]⟩
      simp only [fullPlaquetteOp_thetaSphere_semionConfig, PiLp.smul_apply, PiLp.add_apply,
        PiLp.single_apply, hinj, smul_eq_mul]
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;>
        rcases Int.units_eq_one_or a' with rfl | rfl <;>
        rcases Int.units_eq_one_or b' with rfl | rfl <;> simp
    · rw [hker c' hc', himg _ c' hc']
      simp
  · rw [hker c hc, himg _ c hc]
    simp

end SemionTheta

section FusionOfLoops

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The components of a vector in the image of `B_p^s` vanish at the configurations that are not
admissible at some vertex of `p`. -/
theorem fullLoopOp_apply_ofLp_of_not_isFullAdmissibleAt {D : Type} {V E F : Type*} [Fintype D]
    [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (p : F) (s : M) (d : D) (hd : Γ.face d = p)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x)) (c : (x : E ⊕ V) → T.FullSiteBasis x)
    (h : ¬ T.IsFullAdmissibleAt Γ dir c (Γ.vert d)) : (T.fullLoopOp Γ dir p s x).ofLp c = 0 := by
  have h1 : T.fullVertexProj Γ dir (Γ.vert d) (T.fullLoopOp Γ dir p s x) = T.fullLoopOp Γ dir p s
      x := by
    rw [← _root_.mul_apply_eq_comp, ← fullLoopOp_comm_fullVertexProj,
      fullLoopOp_mul_fullVertexProj T Γ dir p s d hd]
  rw [← h1, fullVertexProj_apply_ofLp, if_neg h]

/-- The loop configurations of the theta graph are admissible at both vertices. -/
theorem isFullAdmissibleAt_loopConfig (x : M) (v : Fin 2) :
    T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] (loopConfig T x) v :=
  (isFullAdmissibleAt_thetaSphere T _ _).2 ⟨rfl, rfl, rfl⟩

/-- A configuration of the theta graph that is admissible at both vertices and has the vacuum on
the edge `0` is a loop configuration. -/
theorem eq_loopConfig_of_isFullAdmissibleAt (c : (x : Fin 3 ⊕ Fin 2) → T.FullSiteBasis x)
    (h : ∀ v, T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c v) (h0 : T.fullEdgeLabel c 0 = T.one) :
    c = loopConfig T (T.fullEdgeLabel c 1) := by
  have h' := fun v => (isFullAdmissibleAt_thetaSphere T c v).1 (h v)
  have key : ∀ y : Σ a b c, T.V a b c, y.2.1 = T.one →
      y = ⟨y.1, T.one, y.1, T.unitL y.1⟩ := by
    rintro ⟨a, b, c, ψ⟩ hb
    dsimp only at hb
    subst hb
    obtain rfl := T.vacuum_right a c ψ
    rw [T.unitL_unique a ψ]
  have h2 : T.fullEdgeLabel c 2 = T.fullEdgeLabel c 1 := by
    obtain ⟨g1, g2, g3⟩ := h' 0
    have := key (T.fullVertexState c 0) (g2.trans h0)
    rw [← g3, ← g1]
    exact (congrArg (fun y : Σ a b c, T.V a b c => y.2.2.1) this)
  funext x
  rcases x with e | v
  · fin_cases e
    · exact h0
    · rfl
    · exact h2
  · obtain ⟨g1, g2, g3⟩ := h' v
    have := key (T.fullVertexState c v) (g2.trans h0)
    rw [g1] at this
    exact this

/-- The fusions of a loop with label `s` in the face `1` of the theta graph into a loop with
label `x` around that face, with result a loop with label `y`: on the left of the edges `1` and
`2`, by two vectors of `V s x y`. -/
def loopFusions (s x y : M) (ψ : T.V s x y × T.V s x y) :
    Fin 3 → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x') :=
  ![(none, none), (some ⟨x, y, ψ.1⟩, none), (some ⟨x, y, ψ.2⟩, none)]

/-- Concentric loops fuse by the fusion rules: on the theta graph, the matrix entry of `B_p^s`
for the face `1` from the configuration with a loop with label `x` around that face to the one
with a loop with label `y` is the fusion multiplicity, the number of basis vectors of `V s x y`.
The loop can be fused into the two edges by any two basis vectors, and the two vertices give `1`
when these agree and `0` otherwise. -/
theorem fullLoopOp_thetaSphere_loopConfig_apply (s x y : M) :
    (T.fullLoopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (loopConfig T x) 1)).ofLp
      (loopConfig T y) = (Fintype.card (T.V s x y) : ℂ) := by
  have hguard : ∀ d, thetaSphere.face d = 1 →
      T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] (loopConfig T x) (thetaSphere.vert d) :=
    fun d _ => isFullAdmissibleAt_loopConfig T x _
  have hex : ∀ Ψ : Fin 3 → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          T.FusesTo s (Ψ e).1 (Ψ e).2 (T.fullEdgeLabel (loopConfig T x) e)
            (T.fullEdgeLabel (loopConfig T y) e)) → ∃ ψ, loopFusions T s x y ψ = Ψ := by
    intro Ψ h
    obtain ⟨h1, h2, h3⟩ := h 1
    have hn1 : (Ψ 1).2 = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    obtain ⟨⟨x₁, y₁, ψ₁⟩, hψ₁⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
    rw [hψ₁, hn1] at h3
    obtain ⟨rfl, rfl⟩ : x₁ = x ∧ y₁ = y := h3
    obtain ⟨k1, k2, k3⟩ := h 2
    have hn2 : (Ψ 2).2 = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => absurd (k2.1 hs) (by decide)
    obtain ⟨⟨x₂, y₂, ψ₂⟩, hψ₂⟩ := Option.isSome_iff_exists.1 (k1.2 (by decide))
    rw [hψ₂, hn2] at k3
    obtain ⟨rfl, rfl⟩ : x₂ = x₁ ∧ y₂ = y₁ := k3
    refine ⟨(ψ₁, ψ₂), ?_⟩
    funext e
    fin_cases e
    · obtain ⟨g1, g2, -⟩ := h 0
      refine Prod.ext ?_ ?_
      · exact (Option.not_isSome_iff_eq_none.1 fun hs => absurd (g1.1 hs) (by decide)).symm
      · exact (Option.not_isSome_iff_eq_none.1 fun hs => absurd (g2.1 hs) (by decide)).symm
    · exact Prod.ext hψ₁.symm hn1.symm
    · exact Prod.ext hψ₂.symm hn2.symm
  have hcond : ∀ ψ e, ((loopFusions T s x y ψ e).1.isSome ↔
      thetaSphere.face (![0, 1, 5] e) = 1) ∧
      ((loopFusions T s x y ψ e).2.isSome ↔
        thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
        T.FusesTo s (loopFusions T s x y ψ e).1 (loopFusions T s x y ψ e).2
          (T.fullEdgeLabel (loopConfig T x) e) (T.fullEdgeLabel (loopConfig T y) e) := by
    intro ψ e
    fin_cases e
    · exact ⟨iff_of_false (by simp [loopFusions]) (by decide),
        iff_of_false (by simp [loopFusions]) (by decide), rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [loopFusions]) (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [loopFusions]) (by decide),
        rfl, rfl⟩
  have hinj : Function.Injective (loopFusions T s x y) := by
    intro ψ ψ' h
    have h1 := congrArg Prod.fst (congrFun h 1)
    have h2 := congrArg Prod.fst (congrFun h 2)
    simp only [loopFusions, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and] at h1 h2
    exact Prod.ext h1 h2
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hentry : ∀ ψ : T.V s x y × T.V s x y,
      T.moveL s (some ⟨x, y, ψ.1⟩) (some ⟨x, y, ψ.2⟩)
        ⟨y, T.one, y, T.unitL y⟩ ⟨x, T.one, x, T.unitL x⟩ = if ψ.1 = ψ.2 then 1 else 0 := by
    intro ψ
    rw [moveL_apply, BasicTest.F_vacuum_right, vertexWeight_one_right, vertexWeight_one_right]
    split_ifs <;> simp
  have hmove : ∀ ψ : T.V s x y × T.V s x y, T.moveR s none none * T.moveMid s none none *
      T.moveL s (some ⟨x, y, ψ.1⟩) (some ⟨x, y, ψ.2⟩) =
        T.moveL s (some ⟨x, y, ψ.1⟩) (some ⟨x, y, ψ.2⟩) := by
    intro ψ
    rw [show T.moveR s none none = 1 from rfl, show T.moveMid s none none = 1 from rfl, one_mul,
      one_mul]
  have h2 : ∀ ψ, T.vertexMove s thetaSphere ![0, 1, 5] (loopFusions T s x y ψ) 2
      (T.fullVertexState (loopConfig T y) (thetaSphere.vert 2))
      (T.fullVertexState (loopConfig T x) (thetaSphere.vert 2)) = if ψ.1 = ψ.2 then 1 else 0 := by
    intro ψ
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ =>
      A ⟨y, T.one, y, T.unitL y⟩ ⟨x, T.one, x, T.unitL x⟩) (hmove ψ)).trans (hentry ψ)
  have h5 : ∀ ψ, T.vertexMove s thetaSphere ![0, 1, 5] (loopFusions T s x y ψ) 5
      (T.fullVertexState (loopConfig T y) (thetaSphere.vert 5))
      (T.fullVertexState (loopConfig T x) (thetaSphere.vert 5)) = if ψ.1 = ψ.2 then 1 else 0 := by
    intro ψ
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    refine (congrArg (fun A : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ =>
      star (A ⟨y, T.one, y, T.unitL y⟩ ⟨x, T.one, x, T.unitL x⟩)) (hmove ψ)).trans ?_
    rw [hentry ψ]
    split_ifs <;> simp
  unfold fullLoopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) (loopConfig T y) (loopConfig T x) = _
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_of_injOn (s := Finset.univ)
    (f := fun ψ : T.V s x y × T.V s x y => (if ψ.1 = ψ.2 then 1 else 0 : ℂ))
    (loopFusions T s x y) hinj.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    ?_ ?_).symm.trans ?_
  · intro Ψ _ hΨ
    refine if_neg fun hc => hΨ ?_
    obtain ⟨ψ, hψ⟩ := hex Ψ hc
    exact ⟨ψ, Finset.mem_coe.2 (Finset.mem_univ _), hψ⟩
  · intro ψ _
    rw [if_pos (hcond ψ), hroots, Finset.prod_pair (by decide), h2, h5]
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type]
    simp

/-- Loop configurations with different labels are different. -/
theorem loopConfig_injective : Function.Injective (loopConfig T) :=
  fun _ _ h => congrFun h (Sum.inl 1)

/-- Concentric loops fuse by the fusion rules: on the theta graph, `B_p^s` for the face `1` takes
the basis vector of the configuration with a loop with label `x` around that face to the sum of
the basis vectors of the configurations with a loop with label `y`, each as many times as the
fusion multiplicity of `y` in `s` and `x`. -/
theorem fullLoopOp_thetaSphere_loopConfig (s x : M) :
    T.fullLoopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (loopConfig T x) 1) =
      ∑ y, (Fintype.card (T.V s x y) : ℂ) • EuclideanSpace.single (loopConfig T y) 1 := by
  ext c'
  have hR : (∑ y, (Fintype.card (T.V s x y) : ℂ) •
      EuclideanSpace.single (loopConfig T y) (1 : ℂ)).ofLp c' =
        ∑ y, if c' = loopConfig T y then (Fintype.card (T.V s x y) : ℂ) else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hR]
  by_cases hc : ∃ y, c' = loopConfig T y
  · obtain ⟨y, rfl⟩ := hc
    rw [fullLoopOp_thetaSphere_loopConfig_apply,
      Finset.sum_eq_single_of_mem y (Finset.mem_univ _) fun z _ hz =>
        if_neg fun h => hz (loopConfig_injective T h).symm, if_pos rfl]
  · rw [Finset.sum_eq_zero fun y _ => if_neg fun h => hc ⟨y, h⟩]
    by_cases hadm : ∀ v, T.IsFullAdmissibleAt thetaSphere ![0, 1, 5] c' v
    · by_cases h0 : T.fullEdgeLabel c' 0 = T.one
      · exact absurd ⟨_, eq_loopConfig_of_isFullAdmissibleAt T c' hadm h0⟩ hc
      · exact fullLoopOp_apply_of_fullEdgeLabel_ne T thetaSphere ![0, 1, 5] 1 s _ c' 0 (by decide)
          (by decide) fun h => h0 h.symm
    · obtain ⟨v, hv⟩ := not_forall.1 hadm
      have hvert : ∀ v : Fin 2, ∃ d, thetaSphere.face d = 1 ∧ thetaSphere.vert d = v := by
        decide
      obtain ⟨d, hd, rfl⟩ := hvert v
      exact fullLoopOp_apply_ofLp_of_not_isFullAdmissibleAt T thetaSphere ![0, 1, 5] 1 s d hd _ c'
          hv

/-- On the loop configurations of the theta graph, the plaquette operator of the face `1` takes
a loop with label `x` to the combination of the loops with labels `y` with coefficients
`D⁻² ∑_s d_s N_{s x}^y`, where `N_{s x}^y` is the fusion multiplicity. -/
theorem fullPlaquetteOp_thetaSphere_loopConfig (x : M) :
    T.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 (EuclideanSpace.single (loopConfig T x) 1) =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
        ∑ y, (∑ s, (T.qdim s : ℂ) * (Fintype.card (T.V s x y) : ℂ)) •
          EuclideanSpace.single (loopConfig T y) (1 : ℂ) := by
  unfold fullPlaquetteOp
  simp only [_root_.smul_apply, _root_.sum_apply, fullLoopOp_thetaSphere_loopConfig,
      Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by rw [mul_assoc]

/-- The loop operators obey the fusion algebra on the loop configurations: on the theta graph,
for the face `1`, `B_p^s B_p^t = ∑_u N_{s t}^u B_p^u` on the basis vector of a loop around that
face, where `N_{s t}^u` is the fusion multiplicity. Both sides count the ways of splitting a
label into `s`, `t` and the label of the loop, through the right trees and through the left
trees. -/
theorem fullLoopOp_fullLoopOp_thetaSphere_loopConfig (s t x : M) :
    T.fullLoopOp thetaSphere ![0, 1, 5] 1 s (T.fullLoopOp thetaSphere ![0, 1, 5] 1 t
      (EuclideanSpace.single (loopConfig T x) 1)) =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.fullLoopOp thetaSphere ![0, 1, 5] 1 u
        (EuclideanSpace.single (loopConfig T x) 1) := by
  simp only [fullLoopOp_thetaSphere_loopConfig, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  congr 1
  have h := congrArg (Nat.cast : ℕ → ℂ) (BasicTest.card_leftTrees_eq_card_rightTrees T s t x z)
  rw [Fintype.card_sigma, Fintype.card_sigma] at h
  simp only [Fintype.card_prod, Nat.cast_sum, Nat.cast_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

end FusionOfLoops

section IsingLoops

/-- The fusion multiplicities of the Ising theory are `1` for the allowed triples and `0` for
the others. -/
theorem card_V_ising (a b c : Anyon.Ising) :
    Fintype.card (ising.V a b c) = if Anyon.Ising.fusion a b c then 1 else 0 := by
  change Fintype.card (PLift (Anyon.Ising.fusion a b c)) = _
  cases a <;> cases b <;> cases c <;> simp [Anyon.Ising.fusion]

/-- The vacuum loop of the Ising theory around the face `1` of the theta graph: the combination
of the loops with the vacuum, the fermion and the vortex with their quantum dimensions `1`, `1`,
`√2` as coefficients. -/
noncomputable def isingVacuumLoop :
    EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → ising.FullSiteBasis x) :=
  EuclideanSpace.single (loopConfig ising Anyon.Ising.one) (1 : ℂ) +
    EuclideanSpace.single (loopConfig ising Anyon.Ising.ε) 1 +
    ((√2 : ℝ) : ℂ) • EuclideanSpace.single (loopConfig ising Anyon.Ising.σ) 1

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` takes a loop
with label `x` around that face to `d_x / D²` times the vacuum loop. -/
theorem fullPlaquetteOp_thetaSphere_ising_loopConfig (x : Anyon.Ising) :
    ising.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 (EuclideanSpace.single (loopConfig ising x) 1) =
      ((ising.qdim x / 4 : ℝ) : ℂ) • isingVacuumLoop := by
  have hu : (Finset.univ : Finset Anyon.Ising) =
      {Anyon.Ising.one, Anyon.Ising.ε, Anyon.Ising.σ} := rfl
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [fullPlaquetteOp_thetaSphere_loopConfig]
  unfold isingVacuumLoop
  cases x <;>
    simp [hu, card_V_ising, qdim_ising, Anyon.Ising.fusion, smul_add, smul_smul] <;>
    match_scalars <;> norm_num <;>
    first | ring1 | linear_combination (-1 / 4 : ℂ) * h2

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` fixes the
vacuum loop around that face. -/
theorem fullPlaquetteOp_thetaSphere_ising_vacuumLoop :
    ising.fullPlaquetteOp thetaSphere ![0, 1, 5] 1 isingVacuumLoop = isingVacuumLoop := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have q1 : ising.qdim Anyon.Ising.one = 1 := by rw [qdim_ising, if_neg (by decide)]
  have qε : ising.qdim Anyon.Ising.ε = 1 := by rw [qdim_ising, if_neg (by decide)]
  have qσ : ising.qdim Anyon.Ising.σ = √2 := by rw [qdim_ising, if_pos rfl]
  have h : ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) * ((√2 / 4 : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination (1 / 4 : ℂ) * h2
  conv_lhs => unfold isingVacuumLoop
  rw [map_add, map_add, map_smul, fullPlaquetteOp_thetaSphere_ising_loopConfig,
    fullPlaquetteOp_thetaSphere_ising_loopConfig, fullPlaquetteOp_thetaSphere_ising_loopConfig,
    q1, qε, qσ, smul_smul, ← add_smul, ← add_smul, h, one_smul]

end IsingLoops

section ZModTwo

/-- If the column `y` of a matrix `A` is the basis vector at `f`, then the column `y` of a
product `B * A` is the column `f` of `B`. -/
theorem mul_apply_of_apply_eq_ite {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ)
    (y' y f : n) (h : ∀ z, A z y = if z = f then 1 else 0) : (B * A) y' y = B y' f := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem f (Finset.mem_univ _), h f, if_pos rfl,
    mul_one]
  intro z _ hz
  rw [h z, if_neg hz, mul_zero]

/-- A vertex state of the theory `zmodTwo` is determined by its first two labels. -/
theorem zmodTwo_state_ext {y y' : Σ a b c, zmodTwo.V a b c} (h1 : y.1 = y'.1)
    (h2 : y.2.1 = y'.2.1) : y = y' := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨a', b', c', ψ'⟩ := y'
  dsimp only at h1 h2
  subst h1 h2
  obtain rfl : c = c' := ψ.down.symm.trans ψ'.down
  exact congrArg (fun ψ => (⟨_, _, _, ψ⟩ : Σ a b c, zmodTwo.V a b c))
    (Subsingleton.elim (α := PLift (a + b = c)) _ _)

/-- The vertex state of the theory `zmodTwo` with first label `a` and second label `b`; its root
label is `a + b`. -/
def zmodTwoState (a b : ZMod 2) : Σ a b c, zmodTwo.V a b c :=
  ⟨a, b, a + b, PLift.up rfl⟩

/-- The vertex state of the theory `zmodTwo` whose first label is moved by `t₁` and whose second
label is moved by `t₂`. -/
def shiftState (t₁ t₂ : ZMod 2) (y : Σ a b c, zmodTwo.V a b c) : Σ a b c, zmodTwo.V a b c :=
  zmodTwoState (y.1 + t₁) (y.2.1 + t₂)

/-- The root label of a vertex state of `zmodTwo` is the sum of the other two. -/
theorem zmodTwo_root (y : Σ a b c, zmodTwo.V a b c) : y.2.2.1 = y.1 + y.2.1 :=
  y.2.2.2.down.symm

/-- Moving no label leaves a vertex state as it is. -/
theorem shiftState_zero (y : Σ a b c, zmodTwo.V a b c) : shiftState 0 0 y = y :=
  zmodTwo_state_ext (add_zero _) (add_zero _)

/-- Moving the labels of a vertex state twice by the same amounts gives the state back. -/
theorem shiftState_shiftState (t₁ t₂ u₁ u₂ : ZMod 2) (y : Σ a b c, zmodTwo.V a b c) :
    shiftState u₁ u₂ (shiftState t₁ t₂ y) = shiftState (t₁ + u₁) (t₂ + u₂) y :=
  zmodTwo_state_ext (add_assoc _ _ _) (add_assoc _ _ _)

/-- The weights of the vertex states of `zmodTwo` are `1`. -/
theorem vertexWeight_zmodTwo (a b c : ZMod 2) : zmodTwo.vertexWeight a b c = 1 := by
  simp [vertexWeight, qdim_zmodTwo]

/-- The entries of `moveL` for the theory `zmodTwo`: a strand with label `s` that crosses the
corner between the root and the first leg moves the first label and the root label by `s`. -/
theorem moveL_zmodTwo_apply (s : ZMod 2) {a a' c c' : ZMod 2} (ψa : zmodTwo.V s a a')
    (ψc : zmodTwo.V s c c') (y' y : Σ a b c, zmodTwo.V a b c) :
    zmodTwo.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) y' y =
      if (y.1 = a ∧ y.2.2.1 = c) ∧ y' = shiftState s 0 y then 1 else 0 := by
  have ha : s + a = a' := ψa.down
  have hc : s + c = c' := ψc.down
  by_cases h : (y.1 = a ∧ y.2.2.1 = c) ∧ y' = shiftState s 0 y
  · rw [if_pos h]
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨a₀, b, c₀, x⟩ := y
    dsimp only at h1 h2
    subst h1 h2
    have hx : a₀ + b = c₀ := x.down
    have hx' : a' + b = c' := by rw [← ha, ← hc, ← hx, add_assoc]
    have x' : zmodTwo.V a' b c' := PLift.up hx'
    have e : shiftState s 0 ⟨a₀, b, c₀, x⟩ = ⟨a', b, c', x'⟩ :=
      zmodTwo_state_ext (by change a₀ + s = a'; rw [add_comm]; exact ha) (add_zero b)
    rw [e, moveL_apply, vertexWeight_zmodTwo, vertexWeight_zmodTwo]
    change ((1 / 1 : ℝ) : ℂ) * star (1 : ℂ) = 1
    simp
  · rw [if_neg h]
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := moveL_apply_ne_zero zmodTwo hne
    refine h ⟨⟨h1.1.symm, h3.1.symm⟩, zmodTwo_state_ext ?_ ?_⟩
    · change y'.1 = y.1 + s
      rw [← h1.2, ← h1.1, add_comm]
      exact ha.symm
    · change y'.2.1 = y.2.1 + 0
      rw [add_zero]
      exact h2

/-- The entries of `moveMid` for the theory `zmodTwo`: a strand with label `s` that crosses the
corner between the two legs moves the first and the second label by `s`. -/
theorem moveMid_zmodTwo_apply (s : ZMod 2) {a a' b b' : ZMod 2}
    (χa : zmodTwo.V a (zmodTwo.dual s) a') (ψb : zmodTwo.V s b b')
    (y' y : Σ a b c, zmodTwo.V a b c) :
    zmodTwo.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) y' y =
      if (y.1 = a ∧ y.2.1 = b) ∧ y' = shiftState s s y then 1 else 0 := by
  have ha : a + s = a' := χa.down
  have hb : s + b = b' := ψb.down
  by_cases h : (y.1 = a ∧ y.2.1 = b) ∧ y' = shiftState s s y
  · rw [if_pos h]
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨a₀, b₀, c, x⟩ := y
    dsimp only at h1 h2
    subst h1 h2
    have hx : a₀ + b₀ = c := x.down
    have hx' : a' + b' = c := by
      rw [← ha, ← hb, ← hx, add_assoc, ← add_assoc s s b₀, CharTwo.add_self_eq_zero, zero_add]
    have x' : zmodTwo.V a' b' c := PLift.up hx'
    have e : shiftState s s ⟨a₀, b₀, c, x⟩ = ⟨a', b', c, x'⟩ :=
      zmodTwo_state_ext ha (by change b₀ + s = b'; rw [add_comm]; exact hb)
    have hb' : s + b' = b₀ := by
      rw [← hb, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have : Unique (zmodTwo.V (zmodTwo.dual s) b' b₀) :=
      ⟨⟨PLift.up hb'⟩, fun _ => Subsingleton.elim (α := PLift (s + b' = b₀)) _ _⟩
    rw [e, moveMid_apply, vertexWeight_zmodTwo, vertexWeight_zmodTwo, qdim_zmodTwo,
      Fintype.sum_unique]
    change ((1 / 1 * Real.sqrt 1 : ℝ) : ℂ) * ((1 : ℂ) * star (1 : ℂ)) = 1
    simp
  · rw [if_neg h]
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := moveMid_apply_ne_zero zmodTwo hne
    refine h ⟨⟨h1.1.symm, h2.1.symm⟩, zmodTwo_state_ext ?_ ?_⟩
    · change y'.1 = y.1 + s
      rw [← h1.2, ← h1.1]
      exact ha.symm
    · change y'.2.1 = y.2.1 + s
      rw [← h2.2, ← h2.1, add_comm]
      exact hb.symm

/-- The entries of `moveR` for the theory `zmodTwo`: a strand with label `s` that crosses the
corner between the second leg and the root moves the second label and the root label by `s`. -/
theorem moveR_zmodTwo_apply (s : ZMod 2) {b b' c c' : ZMod 2}
    (χb : zmodTwo.V b (zmodTwo.dual s) b') (χc : zmodTwo.V c (zmodTwo.dual s) c')
    (y' y : Σ a b c, zmodTwo.V a b c) :
    zmodTwo.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) y' y =
      if (y.2.1 = b ∧ y.2.2.1 = c) ∧ y' = shiftState 0 s y then 1 else 0 := by
  have hb : b + s = b' := χb.down
  have hc : c + s = c' := χc.down
  by_cases h : (y.2.1 = b ∧ y.2.2.1 = c) ∧ y' = shiftState 0 s y
  · rw [if_pos h]
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨a, b₀, c₀, x⟩ := y
    dsimp only at h1 h2
    subst h1 h2
    have hx : a + b₀ = c₀ := x.down
    have hx' : a + b' = c' := by rw [← hb, ← hc, ← hx, add_assoc]
    have x' : zmodTwo.V a b' c' := PLift.up hx'
    have e : shiftState 0 s ⟨a, b₀, c₀, x⟩ = ⟨a, b', c', x'⟩ :=
      zmodTwo_state_ext (add_zero a) hb
    rw [e, moveR_apply, vertexWeight_zmodTwo, vertexWeight_zmodTwo]
    change ((1 / 1 : ℝ) : ℂ) * (1 : ℂ) = 1
    simp
  · rw [if_neg h]
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := moveR_apply_ne_zero zmodTwo hne
    refine h ⟨⟨h2.1.symm, h3.1.symm⟩, zmodTwo_state_ext ?_ ?_⟩
    · change y'.1 = y.1 + 0
      rw [add_zero]
      exact h1
    · change y'.2.1 = y.2.1 + s
      rw [← h2.2, ← h2.1]
      exact hb.symm

/-- The matrix `moveL` of `zmodTwo` when the strand is present exactly if `P` holds: on a vertex
state that carries the labels of the two edges when `P` holds, it moves the first label and the
root label by `s` if `P` holds, and does nothing otherwise. -/
theorem moveL_zmodTwo_ite (s : ZMod 2) (P : Prop) [Decidable P] {a a' c c' : ZMod 2}
    (ψa : zmodTwo.V s a a') (ψc : zmodTwo.V s c c') (y' y : Σ a b c, zmodTwo.V a b c)
    (hy : P → y.1 = a ∧ y.2.2.1 = c) :
    zmodTwo.moveL s (if P then some ⟨a, a', ψa⟩ else none) (if P then some ⟨c, c', ψc⟩ else none)
        y' y = if y' = shiftState (if P then s else 0) 0 y then 1 else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    rw [moveL_zmodTwo_apply]
    simp only [hy hP, and_self, true_and]
  · simp only [if_neg hP]
    change (1 : Matrix _ _ ℂ) y' y = _
    rw [Matrix.one_apply, shiftState_zero]

/-- The matrix `moveMid` of `zmodTwo` when the strand is present exactly if `P` holds. -/
theorem moveMid_zmodTwo_ite (s : ZMod 2) (P : Prop) [Decidable P] {a a' b b' : ZMod 2}
    (χa : zmodTwo.V a (zmodTwo.dual s) a') (ψb : zmodTwo.V s b b')
    (y' y : Σ a b c, zmodTwo.V a b c) (hy : P → y.1 = a ∧ y.2.1 = b) :
    zmodTwo.moveMid s (if P then some ⟨a, a', χa⟩ else none)
        (if P then some ⟨b, b', ψb⟩ else none) y' y =
      if y' = shiftState (if P then s else 0) (if P then s else 0) y then 1 else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    rw [moveMid_zmodTwo_apply]
    simp only [hy hP, and_self, true_and]
  · simp only [if_neg hP]
    change (1 : Matrix _ _ ℂ) y' y = _
    rw [Matrix.one_apply, shiftState_zero]

/-- The matrix `moveR` of `zmodTwo` when the strand is present exactly if `P` holds. -/
theorem moveR_zmodTwo_ite (s : ZMod 2) (P : Prop) [Decidable P] {b b' c c' : ZMod 2}
    (χb : zmodTwo.V b (zmodTwo.dual s) b') (χc : zmodTwo.V c (zmodTwo.dual s) c')
    (y' y : Σ a b c, zmodTwo.V a b c) (hy : P → y.2.1 = b ∧ y.2.2.1 = c) :
    zmodTwo.moveR s (if P then some ⟨b, b', χb⟩ else none)
        (if P then some ⟨c, c', χc⟩ else none) y' y =
      if y' = shiftState 0 (if P then s else 0) y then 1 else 0 := by
  by_cases hP : P
  · simp only [if_pos hP]
    rw [moveR_zmodTwo_apply]
    simp only [hy hP, and_self, true_and]
  · simp only [if_neg hP]
    change (1 : Matrix _ _ ℂ) y' y = _
    rw [Matrix.one_apply, shiftState_zero]

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  (dir : E → D)

/-- The fusion of a strand with label `s` into the left of an edge with label `x`, for the theory
`zmodTwo`: the label becomes `s + x`. -/
def zmodTwoLeft (s x : ZMod 2) : Σ x x', zmodTwo.V s x x' :=
  ⟨x, s + x, PLift.up rfl⟩

/-- The fusion of a strand with label `s` into the right of an edge with label `x`, for the
theory `zmodTwo`: the label becomes `x + s`. -/
def zmodTwoRight (s x : ZMod 2) : Σ x x', zmodTwo.V x (zmodTwo.dual s) x' :=
  ⟨x, x + s, PLift.up rfl⟩

/-- Every fusion of a strand into the left of an edge is the fusion `zmodTwoLeft`. -/
theorem eq_zmodTwoLeft {s : ZMod 2} (ψ : Σ x x', zmodTwo.V s x x') : ψ = zmodTwoLeft s ψ.1 := by
  obtain ⟨x, x', h⟩ := ψ
  obtain rfl : s + x = x' := h.down
  exact congrArg (fun h => (⟨x, s + x, h⟩ : Σ x x', zmodTwo.V s x x'))
    (Subsingleton.elim (α := PLift (s + x = s + x)) _ _)

/-- Every fusion of a strand into the right of an edge is the fusion `zmodTwoRight`. -/
theorem eq_zmodTwoRight {s : ZMod 2} (χ : Σ x x', zmodTwo.V x (zmodTwo.dual s) x') :
    χ = zmodTwoRight s χ.1 := by
  obtain ⟨x, x', h⟩ := χ
  obtain rfl : x + s = x' := h.down
  exact congrArg (fun h => (⟨x, x + s, h⟩ : Σ x x', zmodTwo.V x (zmodTwo.dual s) x'))
    (Subsingleton.elim (α := PLift (x + s = x + s)) _ _)

/-- The fusions `zmodTwoLeft` of different labels are different. -/
theorem zmodTwoLeft_inj {s x x' : ZMod 2} : zmodTwoLeft s x = zmodTwoLeft s x' ↔ x = x' :=
  ⟨fun h => congrArg Sigma.fst h, fun h => congrArg _ h⟩

/-- The fusions `zmodTwoRight` of different labels are different. -/
theorem zmodTwoRight_inj {s x x' : ZMod 2} : zmodTwoRight s x = zmodTwoRight s x' ↔ x = x' :=
  ⟨fun h => congrArg Sigma.fst h, fun h => congrArg _ h⟩

/-- A loop with label `s` can be fused into an edge in one way only, for the theory `zmodTwo`:
the conditions of `fullLoopOp` on the two fusions into an edge with label `l`, the one on the left
being present exactly when `P` holds and the one on the right exactly when `Q` holds, say that
the new label is `l` moved by `s` for each of the two that is present, and that the fusions are
`zmodTwoLeft` and `zmodTwoRight`. -/
theorem fusesTo_zmodTwo_iff (s : ZMod 2) (P Q : Prop) [Decidable P] [Decidable Q]
    (ψ : Option (Σ x x', zmodTwo.V s x x'))
    (χ : Option (Σ x x', zmodTwo.V x (zmodTwo.dual s) x')) (l l' : ZMod 2) :
    ((ψ.isSome ↔ P) ∧ (χ.isSome ↔ Q) ∧ zmodTwo.FusesTo s ψ χ l l') ↔
      l' = l + (if P then s else 0) + (if Q then s else 0) ∧
        ψ = (if P then some (zmodTwoLeft s l) else none) ∧
          χ = (if Q then some (zmodTwoRight s (l + if P then s else 0)) else none) := by
  have key : ∀ s l l' x z : ZMod 2,
      ((l = l' ↔ l' = l + 0 + 0) ∧ ((x = l ∧ s + x = l') ↔ (l' = l + s + 0 ∧ x = l)) ∧
        ((z = l ∧ z + s = l') ↔ (l' = l + 0 + s ∧ z = l + 0)) ∧
          ((x = l ∧ s + x = z ∧ z + s = l') ↔ (l' = l + s + s ∧ x = l ∧ z = l + s))) := by
    decide
  obtain ⟨k1, -, -, -⟩ := key s l l' 0 0
  rcases ψ with _ | ψ <;> rcases χ with _ | χ
  · by_cases hP : P <;> by_cases hQ : Q <;> simp [FusesTo, hP, hQ, k1]
  · obtain ⟨z, rfl⟩ : ∃ z, χ = zmodTwoRight s z := ⟨_, eq_zmodTwoRight χ⟩
    obtain ⟨-, -, k3, -⟩ := key s l l' 0 z
    have e : zmodTwo.FusesTo s none (some (zmodTwoRight s z)) l l' ↔ (z = l ∧ z + s = l') :=
      Iff.rfl
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp [e, hP, hQ, k3, zmodTwoRight_inj]
  · obtain ⟨x, rfl⟩ : ∃ x, ψ = zmodTwoLeft s x := ⟨_, eq_zmodTwoLeft ψ⟩
    obtain ⟨-, k2, -, -⟩ := key s l l' x 0
    have e : zmodTwo.FusesTo s (some (zmodTwoLeft s x)) none l l' ↔ (x = l ∧ s + x = l') :=
      Iff.rfl
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp [e, hP, hQ, k2, zmodTwoLeft_inj]
  · obtain ⟨x, rfl⟩ : ∃ x, ψ = zmodTwoLeft s x := ⟨_, eq_zmodTwoLeft ψ⟩
    obtain ⟨z, rfl⟩ : ∃ z, χ = zmodTwoRight s z := ⟨_, eq_zmodTwoRight χ⟩
    obtain ⟨-, -, -, k4⟩ := key s l l' x z
    have e : zmodTwo.FusesTo s (some (zmodTwoLeft s x)) (some (zmodTwoRight s z)) l l' ↔
        (x = l ∧ s + x = z ∧ z + s = l') := Iff.rfl
    by_cases hP : P <;> by_cases hQ : Q <;>
      simp [e, hP, hQ, k4, zmodTwoLeft_inj, zmodTwoRight_inj]

/-- The one way of fusing a loop with label `s` in the face `p` into the edges, for the theory
`zmodTwo` and edge labels `l`: into the left of the edges that have `p` on their left, and into
the right of the edges that have `p` on their right, after the fusion into the left if there is
one. -/
def zmodTwoFusion [DecidableEq F] (p : F) (s : ZMod 2) (l : E → ZMod 2) (e : E) :
    Option (Σ x x', zmodTwo.V s x x') × Option (Σ x x', zmodTwo.V x (zmodTwo.dual s) x') :=
  (if Γ.face (dir e) = p then some (zmodTwoLeft s (l e)) else none,
    if Γ.face (Γ.flip (dir e)) = p then
      some (zmodTwoRight s (l e + if Γ.face (dir e) = p then s else 0))
    else none)

/-- A loop with label `s` in the face `p` moves the state of a vertex of a trivalent map with a
branching, for the theory `zmodTwo`: the matrix `vertexMove` at the root `r` has the entry `1`
from a vertex state to the state whose first label is moved by `s` for each of the corners of
`p` on the two sides of the first leg, and whose second label is moved by `s` for each of the
corners of `p` on the two sides of the second leg, and `0` to any other state, as soon as the
state carries the labels of the three edges when `p` has a corner at the vertex. -/
theorem vertexMove_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F)
    (s : ZMod 2) (l : E → ZMod 2) {r : D} (hr : Γ.IsRoot dir r)
    (y y' : Σ a b c, zmodTwo.V a b c)
    (hy : (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = p) →
      y.1 = l (Γ.edge (Γ.firstLeg dir r)) ∧ y.2.1 = l (Γ.edge (Γ.secondLeg dir r)) ∧
        y.2.2.1 = l (Γ.edge r)) :
    zmodTwo.vertexMove s Γ dir (zmodTwoFusion Γ dir p s l) r y' y =
      if y' = shiftState
          ((if Γ.face (dir (Γ.edge r)) = p then s else 0) +
            (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0))
          ((if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0) +
            (if Γ.face (Γ.flip (dir (Γ.edge r))) = p then s else 0)) y then 1 else 0 := by
  classical
  obtain ⟨hL, hMid, hR⟩ := face_legs_of_isRoot Γ dir hΓ hdir r hr
  obtain ⟨⟨dL, hvL, hfL⟩, ⟨dR, hvR, hfR⟩, ⟨dM, hvM, hfM⟩⟩ :=
    exists_face_eq_of_isRoot Γ dir hΓ hdir hr
  have key : ∀ y', (zmodTwo.moveR s (zmodTwoFusion Γ dir p s l (Γ.edge (Γ.secondLeg dir r))).2
        (zmodTwoFusion Γ dir p s l (Γ.edge r)).2 *
      zmodTwo.moveMid s (zmodTwoFusion Γ dir p s l (Γ.edge (Γ.firstLeg dir r))).2
        (zmodTwoFusion Γ dir p s l (Γ.edge (Γ.secondLeg dir r))).1 *
      zmodTwo.moveL s (zmodTwoFusion Γ dir p s l (Γ.edge (Γ.firstLeg dir r))).1
        (zmodTwoFusion Γ dir p s l (Γ.edge r)).1) y' y =
      if y' = shiftState
          ((if Γ.face (dir (Γ.edge r)) = p then s else 0) +
            (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0))
          ((if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0) +
            (if Γ.face (Γ.flip (dir (Γ.edge r))) = p then s else 0)) y then 1 else 0 := by
    intro y'
    unfold zmodTwoFusion
    simp only [hL, hR, hMid]
    refine (mul_apply_of_apply_eq_ite _ _ y' y _ fun z =>
      moveL_zmodTwo_ite s _ _ _ z y ?_).trans ?_
    · intro h
      obtain ⟨h1, -, h3⟩ := hy ⟨dL, hvL, hfL.trans h⟩
      exact ⟨h1, h3⟩
    refine (mul_apply_of_apply_eq_ite _ _ y' _ _ fun z =>
      moveMid_zmodTwo_ite s _ _ _ z _ ?_).trans ?_
    · intro h
      obtain ⟨h1, h2, -⟩ := hy ⟨dM, hvM, hfM.trans h⟩
      exact ⟨congrArg (· + (if Γ.face (dir (Γ.edge r)) = p then s else 0)) h1,
        (add_zero _).trans h2⟩
    refine (moveR_zmodTwo_ite s _ _ _ y' _ ?_).trans ?_
    · intro h
      obtain ⟨h1, h2, h3⟩ := hy ⟨dR, hvR, hfR.trans h⟩
      refine ⟨?_, ?_⟩
      · exact congrArg (· + (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0))
          ((add_zero _).trans h2)
      · have h4 := zmodTwo_root y
        rw [h3] at h4
        rw [h4]
        have h5 := CharTwo.add_self_eq_zero
          (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0)
        change y.1 + _ + _ + (y.2.1 + 0 + _) = _
        linear_combination h5
    · rw [shiftState_shiftState, shiftState_shiftState]
      simp only [add_zero, zero_add]
  unfold vertexMove
  by_cases hd : dir (Γ.edge r) = r
  · rw [if_pos hd, Matrix.map_apply, key]
    split_ifs <;> simp
  · rw [if_neg hd, key]

variable [DecidableEq V]

/-- The values of a chain `b` on the edges of the two legs of the vertex `v`: the sums, over the
roots at `v`, of the values of `b` on the edge of the first leg and on the edge of the second
leg. A vertex of a trivalent map with a branching has one root, so each sum has one term. -/
def legSum (b : E → ZMod 2) (v : V) : ZMod 2 × ZMod 2 :=
  (∑ r ∈ Finset.univ.filter (fun r => Γ.vert r = v ∧ Γ.IsRoot dir r),
      b (Γ.edge (Γ.firstLeg dir r)),
    ∑ r ∈ Finset.univ.filter (fun r => Γ.vert r = v ∧ Γ.IsRoot dir r),
      b (Γ.edge (Γ.secondLeg dir r)))

/-- At the vertex of a root `r` of a trivalent map with a branching, `legSum` gives the values
of the chain on the edges of the first and of the second leg of `r`. -/
theorem legSum_vert (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (b : E → ZMod 2) {r : D}
    (hr : Γ.IsRoot dir r) :
    legSum Γ dir b (Γ.vert r) =
      (b (Γ.edge (Γ.firstLeg dir r)), b (Γ.edge (Γ.secondLeg dir r))) := by
  obtain ⟨r₀, -, huniq⟩ := existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)
  have hmem : r ∈ Finset.univ.filter (fun r' => Γ.vert r' = Γ.vert r ∧ Γ.IsRoot dir r') :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hr⟩
  have hne : ∀ r' ∈ Finset.univ.filter (fun r' => Γ.vert r' = Γ.vert r ∧ Γ.IsRoot dir r'),
      r' = r := fun r' h' =>
    (huniq r' (Finset.mem_filter.1 h').2).trans (huniq r ⟨rfl, hr⟩).symm
  unfold legSum
  rw [Finset.sum_eq_single_of_mem r hmem fun r' h' hn => absurd (hne r' h') hn,
    Finset.sum_eq_single_of_mem r hmem fun r' h' hn => absurd (hne r' h') hn]

/-- The configuration of the theory `zmodTwo` with the edge labels `x`, in which the first two
labels of the state of each vertex are the labels of its two legs (so the third label is their
sum). -/
def fullEdgeConfig (x : E → ZMod 2) : (y : E ⊕ V) → zmodTwo.FullSiteBasis y
  | Sum.inl e => (x e : ZMod 2)
  | Sum.inr v => zmodTwoState (legSum Γ dir x v).1 (legSum Γ dir x v).2

/-- The configuration `c` of the theory `zmodTwo` translated by the chain `b`: the label of each
edge is moved by the value of `b` on it, and the first two labels of the state of each vertex by
the values of `b` on its two legs. -/
noncomputable def translateConfig (b : E → ZMod 2) (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    (y : E ⊕ V) → zmodTwo.FullSiteBasis y
  | Sum.inl e => (zmodTwo.fullEdgeLabel c e + b e : ZMod 2)
  | Sum.inr v => shiftState (legSum Γ dir b v).1 (legSum Γ dir b v).2 (zmodTwo.fullVertexState c v)

/-- Translating twice by the same chain gives the configuration back. -/
theorem translateConfig_translateConfig (b : E → ZMod 2)
    (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    translateConfig Γ dir b (translateConfig Γ dir b c) = c := by
  funext y
  rcases y with e | v
  · change zmodTwo.fullEdgeLabel c e + b e + b e = zmodTwo.fullEdgeLabel c e
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · change shiftState _ _ (shiftState _ _ (zmodTwo.fullVertexState c v)) = zmodTwo.fullVertexState c
      v
    rw [shiftState_shiftState, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
      shiftState_zero]

/-- Translating by the zero chain does nothing. -/
theorem translateConfig_zero (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    translateConfig Γ dir 0 c = c := by
  funext y
  rcases y with e | v
  · change zmodTwo.fullEdgeLabel c e + (0 : E → ZMod 2) e = zmodTwo.fullEdgeLabel c e
    rw [Pi.zero_apply, add_zero]
  · change shiftState _ _ (zmodTwo.fullVertexState c v) = zmodTwo.fullVertexState c v
    have h : legSum Γ dir 0 v = (0, 0) := by simp [legSum]
    rw [h, shiftState_zero]

/-- The translate of the configuration of the edge labels `x` is the configuration of the
translated edge labels. -/
theorem translateConfig_fullEdgeConfig (b x : E → ZMod 2) :
    translateConfig Γ dir b (fullEdgeConfig Γ dir x) = fullEdgeConfig Γ dir (x + b) := by
  funext y
  rcases y with e | v
  · rfl
  · refine zmodTwo_state_ext ?_ ?_
    · change (legSum Γ dir x v).1 + (legSum Γ dir b v).1 = (legSum Γ dir (x + b) v).1
      simp only [legSum, Pi.add_apply, Finset.sum_add_distrib]
    · change (legSum Γ dir x v).2 + (legSum Γ dir b v).2 = (legSum Γ dir (x + b) v).2
      simp only [legSum, Pi.add_apply, Finset.sum_add_distrib]

omit [DecidableEq V] in
/-- At the vertex of a root `r` of a trivalent map with a branching, a configuration of any
fusion theory is admissible exactly when the state of the vertex has the labels of the first
leg, of the second leg and of `r`. -/
theorem isFullAdmissibleAt_vert_iff {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (c : (y : E ⊕ V) → T.FullSiteBasis y) {r : D}
    (hr : Γ.IsRoot dir r) :
    T.IsFullAdmissibleAt Γ dir c (Γ.vert r) ↔
      (T.fullVertexState c (Γ.vert r)).1 = T.fullEdgeLabel c (Γ.edge (Γ.firstLeg dir r)) ∧
        (T.fullVertexState c (Γ.vert r)).2.1 = T.fullEdgeLabel c (Γ.edge (Γ.secondLeg dir r)) ∧
          (T.fullVertexState c (Γ.vert r)).2.2.1 = T.fullEdgeLabel c (Γ.edge r) := by
  constructor
  · intro h
    exact h r rfl hr
  · intro h r' hv hr'
    obtain ⟨r₀, -, huniq⟩ := existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)
    obtain rfl : r' = r := (huniq r' ⟨hv, hr'⟩).trans (huniq r ⟨rfl, hr⟩).symm
    exact h

omit [DecidableEq D] in
/-- The sum of the labels of the ends of edges at a vertex of a trivalent map has three terms:
the labels of the edges of a dart at the vertex and of the next two darts. -/
theorem vertexSum_vert (hΓ : Γ.IsTrivalent) (d : D) (x : E → ZMod 2) :
    LevinWen.ZModTwo.vertexSum Γ (Γ.vert d) x =
      x (Γ.edge d) + x (Γ.edge (Γ.rot d)) + x (Γ.edge (Γ.rot (Γ.rot d))) := by
  classical
  have h1 : Γ.rot d ≠ d := (hΓ d).2
  have h2 : Γ.rot (Γ.rot d) ≠ Γ.rot d := (hΓ (Γ.rot d)).2
  have h3 : Γ.rot (Γ.rot d) ≠ d := by
    intro h
    have h4 := (hΓ d).1
    rw [h] at h4
    exact h1 h4
  have hset : Finset.univ.filter (fun d' => Γ.vert d' = Γ.vert d) =
      {d, Γ.rot d, Γ.rot (Γ.rot d)} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact CombinatorialMapB.BranchingTest.vert_eq_iff_of_isTrivalent Γ hΓ d d'
  unfold LevinWen.ZModTwo.vertexSum
  rw [hset, Finset.sum_insert (by simp [h1.symm, h3.symm]), Finset.sum_insert (by simp [h2.symm]),
    Finset.sum_singleton, add_assoc]

omit [DecidableEq V] in
/-- The labels of the edges of the two legs of a root add up to the sum of the labels of the
edges of the two darts after the root. -/
theorem add_legs (x : E → ZMod 2) (r : D) :
    x (Γ.edge (Γ.firstLeg dir r)) + x (Γ.edge (Γ.secondLeg dir r)) =
      x (Γ.edge (Γ.rot r)) + x (Γ.edge (Γ.rot (Γ.rot r))) := by
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  split_ifs
  · rfl
  · exact add_comm _ _

/-- The configuration of the edge labels `x` is admissible at a vertex of a trivalent map with a
branching exactly when the fusion rule of `ℤ/2` holds there: the labels of the three ends of
edges at the vertex add up to `0`. -/
theorem isFullAdmissibleAt_fullEdgeConfig (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (x : E → ZMod 2) (v : V) :
    zmodTwo.IsFullAdmissibleAt Γ dir (fullEdgeConfig Γ dir x) v ↔
      LevinWen.ZModTwo.vertexSum Γ v x = 0 := by
  obtain ⟨r, ⟨rfl, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir v
  rw [isFullAdmissibleAt_vert_iff Γ dir zmodTwo hΓ hdir _ hr, vertexSum_vert Γ hΓ]
  have hs : zmodTwo.fullVertexState (fullEdgeConfig Γ dir x) (Γ.vert r) =
      zmodTwoState (x (Γ.edge (Γ.firstLeg dir r))) (x (Γ.edge (Γ.secondLeg dir r))) := by
    change zmodTwoState _ _ = _
    rw [legSum_vert Γ dir hΓ hdir x hr]
  rw [hs, add_assoc, ← add_legs Γ dir x r, CharTwo.add_eq_zero]
  constructor
  · rintro ⟨-, -, h⟩
    exact h.symm
  · intro h
    exact ⟨rfl, rfl, h.symm⟩

/-- Translation by a chain that satisfies the fusion rule of `ℤ/2` at a vertex of a trivalent map
with a branching keeps the configurations that are admissible at the vertex, and those that are
not. -/
theorem isFullAdmissibleAt_translateConfig (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (b : E → ZMod 2) (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) (v : V)
    (hb : LevinWen.ZModTwo.vertexSum Γ v b = 0) :
    zmodTwo.IsFullAdmissibleAt Γ dir (translateConfig Γ dir b c) v ↔
      zmodTwo.IsFullAdmissibleAt Γ dir c v := by
  obtain ⟨r, ⟨rfl, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir v
  rw [isFullAdmissibleAt_vert_iff Γ dir zmodTwo hΓ hdir _ hr,
    isFullAdmissibleAt_vert_iff Γ dir zmodTwo hΓ hdir _ hr]
  have hs : zmodTwo.fullVertexState (translateConfig Γ dir b c) (Γ.vert r) =
      shiftState (b (Γ.edge (Γ.firstLeg dir r))) (b (Γ.edge (Γ.secondLeg dir r)))
        (zmodTwo.fullVertexState c (Γ.vert r)) := by
    change shiftState _ _ _ = _
    rw [legSum_vert Γ dir hΓ hdir b hr]
  rw [hs]
  rw [vertexSum_vert Γ hΓ, add_assoc, ← add_legs Γ dir b r, CharTwo.add_eq_zero] at hb
  have h3 := zmodTwo_root (zmodTwo.fullVertexState c (Γ.vert r))
  change ((zmodTwo.fullVertexState c (Γ.vert r)).1 + b (Γ.edge (Γ.firstLeg dir r)) =
      zmodTwo.fullEdgeLabel c (Γ.edge (Γ.firstLeg dir r)) + b (Γ.edge (Γ.firstLeg dir r)) ∧
    (zmodTwo.fullVertexState c (Γ.vert r)).2.1 + b (Γ.edge (Γ.secondLeg dir r)) =
      zmodTwo.fullEdgeLabel c (Γ.edge (Γ.secondLeg dir r)) + b (Γ.edge (Γ.secondLeg dir r)) ∧
    (zmodTwo.fullVertexState c (Γ.vert r)).1 + b (Γ.edge (Γ.firstLeg dir r)) +
        ((zmodTwo.fullVertexState c (Γ.vert r)).2.1 + b (Γ.edge (Γ.secondLeg dir r))) =
      zmodTwo.fullEdgeLabel c (Γ.edge r) + b (Γ.edge r)) ↔ _
  rw [add_left_inj, add_left_inj, h3, hb, add_add_add_comm, add_left_inj]

omit [DecidableEq D] [DecidableEq V] in
/-- The boundary of a face `p`, multiplied by `s`: its value on an edge is `s` for each side of
the edge that lies on `p`. -/
theorem smul_dual_star_apply [DecidableEq E] [DecidableEq F] (hdir : Γ.IsBranching dir) (p : F)
    (s : ZMod 2) (e : E) :
    (s • Γ.dual.star p) e =
      (if Γ.face (dir e) = p then s else 0) + (if Γ.face (Γ.flip (dir e)) = p then s else 0) := by
  have h := Γ.dual_star_edge p (dir e)
  rw [hdir.1 e] at h
  rw [Pi.smul_apply, h, smul_eq_mul, mul_add]
  congr 1 <;> split_ifs <;> simp

variable [DecidableEq E]

omit [DecidableEq V] in
/-- At a root `r` of a trivalent map with a branching, the boundary of a face `p` multiplied by
`s` has on the edge of the first leg the value `s` for each of the two corners of `p` beside the
first leg, and likewise on the edge of the second leg. -/
theorem smul_dual_star_legs [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : ZMod 2) {r : D} (hr : Γ.IsRoot dir r) :
    (s • Γ.dual.star p) (Γ.edge (Γ.firstLeg dir r)) =
        (if Γ.face (dir (Γ.edge r)) = p then s else 0) +
          (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0) ∧
      (s • Γ.dual.star p) (Γ.edge (Γ.secondLeg dir r)) =
        (if Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = p then s else 0) +
          (if Γ.face (Γ.flip (dir (Γ.edge r))) = p then s else 0) := by
  obtain ⟨hL, hMid, hR⟩ := face_legs_of_isRoot Γ dir hΓ hdir r hr
  rw [smul_dual_star_apply Γ dir hdir, smul_dual_star_apply Γ dir hdir, hL, hMid, hR]
  exact ⟨rfl, rfl⟩

variable [Fintype V] [Fintype E]

/-- The operators `B_p^s` of the theory `zmodTwo` on a trivalent map with a branching, in closed
form: `B_p^s` takes the basis vector of a configuration that is admissible at the vertices of
the face `p` to the basis vector of its translate by `s` times the boundary of `p`, and kills
the basis vectors of the other configurations. -/
theorem fullLoopOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F)
    (s : ZMod 2) :
    zmodTwo.fullLoopOp Γ dir p s = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
      if (∀ d, Γ.face d = p → zmodTwo.IsFullAdmissibleAt Γ dir c (Γ.vert d)) ∧
        c' = translateConfig Γ dir (s • Γ.dual.star p) c then (1 : ℂ) else 0) := by
  classical
  unfold fullLoopOp
  congr 1
  ext c' c
  simp only [Matrix.of_apply]
  by_cases hc : ∀ d, Γ.face d = p → zmodTwo.IsFullAdmissibleAt Γ dir c (Γ.vert d)
  swap
  · rw [if_neg hc, if_neg fun h => hc h.1]
  rw [if_pos hc]
  have key : ∀ Ψ : E → Option (Σ x x', zmodTwo.V s x x') ×
      Option (Σ x x', zmodTwo.V x (zmodTwo.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          zmodTwo.FusesTo s (Ψ e).1 (Ψ e).2 (zmodTwo.fullEdgeLabel c e)
              (zmodTwo.fullEdgeLabel c' e)) ↔
      (∀ e, zmodTwo.fullEdgeLabel c' e = zmodTwo.fullEdgeLabel c e + (s • Γ.dual.star p) e) ∧
        Ψ = zmodTwoFusion Γ dir p s (zmodTwo.fullEdgeLabel c) := by
    intro Ψ
    simp only [fusesTo_zmodTwo_iff, smul_dual_star_apply Γ dir hdir, add_assoc]
    constructor
    · intro h
      exact ⟨fun e => (h e).1, funext fun e => Prod.ext (h e).2.1 (h e).2.2⟩
    · rintro ⟨h, rfl⟩ e
      exact ⟨h e, rfl, rfl⟩
  simp only [key]
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun Ψ _ hne => if_neg fun h => hne h.2)]
  have hcc : c' = translateConfig Γ dir (s • Γ.dual.star p) c ↔
      (∀ e, zmodTwo.fullEdgeLabel c' e = zmodTwo.fullEdgeLabel c e + (s • Γ.dual.star p) e) ∧
      ∀ r ∈ Finset.univ.filter (Γ.IsRoot dir), zmodTwo.fullVertexState c' (Γ.vert r) =
        zmodTwo.fullVertexState (translateConfig Γ dir (s • Γ.dual.star p) c) (Γ.vert r) := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · rintro ⟨h1, h2⟩
      funext x
      rcases x with e | v
      · exact h1 e
      · obtain ⟨r, ⟨rfl, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir v
        exact h2 r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
  by_cases hA : ∀ e, zmodTwo.fullEdgeLabel c' e = zmodTwo.fullEdgeLabel c e + (s • Γ.dual.star p) e
  · rw [if_pos ⟨hA, rfl⟩]
    have hmove : ∀ r ∈ Finset.univ.filter (Γ.IsRoot dir),
        zmodTwo.vertexMove s Γ dir (zmodTwoFusion Γ dir p s (zmodTwo.fullEdgeLabel c)) r
          (zmodTwo.fullVertexState c' (Γ.vert r)) (zmodTwo.fullVertexState c (Γ.vert r)) =
        if zmodTwo.fullVertexState c' (Γ.vert r) =
            zmodTwo.fullVertexState (translateConfig Γ dir (s • Γ.dual.star p) c) (Γ.vert r) then 1
        else 0 := by
      intro r hr
      have hr' := (Finset.mem_filter.1 hr).2
      rw [vertexMove_zmodTwo Γ dir hΓ hdir p s (zmodTwo.fullEdgeLabel c) hr'
        (zmodTwo.fullVertexState c (Γ.vert r)) (zmodTwo.fullVertexState c' (Γ.vert r)) (by
          rintro ⟨d, hv, hf⟩
          have := hc d hf r hv.symm hr'
          rwa [hv] at this)]
      obtain ⟨h1, h2⟩ := smul_dual_star_legs Γ dir hΓ hdir p s hr'
      rw [← h1, ← h2]
      change _ = if _ = shiftState _ _ _ then _ else _
      rw [legSum_vert Γ dir hΓ hdir _ hr']
    rw [Finset.prod_congr rfl hmove, Finset.prod_ite_zero, Finset.prod_const_one]
    by_cases h : c' = translateConfig Γ dir (s • Γ.dual.star p) c
    · rw [if_pos (hcc.1 h).2, if_pos ⟨hc, h⟩]
    · rw [if_neg fun h2 => h (hcc.2 ⟨hA, h2⟩), if_neg fun h2 => h h2.2]
  · rw [if_neg fun h => hA h.1, if_neg fun h => hA (hcc.1 h.2).1]

omit [DecidableEq D] [Fintype V] in
/-- The boundary of a face, multiplied by `s`, satisfies the fusion rule of `ℤ/2` at every vertex:
a boundary is a cycle. -/
theorem vertexSum_smul_dual_star [DecidableEq F] (p : F) (s : ZMod 2) (v : V) :
    LevinWen.ZModTwo.vertexSum Γ v (s • Γ.dual.star p) = 0 := by
  have h : LevinWen.ZModTwo.vertexSum Γ v (s • Γ.dual.star p) = Γ.star v ⬝ᵥ (s • Γ.dual.star p) :=
    (Γ.star_dotProduct v _).symm
  rw [h, dotProduct_smul, Γ.star_dotProduct_dual_star, smul_zero]

/-- The value of `B_p^s ψ` at a configuration, for the theory `zmodTwo` on a trivalent map with a
branching: the value of `ψ` at the translate of the configuration by `s` times the boundary of
`p` when the configuration is admissible at the vertices of `p`, and zero otherwise. -/
theorem fullLoopOp_zmodTwo_apply [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : ZMod 2) (ψ : EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y))
    (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    (zmodTwo.fullLoopOp Γ dir p s ψ).ofLp c =
      if ∀ d, Γ.face d = p → zmodTwo.IsFullAdmissibleAt Γ dir c (Γ.vert d) then
        ψ.ofLp (translateConfig Γ dir (s • Γ.dual.star p) c) else 0 := by
  classical
  rw [fullLoopOp_zmodTwo Γ dir hΓ hdir, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (translateConfig Γ dir (s • Γ.dual.star p) c) (Finset.mem_univ _)]
  · simp only [translateConfig_translateConfig, and_true,
      isFullAdmissibleAt_translateConfig Γ dir hΓ hdir _ c _ (vertexSum_smul_dual_star Γ p s _)]
    split_ifs <;> simp
  · intro c₀ _ hne
    rw [if_neg, zero_mul]
    rintro ⟨-, h⟩
    exact hne (by rw [h, translateConfig_translateConfig])

/-- The value of `B_p ψ` at a configuration, for the theory `zmodTwo` on a trivalent map with a
branching: the mean of the values of `ψ` at the configuration and at its translate by the
boundary of `p` when the configuration is admissible at the vertices of `p`, and zero
otherwise. -/
theorem fullPlaquetteOp_zmodTwo_apply [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir)
    (p : F) (ψ : EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y))
    (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    (zmodTwo.fullPlaquetteOp Γ dir p ψ).ofLp c =
      (if ∀ d, Γ.face d = p → zmodTwo.IsFullAdmissibleAt Γ dir c (Γ.vert d) then 1 else 0) *
        ((ψ.ofLp c + ψ.ofLp (translateConfig Γ dir (Γ.dual.star p) c)) / 2) := by
  have h2 : ∀ f : ZMod 2 → ℝ, ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h3 : ∀ f : ZMod 2 → EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y) →L[ℂ]
      EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y), ∑ s, f s = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  simp only [fullPlaquetteOp, qdim_zmodTwo, h2, h3, _root_.smul_apply, _root_.add_apply,
    PiLp.smul_apply, PiLp.add_apply, fullLoopOp_zmodTwo_apply Γ dir hΓ hdir, zero_smul, one_smul,
    translateConfig_zero, smul_eq_mul]
  split_ifs
  · push_cast
    rw [show ((1 : ℂ) * 1 + 1 * 1) = 2 by norm_num]
    ring
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Translations by two chains commute. -/
theorem translateConfig_comm (b b' : E → ZMod 2) (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) :
    translateConfig Γ dir b (translateConfig Γ dir b' c) =
      translateConfig Γ dir b' (translateConfig Γ dir b c) := by
  funext y
  rcases y with e | v
  · change zmodTwo.fullEdgeLabel c e + b' e + b e = zmodTwo.fullEdgeLabel c e + b e + b' e
    exact add_right_comm _ _ _
  · change shiftState _ _ (shiftState _ _ _) = shiftState _ _ (shiftState _ _ _)
    rw [shiftState_shiftState, shiftState_shiftState, add_comm (legSum Γ dir b' v).1,
      add_comm (legSum Γ dir b' v).2]

omit [Fintype V] in
/-- Translation by the boundary of a face keeps the configurations that are admissible at a
vertex of a trivalent map with a branching, and those that are not. -/
theorem isFullAdmissibleAt_translateConfig_dual_star [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) (v : V) :
    zmodTwo.IsFullAdmissibleAt Γ dir (translateConfig Γ dir (Γ.dual.star p) c) v ↔
      zmodTwo.IsFullAdmissibleAt Γ dir c v := by
  have h1 := vertexSum_smul_dual_star Γ p 1 v
  rw [one_smul] at h1
  exact isFullAdmissibleAt_translateConfig Γ dir hΓ hdir _ c v h1

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
idempotent. -/
theorem fullPlaquetteOp_zmodTwo_mul_self [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) :
    zmodTwo.fullPlaquetteOp Γ dir p * zmodTwo.fullPlaquetteOp Γ dir p = zmodTwo.fullPlaquetteOp Γ
        dir p := by
  ext ψ c
  rw [_root_.mul_apply_eq_comp]
  simp only [fullPlaquetteOp_zmodTwo_apply Γ dir hΓ hdir,
    isFullAdmissibleAt_translateConfig_dual_star Γ dir hΓ hdir, translateConfig_translateConfig]
  split_ifs <;> ring

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators of any
two faces commute. -/
theorem fullPlaquetteOp_zmodTwo_comm [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p q : F) :
    zmodTwo.fullPlaquetteOp Γ dir p * zmodTwo.fullPlaquetteOp Γ dir q =
      zmodTwo.fullPlaquetteOp Γ dir q * zmodTwo.fullPlaquetteOp Γ dir p := by
  ext ψ c
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
  simp only [fullPlaquetteOp_zmodTwo_apply Γ dir hΓ hdir,
    isFullAdmissibleAt_translateConfig_dual_star Γ dir hΓ hdir]
  rw [translateConfig_comm Γ dir (Γ.dual.star p) (Γ.dual.star q) c]
  split_ifs <;> ring

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
self-adjoint: with `fullPlaquetteOp_zmodTwo_mul_self` they are orthogonal projections. -/
theorem star_fullPlaquetteOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) : star (zmodTwo.fullPlaquetteOp Γ dir p) = zmodTwo.fullPlaquetteOp Γ dir p := by
  apply star_eq_self_of_apply
  intro c c'
  rw [fullPlaquetteOp_zmodTwo_apply Γ dir hΓ hdir, fullPlaquetteOp_zmodTwo_apply Γ dir hΓ hdir]
  simp only [PiLp.single_apply]
  by_cases h1 : c = c'
  · subst h1
    split_ifs <;> simp
  by_cases h2 : translateConfig Γ dir (Γ.dual.star p) c = c'
  · subst h2
    simp only [isFullAdmissibleAt_translateConfig_dual_star Γ dir hΓ hdir,
      translateConfig_translateConfig, if_neg h1, if_neg (Ne.symm h1)]
    split_ifs <;> simp
  · have h3 : translateConfig Γ dir (Γ.dual.star p) c' ≠ c := fun h =>
      h2 (by rw [← h, translateConfig_translateConfig])
    simp [h1, h2, h3, Ne.symm h1]

/-- The embedding of the Hilbert space of the edge labellings, which carries the Levin–Wen model
of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`, into the Hilbert space of the
configurations of the theory `zmodTwo`: the basis vector of a labelling `x` goes to the basis
vector of the configuration `fullEdgeConfig Γ dir x`. -/
noncomputable def edgeEmbedding : EuclideanSpace ℂ (E → ZMod 2) →ₗ[ℂ]
    EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.FullSiteBasis y) where
  toFun ψ := WithLp.toLp 2 fun c =>
    if c = fullEdgeConfig Γ dir (zmodTwo.fullEdgeLabel c) then ψ.ofLp (zmodTwo.fullEdgeLabel c) else
        0
  map_add' ψ φ := by
    ext c
    change (if _ then (ψ + φ).ofLp _ else 0) = (if _ then ψ.ofLp _ else 0) + if _ then _ else 0
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' a ψ := by
    ext c
    change (if _ then (a • ψ).ofLp _ else 0) = a • if _ then ψ.ofLp _ else 0
    split_ifs
    · rfl
    · rw [smul_zero]

omit [DecidableEq E] in
/-- The value of the image of a state at the configuration of a labelling is the value of the
state at the labelling. -/
theorem edgeEmbedding_apply_fullEdgeConfig (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (edgeEmbedding Γ dir ψ).ofLp (fullEdgeConfig Γ dir x) = ψ.ofLp x :=
  if_pos rfl

omit [DecidableEq E] in
/-- The image of a state vanishes at the configurations that are not configurations of
labellings. -/
theorem edgeEmbedding_apply_of_ne (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (c : (y : E ⊕ V) → zmodTwo.FullSiteBasis y) (h : ∀ x, c ≠ fullEdgeConfig Γ dir x) :
    (edgeEmbedding Γ dir ψ).ofLp c = 0 :=
  if_neg (h _)

omit [DecidableEq E] in
/-- The embedding `edgeEmbedding` is injective. -/
theorem edgeEmbedding_injective : Function.Injective (edgeEmbedding (V := V) Γ dir) := by
  intro ψ φ h
  ext x
  rw [← edgeEmbedding_apply_fullEdgeConfig Γ dir ψ x, ← edgeEmbedding_apply_fullEdgeConfig Γ dir φ
      x, h]

omit [DecidableEq E] in
/-- The embedding `edgeEmbedding` takes the basis vector of a labelling to the basis vector of its
configuration. -/
theorem edgeEmbedding_single (x : E → ZMod 2) :
    edgeEmbedding Γ dir (EuclideanSpace.single x 1) =
      EuclideanSpace.single (fullEdgeConfig Γ dir x) (1 : ℂ) := by
  ext c
  by_cases hc : c = fullEdgeConfig Γ dir x
  · subst hc
    rw [edgeEmbedding_apply_fullEdgeConfig]
    simp
  · have h1 : (EuclideanSpace.single (fullEdgeConfig Γ dir x) (1 : ℂ)).ofLp c = 0 := by
      simp [hc]
    rw [h1]
    change (if c = fullEdgeConfig Γ dir (zmodTwo.fullEdgeLabel c) then
      (EuclideanSpace.single x (1 : ℂ)).ofLp (zmodTwo.fullEdgeLabel c) else 0) = 0
    split_ifs with h2
    · have h3 : zmodTwo.fullEdgeLabel c ≠ x := fun h3 => hc (h3 ▸ h2)
      simp [h3]
    · rfl

omit [DecidableEq D] [Fintype V] in
/-- The sum of the labels of the ends of edges at a vertex is the dot product of the labelling
with the star of the vertex. -/
theorem vertexSum_eq_star_dotProduct (v : V) (x : E → ZMod 2) :
    LevinWen.ZModTwo.vertexSum Γ v x = Γ.star v ⬝ᵥ x :=
  (Γ.star_dotProduct v x).symm

/-- On a trivalent map with a branching, the vertex projection of the Levin–Wen model of the
fusion theory `zmodTwo` restricts, along the embedding `edgeEmbedding`, to the vertex projector
of the Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem fullVertexProj_zmodTwo_edgeEmbedding (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.fullVertexProj Γ dir v (edgeEmbedding Γ dir ψ) =
      edgeEmbedding Γ dir (LevinWen.ZModTwo.vertexProj Γ v ψ) := by
  ext c
  rw [fullVertexProj_apply_ofLp]
  by_cases hc : ∃ x, c = fullEdgeConfig Γ dir x
  · obtain ⟨x, rfl⟩ := hc
    rw [edgeEmbedding_apply_fullEdgeConfig, edgeEmbedding_apply_fullEdgeConfig,
        LevinWen.vertexProj_apply]
    simp only [isFullAdmissibleAt_fullEdgeConfig Γ dir hΓ hdir, vertexSum_eq_star_dotProduct]
    split_ifs <;> simp
  · rw [not_exists] at hc
    rw [edgeEmbedding_apply_of_ne Γ dir ψ c hc, edgeEmbedding_apply_of_ne Γ dir _ c hc, ite_self]

/-- On a trivalent map with a branching, the operators `B_p^s` of the Levin–Wen model of the
fusion theory `zmodTwo` restrict, along the embedding `edgeEmbedding`, to the operators `B_p^s`
of the Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem fullLoopOp_zmodTwo_edgeEmbedding [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir)
    (p : F) (s : ZMod 2) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.fullLoopOp Γ dir p s (edgeEmbedding Γ dir ψ) =
      edgeEmbedding Γ dir (LevinWen.ZModTwo.loopOp Γ p s ψ) := by
  ext c
  rw [fullLoopOp_zmodTwo_apply Γ dir hΓ hdir]
  by_cases hc : ∃ x, c = fullEdgeConfig Γ dir x
  · obtain ⟨x, rfl⟩ := hc
    rw [translateConfig_fullEdgeConfig, edgeEmbedding_apply_fullEdgeConfig,
        edgeEmbedding_apply_fullEdgeConfig,
      LevinWen.loopOp_apply]
    simp only [isFullAdmissibleAt_fullEdgeConfig Γ dir hΓ hdir, vertexSum_eq_star_dotProduct]
    split_ifs <;> simp
  · rw [not_exists] at hc
    rw [edgeEmbedding_apply_of_ne Γ dir (LevinWen.ZModTwo.loopOp Γ p s ψ) c hc,
      edgeEmbedding_apply_of_ne Γ dir ψ _ fun x hx => hc (x + s • Γ.dual.star p)
        (by rw [← translateConfig_fullEdgeConfig, ← hx, translateConfig_translateConfig]), ite_self]

/-- On a trivalent map with a branching, the plaquette operator of the Levin–Wen model of the
fusion theory `zmodTwo` restricts, along the embedding `edgeEmbedding`, to the plaquette operator
of the Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem fullPlaquetteOp_zmodTwo_edgeEmbedding [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.fullPlaquetteOp Γ dir p (edgeEmbedding Γ dir ψ) =
      edgeEmbedding Γ dir (LevinWen.ZModTwo.plaquetteOp Γ p ψ) := by
  ext c
  rw [fullPlaquetteOp_zmodTwo_apply Γ dir hΓ hdir]
  by_cases hc : ∃ x, c = fullEdgeConfig Γ dir x
  · obtain ⟨x, rfl⟩ := hc
    rw [translateConfig_fullEdgeConfig, edgeEmbedding_apply_fullEdgeConfig,
        edgeEmbedding_apply_fullEdgeConfig,
      edgeEmbedding_apply_fullEdgeConfig, LevinWen.plaquetteOp_apply]
    simp only [isFullAdmissibleAt_fullEdgeConfig Γ dir hΓ hdir, vertexSum_eq_star_dotProduct]
  · rw [not_exists] at hc
    rw [edgeEmbedding_apply_of_ne Γ dir (LevinWen.ZModTwo.plaquetteOp Γ p ψ) c hc,
      edgeEmbedding_apply_of_ne Γ dir ψ c hc,
      edgeEmbedding_apply_of_ne Γ dir ψ _ fun x hx => hc (x + Γ.dual.star p)
        (by rw [← translateConfig_fullEdgeConfig, ← hx, translateConfig_translateConfig])]
    simp

/-- On a trivalent map with a branching, the Levin–Wen Hamiltonian of the fusion theory `zmodTwo`
restricts, along the embedding `edgeEmbedding`, to the Hamiltonian of the Levin–Wen model of
`ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem fullHamiltonian_zmodTwo_edgeEmbedding [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.fullHamiltonian Γ dir (edgeEmbedding Γ dir ψ) =
      edgeEmbedding Γ dir (LevinWen.ZModTwo.hamiltonian Γ ψ) := by
  simp only [fullHamiltonian, LevinWen.ZModTwo.hamiltonian, _root_.sub_apply, _root_.neg_apply,
    _root_.sum_apply, fullVertexProj_zmodTwo_edgeEmbedding Γ dir hΓ hdir,
    fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir, map_sub, map_neg, map_sum]

/-- The theta graph on the torus is a cell decomposition of a surface of genus `1`. -/
theorem thetaTorus_hasGenus : thetaTorus.HasGenus 1 :=
  ⟨⟨0⟩, thetaTorus_connected, by simp [Nat.card_eq_fintype_card]⟩

/-- The theta graph on the sphere is a cell decomposition of a surface of genus `0`. -/
theorem thetaSphere_hasGenus : thetaSphere.HasGenus 0 :=
  ⟨⟨0⟩, thetaSphere_connected, by simp [Nat.card_eq_fintype_card]⟩

end ZModTwo

section ZModThree

/-- The weights of the vertex states of `zmodThree` are `1`. -/
theorem vertexWeight_zmodThree (a b c : ZMod 3) : zmodThree.vertexWeight a b c = 1 := by
  simp [vertexWeight, qdim_zmodThree]

/-- A vertex state of the theory `zmodThree` is determined by its first two labels. -/
theorem zmodThree_state_ext {y y' : Σ a b c, zmodThree.V a b c} (h1 : y.1 = y'.1)
    (h2 : y.2.1 = y'.2.1) : y = y' := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨a', b', c', ψ'⟩ := y'
  dsimp only at h1 h2
  subst h1 h2
  obtain rfl : c = c' := ψ.down.symm.trans ψ'.down
  exact congrArg (fun ψ => (⟨_, _, _, ψ⟩ : Σ a b c, zmodThree.V a b c))
    (Subsingleton.elim (α := PLift (a + b = c)) _ _)

/-- The conjugate of a value of the standard character of `ℤ/3` is its value at the opposite
element. -/
theorem star_stdAddChar (x : ZMod 3) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj _ _).symm

/-- The exponent of the phase that the three corners of a splitting vertex in the state with the
labels `a`, `b` contribute when a loop with label `s` crosses all three of them. -/
def zmodThreeCornerExp (s a b : ZMod 3) : ZMod 3 :=
  zmodThreeExp a (s + b) (-s) + (zmodThreeExp (-s) s b + -zmodThreeExp (s + a) (-s) (s + b)) +
    -zmodThreeExp s a b

/-- The exponents of the phases of the two vertices of the theta graph on the torus cancel. -/
theorem zmodThreeCornerExp_symm : ∀ s a b : ZMod 3,
    zmodThreeCornerExp s a b + -zmodThreeCornerExp s b a = 0 := by
  decide

/-- The F-symbols of the theory `zmodThree` are not all real: the one of the labels `2 2 1` is a
primitive cube root of unity. -/
theorem star_F_zmodThree_ne :
    star (zmodThree.F 2 2 1 2 ⟨1, ⟨by decide⟩, ⟨by decide⟩⟩ ⟨0, ⟨by decide⟩, ⟨by decide⟩⟩) ≠
      zmodThree.F 2 2 1 2 ⟨1, ⟨by decide⟩, ⟨by decide⟩⟩ ⟨0, ⟨by decide⟩, ⟨by decide⟩⟩ := by
  change star (zmodThreeCocycle 2 2 1) ≠ zmodThreeCocycle 2 2 1
  unfold zmodThreeCocycle
  rw [star_stdAddChar]
  intro h
  have h' := ZMod.injective_stdAddChar h
  revert h'
  decide

end ZModThree

end FullRegister

end FusionTheory
