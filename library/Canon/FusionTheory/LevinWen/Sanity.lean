import Canon.FusionTheory.LevinWen
import Canon.FusionTheory.LevinWen.Witnesses.EdgeSpace
import Canon.LatticeConjectures.LevinWen.Witnesses.GroundSpace
import Canon.Quantum.SiteOperator.Sanity

/-!
# Tests for the Levin–Wen model

**Sites.** An edge has one basis state for each label, given by the label of either of its two
darts, and the labels of the two darts are dual to each other (`edgeSiteEquiv`,
`card_siteBasis_edge`, `dartLabel_flip`); a vertex has the blank state and the basis vectors of
the splitting spaces with more than one (`card_siteBasis_vertex`). Without fusion
multiplicities a vertex is blank, the configurations are the labellings of the edges
(`edgeConfigEquiv`, `card_config_of_subsingleton`), and the Hilbert space of the model is the
space of the source, with the labellings of the edges as an orthonormal basis (`edgeEquiv`).

**The source's formulas.** For a theory without fusion multiplicities the Hilbert space is the
source's, and on it `Q_v` is the source's formula (79): it multiplies a labelling of the edges
by `δ_{ijk}` (`vertexProj_edgeEquiv_single`). For a face `p` that lies on the left of all its
sides, whose outer legs point away from it, and that meets each of its vertices in one corner
(`IsUniformFace`), `B_p^s` is the source's formula (80): its matrix entry between two labellings
is the product, over the corners of `p`, of one F-symbol with six labels (`cornerSymbol`), with
no weights, on every trivalent map with a branching (`loopOp_edgeEquiv_apply_of_uniform`,
`loopOp_single_apply_of_uniform`, and `plaquetteOp_single_apply_of_uniform` for `B_p`); each
corner contributes this F-symbol times the ratio of the weights of the old and the new vertex
state (`corner_sum_of_splitting`), and the weights cancel around the face. The inner triangle
of a prism is such a face (`loopOp_prism_edgeEquiv_apply`); for the Ising theory the six-label
F-symbols are Kitaev's (`fSymbol_ising`), and a vortex loop in the triangle has the
coefficients `1 / √2` (`loopOp_prism_ising`). When some outer legs point towards the face
(`IsLeftFace`), the entry is still a product over the corners (`loopOp_single_apply_of_left`):
a corner whose outer leg points towards the face is a fusion vertex and contributes the ratio
of the weights times one F-symbol, not conjugated (`corner_sum_of_fusion`, `cornerFactor`).
With other directions of the sides the corners carry the other F-symbols of the definition;
the tests below compute them.

**Vertex projections.** They are computed on basis vectors and are commuting self-adjoint
idempotents. On a trivalent map with a branching every vertex has exactly one root
(`existsUnique_isRoot`), and a configuration is admissible at the vertex exactly when it has a
state at this root (`isAdmissibleAt_vert_iff`). Without fusion multiplicities this holds exactly
when the labels of its three edges may fuse (`isAdmissibleAt_vert_iff_of_splitting`,
`isAdmissibleAt_vert_iff_of_fusion`, `isAdmissibleAt_vert_iff_of_subsingleton`), and the
configurations fixed by all vertex projections are the labellings of the edges that obey the
fusion rules at every vertex (`existsUnique_vertexProj_fixed`,
`nonempty_V_of_vertexProj_fixed`). For the Ising theory on the theta graph this is the fusion
rule of the three labels (`isAdmissibleAt_isingConfig`).

**The Fibonacci code.** For the Fibonacci theory, on every trivalent map with a branching, the
vertex projection is the source's formula for the Fibonacci code: it fixes the basis vector of a
configuration whose labels `i`, `j`, `k` on the three edges at the vertex, `0` for the vacuum and
`1` for `τ`, satisfy `i + j + k ≠ 1`, and kills the others (`vertexProj_fibonacci_single`,
`isAdmissibleAt_fibonacci_iff`). On the theta graph this leaves five of the eight labellings of
the edges (`card_vertexProj_fibonacci_thetaSphere_fixed`). There every matrix entry of `B_p^s`
is computed for the three faces and both labels, as a product of squared absolute values of
F-symbols and ratios of vertex weights (`loopOp_thetaSphere_fibonacciConfig_apply`,
`fibonacciLoopEntry`): a loop `τ` takes the labelling of the three edges by `τ` to itself with
the coefficient `φ⁻²` and to the two labellings with the vacuum on one side of the face with
the coefficient `φ^(-1/2)` (`loopOp_thetaSphere_fibonacci`). Every matrix entry of `B_p` is
`√(d_a d_b d_c d_a' d_b' d_c') / (D² d_o²)`, with `D² = 1 + φ²`, between two labellings that
obey the fusion rule and have the same label `o` on the edge that is not a side of the face,
and zero otherwise (`plaquetteOp_thetaSphere_fibonacciConfig_apply`). So the three plaquette
operators are commuting orthogonal projections (`plaquetteOp_thetaSphere_fibonacci_mul_self`,
`star_plaquetteOp_thetaSphere_fibonacci`, `plaquetteOp_thetaSphere_fibonacci_comm`), and the
code space, the ground space of the Hamiltonian, is the line of the vector with the
coefficients `√(d_a d_b d_c)` on the five labellings
(`groundSpace_levinWenHamiltonian_fibonacci_thetaSphere`,
`finrank_groundSpace_levinWenHamiltonian_fibonacci_thetaSphere`). For every theory, map and
branching: if the plaquette operators are self-adjoint idempotents and some non-zero vector is
fixed by them and by the vertex projections, the ground space of the Hamiltonian is the space
of the vectors fixed by all of them (`coe_groundSpace_levinWenHamiltonian_of_fixed`).

**The Hamiltonian, every fusion theory.** On a trivalent map with a branching it is self-adjoint
and its ground space is not zero, so it is the eigenspace of the least eigenvalue and never the
value `⊥` of an operator without one (`levinWenHamiltonian_hasGroundSpace`).

**Corner matrices.** The entries of the three matrices by which a loop changes the state of a
vertex when it crosses one of its corners are F-symbols of the theory, or their conjugates,
times ratios of the vertex weights (`moveL_apply`, `moveR_apply`, `moveMid_apply`).

**Loop and plaquette operators, every fusion theory.** The operators `B_p^s` and `B_p` kill the
configurations that are not admissible around the face, absorb the vertex projections of its
vertices and do not change the labels away from the face. On a trivalent map they commute with
all vertex projections (`loopOp_comm_vertexProj`, `plaquetteOp_comm_vertexProj`,
`levinWenHamiltonian_comm_vertexProj`), and the operator `B_p^s` of the vacuum label fixes the
admissible configurations (`loopOp_one_single`); for the trivial theory every `B_p` is the
identity and the Hamiltonian is the scalar `-(V + F)`. On the
theta graph `B_p^s` takes the vacuum configuration to the configuration with a loop with label
`s` around `p`, so that `B_p` has the coefficient `d_s / D²` there, and concentric loops fuse by
the fusion rules, with fusion multiplicities: `B_p^s` takes a loop with label `x` to the sum of
the loops with labels `y` with the multiplicities `N_{s x}^y` as coefficients
(`loopOp_thetaSphere_loopConfig`), and `B_p^s B_p^t = ∑_u N_{s t}^u B_p^u` on the loops
(`loopOp_loopOp_thetaSphere_loopConfig`).

**Locality.** On a trivalent map with a branching `B_p^s` and `B_p` act only on the vertices of
the face `p` and on the edges at these vertices: each is an operator on these tensor factors
tensored with the identity on all other edges and vertices, so its support lies in this set of
sites (`exists_loopOp_eq_localOpOn`, `support_plaquetteOp_subset`), and only the labels of the
sides of the face change (`loopOp_apply_of_dartLabel_ne`). The constraints of the vertices away
from `p` are not tested; `B_p` commutes with all vertex projections, so it preserves the
subspace on which the constraints of all vertices hold (`vertexProj_plaquetteOp_of_fixed`).

**The source's formula.** For the Ising theory on the theta graph every matrix entry of `B_p^s`
of the face `1` is computed (`loopOp_thetaSphere_isingConfig_apply`,
`loopOp_thetaSphere_isingConfig_apply_eq_zero`): between admissible configurations that differ
by the fusion of `s` into the two edges of the face it is the product, over the two corners of
the face, of an F-symbol and a ratio of vertex weights `(d_a d_b / d_c)^(1/4)`; all other
entries vanish. For example `B_p^σ` takes the configuration of two vortices fusing to the vacuum
to `√2 / 2` times the sum of the two configurations with the vacuum and with the fermion on the
first edge (`loopOp_thetaSphere_ising`); the same value is found at the other two faces, where
the loop crosses the other two kinds of corners (`loopOp_thetaSphere_ising_two`,
`loopOp_thetaSphere_ising_zero`). `B_p` of the Ising theory takes a loop with label `x` to
`d_x / D²` times the vacuum loop, which it fixes (`plaquetteOp_thetaSphere_ising_vacuumLoop`).
At the other two faces every matrix entry of `B_p^s` is computed as well
(`loopOp_thetaSphere_isingConfig_apply_two`, `loopOp_thetaSphere_isingConfig_apply_zero`), and
so is every matrix entry of `B_p` at the three faces: between two admissible configurations
with the same label `o` on the edge that is not a side of the face it is
`√(d d d d) / (D² d_o)`, with the quantum dimensions of the four labels on the sides of the
face, and it vanishes otherwise (`plaquetteOp_thetaSphere_isingConfig_apply` and its two
companions). So the three plaquette operators of the Ising theory on the theta graph are
commuting orthogonal projections (`plaquetteOp_thetaSphere_ising_mul_self`,
`star_plaquetteOp_thetaSphere_ising`, `plaquetteOp_thetaSphere_ising_comm`). The vectors fixed
by them and by the two vertex projections are the multiples of the vector with the coefficients
`√(d_a d_b d_c)` on the labellings of the edges that obey the fusion rule, so the ground space
of the Hamiltonian of the Ising theory on the theta graph on the sphere is one-dimensional
(`groundSpace_levinWenHamiltonian_ising_thetaSphere`,
`finrank_groundSpace_levinWenHamiltonian_ising_thetaSphere`).
For the semion theory `B_p^s` multiplies the labels of the two edges of the face by `s`, and
`B_p` is a self-adjoint idempotent (`plaquetteOp_thetaSphere_semion_mul_self`,
`star_plaquetteOp_thetaSphere_semion`).

**The group of order two.** For the theory `zmodTwo`, on every trivalent map with a branching,
the isomorphism `edgeEquiv` carries the vertex projectors, the operators `B_p^s`, the plaquette
operators and the Hamiltonian of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`, which is written with the source's formula and qubits on the edges,
to those of the model (`vertexProj_zmodTwo_edgeEquiv`, `loopOp_zmodTwo_edgeEquiv`,
`plaquetteOp_zmodTwo_edgeEquiv`, `levinWenHamiltonian_zmodTwo_edgeEquiv`). The plaquette
operators are commuting orthogonal projections, the ground space is the space of the vectors
fixed by all `Q_v` and `B_p`, and on a map of genus `g` it has dimension `4 ^ g`, as for the
toric code (`finrank_groundSpace_levinWenHamiltonian_zmodTwo`): `4` on the torus, `1` on the
sphere.

**The choice of the branching.** For the theory `zmodTwo` the operators of any two branchings of
a trivalent map are equal (`vertexProj_zmodTwo_eq`, `plaquetteOp_zmodTwo_eq`,
`levinWenHamiltonian_zmodTwo_eq`). For a theory without fusion multiplicities whose labels are
their own duals and whose fusion rules are symmetric in the three labels, the vertex
projections do not depend on the branching (`vertexProj_eq_of_symmetric`); the Ising theory is
one (`vertexProj_ising_eq`). If moreover the F-symbols have the tetrahedral symmetry that
exchanges the two sides of a corner, as those of the Ising theory do (`cornerSymmetry_ising`),
the factor of a corner is the same at a splitting and at a fusion vertex
(`cornerFactor_eq_of_symmetric`), so `B_p^s` and `B_p` are the same for any two branchings for
which the face lies on the left of its sides (`loopOp_eq_of_left`, `plaquetteOp_eq_of_left`,
`plaquetteOp_ising_eq_of_left`): on the theta graph and on the prism the plaquette operator of
the Ising theory does not change when the outer legs are reversed
(`plaquetteOp_thetaSphere_ising_eq`, `plaquetteOp_prism_ising_eq`).

**Complex F-symbols.** The theory `zmodThree` of the group of order three with a non-trivial
3-cocycle has F-symbols that are not real (`star_F_zmodThree_ne`). The theta graph on the torus
has one face, which meets each of the two vertices in all three corners; one vertex is a
splitting vertex and the other a fusion vertex. Every `B_p^s` of this theory fixes the basis
vectors of the configurations that are admissible at both vertices
(`loopOp_thetaTorus_zmodThree_single`): the phases of the six corners cancel, which they do only
with the complex conjugations where the definition has them. So `B_p` is the product of the two
vertex projections, a self-adjoint idempotent (`plaquetteOp_thetaTorus_zmodThree`).

Most of the values are computed in a second form of the model, with a full vertex state at every
vertex (`Canon.FusionTheory.LevinWen.Witnesses.FullRegister`), and carried over along the
embedding of `Canon.FusionTheory.LevinWen.Witnesses.Bridge`, under which the operators of the
model are compressions of those of the second form; the isomorphism `edgeEquiv` and the
comparison with the model of the group of order two are in
`Canon.FusionTheory.LevinWen.Witnesses.EdgeSpace`. The source's formulas and the tests of the
theory `zmodThree` and of the Ising theory on the face `1` are computed in the model itself.
-/

namespace FusionTheory

namespace LevinWenTest

open CombinatorialMapB hiding star

open FullRegister (toEuclideanCLM_single clm_ext_single moveL_apply_ne_zero
  moveMid_apply_ne_zero moveR_apply_ne_zero vertexWeight_zmodThree zmodThree_state_ext
  star_stdAddChar zmodThreeCornerExp zmodThreeCornerExp_symm)

open EdgeSpace (edgeConfigEquiv edgeEquiv)

universe u

section Branchings

/-- The orientation of the theta graph on the sphere in which the edges `0` and `1` leave the
vertex `0` and the edge `2` enters it is a branching. -/
theorem thetaSphere_isBranching : thetaSphere.IsBranching ![0, 1, 5] :=
  FullRegister.thetaSphere_isRootChoice.branching

/-- The orientation of the theta graph on the torus in which the edges `0` and `1` leave the
vertex `0` and the edge `2` enters it is a branching. -/
theorem thetaTorus_isBranching : thetaTorus.IsBranching ![0, 1, 5] :=
  FullRegister.thetaTorus_isRootChoice.branching

end Branchings

section Roots

variable {D V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  (dir : E → D)

omit [DecidableEq D] in
/-- On a trivalent map with a branching every vertex has exactly one root: the dart of the one
edge that enters a splitting vertex, or leaves a fusion vertex. -/
theorem existsUnique_isRoot (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V) :
    ∃! r, Γ.vert r = v ∧ Γ.IsRoot dir r :=
  FullRegister.existsUnique_isRoot Γ dir hΓ hdir v

/-- The roots of the theta graph on the sphere, with the edges `0` and `1` leaving the vertex
`0` and the edge `2` entering it, are the two darts of the edge `2`: the dart `2` at the
splitting vertex `0` and the dart `5` at the fusion vertex `1`. -/
theorem isRoot_thetaSphere_iff : ∀ r, thetaSphere.IsRoot ![0, 1, 5] r ↔ r = 2 ∨ r = 5 := by
  decide

/-- With all three edges leaving the vertex `0` and entering the vertex `1`, an orientation that
is not a branching, the theta graph on the sphere has no root. -/
theorem not_isRoot_thetaSphere : ∀ r, ¬ thetaSphere.IsRoot ![0, 1, 2] r := by
  decide

/-- The legs of the two vertices of the theta graph on the sphere. At the splitting vertex `0`
with root `2` the first leg is the dart `1`, which follows the root clockwise, and the second
leg is the dart `0`; at the fusion vertex `1` with root `5` the first leg is the dart `4`,
which follows the root counterclockwise, and the second leg is the dart `3`. -/
theorem legs_thetaSphere :
    thetaSphere.firstLeg ![0, 1, 5] 2 = 1 ∧ thetaSphere.secondLeg ![0, 1, 5] 2 = 0 ∧
      thetaSphere.firstLeg ![0, 1, 5] 5 = 4 ∧ thetaSphere.secondLeg ![0, 1, 5] 5 = 3 := by
  decide

end Roots

section SiteBasis

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)

/-- The label of a dart, read off the state of its edge. -/
theorem dartLabel_eq (c : (x : E ⊕ V) → T.SiteBasis Γ x) {d : D} {e : E} (h : Γ.edge d = e) :
    T.dartLabel Γ c d = (c (Sum.inl e)).1 ⟨d, h⟩ := by
  subst h
  rfl

/-- The two darts of an edge carry labels dual to each other. -/
theorem dartLabel_flip (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ c (Γ.flip d) = T.dual (T.dartLabel Γ c d) := by
  rw [dartLabel_eq T Γ c (((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm)]
  exact (c (Sum.inl (Γ.edge d))).2 ⟨d, rfl⟩

/-- Two configurations with the same labels along a direction of every edge and the same vertex
registers are equal. -/
theorem config_ext (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)
    {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : ∀ e, T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e))
    (hv : ∀ v, c (Sum.inr v) = c' (Sum.inr v)) : c = c' := by
  funext x
  rcases x with e | v
  · apply Subtype.ext
    funext d
    obtain ⟨d, hd⟩ := d
    have h0 := he e
    rw [dartLabel_eq T Γ c (hdir e), dartLabel_eq T Γ c' (hdir e)] at h0
    rcases (Γ.edge_eq_iff (dir e) d).1 ((hdir e).trans hd.symm) with rfl | rfl
    · exact h0
    · have h1 := (c (Sum.inl e)).2 ⟨dir e, hdir e⟩
      have h2 := (c' (Sum.inl e)).2 ⟨dir e, hdir e⟩
      exact h1.trans ((congrArg T.dual h0).trans h2.symm)
  · exact hv v

variable [DecidableEq D]

/-- The basis states of an edge correspond to the labels: a basis state is given by the label
of either dart of the edge. -/
def edgeSiteEquiv (d : D) : T.SiteBasis Γ (Sum.inl (Γ.edge d) : E ⊕ V) ≃ M where
  toFun s := s.1 ⟨d, rfl⟩
  invFun a := ⟨fun d' => if d'.1 = d then a else T.dual a, fun d' => by
    change (if Γ.flip d'.1 = d then a else T.dual a) = T.dual (if d'.1 = d then a else T.dual a)
    have h2 := (Γ.edge_eq_iff d d'.1).1 d'.2.symm
    by_cases h : d'.1 = d
    · rw [if_pos h, if_neg (by rw [h]; exact Γ.flip_ne d)]
    · have h3 : d'.1 = Γ.flip d := h2.resolve_left h
      rw [if_neg h, if_pos (by rw [h3, Γ.flip_flip]), BasicTest.dual_dual]⟩
  left_inv s := by
    refine Subtype.ext (funext fun d' => ?_)
    change (if d'.1 = d then s.1 ⟨d, rfl⟩ else T.dual (s.1 ⟨d, rfl⟩)) = s.1 d'
    have h2 := (Γ.edge_eq_iff d d'.1).1 d'.2.symm
    by_cases h : d'.1 = d
    · rw [if_pos h]
      exact congrArg s.1 (Subtype.ext h.symm)
    · have h3 : d'.1 = Γ.flip d := h2.resolve_left h
      rw [if_neg h, ← s.2 ⟨d, rfl⟩]
      exact congrArg s.1 (Subtype.ext h3.symm)
  right_inv a := if_pos rfl

/-- The local space of an edge has one basis vector for each label. -/
theorem card_siteBasis_edge [DecidableEq E] (e : E) :
    Fintype.card (T.SiteBasis Γ (Sum.inl e : E ⊕ V)) = Fintype.card M := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  exact Fintype.card_congr (edgeSiteEquiv T Γ d)

/-- The basis states of a vertex: the blank state, and the basis vectors of the splitting spaces
that have more than one. -/
theorem card_siteBasis_vertex [DecidableEq E] (v : V) :
    Fintype.card (T.SiteBasis Γ (Sum.inr v : E ⊕ V)) =
      1 + ∑ a, ∑ b, ∑ c, if 1 < Fintype.card (T.V a b c) then Fintype.card (T.V a b c) else 0 := by
  change Fintype.card (Option {x : Σ a b c, T.V a b c //
    1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}) = _
  rw [Fintype.card_option, add_comm, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · simp
  · simp

end SiteBasis

/-- In a theory without fusion multiplicities the local space of a vertex is `ℂ`: the blank
state is its only basis state. -/
theorem card_siteBasis_vertex_of_subsingleton {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq E] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (hT : ∀ a b c, Subsingleton (T.V a b c)) (v : V) :
    Fintype.card (T.SiteBasis Γ (Sum.inr v : E ⊕ V)) = 1 := by
  have hle : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  have : IsEmpty {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} :=
    ⟨fun x => absurd x.2 (not_lt.2 (hle _ _ _))⟩
  exact Fintype.card_eq_one_iff.2 ⟨(none : Option {x : Σ a b c, T.V a b c //
    1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}), fun y => Option.rec rfl (fun x => isEmptyElim x) y⟩

section SiteBasis

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)

/-- In a theory without fusion multiplicities the Hilbert space of the model is the tensor
product of the spaces of the edges: it has one basis vector for each labelling of the edges. -/
theorem card_config_of_subsingleton [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hT : ∀ a b c, Subsingleton (T.V a b c)) :
    Fintype.card ((x : E ⊕ V) → T.SiteBasis Γ x) = Fintype.card M ^ Fintype.card E := by
  rw [Fintype.card_pi, Fintype.prod_sum_type]
  simp only [card_siteBasis_edge, card_siteBasis_vertex_of_subsingleton T Γ hT,
    Finset.prod_const, Finset.card_univ, one_pow, mul_one]

/-- In the theory `zmodThree` no configuration has the label `1` on both darts of an edge: the
other dart of a dart with the label `1` has the label `2`. -/
theorem dartLabel_flip_zmodThree {D : Type} [Fintype D] [DecidableEq D]
    (Γ : CombinatorialMapB D V E F) (c : (x : E ⊕ V) → zmodThree.SiteBasis Γ x) (d : D)
    (h : zmodThree.dartLabel Γ c d = 1) : zmodThree.dartLabel Γ c (Γ.flip d) = 2 := by
  rw [dartLabel_flip, h]
  decide

variable (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)

/-- The configuration of a labelling of the edges has the label of an edge on the dart at which
the edge starts, and the dual label on the other dart. -/
theorem dartLabel_edgeConfig (l : E → M) (e : E) :
    T.dartLabel Γ (T.edgeConfig (V := V) Γ dir hdir l) (dir e) = l e ∧
      T.dartLabel Γ (T.edgeConfig (V := V) Γ dir hdir l) (Γ.flip (dir e)) = T.dual (l e) := by
  rw [dartLabel_flip, FullRegister.dartLabel_edgeConfig_dir]
  exact ⟨rfl, rfl⟩

/-- The configuration of a labelling of the edges has blank vertices. -/
theorem edgeConfig_vertex (l : E → M) (v : V) : T.edgeConfig Γ dir hdir l (Sum.inr v) = none :=
  rfl

/-- Different labellings of the edges have different configurations. -/
theorem edgeConfig_injective : Function.Injective (T.edgeConfig (V := V) Γ dir hdir) :=
  FullRegister.edgeConfig_injective T Γ dir hdir

/-- In a theory without fusion multiplicities every configuration is the configuration of a
labelling of the edges, the labelling by its labels along the orientation: the configurations
are the labellings of the edges. -/
theorem edgeConfig_dartLabel (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.edgeConfig Γ dir hdir (fun e => T.dartLabel Γ c (dir e)) = c :=
  FullRegister.edgeConfig_dartLabel T Γ dir hdir hT c

end SiteBasis

section General

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)

variable [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The vertex projection fixes the basis vector of a configuration that is admissible at the
vertex and kills the basis vectors of the other configurations. -/
theorem vertexProj_single (b : {dir : E → D // Γ.IsBranching dir}) (v : V)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.vertexProj Γ b v (EuclideanSpace.single c 1) =
      if T.IsAdmissibleAt Γ b.1 c v then EuclideanSpace.single c 1 else 0 := by
  unfold vertexProj
  rw [toEuclideanCLM_single]
  ext c'
  by_cases hc : c' = c
  · subst hc
    by_cases h : T.IsAdmissibleAt Γ b.1 c' v <;> simp [h]
  · by_cases h : T.IsAdmissibleAt Γ b.1 c v <;> simp [h, hc]

/-- The vertex projection is idempotent. -/
theorem vertexProj_mul_self (b : {dir : E → D // Γ.IsBranching dir}) (v : V) :
    T.vertexProj Γ b v * T.vertexProj Γ b v = T.vertexProj Γ b v := by
  unfold vertexProj
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext c
  split_ifs <;> simp

/-- The vertex projection is self-adjoint. -/
theorem star_vertexProj (b : {dir : E → D // Γ.IsBranching dir}) (v : V) :
    star (T.vertexProj Γ b v) = T.vertexProj Γ b v := by
  unfold vertexProj
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2
  funext c
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The vertex projections commute with each other. -/
theorem vertexProj_comm (b : {dir : E → D // Γ.IsBranching dir}) (v w : V) :
    T.vertexProj Γ b v * T.vertexProj Γ b w = T.vertexProj Γ b w * T.vertexProj Γ b v := by
  unfold vertexProj
  rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext c
  exact mul_comm _ _

/-- The operator `B_p^s` kills the basis vector of a configuration that is not admissible at
some vertex of the face `p`. -/
theorem loopOp_single_of_not_isAdmissibleAt [DecidableEq F] (dir : E → D) (p : F) (s : M)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) (hd : Γ.face d = p)
    (h : ¬ T.IsAdmissibleAt Γ dir c (Γ.vert d)) :
    T.loopOp Γ dir p s (EuclideanSpace.single c 1) = 0 := by
  unfold loopOp
  rw [toEuclideanCLM_single]
  ext c'
  simp only [Matrix.of_apply]
  rw [if_neg fun hall => h (hall d hd)]
  rfl

/-- The plaquette operator `B_p` kills the basis vector of a configuration that is not
admissible at some vertex of the face `p`. -/
theorem plaquetteOp_single_of_not_isAdmissibleAt [DecidableEq F]
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) (hd : Γ.face d = p)
    (h : ¬ T.IsAdmissibleAt Γ b.1 c (Γ.vert d)) :
    T.plaquetteOp Γ b p (EuclideanSpace.single c 1) = 0 := by
  unfold plaquetteOp
  simp [loopOp_single_of_not_isAdmissibleAt T Γ b.1 p _ c d hd h]

/-- In a theory without fusion multiplicities, a vertex state is determined by its labels. -/
theorem state_ext_of_card_le_one (hT : ∀ a b c, Fintype.card (T.V a b c) ≤ 1)
    {y y' : Σ a b c, T.V a b c} (h : (y.1, y.2.1, y.2.2.1) = (y'.1, y'.2.1, y'.2.2.1)) :
    y = y' := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨a', b', c', ψ'⟩ := y'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have := Fintype.card_le_one_iff_subsingleton.1 (hT a b c)
  rw [Subsingleton.elim ψ ψ']

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities a vertex has the blank state only. -/
theorem subsingleton_siteBasis_vertex (hT : ∀ a b c, Fintype.card (T.V a b c) ≤ 1) (v : V) :
    Subsingleton (T.SiteBasis Γ (Sum.inr v : E ⊕ V)) := by
  have : IsEmpty {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} :=
    ⟨fun x => absurd x.2 (not_lt.2 (hT _ _ _))⟩
  exact inferInstanceAs (Subsingleton (Option {x : Σ a b c, T.V a b c //
    1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities, a vertex state is the state of a configuration at
a dart exactly when its three labels are the labels that the edges show there. -/
theorem isStateAt_iff_of_card_le_one (hT : ∀ a b c, Fintype.card (T.V a b c) ≤ 1) (dir : E → D)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) (x : Σ a b c, T.V a b c) :
    T.IsStateAt Γ dir c r x ↔ (x.1, x.2.1, x.2.2.1) = T.stateLabels Γ dir c r := by
  unfold IsStateAt
  refine and_iff_left ?_
  generalize c (Sum.inr (Γ.vert r)) = o
  obtain _ | y := o
  · exact le_antisymm (hT _ _ _) (Fintype.card_pos_iff.2 ⟨x.2.2.2⟩)
  · exact absurd y.2 (not_lt.2 (hT _ _ _))

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- In a theory without fusion multiplicities, a sum over the pairs of a state of `c'` and a
state of `c` at a dart has at most one term. -/
theorem sum_isStateAt_of_card_le_one (hT : ∀ a b c, Fintype.card (T.V a b c) ≤ 1) (dir : E → D)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D)
    (f : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ) {x x' : Σ a b c, T.V a b c}
    (hx' : T.IsStateAt Γ dir c' r x') (hx : T.IsStateAt Γ dir c r x) :
    (∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if T.IsStateAt Γ dir c' r y' ∧ T.IsStateAt Γ dir c r y then f y' y else 0) = f x' x := by
  rw [isStateAt_iff_of_card_le_one T Γ hT] at hx' hx
  rw [Finset.sum_eq_single_of_mem x' (Finset.mem_univ _), Finset.sum_eq_single_of_mem x
    (Finset.mem_univ _), if_pos ⟨(isStateAt_iff_of_card_le_one T Γ hT _ _ _ _).2 hx',
      (isStateAt_iff_of_card_le_one T Γ hT _ _ _ _).2 hx⟩]
  · intro y _ hy
    refine if_neg fun h => hy (state_ext_of_card_le_one T hT ?_)
    exact ((isStateAt_iff_of_card_le_one T Γ hT _ _ _ _).1 h.2).trans hx.symm
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun y _ => if_neg fun h => hy' (state_ext_of_card_le_one T hT ?_)
    exact ((isStateAt_iff_of_card_le_one T Γ hT _ _ _ _).1 h.1).trans hx'.symm

end General

section Moves

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The entries of the corner matrix `moveL`, for a strand with label `s` that crosses the
corner between the root and the first leg of a splitting vertex: the coefficient of the state
`x' ∈ V a' b c'` in the image of the state `x ∈ V a b c` is the ratio of the vertex weights
times the conjugate of the F-symbol between the left tree of `ψa`, `x'` and the right tree of
`ψc`, `x`. -/
theorem moveL_apply (s : M) {a a' b c c' : M} (ψa : T.V s a a') (ψc : T.V s c c')
    (x : T.V a b c) (x' : T.V a' b c') :
    T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) ⟨a', b, c', x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) *
        star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) :=
  FullRegister.moveL_apply T s ψa ψc x x'

/-- The entries of the corner matrix `moveR`, for a strand with label `s` that crosses the
corner between the second leg and the root of a splitting vertex: the coefficient of the state
`x' ∈ V a b' c'` in the image of the state `x ∈ V a b c` is the ratio of the vertex weights
times the F-symbol between the left tree of `x`, `χc` and the right tree of `x'`, `χb`. -/
theorem moveR_apply (s : M) {a b b' c c' : M} (χb : T.V b (T.dual s) b')
    (χc : T.V c (T.dual s) c') (x : T.V a b c) (x' : T.V a b' c') :
    T.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) ⟨a, b', c', x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) *
        T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩ :=
  FullRegister.moveR_apply T s χb χc x x'

/-- The entries of the corner matrix `moveMid`, for a strand with label `s` that crosses the
corner between the two legs of a splitting vertex, where it turns around: the coefficient of
the state `x' ∈ V a' b' c` in the image of the state `x ∈ V a b c` is the ratio of the vertex
weights times `√d_s` times a sum of products of two F-symbols, one for the turn of the strand
and one for its passage across the vertex. -/
theorem moveMid_apply (s : M) {a a' b b' c : M} (χa : T.V a (T.dual s) a') (ψb : T.V s b b')
    (x : T.V a b c) (x' : T.V a' b' c) :
    T.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) ⟨a', b', c, x'⟩ ⟨a, b, c, x⟩ =
      (T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s) : ℝ) *
        ∑ χ : T.V (T.dual s) b' b,
          T.F (T.dual s) s b b ⟨T.one, T.cupRev s, T.unitR b⟩ ⟨b', χ, ψb⟩ *
            star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) :=
  FullRegister.moveMid_apply T s χa ψb x x'

/-- The weight of a vertex state is the fourth root of `d_a d_b / d_c`: for the Ising theory
the vertex that splits the vacuum into two vortices has the weight `2^(1/4)`. -/
theorem vertexWeight_ising :
    ising.vertexWeight Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one = √(√2) := by
  simp [vertexWeight, qdim_ising]

/-- A vertex state with the vacuum on its second leg has the weight `1`. -/
theorem vertexWeight_one_right (a : M) : T.vertexWeight a T.one a = 1 := by
  have h : T.qdim a ≠ 0 := (lt_of_lt_of_le one_pos (BasicTest.one_le_qdim T a)).ne'
  unfold vertexWeight
  rw [BasicTest.qdim_one, mul_one, div_self h, Real.sqrt_one, Real.sqrt_one]

/-- A loop that is not fused into any edge leaves the state of every vertex as it is. -/
theorem vertexMove_none {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] (s : M)
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (r : D) :
    T.vertexMove s Γ dir (fun _ => (none, none)) r = 1 := by
  unfold vertexMove
  simp only [moveL, moveR, moveMid, mul_one, Matrix.map_one star (star_zero ℂ) (star_one ℂ),
    ite_self]

/-- A loop that is fused into an edge only on its left, by a vector of `V s x x'`, takes the
label `x` of the edge to `x'`. -/
theorem fusesTo_some_none (s : M) {x x' : M} (ψ : T.V s x x') (l l' : M) :
    T.FusesTo s (some ⟨x, x', ψ⟩) none l l' ↔ l = x ∧ l' = x' := by
  change x = l ∧ x' = l' ↔ l = x ∧ l' = x'
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

end Moves

section Carried

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})

/-- The component of the image of a vector under the vertex projection at a configuration is
the component of the vector if the configuration is admissible at the vertex, and zero
otherwise. -/
theorem vertexProj_apply_ofLp (v : V)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.vertexProj Γ b v x).ofLp c = if T.IsAdmissibleAt Γ b.1 c v then x.ofLp c else 0 := by
  unfold vertexProj
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The basis vector of a configuration is fixed by the vertex projection exactly when the
configuration is admissible at the vertex. -/
theorem vertexProj_single_eq_iff (v : V) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.vertexProj Γ b v (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 ↔
      T.IsAdmissibleAt Γ b.1 c v := by
  rw [vertexProj_single]
  constructor
  · intro h
    by_contra hn
    rw [if_neg hn] at h
    have h1 := congrArg (fun x => x.ofLp c) h
    simp at h1
  · intro h
    rw [if_pos h]

/-- The operator `B_p^s` absorbs the vertex projection of every vertex of the face `p`. -/
theorem loopOp_mul_vertexProj [DecidableEq F] (p : F) (s : M) (d : D) (hd : Γ.face d = p) :
    T.loopOp Γ b.1 p s * T.vertexProj Γ b (Γ.vert d) = T.loopOp Γ b.1 p s := by
  refine clm_ext_single fun c => ?_
  rw [_root_.mul_apply_eq_comp, vertexProj_single]
  split_ifs with h
  · rfl
  · rw [map_zero]
    exact (loopOp_single_of_not_isAdmissibleAt T Γ b.1 p s c d hd h).symm

/-- The plaquette operator `B_p` absorbs the vertex projection of every vertex of the face `p`:
it is supported on the subspace on which the vertex constraints around `p` hold. -/
theorem plaquetteOp_mul_vertexProj [DecidableEq F] (p : F) (d : D) (hd : Γ.face d = p) :
    T.plaquetteOp Γ b p * T.vertexProj Γ b (Γ.vert d) = T.plaquetteOp Γ b p := by
  refine clm_ext_single fun c => ?_
  rw [_root_.mul_apply_eq_comp, vertexProj_single]
  split_ifs with h
  · rfl
  · rw [map_zero]
    exact (plaquetteOp_single_of_not_isAdmissibleAt T Γ b p c d hd h).symm

/-- The operator `B_p^s` does not change the label of an edge that has the face `p` on neither
side: its matrix entries between configurations with different labels on such an edge vanish. -/
theorem loopOp_apply_of_dartLabel_ne [DecidableEq F] (dir : E → D) (p : F) (s : M)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (e : E) (h1 : Γ.face (dir e) ≠ p)
    (h2 : Γ.face (Γ.flip (dir e)) ≠ p)
    (hne : T.dartLabel Γ c (dir e) ≠ T.dartLabel Γ c' (dir e)) :
    (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' = 0 := by
  unfold loopOp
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

/-- A vector that is fixed by all vertex projections and all plaquette operators is an
eigenvector of the Hamiltonian with eigenvalue `-(V + F)`, minus the number of vertices and
faces. -/
theorem levinWenHamiltonian_apply_of_fixed [Fintype F] [DecidableEq F]
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (hQ : ∀ v, T.vertexProj Γ b v x = x) (hB : ∀ p, T.plaquetteOp Γ b p x = x) :
    T.levinWenHamiltonian Γ b x = -((Fintype.card V + Fintype.card F : ℕ) : ℂ) • x := by
  unfold levinWenHamiltonian
  simp only [_root_.sub_apply, _root_.neg_apply, _root_.sum_apply, hQ,
    hB, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_add]
  module

end Carried

/-- The Hamiltonian on the basis vector of a configuration: each vertex at which the
configuration is admissible contributes `-1`, and each face the image under its plaquette
operator. -/
theorem levinWenHamiltonian_single {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (b : {dir : E → D // Γ.IsBranching dir}) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.levinWenHamiltonian Γ b (EuclideanSpace.single c 1) =
      -((Finset.univ.filter fun v => T.IsAdmissibleAt Γ b.1 c v).card : ℂ) •
          EuclideanSpace.single c 1 -
        ∑ p, T.plaquetteOp Γ b p (EuclideanSpace.single c 1) := by
  unfold levinWenHamiltonian
  simp only [_root_.sub_apply, _root_.neg_apply, _root_.sum_apply, vertexProj_single]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, neg_smul,
    Nat.cast_smul_eq_nsmul]

section Carried

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- On a trivalent map with a branching, the operator `B_p^s` for the vacuum label fixes the
basis vector of every configuration that is admissible at the vertices of the face `p`, for any
fusion theory: inserting an invisible loop does nothing. -/
theorem loopOp_one_single [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (hc : ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d)) :
    T.loopOp Γ dir p T.one (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_isRootChoice hΓ hdir
  refine (FullRegister.isCompression_loopOp T hρ p T.one).apply_eq
    (FullRegister.decode_injective T hρ) ?_
  rw [FullRegister.basisMap_single]
  exact FullRegister.fullLoopOp_one_single T Γ dir hΓ hdir p _ fun d hd =>
    (FullRegister.isFullAdmissibleAt_decode_iff T hρ c _).2 (hc d hd)

/-- On a trivalent map with a branching, a non-zero matrix entry of `B_p^s` joins two
configurations that are both admissible at a vertex, or both not: a loop that is fused into the
boundary of a face takes a configuration that is admissible at a vertex to a combination of such
configurations. -/
theorem isAdmissibleAt_iff_of_loopOp_apply_ne_zero [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V)
    (h : (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' ≠ 0) :
    T.IsAdmissibleAt Γ dir c' v ↔ T.IsAdmissibleAt Γ dir c v := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_isRootChoice hΓ hdir
  rw [← FullRegister.isCompression_loopOp T hρ p s] at h
  rw [← FullRegister.isFullAdmissibleAt_decode_iff T hρ c v,
    ← FullRegister.isFullAdmissibleAt_decode_iff T hρ c' v]
  have h1 := congrArg (fun A : EuclideanSpace ℂ ((x : E ⊕ V) → T.FullSiteBasis x) →L[ℂ] _ =>
    (A (EuclideanSpace.single (FullRegister.decode T Γ dir ρ c) 1)).ofLp
      (FullRegister.decode T Γ dir ρ c'))
    (FullRegister.fullLoopOp_comm_fullVertexProj T Γ dir p s v)
  simp only [_root_.mul_apply_eq_comp, FullRegister.fullVertexProj_apply_ofLp,
    FullRegister.fullVertexProj_single] at h1
  by_cases h2 : T.IsFullAdmissibleAt Γ dir (FullRegister.decode T Γ dir ρ c) v
  · rw [if_pos h2] at h1
    by_contra h3
    rw [if_neg fun h4 => h3 ⟨fun _ => h2, fun _ => h4⟩] at h1
    exact h h1
  · rw [if_neg h2, map_zero] at h1
    by_contra h3
    have h4 : T.IsFullAdmissibleAt Γ dir (FullRegister.decode T Γ dir ρ c') v := by
      by_contra h4
      exact h3 ⟨fun h5 => absurd h5 h4, fun h5 => absurd h5 h2⟩
    rw [if_pos h4] at h1
    exact h h1.symm

/-- On a trivalent map with a branching, the operators `B_p^s` commute with the vertex
projections, for every fusion theory. -/
theorem loopOp_comm_vertexProj [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : M) (v : V) :
    T.loopOp Γ dir p s * T.vertexProj Γ ⟨dir, hdir⟩ v = T.vertexProj Γ ⟨dir, hdir⟩ v *
        T.loopOp Γ dir p s := by
  refine clm_ext_single fun c => ?_
  ext c'
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, vertexProj_single, vertexProj_apply_ofLp]
  by_cases h : (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' = 0
  · rw [h]
    split_ifs <;> simp [h]
  · have hiff := isAdmissibleAt_iff_of_loopOp_apply_ne_zero T hΓ hdir p s c c' v h
    by_cases h2 : T.IsAdmissibleAt Γ dir c v
    · rw [if_pos h2, if_pos (hiff.2 h2)]
    · rw [if_neg h2, if_neg fun h3 => h2 (hiff.1 h3), map_zero]
      rfl

/-- On a trivalent map with a branching, the plaquette operators commute with the vertex
projections. -/
theorem plaquetteOp_comm_vertexProj [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (v : V) :
    T.plaquetteOp Γ ⟨dir, hdir⟩ p * T.vertexProj Γ ⟨dir, hdir⟩ v =
      T.vertexProj Γ ⟨dir, hdir⟩ v * T.plaquetteOp Γ ⟨dir, hdir⟩ p := by
  unfold plaquetteOp
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, loopOp_comm_vertexProj T hΓ hdir]

/-- On a trivalent map with a branching, the Levin–Wen Hamiltonian commutes with every vertex
projection. -/
theorem levinWenHamiltonian_comm_vertexProj [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (v : V) :
    T.levinWenHamiltonian Γ ⟨dir, hdir⟩ * T.vertexProj Γ ⟨dir, hdir⟩ v =
      T.vertexProj Γ ⟨dir, hdir⟩ v * T.levinWenHamiltonian Γ ⟨dir, hdir⟩ := by
  have h1 : Commute (∑ w, T.vertexProj Γ ⟨dir, hdir⟩ w) (T.vertexProj Γ ⟨dir, hdir⟩ v) :=
    Commute.sum_left _ _ _ fun w _ => vertexProj_comm T Γ ⟨dir, hdir⟩ w v
  have h2 : Commute (∑ p, T.plaquetteOp Γ ⟨dir, hdir⟩ p) (T.vertexProj Γ ⟨dir, hdir⟩ v) :=
    Commute.sum_left _ _ _ fun p _ => plaquetteOp_comm_vertexProj T hΓ hdir p v
  exact (h1.neg_left.sub_left h2).eq

/-- On a trivalent map with a branching, `B_p` carries the subspace on which all vertex
constraints hold into itself, so there it restricts to the operator of the string-net picture. -/
theorem vertexProj_plaquetteOp_of_fixed [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (hx : ∀ v, T.vertexProj Γ ⟨dir, hdir⟩ v x = x) (v : V) :
    T.vertexProj Γ ⟨dir, hdir⟩ v (T.plaquetteOp Γ ⟨dir, hdir⟩ p x) =
      T.plaquetteOp Γ ⟨dir, hdir⟩ p x := by
  rw [← _root_.mul_apply_eq_comp, ← plaquetteOp_comm_vertexProj T hΓ hdir p v,
    _root_.mul_apply_eq_comp, hx v]

/-- On a trivalent map with a branching, the components of a vector in the image of the
plaquette operator `B_p` vanish at the configurations that are not admissible at some vertex of
`p`: the image lies in the subspace on which the vertex constraints around `p` hold. -/
theorem plaquetteOp_apply_ofLp_of_not_isAdmissibleAt [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (d : D) (hd : Γ.face d = p)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (h : ¬ T.IsAdmissibleAt Γ dir c (Γ.vert d)) : (T.plaquetteOp Γ ⟨dir, hdir⟩ p x).ofLp c = 0 := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_isRootChoice hΓ hdir
  rw [← (FullRegister.isCompression_plaquetteOp T hρ p).apply]
  exact FullRegister.fullPlaquetteOp_apply_ofLp_of_not_isFullAdmissibleAt T Γ dir p d hd _ _
    fun h' => h ((FullRegister.isFullAdmissibleAt_decode_iff T hρ c _).1 h')

end Carried

section Trivial

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F) (dir : E → D)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In the trivial theory every configuration is admissible at every vertex. -/
theorem isAdmissibleAt_trivial (c : (x : E ⊕ V) → trivial.SiteBasis Γ x) (v : V) :
    trivial.IsAdmissibleAt Γ dir c v := by
  intro r _ _
  refine ⟨⟨(), (), (), ()⟩, rfl, ?_⟩
  have h1 : Fintype.card (trivial.V () () ()) = 1 := rfl
  cases hc : c (Sum.inr (Γ.vert r)) with
  | none => exact h1
  | some y =>
    have h2 : Fintype.card (trivial.V y.1.1 y.1.2.1 y.1.2.2.1) = 1 := rfl
    exact absurd y.2 (by rw [h2]; exact lt_irrefl 1)

/-- The vertex projections of the trivial theory are the identity. -/
theorem vertexProj_trivial (b : {dir : E → D // Γ.IsBranching dir}) (v : V) :
    trivial.vertexProj Γ b v = 1 := by
  refine clm_ext_single fun c => ?_
  rw [vertexProj_single, if_pos (isAdmissibleAt_trivial Γ b.1 c v)]
  rfl

variable {Γ dir}

/-- In the trivial theory on a trivalent map with a branching, every operator `B_p^s` is the
identity. -/
theorem loopOp_trivial [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) :
    trivial.loopOp Γ dir p () = 1 := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_isRootChoice hΓ hdir
  refine clm_ext_single fun c => ?_
  refine (FullRegister.isCompression_loopOp trivial hρ p ()).apply_eq
    (FullRegister.decode_injective trivial hρ) ?_
  rw [FullRegister.fullLoopOp_trivial Γ dir hΓ hdir p]
  rfl

/-- In the trivial theory on a trivalent map with a branching, every plaquette operator is the
identity. -/
theorem plaquetteOp_trivial [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) : trivial.plaquetteOp Γ ⟨dir, hdir⟩ p = 1 := by
  unfold plaquetteOp
  simp [qdim_trivial, loopOp_trivial hΓ hdir p]

/-- In the trivial theory on a trivalent map with a branching, the Hamiltonian is the scalar
`-(V + F)`, minus the number of vertices and faces: every vector is a ground state. -/
theorem levinWenHamiltonian_trivial [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) :
    trivial.levinWenHamiltonian Γ ⟨dir, hdir⟩ =
      -((Fintype.card V + Fintype.card F : ℕ) : ℂ) • 1 := by
  unfold levinWenHamiltonian
  simp only [vertexProj_trivial, plaquetteOp_trivial hΓ hdir, Finset.sum_const,
    Finset.card_univ]
  rw [Nat.cast_add]
  module

/-- On the theta graph, with two vertices and three faces, the Hamiltonian of the trivial theory
is the scalar `-5`. -/
theorem levinWenHamiltonian_trivial_thetaSphere :
    trivial.levinWenHamiltonian thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ =
        -(5 : ℂ) • 1 := by
  rw [levinWenHamiltonian_trivial FullRegister.thetaSphere_isRootChoice.trivalent]
  norm_num

end Trivial

section ThetaSphere

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The darts `0`, `1`, `5` are darts of the edges `0`, `1`, `2` of the theta graph. -/
theorem thetaSphere_edge_dir :
    ∀ e : Fin 3, thetaSphere.edge ((![0, 1, 5] : Fin 3 → Fin 6) e) = e := by
  decide

/-- The vacuum configuration of the theta graph: every edge carries the vacuum. -/
def vacuumConfig : (x : Fin 3 ⊕ Fin 2) → T.SiteBasis thetaSphere x :=
  T.edgeConfig thetaSphere ![0, 1, 5] thetaSphere_edge_dir fun _ => T.one

/-- The configuration of the theta graph with a loop with label `s` around the face `1`: the
edges `1` and `2` on the boundary of that face carry `s`, read along the orientation, and the
edge `0` the vacuum. -/
def loopConfig (s : M) : (x : Fin 3 ⊕ Fin 2) → T.SiteBasis thetaSphere x :=
  T.edgeConfig thetaSphere ![0, 1, 5] thetaSphere_edge_dir ![T.one, s, s]

/-- The vacuum configuration, in the form with full vertex registers. -/
theorem decode_vacuumConfig :
    FullRegister.decode T thetaSphere ![0, 1, 5] ![2, 5] (vacuumConfig T) =
      FullRegister.vacuumConfig T :=
  FullRegister.decode_edgeConfig T FullRegister.thetaSphere_isRootChoice _ (fun _ => rfl)
    (fun _ => Fintype.card_eq_one_iff.2 ⟨T.unitL T.one, fun y => T.unitL_unique _ y⟩)
    fun _ => (FullRegister.isFullAdmissibleAt_thetaSphere T _ _).2 ⟨rfl, rfl, rfl⟩

/-- The loop configurations, in the form with full vertex registers. -/
theorem decode_loopConfig (s : M) :
    FullRegister.decode T thetaSphere ![0, 1, 5] ![2, 5] (loopConfig T s) =
      FullRegister.loopConfig T s :=
  FullRegister.decode_edgeConfig T FullRegister.thetaSphere_isRootChoice _ (fun _ => rfl)
    (fun _ => Fintype.card_eq_one_iff.2 ⟨T.unitL s, fun y => T.unitL_unique _ y⟩)
    (FullRegister.isFullAdmissibleAt_loopConfig T s)

/-- On the theta graph, the matrix entry of `B_p^s` for the face `1` from the vacuum
configuration to the configuration with an `s`-loop around that face is `1`: the operator
`B_p^s` creates a loop with label `s`. -/
theorem loopOp_thetaSphere_vacuumConfig (s : M) :
    (T.loopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = 1 := by
  rw [← FullRegister.isCompression_loopOp T FullRegister.thetaSphere_isRootChoice 1 s,
    decode_vacuumConfig, decode_loopConfig]
  exact FullRegister.fullLoopOp_thetaSphere_vacuumConfig T s

/-- On the theta graph, `B_p^t` for the face `1` has no matrix entry from the vacuum
configuration to the configuration with an `s`-loop for a label `s` other than `t`. -/
theorem loopOp_thetaSphere_vacuumConfig_of_ne (s t : M) (hts : t ≠ s) :
    (T.loopOp thetaSphere ![0, 1, 5] 1 t (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = 0 := by
  rw [← FullRegister.isCompression_loopOp T FullRegister.thetaSphere_isRootChoice 1 t,
    decode_vacuumConfig, decode_loopConfig]
  exact FullRegister.fullLoopOp_thetaSphere_vacuumConfig_of_ne T s t hts

/-- On the theta graph, the matrix entry of the plaquette operator of the face `1` from the
vacuum configuration to the configuration with an `s`-loop around that face is `d_s / D²`, the
quantum dimension of `s` over the sum of the squares of all quantum dimensions: `B_p` adds a
vacuum loop, the combination of the loops with the weights `d_s / D²`. -/
theorem plaquetteOp_thetaSphere_vacuumConfig (s : M) :
    (T.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (vacuumConfig T) 1)).ofLp
      (loopConfig T s) = ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) := by
  rw [← FullRegister.isCompression_plaquetteOp T FullRegister.thetaSphere_isRootChoice 1,
    decode_vacuumConfig, decode_loopConfig]
  exact FullRegister.fullPlaquetteOp_thetaSphere_vacuumConfig T s

/-- For the Ising theory on the theta graph, the matrix entry of the plaquette operator from the
vacuum configuration to the configuration with a vortex loop is `√2 / 4`. -/
theorem plaquetteOp_thetaSphere_vacuumConfig_ising :
    (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
      (EuclideanSpace.single (vacuumConfig ising) 1)).ofLp (loopConfig ising Anyon.Ising.σ) =
        ((√2 / 4 : ℝ) : ℂ) := by
  rw [← FullRegister.isCompression_plaquetteOp ising FullRegister.thetaSphere_isRootChoice 1,
    decode_vacuumConfig, decode_loopConfig]
  exact FullRegister.fullPlaquetteOp_thetaSphere_vacuumConfig_ising

end ThetaSphere

section FusionOfLoops

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- Concentric loops fuse by the fusion rules: on the theta graph, the matrix entry of `B_p^s`
for the face `1` from the configuration with a loop with label `x` around that face to the one
with a loop with label `y` is the fusion multiplicity, the number of basis vectors of `V s x y`.
The loop can be fused into the two edges by any two basis vectors, and the two vertices give `1`
when these agree and `0` otherwise. -/
theorem loopOp_thetaSphere_loopConfig_apply (s x y : M) :
    (T.loopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (loopConfig T x) 1)).ofLp
      (loopConfig T y) = (Fintype.card (T.V s x y) : ℂ) := by
  rw [← FullRegister.isCompression_loopOp T FullRegister.thetaSphere_isRootChoice 1 s,
    decode_loopConfig, decode_loopConfig]
  exact FullRegister.fullLoopOp_thetaSphere_loopConfig_apply T s x y

/-- Loop configurations with different labels are different. -/
theorem loopConfig_injective : Function.Injective (loopConfig T) := fun x y h => by
  have h1 := congrFun (FullRegister.edgeConfig_injective T thetaSphere ![0, 1, 5]
    thetaSphere_edge_dir h) 1
  exact h1

/-- The loop configuration with the vacuum label is the vacuum configuration. -/
theorem loopConfig_one : loopConfig T T.one = vacuumConfig T := by
  unfold loopConfig vacuumConfig
  congr 1
  funext e
  fin_cases e <;> rfl

/-- Concentric loops fuse by the fusion rules: on the theta graph, `B_p^s` for the face `1` takes
the basis vector of the configuration with a loop with label `x` around that face to the sum of
the basis vectors of the configurations with a loop with label `y`, each as many times as the
fusion multiplicity of `y` in `s` and `x`. This holds for every fusion theory, with fusion
multiplicities or without. -/
theorem loopOp_thetaSphere_loopConfig (s x : M) :
    T.loopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (loopConfig T x) 1) =
      ∑ y, (Fintype.card (T.V s x y) : ℂ) • EuclideanSpace.single (loopConfig T y) 1 := by
  refine (FullRegister.isCompression_loopOp T FullRegister.thetaSphere_isRootChoice 1 s).apply_eq
    (FullRegister.decode_injective T FullRegister.thetaSphere_isRootChoice) ?_
  simp only [map_sum, map_smul, FullRegister.basisMap_single, decode_loopConfig]
  exact FullRegister.fullLoopOp_thetaSphere_loopConfig T s x

/-- On the loop configurations of the theta graph, the plaquette operator of the face `1` takes
a loop with label `x` to the combination of the loops with labels `y` with coefficients
`D⁻² ∑_s d_s N_{s x}^y`, where `N_{s x}^y` is the fusion multiplicity. -/
theorem plaquetteOp_thetaSphere_loopConfig (x : M) :
    T.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (loopConfig T x) 1) =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ •
        ∑ y, (∑ s, (T.qdim s : ℂ) * (Fintype.card (T.V s x y) : ℂ)) •
          EuclideanSpace.single (loopConfig T y) (1 : ℂ) := by
  refine (FullRegister.isCompression_plaquetteOp T FullRegister.thetaSphere_isRootChoice 1).apply_eq
    (FullRegister.decode_injective T FullRegister.thetaSphere_isRootChoice) ?_
  simp only [map_sum, map_smul, FullRegister.basisMap_single, decode_loopConfig]
  exact FullRegister.fullPlaquetteOp_thetaSphere_loopConfig T x

/-- The loop operators obey the fusion algebra on the loop configurations: on the theta graph,
for the face `1`, `B_p^s B_p^t = ∑_u N_{s t}^u B_p^u` on the basis vector of a loop around that
face, where `N_{s t}^u` is the fusion multiplicity. Both sides count the ways of splitting a
label into `s`, `t` and the label of the loop, through the right trees and through the left
trees. -/
theorem loopOp_loopOp_thetaSphere_loopConfig (s t x : M) :
    T.loopOp thetaSphere ![0, 1, 5] 1 s (T.loopOp thetaSphere ![0, 1, 5] 1 t
      (EuclideanSpace.single (loopConfig T x) 1)) =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.loopOp thetaSphere ![0, 1, 5] 1 u
        (EuclideanSpace.single (loopConfig T x) 1) := by
  apply FullRegister.basisMap_injective
    (FullRegister.decode_injective T FullRegister.thetaSphere_isRootChoice)
  have h := FullRegister.fullLoopOp_fullLoopOp_thetaSphere_loopConfig T s t x
  simp only [FullRegister.fullLoopOp_thetaSphere_loopConfig, map_sum, map_smul] at h
  simp only [loopOp_thetaSphere_loopConfig, map_sum, map_smul, FullRegister.basisMap_single,
    decode_loopConfig]
  exact h

end FusionOfLoops

section IsingLoops

/-- The vacuum loop of the Ising theory around the face `1` of the theta graph: the combination
of the loops with the vacuum, the fermion and the vortex with their quantum dimensions `1`, `1`,
`√2` as coefficients. -/
noncomputable def isingVacuumLoop :
    EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x) :=
  EuclideanSpace.single (loopConfig ising Anyon.Ising.one) (1 : ℂ) +
    EuclideanSpace.single (loopConfig ising Anyon.Ising.ε) 1 +
    ((√2 : ℝ) : ℂ) • EuclideanSpace.single (loopConfig ising Anyon.Ising.σ) 1

/-- The vacuum loop of the Ising theory, in the form with full vertex registers. -/
theorem basisMap_isingVacuumLoop :
    FullRegister.basisMap (FullRegister.decode ising thetaSphere ![0, 1, 5] ![2, 5])
      isingVacuumLoop = FullRegister.isingVacuumLoop := by
  unfold isingVacuumLoop FullRegister.isingVacuumLoop
  simp only [map_add, map_smul, FullRegister.basisMap_single, decode_loopConfig]

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` takes a loop
with label `x` around that face to `d_x / D²` times the vacuum loop. -/
theorem plaquetteOp_thetaSphere_ising_loopConfig (x : Anyon.Ising) :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (loopConfig ising x) 1) =
      ((ising.qdim x / 4 : ℝ) : ℂ) • isingVacuumLoop := by
  refine (FullRegister.isCompression_plaquetteOp ising
    FullRegister.thetaSphere_isRootChoice 1).apply_eq
    (FullRegister.decode_injective ising FullRegister.thetaSphere_isRootChoice) ?_
  rw [map_smul, basisMap_isingVacuumLoop, FullRegister.basisMap_single, decode_loopConfig]
  exact FullRegister.fullPlaquetteOp_thetaSphere_ising_loopConfig x

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` fixes the
vacuum loop around that face. -/
theorem plaquetteOp_thetaSphere_ising_vacuumLoop :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 isingVacuumLoop =
        isingVacuumLoop := by
  refine (FullRegister.isCompression_plaquetteOp ising
    FullRegister.thetaSphere_isRootChoice 1).apply_eq
    (FullRegister.decode_injective ising FullRegister.thetaSphere_isRootChoice) ?_
  rw [basisMap_isingVacuumLoop]
  exact FullRegister.fullPlaquetteOp_thetaSphere_ising_vacuumLoop

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` is idempotent
on the vacuum configuration: it takes it to a quarter of the vacuum loop, which it fixes. -/
theorem plaquetteOp_thetaSphere_ising_vacuumConfig_idem :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
      (EuclideanSpace.single (vacuumConfig ising) 1)) =
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (vacuumConfig ising) 1) := by
  rw [← loopConfig_one, show ising.one = Anyon.Ising.one from rfl,
    plaquetteOp_thetaSphere_ising_loopConfig, map_smul,
    plaquetteOp_thetaSphere_ising_vacuumLoop]

end IsingLoops

section SemionTheta

/-- The semion theory has no fusion multiplicities. -/
theorem subsingleton_V_semion (a b c : ℤˣ) : Subsingleton (semion.V a b c) :=
  inferInstanceAs (Subsingleton (PLift (a * b = c)))

/-- The configuration of the semion theory on the theta graph with the labels `a`, `b` on the
edges `1`, `0` and their product on the edge `2`, read along the orientation. -/
noncomputable def semionConfig (a b : ℤˣ) : (x : Fin 3 ⊕ Fin 2) → semion.SiteBasis thetaSphere x :=
  semion.edgeConfig thetaSphere ![0, 1, 5] thetaSphere_edge_dir ![b, a, a * b]

/-- The configuration `semionConfig a b`, in the form with full vertex registers. -/
theorem decode_semionConfig (a b : ℤˣ) :
    FullRegister.decode semion thetaSphere ![0, 1, 5] ![2, 5] (semionConfig a b) =
      FullRegister.semionConfig a b :=
  FullRegister.decode_edgeConfig_of_subsingleton semion FullRegister.thetaSphere_isRootChoice
    subsingleton_V_semion _ (fun _ => rfl) (FullRegister.isFullAdmissibleAt_semionConfig a b)

/-- The configurations `semionConfig a b` are admissible at both vertices. -/
theorem isAdmissibleAt_semionConfig (a b : ℤˣ) (v : Fin 2) :
    semion.IsAdmissibleAt thetaSphere ![0, 1, 5] (semionConfig a b) v := by
  rw [← FullRegister.isFullAdmissibleAt_decode_iff semion FullRegister.thetaSphere_isRootChoice,
    decode_semionConfig]
  exact FullRegister.isFullAdmissibleAt_semionConfig a b v

/-- Every configuration of the semion theory on the theta graph that is admissible at both
vertices is one of the four configurations `semionConfig a b`, given by its labels on the darts
`1` and `0`. -/
theorem eq_semionConfig_of_isAdmissibleAt
    (c : (x : Fin 3 ⊕ Fin 2) → semion.SiteBasis thetaSphere x)
    (h : ∀ v, semion.IsAdmissibleAt thetaSphere ![0, 1, 5] c v) :
    c = semionConfig (semion.dartLabel thetaSphere c 1) (semion.dartLabel thetaSphere c 0) := by
  apply FullRegister.decode_injective semion FullRegister.thetaSphere_isRootChoice
  rw [decode_semionConfig]
  exact FullRegister.eq_semionConfig_of_isFullAdmissibleAt _ fun v =>
    (FullRegister.isFullAdmissibleAt_decode_iff semion FullRegister.thetaSphere_isRootChoice
      c v).2 (h v)

/-- For the semion theory on the theta graph, the operator `B_p^s` of the face `1` takes the
basis vector of `semionConfig a b` to the basis vector of `semionConfig (s * a) b`: it multiplies
the labels of the two edges around the face by `s`. -/
theorem loopOp_thetaSphere_semionConfig (s a b : ℤˣ) :
    semion.loopOp thetaSphere ![0, 1, 5] 1 s (EuclideanSpace.single (semionConfig a b) 1) =
      EuclideanSpace.single (semionConfig (s * a) b) 1 := by
  refine (FullRegister.isCompression_loopOp semion
    FullRegister.thetaSphere_isRootChoice 1 s).apply_eq
    (FullRegister.decode_injective semion FullRegister.thetaSphere_isRootChoice) ?_
  simp only [FullRegister.basisMap_single, decode_semionConfig]
  exact FullRegister.fullLoopOp_thetaSphere_semionConfig s a b

/-- For the semion theory on the theta graph, the plaquette operator of the face `1` takes the
basis vector of `semionConfig a b` to half the sum of the basis vectors of `semionConfig a b` and
`semionConfig (-a) b`. -/
theorem plaquetteOp_thetaSphere_semionConfig (a b : ℤˣ) :
    semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (semionConfig a b) 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single (semionConfig a b) 1 +
        EuclideanSpace.single (semionConfig (-a) b) 1) := by
  refine (FullRegister.isCompression_plaquetteOp semion
    FullRegister.thetaSphere_isRootChoice 1).apply_eq
    (FullRegister.decode_injective semion FullRegister.thetaSphere_isRootChoice) ?_
  simp only [map_smul, map_add, FullRegister.basisMap_single, decode_semionConfig]
  exact FullRegister.fullPlaquetteOp_thetaSphere_semionConfig a b

/-- For the semion theory on the theta graph, the plaquette operator of the face `1` is
idempotent: together with `star_plaquetteOp_thetaSphere_semion` it is a projection. -/
theorem plaquetteOp_thetaSphere_semion_mul_self :
    semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 *
        semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 =
      semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 := by
  apply clm_ext_single
  intro c
  rw [_root_.mul_apply_eq_comp]
  by_cases hadm : ∀ v, semion.IsAdmissibleAt thetaSphere ![0, 1, 5] c v
  · rw [eq_semionConfig_of_isAdmissibleAt c hadm]
    simp only [plaquetteOp_thetaSphere_semionConfig, map_smul, map_add, neg_neg]
    module
  · obtain ⟨v, hv⟩ := not_forall.1 hadm
    have h0 : semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single c 1) = 0 := by
      fin_cases v
      · exact plaquetteOp_single_of_not_isAdmissibleAt semion thetaSphere _ 1 c 1 (by decide) hv
      · exact plaquetteOp_single_of_not_isAdmissibleAt semion thetaSphere _ 1 c 5 (by decide) hv
    rw [h0, map_zero]

/-- For the semion theory on the theta graph, the plaquette operator of the face `1` is
self-adjoint. -/
theorem star_plaquetteOp_thetaSphere_semion :
    star (semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1) =
      semion.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 :=
  (FullRegister.isCompression_plaquetteOp semion FullRegister.thetaSphere_isRootChoice 1).star_eq
    FullRegister.star_fullPlaquetteOp_thetaSphere_semion

end SemionTheta

section MultiplicityFree

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities, a configuration has a state at a dart `r` that
is not the root of a fusion vertex exactly when the labels may fuse there: if `x`, `y`, `z` are
the labels of the darts `r`, `rot r`, `rot (rot r)`, each read away from the vertex, then the
dual of `x` splits into `z` and `y`. -/
theorem exists_isStateAt_iff_of_subsingleton (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) (hr : ¬ (Γ.IsRoot dir r ∧ dir (Γ.edge r) = r)) :
    (∃ x, T.IsStateAt Γ dir c r x) ↔
      Nonempty (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) := by
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  have hl : T.stateLabels Γ dir c r = (T.dartLabel Γ c (Γ.rot (Γ.rot r)),
      T.dartLabel Γ c (Γ.rot r), T.dual (T.dartLabel Γ c r)) := by
    unfold stateLabels
    rw [if_neg hr]
  simp only [isStateAt_iff_of_card_le_one T Γ hT', hl, Prod.mk.injEq]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    rw [← h1, ← h2, ← h3]
    exact ⟨x.2.2.2⟩
  · rintro ⟨ψ⟩
    exact ⟨⟨_, _, _, ψ⟩, rfl, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities, a configuration has a state at the root `r` of a
fusion vertex exactly when the labels may fuse there: if `x`, `y`, `z` are the labels of the
darts `r`, `rot r`, `rot (rot r)`, each read away from the vertex, then `x` splits into the
duals of `y` and `z`. -/
theorem exists_isStateAt_iff_of_subsingleton_of_fusion (hT : ∀ a b c, Subsingleton (T.V a b c))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) (hr : Γ.IsRoot dir r ∧ dir (Γ.edge r) = r) :
    (∃ x, T.IsStateAt Γ dir c r x) ↔
      Nonempty (T.V (T.dual (T.dartLabel Γ c (Γ.rot r)))
        (T.dual (T.dartLabel Γ c (Γ.rot (Γ.rot r)))) (T.dartLabel Γ c r)) := by
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  have hl : T.stateLabels Γ dir c r = (T.dual (T.dartLabel Γ c (Γ.rot r)),
      T.dual (T.dartLabel Γ c (Γ.rot (Γ.rot r))), T.dartLabel Γ c r) := by
    unfold stateLabels
    rw [if_pos hr]
  simp only [isStateAt_iff_of_card_le_one T Γ hT', hl, Prod.mk.injEq]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    rw [← h1, ← h2, ← h3]
    exact ⟨x.2.2.2⟩
  · rintro ⟨ψ⟩
    exact ⟨⟨_, _, _, ψ⟩, rfl, rfl, rfl⟩

/-- For every fusion theory, the edge labels of a configuration whose basis vector is fixed by
the vertex projections obey the fusion rules: at every root, the label of the root edge splits
into the labels of the two legs, all read along the orientation. -/
theorem nonempty_V_of_vertexProj_fixed (b : {dir : E → D // Γ.IsBranching dir})
    (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (hc : ∀ v, T.vertexProj Γ b v (EuclideanSpace.single c 1) = EuclideanSpace.single c 1)
    (r : D) (hr : Γ.IsRoot b.1 r) :
    Nonempty (T.V (T.dartLabel Γ c (b.1 (Γ.edge (Γ.firstLeg b.1 r))))
      (T.dartLabel Γ c (b.1 (Γ.edge (Γ.secondLeg b.1 r)))) (T.dartLabel Γ c (b.1 (Γ.edge r)))) := by
  obtain ⟨x, hx, -⟩ := (vertexProj_single_eq_iff T Γ b _ c).1 (hc (Γ.vert r)) r rfl (Or.inl hr)
  rw [FullRegister.stateLabels_of_isRoot T Γ b.1 b.2.1 c hr, Prod.mk.injEq, Prod.mk.injEq] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [← h1, ← h2, ← h3]
  exact ⟨x.2.2.2⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- For every fusion theory, on a trivalent map with a branching, a configuration is admissible
at a vertex exactly when it has a state at the root of the vertex. -/
theorem isAdmissibleAt_vert_iff (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D) (hr : Γ.IsRoot dir r) :
    T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔ ∃ x, T.IsStateAt Γ dir c r x := by
  constructor
  · intro h
    exact h r rfl (Or.inl hr)
  · intro h r' hr' hroot
    have hroot' : Γ.IsRoot dir r' := hroot.resolve_right fun hno => hno r rfl hr
    obtain rfl : r' = r :=
      (FullRegister.existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)).unique ⟨hr', hroot'⟩ ⟨rfl, hr⟩
    exact h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without fusion multiplicities, on a trivalent map with a branching, a configuration is
admissible at a splitting vertex, whose root `r` enters it, exactly when the labels of its three
edges may fuse: if `x`, `y`, `z` are the labels of the darts `r`, `rot r`, `rot (rot r)`, each
read away from the vertex, then the dual of `x` splits into `z` and `y`. -/
theorem isAdmissibleAt_vert_iff_of_splitting (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D)
    (hr : Γ.IsRoot dir r) (hr' : dir (Γ.edge r) ≠ r) :
    T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      Nonempty (T.V (T.dartLabel Γ c (Γ.rot (Γ.rot r))) (T.dartLabel Γ c (Γ.rot r))
        (T.dual (T.dartLabel Γ c r))) :=
  (isAdmissibleAt_vert_iff T Γ dir hΓ hdir c r hr).trans
    (exists_isStateAt_iff_of_subsingleton T Γ dir hT c r fun h => hr' h.2)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without fusion multiplicities, on a trivalent map with a branching, a configuration is
admissible at a fusion vertex, whose root `r` leaves it, exactly when the labels of its three
edges may fuse: if `x`, `y`, `z` are the labels of the darts `r`, `rot r`, `rot (rot r)`, each
read away from the vertex, then `x` splits into the duals of `y` and `z`. -/
theorem isAdmissibleAt_vert_iff_of_fusion (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D)
    (hr : Γ.IsRoot dir r) (hr' : dir (Γ.edge r) = r) :
    T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      Nonempty (T.V (T.dual (T.dartLabel Γ c (Γ.rot r)))
        (T.dual (T.dartLabel Γ c (Γ.rot (Γ.rot r)))) (T.dartLabel Γ c r)) :=
  (isAdmissibleAt_vert_iff T Γ dir hΓ hdir c r hr).trans
    (exists_isStateAt_iff_of_subsingleton_of_fusion T Γ dir hT c r ⟨hr, hr'⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without fusion multiplicities, on a trivalent map with a branching, a configuration is
admissible at the vertex of a root `r` exactly when the labels of the three edges may fuse
there: the label of the edge of `r` splits into the labels of the two legs, all read along the
orientation. -/
theorem isAdmissibleAt_vert_iff_of_subsingleton (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (r : D)
    (hr : Γ.IsRoot dir r) :
    T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      Nonempty (T.V (T.dartLabel Γ c (dir (Γ.edge (Γ.firstLeg dir r))))
        (T.dartLabel Γ c (dir (Γ.edge (Γ.secondLeg dir r))))
        (T.dartLabel Γ c (dir (Γ.edge r)))) := by
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  have hl := FullRegister.stateLabels_of_isRoot T Γ dir hdir.1 c hr
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h r rfl (Or.inl hr)
    rw [hl, Prod.mk.injEq, Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [← h1, ← h2, ← h3]
    exact ⟨x.2.2.2⟩
  · rintro ⟨ψ⟩ r' hr' hroot
    have hroot' : Γ.IsRoot dir r' := hroot.resolve_right fun hno => hno r rfl hr
    obtain rfl : r' = r :=
      (FullRegister.existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)).unique ⟨hr', hroot'⟩ ⟨rfl, hr⟩
    exact ⟨⟨_, _, _, ψ⟩, (isStateAt_iff_of_card_le_one T Γ hT' _ _ _ _).2 hl.symm⟩

/-- Without fusion multiplicities, on a trivalent map with a branching, the vertex projections
cut the Hilbert space down to the labellings of the edges that obey the fusion rules: if the
labels of the three edges at every vertex may fuse, there is exactly one configuration with
these labels along the orientation, and its basis vector is fixed by all vertex projections. -/
theorem existsUnique_vertexProj_fixed (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (l : E → M)
    (hl : ∀ r, Γ.IsRoot dir r → Nonempty
      (T.V (l (Γ.edge (Γ.firstLeg dir r))) (l (Γ.edge (Γ.secondLeg dir r))) (l (Γ.edge r)))) :
    ∃! c : (x : E ⊕ V) → T.SiteBasis Γ x, (∀ e, T.dartLabel Γ c (dir e) = l e) ∧
      ∀ v, T.vertexProj Γ ⟨dir, hdir⟩ v (EuclideanSpace.single c 1) =
        EuclideanSpace.single c 1 := by
  simp only [vertexProj_single_eq_iff]
  refine ⟨T.edgeConfig Γ dir hdir.1 l,
    ⟨fun e => FullRegister.dartLabel_edgeConfig_dir T Γ dir hdir.1 l e, fun v => ?_⟩, ?_⟩
  · obtain ⟨r, ⟨rfl, hr⟩, -⟩ := FullRegister.existsUnique_isRoot Γ dir hΓ hdir v
    rw [isAdmissibleAt_vert_iff_of_subsingleton T Γ dir hT hΓ hdir _ r hr]
    simp only [FullRegister.dartLabel_edgeConfig_dir]
    exact hl r hr
  · rintro c' ⟨hl', -⟩
    rw [← FullRegister.edgeConfig_dartLabel T Γ dir hdir.1 hT c']
    congr 1
    funext e
    exact hl' e

end MultiplicityFree

section Fibonacci

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In the Fibonacci theory, on a trivalent map with a branching, a configuration is admissible
at a vertex exactly when the number of labels `τ` on its three edges is not one. -/
theorem isAdmissibleAt_fibonacci_iff (hΓ : Γ.IsTrivalent) {dir : E → D}
    (hdir : Γ.IsBranching dir) (c : (x : E ⊕ V) → fibonacci.SiteBasis Γ x) (d : D) :
    fibonacci.IsAdmissibleAt Γ dir c (Γ.vert d) ↔
      (fibonacci.dartLabel Γ c d).toNat + (fibonacci.dartLabel Γ c (Γ.rot d)).toNat +
        (fibonacci.dartLabel Γ c (Γ.rot (Γ.rot d))).toNat ≠ 1 := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := FullRegister.existsUnique_isRoot Γ dir hΓ hdir (Γ.vert d)
  have key : fibonacci.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      (fibonacci.dartLabel Γ c r).toNat + (fibonacci.dartLabel Γ c (Γ.rot r)).toNat +
        (fibonacci.dartLabel Γ c (Γ.rot (Γ.rot r))).toNat ≠ 1 := by
    by_cases hr' : dir (Γ.edge r) = r
    · rw [isAdmissibleAt_vert_iff_of_fusion fibonacci Γ dir (fun _ _ _ => inferInstance) hΓ hdir
        c r hr hr', nonempty_V_fibonacci_iff, fibN_iff_toNat]
      simp only [dual_fibonacci]
      omega
    · rw [isAdmissibleAt_vert_iff_of_splitting fibonacci Γ dir (fun _ _ _ => inferInstance) hΓ
        hdir c r hr hr', nonempty_V_fibonacci_iff, fibN_iff_toNat]
      simp only [dual_fibonacci]
      omega
  rw [← hrv, key]
  rcases (BranchingTest.vert_eq_iff_of_isTrivalent Γ hΓ d r).1 hrv with rfl | rfl | rfl
  · rfl
  · rw [(hΓ d).1]
    omega
  · rw [(hΓ d).1]
    omega

/-- The vertex projection of the Fibonacci theory, on a trivalent map with a branching, is the
source's formula for the Fibonacci code: the diagonal operator that fixes the basis vector of a
configuration whose labels `i`, `j`, `k` on the three edges at the vertex, `0` for the vacuum and
`1` for `τ`, satisfy `i + j + k ≠ 1`, and kills the others. -/
theorem vertexProj_fibonacci_single (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (c : (x : E ⊕ V) → fibonacci.SiteBasis Γ x) (d : D) :
    fibonacci.vertexProj Γ b (Γ.vert d) (EuclideanSpace.single c 1) =
      if (fibonacci.dartLabel Γ c d).toNat + (fibonacci.dartLabel Γ c (Γ.rot d)).toNat +
          (fibonacci.dartLabel Γ c (Γ.rot (Γ.rot d))).toNat ≠ 1 then
        EuclideanSpace.single c 1
      else 0 := by
  rw [vertexProj_single]
  exact if_congr (isAdmissibleAt_fibonacci_iff Γ hΓ b.2 c d) rfl rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The labels of the Fibonacci theory do not depend on the direction in which an edge is read:
the configuration of a labelling of the edges has the label of an edge on both of its darts. -/
theorem dartLabel_edgeConfig_fibonacci (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)
    (l : E → Bool) (d : D) :
    fibonacci.dartLabel Γ (fibonacci.edgeConfig (V := V) Γ dir hdir l) d = l (Γ.edge d) := by
  obtain ⟨h1, h2⟩ := dartLabel_edgeConfig fibonacci (V := V) Γ dir hdir l (Γ.edge d)
  rcases (Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir _) with h | h
  · rw [← h] at h1
    exact h1
  · rw [← h] at h2
    exact h2

/-- On the theta graph on the sphere exactly five basis vectors are fixed by the vertex
projections of the Fibonacci theory: those of the labellings `000`, `011`, `101`, `110`, `111` of
the three edges. -/
theorem card_vertexProj_fibonacci_thetaSphere_fixed :
    Nat.card {c : (x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x //
      ∀ v, fibonacci.vertexProj thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ v
        (EuclideanSpace.single c 1) = EuclideanSpace.single c 1} = 5 := by
  have hΓ : thetaSphere.IsTrivalent := by decide
  let e := edgeConfigEquiv fibonacci (V := Fin 2) thetaSphere ![0, 1, 5] thetaSphere_edge_dir
    (fun _ _ _ => inferInstance)
  have key : ∀ l : Fin 3 → Bool,
      (∀ v, fibonacci.vertexProj thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ v
        (EuclideanSpace.single (e l) 1) = EuclideanSpace.single (e l) 1) ↔
      ∀ d : Fin 6, (l (thetaSphere.edge d)).toNat +
        (l (thetaSphere.edge (thetaSphere.rot d))).toNat +
        (l (thetaSphere.edge (thetaSphere.rot (thetaSphere.rot d)))).toNat ≠ 1 := by
    intro l
    simp only [vertexProj_single_eq_iff]
    constructor
    · intro h d
      have h1 := (isAdmissibleAt_fibonacci_iff thetaSphere hΓ thetaSphere_isBranching (e l) d).1
        (h _)
      change _ ≠ 1 at h1
      simpa only [e, edgeConfigEquiv, Equiv.coe_fn_mk, dartLabel_edgeConfig_fibonacci] using h1
    · intro h v
      obtain ⟨d, rfl⟩ := thetaSphere.vert_surjective v
      refine (isAdmissibleAt_fibonacci_iff thetaSphere hΓ thetaSphere_isBranching (e l) d).2 ?_
      simpa only [e, edgeConfigEquiv, Equiv.coe_fn_mk, dartLabel_edgeConfig_fibonacci] using h d
  rw [Nat.card_congr (e.subtypeEquiv fun l => (key l).symm).symm, Nat.card_eq_fintype_card]
  decide

end Fibonacci

section EdgeSpace

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)
  (hT : ∀ a b c, Subsingleton (T.V a b c))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities the configurations are the labellings of the
edges: the correspondence `edgeConfigEquiv` takes a labelling to the configuration with its
labels along the orientation. -/
theorem edgeConfigEquiv_apply (l : E → M) :
    edgeConfigEquiv T Γ dir hdir hT l = T.edgeConfig Γ dir hdir l :=
  rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The correspondence `edgeConfigEquiv` takes a configuration back to its labels along the
orientation. -/
theorem edgeConfigEquiv_symm_apply (c : (x : E ⊕ V) → T.SiteBasis Γ x) (e : E) :
    (edgeConfigEquiv T Γ dir hdir hT).symm c e = T.dartLabel Γ c (dir e) :=
  rfl

/-- In a theory without fusion multiplicities the Hilbert space of the model is the space of the
source, the tensor product of the spaces `ℂ^M` of the edges, with the labellings of the edges as
an orthonormal basis: the isometric isomorphism `edgeEquiv` takes the basis vector of a
labelling to the basis vector of its configuration. -/
theorem edgeEquiv_single (l : E → M) :
    edgeEquiv T Γ dir hdir hT (EuclideanSpace.single l 1) =
      EuclideanSpace.single (T.edgeConfig Γ dir hdir l) (1 : ℂ) :=
  EdgeSpace.edgeEquiv_single T Γ dir hdir hT l

/-- The component of the image of a vector at the configuration of a labelling is its component
at the labelling. -/
theorem edgeEquiv_apply (ψ : EuclideanSpace ℂ (E → M)) (l : E → M) :
    (edgeEquiv T Γ dir hdir hT ψ).ofLp (T.edgeConfig Γ dir hdir l) = ψ.ofLp l :=
  EdgeSpace.edgeEquiv_apply T Γ dir hdir hT ψ l

end EdgeSpace

section ZModTwo

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The theory `zmodTwo` has no fusion multiplicities. -/
theorem subsingleton_V_zmodTwo (a b c : ZMod 2) : Subsingleton (zmodTwo.V a b c) :=
  inferInstanceAs (Subsingleton (PLift (a + b = c)))

/-- On a trivalent map with a branching, the vertex projection of the Levin–Wen model of the
fusion theory `zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the vertex
projector of the Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem vertexProj_zmodTwo_edgeEquiv (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.vertexProj Γ ⟨dir, hdir⟩ v (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo
        (LevinWen.ZModTwo.vertexProj Γ v ψ) :=
  EdgeSpace.vertexProj_zmodTwo_edgeEquiv hΓ hdir v ψ

/-- On a trivalent map with a branching, the operators `B_p^s` of the Levin–Wen model of the
fusion theory `zmodTwo` are, under the isomorphism `edgeEquiv` of the Hilbert spaces, the
operators `B_p^s` of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`, which are given by the source's formula with the F-symbols of
`ℤ/2`. -/
theorem loopOp_zmodTwo_edgeEquiv [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : ZMod 2) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.loopOp Γ dir p s (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo
        (LevinWen.ZModTwo.loopOp Γ p s ψ) :=
  EdgeSpace.loopOp_zmodTwo_edgeEquiv hΓ hdir p s ψ

/-- On a trivalent map with a branching, the plaquette operator of the Levin–Wen model of the
fusion theory `zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the
plaquette operator of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`. -/
theorem plaquetteOp_zmodTwo_edgeEquiv [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo
        (LevinWen.ZModTwo.plaquetteOp Γ p ψ) :=
  EdgeSpace.plaquetteOp_zmodTwo_edgeEquiv hΓ hdir p ψ

/-- On a trivalent map with a branching, the Levin–Wen Hamiltonian of the fusion theory
`zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the Hamiltonian of the
Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem levinWenHamiltonian_zmodTwo_edgeEquiv [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩
        (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo (LevinWen.ZModTwo.hamiltonian Γ ψ) :=
  EdgeSpace.levinWenHamiltonian_zmodTwo_edgeEquiv hΓ hdir ψ

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
idempotent. -/
theorem plaquetteOp_zmodTwo_mul_self [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p =
        zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p :=
  EdgeSpace.plaquetteOp_zmodTwo_mul_self hΓ hdir p

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators of any
two faces commute. -/
theorem plaquetteOp_zmodTwo_comm [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p q : F) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ q =
      zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ q * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p :=
  EdgeSpace.plaquetteOp_zmodTwo_comm hΓ hdir p q

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
self-adjoint: with `plaquetteOp_zmodTwo_mul_self` they are orthogonal projections. -/
theorem star_plaquetteOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) : star (zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p) = zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p :=
  EdgeSpace.star_plaquetteOp_zmodTwo hΓ hdir p

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
map with a branching is the image, under the isomorphism `edgeEquiv` of the Hilbert spaces, of
the ground space of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`. -/
theorem groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩) =
      (Quantum.groundSpace (LevinWen.ZModTwo.hamiltonian Γ)).map
        (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).toLinearEquiv.toLinearMap :=
  EdgeSpace.groundSpace_levinWenHamiltonian_zmodTwo hΓ hdir

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
map with a branching is the space of the vectors fixed by all the vertex projections and all
the plaquette operators. -/
theorem coe_groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    (Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩) :
        Set (EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.SiteBasis Γ y))) =
      {ψ | (∀ v, zmodTwo.vertexProj Γ ⟨dir, hdir⟩ v ψ = ψ) ∧
          ∀ p, zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p ψ = ψ} :=
  EdgeSpace.coe_groundSpace_levinWenHamiltonian_zmodTwo hΓ hdir

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
cell decomposition, with a branching, of a closed oriented surface of genus `g` has dimension
`4 ^ g`: the degeneracy of the toric code. -/
theorem finrank_groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (g : ℕ) (hg : Γ.HasGenus g) :
    Module.finrank ℂ (Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩)) = 4 ^ g :=
  EdgeSpace.finrank_groundSpace_levinWenHamiltonian_zmodTwo hΓ hdir g hg

/-- The Levin–Wen model of the fusion theory `zmodTwo` on the theta graph on the torus has four
ground states up to linear combinations, as the toric code has on the torus. -/
theorem finrank_groundSpace_zmodTwo_thetaTorus :
    Module.finrank ℂ (Quantum.groundSpace (zmodTwo.levinWenHamiltonian thetaTorus
        ⟨![0, 1, 5], thetaTorus_isBranching⟩)) =
      4 := by
  rw [finrank_groundSpace_levinWenHamiltonian_zmodTwo
    CombinatorialMapB.BranchingTest.thetaTorus_isTrivalent
    CombinatorialMapB.BranchingTest.thetaTorus_isBranching 1 FullRegister.thetaTorus_hasGenus,
    pow_one]

/-- On the theta graph on the sphere the Levin–Wen model of the fusion theory `zmodTwo` has one
ground state up to scalars. -/
theorem finrank_groundSpace_zmodTwo_thetaSphere :
    Module.finrank ℂ (Quantum.groundSpace (zmodTwo.levinWenHamiltonian thetaSphere
        ⟨![0, 1, 5], thetaSphere_isBranching⟩)) =
      1 := by
  rw [finrank_groundSpace_levinWenHamiltonian_zmodTwo
    FullRegister.thetaSphere_isRootChoice.trivalent FullRegister.thetaSphere_isRootChoice.branching
    0 FullRegister.thetaSphere_hasGenus, pow_zero]

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
vertex projections of any two branchings are equal. -/
theorem vertexProj_zmodTwo_eq (hΓ : Γ.IsTrivalent) (b b' : {dir : E → D // Γ.IsBranching dir})
    (v : V) : zmodTwo.vertexProj Γ b v = zmodTwo.vertexProj Γ b' v :=
  EdgeSpace.vertexProj_zmodTwo_eq hΓ b b' v

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
operators `B_p^s` of any two branchings are equal. -/
theorem loopOp_zmodTwo_eq [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F) (s : ZMod 2) :
    zmodTwo.loopOp Γ b.1 p s = zmodTwo.loopOp Γ b'.1 p s :=
  EdgeSpace.loopOp_zmodTwo_eq hΓ b b' p s

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
plaquette operators of any two branchings are equal. -/
theorem plaquetteOp_zmodTwo_eq [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F) :
    zmodTwo.plaquetteOp Γ b p = zmodTwo.plaquetteOp Γ b' p :=
  EdgeSpace.plaquetteOp_zmodTwo_eq hΓ b b' p

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
Hamiltonians of any two branchings are equal. -/
theorem levinWenHamiltonian_zmodTwo_eq [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) :
    zmodTwo.levinWenHamiltonian Γ b = zmodTwo.levinWenHamiltonian Γ b' :=
  EdgeSpace.levinWenHamiltonian_zmodTwo_eq hΓ b b'

end ZModTwo

section ZModThree

/-- If the column `y` of a matrix `A` vanishes outside the row `f`, then the entry of a product
`B * A` in the column `y` is the product of the entries through `f`. -/
theorem mul_apply_eq_of_col {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ)
    (y' y f : n) (h : ∀ z, z ≠ f → A z y = 0) : (B * A) y' y = B y' f * A f y := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single_of_mem f (Finset.mem_univ _) fun z _ hz => by rw [h z hz, mul_zero]


/-- The fusion of a strand with label `s` into an edge with label `x` on its left. -/
def zmodThreeLeft (s x : ZMod 3) : Σ x x', zmodThree.V s x x' :=
  ⟨x, s + x, PLift.up rfl⟩

/-- The fusion of a strand with label `s` into an edge with label `s + x` on its right, which
gives the label `x` back. -/
def zmodThreeRight (s x : ZMod 3) : Σ x x', zmodThree.V x (zmodThree.dual s) x' :=
  ⟨s + x, x, PLift.up (add_neg_cancel_comm s x)⟩

/-- The three corner matrices of a vertex of the theory `zmodThree`, for a loop with label `s`
that crosses all three corners: the state with the legs `a`, `b` comes back with the phase of
exponent `zmodThreeCornerExp s a b`. -/
theorem moves_zmodThree_apply (s a b c : ZMod 3) (h : a + b = c) :
    (zmodThree.moveR s (some (zmodThreeRight s b)) (some (zmodThreeRight s c)) *
      zmodThree.moveMid s (some (zmodThreeRight s a)) (some (zmodThreeLeft s b)) *
      zmodThree.moveL s (some (zmodThreeLeft s a)) (some (zmodThreeLeft s c)))
        ⟨a, b, c, PLift.up h⟩ ⟨a, b, c, PLift.up h⟩ =
      (ZMod.stdAddChar (zmodThreeCornerExp s a b) : ℂ) := by
  have h₁ : s + a + b = s + c := by rw [add_assoc, h]
  have h₂ : a + (s + b) = s + c := by rw [add_left_comm, h]
  set y : Σ a b c, zmodThree.V a b c := ⟨a, b, c, PLift.up h⟩ with hy
  set y₁ : Σ a b c, zmodThree.V a b c := ⟨s + a, b, s + c, PLift.up h₁⟩ with hy₁
  set y₂ : Σ a b c, zmodThree.V a b c := ⟨a, s + b, s + c, PLift.up h₂⟩ with hy₂
  have hL : zmodThree.moveL s (some (zmodThreeLeft s a)) (some (zmodThreeLeft s c)) y₁ y =
      star (zmodThreeCocycle s a b) := by
    refine (moveL_apply zmodThree s (a := a) (a' := s + a) (b := b) (c := c) (c' := s + c)
      (PLift.up rfl) (PLift.up rfl) (PLift.up h) (PLift.up h₁)).trans ?_
    rw [vertexWeight_zmodThree, vertexWeight_zmodThree, div_one, Complex.ofReal_one, one_mul]
    rfl
  have hLz : ∀ z, z ≠ y₁ →
      zmodThree.moveL s (some (zmodThreeLeft s a)) (some (zmodThreeLeft s c)) z y = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨g1, g2, -⟩ := moveL_apply_ne_zero zmodThree hne
    exact hz (zmodThree_state_ext g1.2.symm g2)
  have hM : zmodThree.moveMid s (some (zmodThreeRight s a)) (some (zmodThreeLeft s b)) y₂ y₁ =
      zmodThreeCocycle (-s) s b * star (zmodThreeCocycle (s + a) (-s) (s + b)) := by
    refine (moveMid_apply zmodThree s (a := s + a) (a' := a) (b := b) (b' := s + b) (c := s + c)
      (PLift.up (add_neg_cancel_comm s a)) (PLift.up rfl) (PLift.up h₁) (PLift.up h₂)).trans ?_
    rw [vertexWeight_zmodThree, vertexWeight_zmodThree, div_one, qdim_zmodThree, Real.sqrt_one,
      one_mul, Complex.ofReal_one, one_mul]
    have : Subsingleton (zmodThree.V (zmodThree.dual s) (s + b) b) :=
      inferInstanceAs (Subsingleton (PLift (-s + (s + b) = b)))
    exact (Fintype.sum_subsingleton _ (PLift.up (neg_add_cancel_left s b) :
      zmodThree.V (zmodThree.dual s) (s + b) b)).trans rfl
  have hMz : ∀ z, z ≠ y₂ →
      zmodThree.moveMid s (some (zmodThreeRight s a)) (some (zmodThreeLeft s b)) z y₁ = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨g1, g2, -⟩ := moveMid_apply_ne_zero zmodThree hne
    exact hz (zmodThree_state_ext g1.2.symm g2.2.symm)
  have hR : zmodThree.moveR s (some (zmodThreeRight s b)) (some (zmodThreeRight s c)) y y₂ =
      zmodThreeCocycle a (s + b) (-s) := by
    refine (moveR_apply zmodThree s (a := a) (b := s + b) (b' := b) (c := s + c) (c' := c)
      (PLift.up (add_neg_cancel_comm s b)) (PLift.up (add_neg_cancel_comm s c)) (PLift.up h₂)
      (PLift.up h)).trans ?_
    rw [vertexWeight_zmodThree, vertexWeight_zmodThree, div_one, Complex.ofReal_one, one_mul]
    rfl
  rw [mul_apply_eq_of_col _ _ y y y₁ hLz, mul_apply_eq_of_col _ _ y y₁ y₂ hMz, hL, hM, hR]
  unfold zmodThreeCocycle zmodThreeCornerExp
  rw [star_stdAddChar, star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]

/-- A strand of the theory `zmodThree` that is fused into an edge on both sides leaves the
label of the edge as it is. -/
theorem eq_of_fusesTo_zmodThree {s : ZMod 3} {ψ : Σ x x', zmodThree.V s x x'}
    {χ : Σ x x', zmodThree.V x (zmodThree.dual s) x'} {l l' : ZMod 3}
    (h : zmodThree.FusesTo s (some ψ) (some χ) l l') :
    l = l' ∧ ψ = zmodThreeLeft s l ∧ χ = zmodThreeRight s l := by
  obtain ⟨x, x', ψ⟩ := ψ
  obtain ⟨y, y', χ⟩ := χ
  obtain ⟨rfl, rfl, rfl⟩ : x = l ∧ x' = y ∧ y' = l' := h
  obtain rfl : s + x = x' := ψ.down
  obtain rfl : x = y' := by
    have := χ.down
    change s + x + -s = y' at this
    rw [add_neg_cancel_comm] at this
    exact this
  refine ⟨rfl, ?_, ?_⟩
  · exact congrArg (fun ψ => (⟨x, s + x, ψ⟩ : Σ x x', zmodThree.V s x x'))
      (Subsingleton.elim (α := PLift (s + x = s + x)) _ _)
  · exact congrArg (fun χ => (⟨s + x, x, χ⟩ : Σ x x', zmodThree.V x (zmodThree.dual s) x'))
      (Subsingleton.elim (α := PLift (s + x + -s = x)) _ _)

/-- A splitting space of the theory `zmodThree` has at most one basis vector. -/
theorem card_V_zmodThree_le_one (a b c : ZMod 3) : Fintype.card (zmodThree.V a b c) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.2 (inferInstanceAs (Subsingleton (PLift (a + b = c))))

/-! ### Configurations on the sites of the model -/

/-- The F-symbols of the theory `zmodThree` are not all real: the F-symbol of the labels `2`,
`2`, `1` is a primitive cube root of unity, which differs from its complex conjugate. So the
complex conjugations in the corner matrices of the model are tested by this theory. -/
theorem star_F_zmodThree_ne :
    star (zmodThree.F 2 2 1 2 ⟨1, ⟨by decide⟩, ⟨by decide⟩⟩ ⟨0, ⟨by decide⟩, ⟨by decide⟩⟩) ≠
      zmodThree.F 2 2 1 2 ⟨1, ⟨by decide⟩, ⟨by decide⟩⟩ ⟨0, ⟨by decide⟩, ⟨by decide⟩⟩ :=
  FullRegister.star_F_zmodThree_ne

end ZModThree

/-! ### The theory `zmodThree` on the theta graph on the torus -/

section ZModThreeTorus

/-- The theory `zmodThree` has no fusion multiplicities, so a vertex has the blank state only. -/
theorem subsingleton_siteBasis_zmodThree_vertex {D V E F : Type} [Fintype D]
    (Γ : CombinatorialMapB D V E F) (v : V) :
    Subsingleton (zmodThree.SiteBasis Γ (Sum.inr v : E ⊕ V)) := by
  have : IsEmpty {x : Σ a b c, zmodThree.V a b c //
      1 < Fintype.card (zmodThree.V x.1 x.2.1 x.2.2.1)} :=
    ⟨fun x => absurd x.2 (not_lt.2 (card_V_zmodThree_le_one _ _ _))⟩
  exact inferInstanceAs (Subsingleton (Option {x : Σ a b c, zmodThree.V a b c //
    1 < Fintype.card (zmodThree.V x.1 x.2.1 x.2.2.1)}))

/-- For the theory `zmodThree` a vertex state is the state of a configuration at a dart exactly
when its three labels are the labels that the edges show there. -/
theorem isStateAt_zmodThree_iff {D V E F : Type} [Fintype D] [DecidableEq D]
    (Γ : CombinatorialMapB D V E F) (dir : E → D) (c : (x : E ⊕ V) → zmodThree.SiteBasis Γ x)
    (r : D) (x : Σ a b c, zmodThree.V a b c) :
    zmodThree.IsStateAt Γ dir c r x ↔
      (x.1, x.2.1, x.2.2.1) = zmodThree.stateLabels Γ dir c r := by
  unfold IsStateAt
  refine and_iff_left ?_
  generalize c (Sum.inr (Γ.vert r)) = o
  obtain _ | y := o
  · exact le_antisymm (card_V_zmodThree_le_one _ _ _) (Fintype.card_pos_iff.2 ⟨x.2.2.2⟩)
  · exact absurd y.2 (not_lt.2 (card_V_zmodThree_le_one _ _ _))

variable (c : (x : Fin 3 ⊕ Fin 2) → zmodThree.SiteBasis thetaTorus x)

/-- On the theta graph on the torus with the edges `0` and `1` leaving the vertex `0` and the
edge `2` entering it, the labels that the edges show at the root `2` of the vertex `0`. -/
theorem stateLabels_thetaTorus_two :
    zmodThree.stateLabels thetaTorus ![0, 1, 5] c 2 =
      (zmodThree.dartLabel thetaTorus c 1, zmodThree.dartLabel thetaTorus c 0,
        zmodThree.dartLabel thetaTorus c 5) := by
  unfold stateLabels
  rw [if_neg (by decide)]
  have h1 : thetaTorus.rot (thetaTorus.rot 2) = 1 := by decide
  have h2 : thetaTorus.rot 2 = 0 := by decide
  have h3 : thetaTorus.flip 5 = 2 := by decide
  rw [h1, h2, ← h3, dartLabel_flip]
  exact congrArg (fun z => (_, _, z)) (neg_neg _)

/-- The labels that the edges show at the root `5` of the vertex `1`. -/
theorem stateLabels_thetaTorus_five :
    zmodThree.stateLabels thetaTorus ![0, 1, 5] c 5 =
      (zmodThree.dartLabel thetaTorus c 0, zmodThree.dartLabel thetaTorus c 1,
        zmodThree.dartLabel thetaTorus c 5) := by
  unfold stateLabels
  rw [if_pos (by decide)]
  have h1 : thetaTorus.rot (thetaTorus.rot 5) = 4 := by decide
  have h2 : thetaTorus.rot 5 = 3 := by decide
  have h3 : thetaTorus.flip 0 = 3 := by decide
  have h4 : thetaTorus.flip 1 = 4 := by decide
  rw [h1, h2, ← h3, ← h4, dartLabel_flip, dartLabel_flip]
  exact congrArg₂ (fun y z => (y, z, _)) (neg_neg _) (neg_neg _)

/-- A configuration of the theory `zmodThree` on the theta graph on the torus is admissible at
the vertex `0` exactly when the labels of the edges `1` and `0` add up to the label of the edge
`2`. -/
theorem isAdmissibleAt_thetaTorus_zero :
    zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 0 ↔
      zmodThree.dartLabel thetaTorus c 1 + zmodThree.dartLabel thetaTorus c 0 =
        zmodThree.dartLabel thetaTorus c 5 := by
  unfold IsAdmissibleAt
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 2 (by decide) (Or.inl (by decide))
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_two, Prod.mk.injEq, Prod.mk.injEq] at hx
    obtain ⟨g1, g2, g3⟩ := hx
    rw [← g1, ← g2, ← g3]
    exact x.2.2.2.down
  · intro h r hr hroot
    have hr2 : r = 2 := by
      rcases hroot with hroot | hno
      · revert r
        decide
      · exact absurd (by decide : thetaTorus.IsRoot ![0, 1, 5] 2) (hno 2 (by decide))
    subst hr2
    refine ⟨⟨_, _, _, PLift.up h⟩, ?_⟩
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_two]

/-- A configuration of the theory `zmodThree` on the theta graph on the torus is admissible at
the vertex `1` exactly when the labels of the edges `0` and `1` add up to the label of the edge
`2`. -/
theorem isAdmissibleAt_thetaTorus_one :
    zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 1 ↔
      zmodThree.dartLabel thetaTorus c 0 + zmodThree.dartLabel thetaTorus c 1 =
        zmodThree.dartLabel thetaTorus c 5 := by
  unfold IsAdmissibleAt
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 5 (by decide) (Or.inl (by decide))
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_five, Prod.mk.injEq, Prod.mk.injEq] at hx
    obtain ⟨g1, g2, g3⟩ := hx
    rw [← g1, ← g2, ← g3]
    exact x.2.2.2.down
  · intro h r hr hroot
    have hr5 : r = 5 := by
      rcases hroot with hroot | hno
      · revert r
        decide
      · exact absurd (by decide : thetaTorus.IsRoot ![0, 1, 5] 5) (hno 5 (by decide))
    subst hr5
    refine ⟨⟨_, _, _, PLift.up h⟩, ?_⟩
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_five]

/-- The diagonal matrix entry of `B_p^s` of the theory `zmodThree` on the theta graph on the
torus, at a configuration that is admissible at both vertices, is `1`: the loop crosses the three
corners of each vertex, the splitting vertex contributes the phase with exponent
`zmodThreeCornerExp s b a`, the fusion vertex the conjugate of the phase with exponent
`zmodThreeCornerExp s a b`, and the two cancel. -/
theorem loopOp_thetaTorus_zmodThree_apply_self (s : ZMod 3)
    (h0 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 0)
    (h1 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 1) :
    (zmodThree.loopOp thetaTorus ![0, 1, 5] 0 s (EuclideanSpace.single c 1)).ofLp c =
      1 := by
  have hguard : ∀ d, thetaTorus.face d = 0 →
      zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c (thetaTorus.vert d) := by
    intro d _
    generalize thetaTorus.vert d = v
    fin_cases v
    · exact h0
    · exact h1
  rw [isAdmissibleAt_thetaTorus_zero] at h0
  rw [isAdmissibleAt_thetaTorus_one] at h1
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c c = _
  rw [Matrix.of_apply, if_pos hguard]
  set Ψ₀ : Fin 3 → Option (Σ x x', zmodThree.V s x x') ×
      Option (Σ x x', zmodThree.V x (zmodThree.dual s) x') := fun e =>
    (some (zmodThreeLeft s (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e))),
      some (zmodThreeRight s (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e)))) with hΨ₀
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', zmodThree.V s x x') ×
      Option (Σ x x', zmodThree.V x (zmodThree.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaTorus.face (![0, 1, 5] e) = 0) ∧
        ((Ψ e).2.isSome ↔ thetaTorus.face (thetaTorus.flip (![0, 1, 5] e)) = 0) ∧
          zmodThree.FusesTo s (Ψ e).1 (Ψ e).2 (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e))
            (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e))) → Ψ = Ψ₀ := by
    intro Ψ h
    funext e
    obtain ⟨g1, g2, g3⟩ := h e
    obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.1 (g1.2 (Subsingleton.elim _ _))
    obtain ⟨χ, hχ⟩ := Option.isSome_iff_exists.1 (g2.2 (Subsingleton.elim _ _))
    rw [hψ, hχ] at g3
    obtain ⟨-, rfl, rfl⟩ := eq_of_fusesTo_zmodThree g3
    exact Prod.ext hψ hχ
  have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaTorus.face (![0, 1, 5] e) = 0) ∧
      ((Ψ₀ e).2.isSome ↔ thetaTorus.face (thetaTorus.flip (![0, 1, 5] e)) = 0) ∧
        zmodThree.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e))
          (zmodThree.dartLabel thetaTorus c (![0, 1, 5] e)) :=
    fun e => ⟨iff_of_true rfl (Subsingleton.elim _ _), iff_of_true rfl (Subsingleton.elim _ _),
      rfl, rfl, rfl⟩
  have hroots : Finset.univ.filter (thetaTorus.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hst2 : ∀ x, zmodThree.IsStateAt thetaTorus ![0, 1, 5] c 2 x ↔
      x = ⟨_, _, _, PLift.up h0⟩ := by
    intro x
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_two, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨fun h => zmodThree_state_ext h.1 h.2.1, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  have hst5 : ∀ x, zmodThree.IsStateAt thetaTorus ![0, 1, 5] c 5 x ↔
      x = ⟨_, _, _, PLift.up h1⟩ := by
    intro x
    rw [isStateAt_zmodThree_iff, stateLabels_thetaTorus_five, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨fun h => zmodThree_state_ext h.1 h.2.1, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  have h2 : zmodThree.vertexMove s thetaTorus ![0, 1, 5] Ψ₀ 2 ⟨_, _, _, PLift.up h0⟩
      ⟨_, _, _, PLift.up h0⟩ = (ZMod.stdAddChar (zmodThreeCornerExp s
        (zmodThree.dartLabel thetaTorus c 1) (zmodThree.dartLabel thetaTorus c 0)) : ℂ) := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaTorus.edge (thetaTorus.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaTorus.edge (thetaTorus.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaTorus.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact moves_zmodThree_apply s _ _ _ h0
  have h5 : zmodThree.vertexMove s thetaTorus ![0, 1, 5] Ψ₀ 5 ⟨_, _, _, PLift.up h1⟩
      ⟨_, _, _, PLift.up h1⟩ = star (ZMod.stdAddChar (zmodThreeCornerExp s
        (zmodThree.dartLabel thetaTorus c 0) (zmodThree.dartLabel thetaTorus c 1)) : ℂ) := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaTorus.edge (thetaTorus.firstLeg ![0, 1, 5] 5) = 0 := by decide
    have e2 : thetaTorus.edge (thetaTorus.secondLeg ![0, 1, 5] 5) = 1 := by decide
    have e3 : thetaTorus.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    exact congrArg star (moves_zmodThree_apply s _ _ _ h1)
  have hsum : ∀ (r : Fin 6) (x₀ : Σ a b c, zmodThree.V a b c),
      (∀ x, zmodThree.IsStateAt thetaTorus ![0, 1, 5] c r x ↔ x = x₀) →
      (∑ x' : Σ a b c, zmodThree.V a b c, ∑ x : Σ a b c, zmodThree.V a b c,
        if zmodThree.IsStateAt thetaTorus ![0, 1, 5] c r x' ∧
            zmodThree.IsStateAt thetaTorus ![0, 1, 5] c r x then
          zmodThree.vertexMove s thetaTorus ![0, 1, 5] Ψ₀ r x' x
        else 0) = zmodThree.vertexMove s thetaTorus ![0, 1, 5] Ψ₀ r x₀ x₀ := by
    intro r x₀ hx
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _), if_pos ⟨(hx x₀).2 rfl, (hx x₀).2 rfl⟩]
    · intro x _ hne
      exact if_neg fun h => hne ((hx x).1 h.2)
    · intro x' _ hne
      exact Finset.sum_eq_zero fun x _ => if_neg fun h => hne ((hx x').1 h.1)
  refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide),
    if_pos ⟨2, Subsingleton.elim _ _, rfl⟩, if_pos ⟨5, Subsingleton.elim _ _, rfl⟩,
    hsum 2 _ hst2, hsum 5 _ hst5, h2, h5, star_stdAddChar, ← AddChar.map_add_eq_mul,
    zmodThreeCornerExp_symm, AddChar.map_zero_eq_one]

/-- The operators `B_p^s` of the theory `zmodThree` on the theta graph on the torus have no
matrix entry between two different configurations: the face lies on both sides of every edge, so
the loop is fused into each edge twice and gives every label back. -/
theorem loopOp_thetaTorus_zmodThree_apply_of_ne (s : ZMod 3)
    (c' : (x : Fin 3 ⊕ Fin 2) → zmodThree.SiteBasis thetaTorus x) (hc : c' ≠ c) :
    (zmodThree.loopOp thetaTorus ![0, 1, 5] 0 s (EuclideanSpace.single c 1)).ofLp c' = 0 := by
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c' c = _
  rw [Matrix.of_apply]
  split_ifs
  · refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hc ?_
    refine (config_ext zmodThree thetaTorus ![0, 1, 5] (by decide) (fun e => ?_)
      (fun v => (subsingleton_siteBasis_zmodThree_vertex thetaTorus v).elim _ _)).symm
    obtain ⟨g1, g2, g3⟩ := hΨ e
    obtain ⟨ψ, hψ⟩ := Option.isSome_iff_exists.1 (g1.2 (Subsingleton.elim _ _))
    obtain ⟨χ, hχ⟩ := Option.isSome_iff_exists.1 (g2.2 (Subsingleton.elim _ _))
    rw [hψ, hχ] at g3
    exact (eq_of_fusesTo_zmodThree g3).1
  · rfl

/-- For the theory `zmodThree`, whose F-symbols are not real, on the theta graph on the torus
(one face, which meets each of the two vertices in all three corners), every operator `B_p^s`
fixes the basis vector of each configuration that is admissible at both vertices. -/
theorem loopOp_thetaTorus_zmodThree_single (s : ZMod 3)
    (h0 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 0)
    (h1 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 1) :
    zmodThree.loopOp thetaTorus ![0, 1, 5] 0 s (EuclideanSpace.single c 1) =
      EuclideanSpace.single c 1 := by
  ext c'
  by_cases hc : c' = c
  · subst hc
    rw [loopOp_thetaTorus_zmodThree_apply_self c' s h0 h1]
    simp
  · rw [loopOp_thetaTorus_zmodThree_apply_of_ne c s c' hc]
    simp [hc]

/-- For the theory `zmodThree` on the theta graph on the torus, the plaquette operator fixes the
basis vector of each configuration that is admissible at both vertices. -/
theorem plaquetteOp_thetaTorus_zmodThree_single
    (h0 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 0)
    (h1 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 1) :
    zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0
        (EuclideanSpace.single c 1) =
      EuclideanSpace.single c 1 := by
  unfold plaquetteOp
  simp only [_root_.smul_apply, _root_.sum_apply, loopOp_thetaTorus_zmodThree_single c _ h0 h1,
    qdim_zmodThree]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, Complex.ofReal_one,
    one_smul, mul_one, nsmul_one, ← Nat.cast_smul_eq_nsmul ℂ (3 : ℕ), smul_smul]
  norm_num

/-- For the theory `zmodThree`, whose F-symbols are not real, on the theta graph on the torus,
the plaquette operator is the product of the two vertex projections: it fixes every
configuration whose edge labels obey the fusion rule at both vertices and kills the other
ones. -/
theorem plaquetteOp_thetaTorus_zmodThree :
    zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 =
      zmodThree.vertexProj thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 *
        zmodThree.vertexProj thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 1 := by
  apply clm_ext_single
  intro c
  rw [_root_.mul_apply_eq_comp]
  by_cases h1 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 1
  · rw [vertexProj_single, if_pos h1, vertexProj_single]
    by_cases h0 : zmodThree.IsAdmissibleAt thetaTorus ![0, 1, 5] c 0
    · rw [if_pos h0]
      exact plaquetteOp_thetaTorus_zmodThree_single c h0 h1
    · rw [if_neg h0]
      exact plaquetteOp_single_of_not_isAdmissibleAt zmodThree thetaTorus _ 0 c 0 (by decide) h0
  · rw [vertexProj_single, if_neg h1, map_zero]
    exact plaquetteOp_single_of_not_isAdmissibleAt zmodThree thetaTorus _ 0 c 3 (by decide) h1

/-- For the theory `zmodThree`, whose F-symbols are not real, the plaquette operator of the theta
graph on the torus is self-adjoint. -/
theorem star_plaquetteOp_thetaTorus_zmodThree :
    star (zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0) =
      zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 := by
  rw [plaquetteOp_thetaTorus_zmodThree, star_mul, star_vertexProj, star_vertexProj,
    vertexProj_comm]

/-- For the theory `zmodThree`, whose F-symbols are not real, the plaquette operator of the theta
graph on the torus is idempotent. -/
theorem plaquetteOp_thetaTorus_zmodThree_mul_self :
    zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 *
        zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 =
      zmodThree.plaquetteOp thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 0 := by
  rw [plaquetteOp_thetaTorus_zmodThree, mul_assoc,
    ← mul_assoc (zmodThree.vertexProj thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 1),
    vertexProj_comm zmodThree thetaTorus ⟨![0, 1, 5], thetaTorus_isBranching⟩ 1 0, mul_assoc,
        vertexProj_mul_self,
    ← mul_assoc, vertexProj_mul_self]

end ZModThreeTorus

/-! ### The Ising theory on the theta graph on the sphere -/

section IsingSphere

/-- A splitting space of the Ising theory has at most one basis vector. -/
theorem card_V_ising_le_one (a b c : Anyon.Ising) : Fintype.card (ising.V a b c) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.2
    (inferInstanceAs (Subsingleton (PLift (Anyon.Ising.fusion a b c))))

/-- The configuration of the Ising theory on the theta graph with the labels `a`, `b`, `c` on the
edges `1`, `0`, `2`. The labels are their own duals, so both darts of an edge carry its label;
the theory has no fusion multiplicities, so the vertices are blank. -/
def isingConfig (a b c : Anyon.Ising) : (x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x
  | Sum.inl e => ⟨fun _ => ![b, a, c] e, fun _ => rfl⟩
  | Sum.inr _ => none

/-- The label of a dart in the configuration `isingConfig a b c`. -/
theorem dartLabel_isingConfig (a b c : Anyon.Ising) (d : Fin 6) :
    ising.dartLabel thetaSphere (isingConfig a b c) d = ![b, a, c] (thetaSphere.edge d) :=
  rfl

/-- Every configuration of the Ising theory on the theta graph is given by the labels of its
three edges. -/
theorem eq_isingConfig (c : (x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x) :
    c = isingConfig (ising.dartLabel thetaSphere c 1) (ising.dartLabel thetaSphere c 0)
      (ising.dartLabel thetaSphere c 5) := by
  refine config_ext ising thetaSphere ![0, 1, 5] (by decide) (fun e => ?_) fun v => ?_
  · fin_cases e <;> rfl
  · exact (subsingleton_siteBasis_vertex ising thetaSphere card_V_ising_le_one v).elim _ _

/-- The labels that the edges of the theta graph show at the roots `2` and `5` of its two
vertices, for the edges `0` and `1` leaving the vertex `0` and the edge `2` entering it. -/
theorem stateLabels_isingConfig (a b c : Anyon.Ising) (r : Fin 6) (hr : r = 2 ∨ r = 5) :
    ising.stateLabels thetaSphere ![0, 1, 5] (isingConfig a b c) r = (a, b, c) := by
  rcases hr with rfl | rfl
  · unfold stateLabels
    rw [if_neg (by decide)]
    rfl
  · unfold stateLabels
    rw [if_pos (by decide)]
    rfl

/-- The state of the configuration `isingConfig a b c` at the roots of the two vertices. -/
theorem isStateAt_isingConfig {a b c : Anyon.Ising} (h : Anyon.Ising.fusion a b c) (r : Fin 6)
    (hr : r = 2 ∨ r = 5) :
    ising.IsStateAt thetaSphere ![0, 1, 5] (isingConfig a b c) r ⟨a, b, c, PLift.up h⟩ :=
  (isStateAt_iff_of_card_le_one ising thetaSphere card_V_ising_le_one _ _ _ _).2
    (stateLabels_isingConfig a b c r hr).symm

/-- The configuration `isingConfig a b c` is admissible at a vertex of the theta graph exactly
when `c` occurs in the fusion of `a` and `b`. -/
theorem isAdmissibleAt_isingConfig (a b c : Anyon.Ising) (v : Fin 2) :
    ising.IsAdmissibleAt thetaSphere ![0, 1, 5] (isingConfig a b c) v ↔
      Anyon.Ising.fusion a b c := by
  unfold IsAdmissibleAt
  constructor
  · intro h
    obtain ⟨r, hr, hv, hroot⟩ := (by decide : ∀ v : Fin 2, ∃ r : Fin 6, (r = 2 ∨ r = 5) ∧
      thetaSphere.vert r = v ∧ thetaSphere.IsRoot ![0, 1, 5] r) v
    obtain ⟨x, hx⟩ := h r hv (Or.inl hroot)
    rw [isStateAt_iff_of_card_le_one ising thetaSphere card_V_ising_le_one,
      stateLabels_isingConfig a b c r hr, Prod.mk.injEq, Prod.mk.injEq] at hx
    obtain ⟨g1, g2, g3⟩ := hx
    rw [← g1, ← g2, ← g3]
    exact x.2.2.2.down
  · intro h r hr hroot
    have hr2 : r = 2 ∨ r = 5 := by
      rcases hroot with hroot | hno
      · exact (by decide : ∀ r : Fin 6, thetaSphere.IsRoot ![0, 1, 5] r → r = 2 ∨ r = 5) r hroot
      · exact absurd hno ((by decide : ∀ v : Fin 2, ¬ ∀ r' : Fin 6, thetaSphere.vert r' = v →
          ¬ thetaSphere.IsRoot ![0, 1, 5] r') v)
    exact ⟨_, isStateAt_isingConfig h r hr2⟩

/-- The fusions of a loop with label `s` in the face `1` of the theta graph into the edges `1`
and `2`, which have that face on their left: the labels `a`, `c` of these edges become `a'`,
`c'`. The edge `0` is not on the boundary of the face. -/
def isingFusion (s a a' c c' : Anyon.Ising) (ha : Anyon.Ising.fusion s a a')
    (hc : Anyon.Ising.fusion s c c') :
    Fin 3 → Option (Σ x x', ising.V s x x') × Option (Σ x x', ising.V x (ising.dual s) x') :=
  ![(none, none), (some ⟨a, a', PLift.up ha⟩, none), (some ⟨c, c', PLift.up hc⟩, none)]

/-- For the Ising theory on the theta graph, the matrix entry of `B_p^s` for the face `1` between
two configurations that are admissible and differ by the fusion of `s` into the two edges of the
face: the labels `a`, `c` of the edges `1`, `2` become `a'`, `c'`, the label `b` of the edge `0`
stays. The loop crosses one corner of each vertex, and the entry is the product of the two
factors, conjugate to each other: the square of the ratio of the vertex weights times the
squared absolute value of the F-symbol `F^{s a b}_{c'}` between the inner labels `a'` and `c`. -/
theorem loopOp_thetaSphere_isingConfig_apply (s a b c a' c' : Anyon.Ising)
    (h : Anyon.Ising.fusion a b c) (ha : Anyon.Ising.fusion s a a')
    (hc : Anyon.Ising.fusion s c c') (h' : Anyon.Ising.fusion a' b c') :
    (ising.loopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b c') =
      (((ising.vertexWeight a b c / ising.vertexWeight a' b c') ^ 2 : ℝ) : ℂ) *
        (star (Anyon.Ising.kitaevF 1 s a b c' a' c) * Anyon.Ising.kitaevF 1 s a b c' a' c) := by
  set c₀ := isingConfig a b c with hc₀
  set c₁ := isingConfig a' b c' with hc₁
  set Ψ₀ := isingFusion s a a' c c' ha hc with hΨ₀
  have hguard : ∀ d, thetaSphere.face d = 1 →
      ising.IsAdmissibleAt thetaSphere ![0, 1, 5] c₀ (thetaSphere.vert d) :=
    fun d _ => (isAdmissibleAt_isingConfig a b c _).2 h
  have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', ising.V s x x') ×
      Option (Σ x x', ising.V x (ising.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          ising.FusesTo s (Ψ e).1 (Ψ e).2 (ising.dartLabel thetaSphere c₀ (![0, 1, 5] e))
            (ising.dartLabel thetaSphere c₁ (![0, 1, 5] e))) → Ψ = Ψ₀ := by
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
      obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact Prod.ext hψ hn
    · obtain ⟨h1, h2, h3⟩ := h 2
      have hn : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact Prod.ext hψ hn
  have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
      ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
        ising.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (ising.dartLabel thetaSphere c₀ (![0, 1, 5] e))
          (ising.dartLabel thetaSphere c₁ (![0, 1, 5] e)) := by
    intro e
    fin_cases e
    · exact ⟨iff_of_false (by simp [hΨ₀, isingFusion]) (by decide),
        iff_of_false (by simp [hΨ₀, isingFusion]) (by decide), rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀, isingFusion]) (by decide),
        rfl, rfl⟩
    · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀, isingFusion]) (by decide),
        rfl, rfl⟩
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hentry : ising.moveL s (some ⟨a, a', PLift.up ha⟩) (some ⟨c, c', PLift.up hc⟩)
      ⟨a', b, c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩ =
        ((ising.vertexWeight a b c / ising.vertexWeight a' b c' : ℝ) : ℂ) *
          star (Anyon.Ising.kitaevF 1 s a b c' a' c) :=
    moveL_apply ising s (a := a) (a' := a') (b := b) (c := c) (c' := c') (PLift.up ha)
      (PLift.up hc) (PLift.up h) (PLift.up h')
  have hmove : ising.moveR s none none * ising.moveMid s none none *
      ising.moveL s (some ⟨a, a', PLift.up ha⟩) (some ⟨c, c', PLift.up hc⟩) =
        ising.moveL s (some ⟨a, a', PLift.up ha⟩) (some ⟨c, c', PLift.up hc⟩) := by
    rw [show ising.moveR s none none = 1 from rfl, show ising.moveMid s none none = 1 from rfl,
      one_mul, one_mul]
  have h2 : ising.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 2 ⟨a', b, c', PLift.up h'⟩
      ⟨a, b, c, PLift.up h⟩ =
        ((ising.vertexWeight a b c / ising.vertexWeight a' b c' : ℝ) : ℂ) *
          star (Anyon.Ising.kitaevF 1 s a b c' a' c) := by
    unfold vertexMove
    rw [if_neg (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    rw [e1, e2, e3]
    exact (congrArg (fun A : Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ =>
      A ⟨a', b, c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩) hmove).trans hentry
  have h5 : ising.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 5 ⟨a', b, c', PLift.up h'⟩
      ⟨a, b, c, PLift.up h⟩ =
        star (((ising.vertexWeight a b c / ising.vertexWeight a' b c' : ℝ) : ℂ) *
          star (Anyon.Ising.kitaevF 1 s a b c' a' c)) := by
    unfold vertexMove
    rw [if_pos (by decide)]
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have e3 : thetaSphere.edge 5 = 2 := by decide
    rw [e1, e2, e3, Matrix.map_apply]
    exact congrArg star ((congrArg (fun A : Matrix (Σ a b c, ising.V a b c)
      (Σ a b c, ising.V a b c) ℂ => A ⟨a', b, c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩)
        hmove).trans hentry)
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c₁ c₀ = _
  rw [Matrix.of_apply, if_pos hguard]
  refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hne => if_neg fun h => hne (huniq Ψ h))).trans ?_
  rw [if_pos hcond, hroots, Finset.prod_pair (by decide), if_pos (by decide), if_pos (by decide)]
  refine (congrArg₂ (· * ·)
    (sum_isStateAt_of_card_le_one ising thetaSphere card_V_ising_le_one ![0, 1, 5] c₀ c₁ 2
      (ising.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 2) (isStateAt_isingConfig h' 2 (Or.inl rfl))
      (isStateAt_isingConfig h 2 (Or.inl rfl)))
    (sum_isStateAt_of_card_le_one ising thetaSphere card_V_ising_le_one ![0, 1, 5] c₀ c₁ 5
      (ising.vertexMove s thetaSphere ![0, 1, 5] Ψ₀ 5) (isStateAt_isingConfig h' 5 (Or.inr rfl))
      (isStateAt_isingConfig h 5 (Or.inr rfl)))).trans ?_
  rw [h2, h5, star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- For the Ising theory on the theta graph, `B_p^s` for the face `1` has no matrix entry between
two configurations unless the first is admissible, the second differs from it by a fusion of `s`
into the two edges of the face, and the second is admissible. -/
theorem loopOp_thetaSphere_isingConfig_apply_eq_zero (s a b c a' b' c' : Anyon.Ising)
    (hne : ¬ (Anyon.Ising.fusion a b c ∧ b' = b ∧ Anyon.Ising.fusion s a a' ∧
      Anyon.Ising.fusion s c c' ∧ Anyon.Ising.fusion a' b c')) :
    (ising.loopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') = 0 := by
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) (isingConfig a' b' c') (isingConfig a b c) = 0
  rw [Matrix.of_apply]
  by_cases hguard : ∀ d, thetaSphere.face d = 1 →
      ising.IsAdmissibleAt thetaSphere ![0, 1, 5] (isingConfig a b c) (thetaSphere.vert d)
  · rw [if_pos hguard]
    have h : Anyon.Ising.fusion a b c :=
      (isAdmissibleAt_isingConfig a b c _).1 (hguard 1 (by decide))
    refine Finset.sum_eq_zero fun Ψ _ => ?_
    by_cases hcond : ∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          ising.FusesTo s (Ψ e).1 (Ψ e).2
            (ising.dartLabel thetaSphere (isingConfig a b c) (![0, 1, 5] e))
            (ising.dartLabel thetaSphere (isingConfig a' b' c') (![0, 1, 5] e))
    · rw [if_pos hcond]
      have hb : b = b' := by
        obtain ⟨h1, h2, h3⟩ := hcond 0
        have hn1 : (Ψ 0).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        have hn2 : (Ψ 0).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        rw [hn1, hn2] at h3
        exact h3
      have ha : Anyon.Ising.fusion s a a' := by
        obtain ⟨h1, h2, h3⟩ := hcond 1
        have hn : (Ψ 1).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact ψ.down
      have hc : Anyon.Ising.fusion s c c' := by
        obtain ⟨h1, h2, h3⟩ := hcond 2
        have hn : (Ψ 2).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact ψ.down
      subst hb
      have hf : ¬ Anyon.Ising.fusion a' b c' := fun hf => hne ⟨h, rfl, ha, hc, hf⟩
      have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
      rw [hroots, Finset.prod_pair (by decide), if_pos (by decide)]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ =>
        if_neg fun hst => hf ?_) _
      have hx' := (isStateAt_iff_of_card_le_one ising thetaSphere card_V_ising_le_one _ _ _ _).1
        hst.1
      rw [stateLabels_isingConfig a' b c' 2 (Or.inl rfl), Prod.mk.injEq, Prod.mk.injEq] at hx'
      obtain ⟨g1, g2, g3⟩ := hx'
      rw [← g1, ← g2, ← g3]
      exact x'.2.2.2.down
    · rw [if_neg hcond]
  · rw [if_neg hguard]

/-- The coordinates of the basis vector of the configuration `isingConfig a b c`. -/
theorem single_isingConfig_apply (a b c a' b' c' : Anyon.Ising) :
    (EuclideanSpace.single (isingConfig a b c) (1 : ℂ)).ofLp (isingConfig a' b' c') =
      if a' = a ∧ b' = b ∧ c' = c then 1 else 0 := by
  refine (PiLp.single_apply 2 ℂ _ _ _).trans
    (if_congr ⟨fun h => ?_, fun h => by rw [h.1, h.2.1, h.2.2]⟩ rfl rfl)
  have h1 := congrArg (fun c => ising.dartLabel thetaSphere c 1) h
  have h0 := congrArg (fun c => ising.dartLabel thetaSphere c 0) h
  have h5 := congrArg (fun c => ising.dartLabel thetaSphere c 5) h
  exact ⟨h1, h0, h5⟩

/-- The value of the two nonzero matrix entries of `B_p^σ` on the configuration with two vortices
fusing to the vacuum: the ratio `√2` of the squares of the vertex weights times the squared
absolute value `1 / 2` of the F-symbol. -/
theorem entry_ising_sigma (a' : Anyon.Ising) (ha : a' ≠ Anyon.Ising.σ) :
    (((ising.vertexWeight Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one /
        ising.vertexWeight a' Anyon.Ising.σ Anyon.Ising.σ) ^ 2 : ℝ) : ℂ) *
      (star (Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ a'
          Anyon.Ising.one) *
        Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ a'
          Anyon.Ising.one) = ((√2 / 2 : ℝ) : ℂ) := by
  have hF : Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ a'
      Anyon.Ising.one = ((1 / √2 : ℝ) : ℂ) := by
    revert ha
    cases a' <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]
  have hw : ising.vertexWeight Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one /
      ising.vertexWeight a' Anyon.Ising.σ Anyon.Ising.σ = √(√2) := by
    simp [vertexWeight, qdim_ising, ha]
  rw [hF, hw, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h1 : √(√2) ^ 2 = √2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ≠ 0 := by positivity
  rw [h1]
  field_simp
  linarith

/-- For the Ising theory on the theta graph, start from the configuration with two vortices
fusing to the vacuum, on the edges `1`, `0` and `2`, and let `B_p^σ` insert a vortex loop in the
face `1`, between the edges `1` and `2`. The edge `2` then carries a vortex and the edge `1` the
vacuum or the fermion, each with the coefficient `1 / √2`: the product, over the two corners of
the face, of the F-symbols `F^{σσσ}_σ` between `1` or `ε` and `1`, as in the source's formula
for `B_p^s`. -/
theorem loopOp_thetaSphere_ising :
    ising.loopOp thetaSphere ![0, 1, 5] 1 Anyon.Ising.σ
        (EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one) 1) =
      ((√2 / 2 : ℝ) : ℂ) •
        (EuclideanSpace.single (isingConfig Anyon.Ising.one Anyon.Ising.σ Anyon.Ising.σ) 1 +
          EuclideanSpace.single (isingConfig Anyon.Ising.ε Anyon.Ising.σ Anyon.Ising.σ) 1) := by
  ext c'
  rw [eq_isingConfig c']
  generalize ising.dartLabel thetaSphere c' 1 = a'
  generalize ising.dartLabel thetaSphere c' 0 = b'
  generalize ising.dartLabel thetaSphere c' 5 = c''
  simp only [PiLp.smul_apply, PiLp.add_apply, single_isingConfig_apply, smul_eq_mul]
  cases a' <;> cases b' <;> cases c'' <;>
    first
      | (rw [loopOp_thetaSphere_isingConfig_apply_eq_zero _ _ _ _ _ _ _ (by decide)]
         simp)
      | (rw [loopOp_thetaSphere_isingConfig_apply _ _ _ _ _ _ (by decide) (by decide) (by decide)
          (by decide), entry_ising_sigma _ (by decide)]
         simp)

/-- The value of the matrix entry of `B_p^s` from the vacuum configuration to the configuration
with a loop with label `s`: the vertex weights and the F-symbol are `1`. -/
theorem entry_ising_vacuum (s : Anyon.Ising) :
    (((ising.vertexWeight Anyon.Ising.one Anyon.Ising.one Anyon.Ising.one /
        ising.vertexWeight s Anyon.Ising.one s) ^ 2 : ℝ) : ℂ) *
      (star (Anyon.Ising.kitaevF 1 s Anyon.Ising.one Anyon.Ising.one s s Anyon.Ising.one) *
        Anyon.Ising.kitaevF 1 s Anyon.Ising.one Anyon.Ising.one s s Anyon.Ising.one) = 1 := by
  cases s <;> simp [vertexWeight, qdim_ising, Anyon.Ising.kitaevF, Anyon.Ising.fusion]

/-- For the Ising theory on the theta graph, `B_p^s` for the face `1` takes the vacuum
configuration to the configuration with a loop with label `s` around that face, on the edges `1`
and `2`, with the coefficient `1`: the operator adds a loop with label `s`. -/
theorem loopOp_thetaSphere_ising_vacuum (s : Anyon.Ising) :
    ising.loopOp thetaSphere ![0, 1, 5] 1 s
        (EuclideanSpace.single (isingConfig Anyon.Ising.one Anyon.Ising.one Anyon.Ising.one) 1) =
      EuclideanSpace.single (isingConfig s Anyon.Ising.one s) 1 := by
  ext c'
  rw [eq_isingConfig c']
  generalize ising.dartLabel thetaSphere c' 1 = a'
  generalize ising.dartLabel thetaSphere c' 0 = b'
  generalize ising.dartLabel thetaSphere c' 5 = c''
  simp only [single_isingConfig_apply]
  cases s <;> cases a' <;> cases b' <;> cases c'' <;>
    first
      | (rw [loopOp_thetaSphere_isingConfig_apply_eq_zero _ _ _ _ _ _ _ (by decide)]
         simp)
      | (rw [loopOp_thetaSphere_isingConfig_apply _ _ _ _ _ _ (by decide) (by decide) (by decide)
          (by decide), entry_ising_vacuum]
         simp)

/-- For the Ising theory on the theta graph, the plaquette operator of the face `1` takes the
vacuum configuration to the combination of the configurations with a loop around that face, the
loop with label `s` having the coefficient `d_s / D²`: `1 / 4` for the vacuum and the fermion,
`√2 / 4` for the vortex. The plaquette operator adds a vacuum loop. -/
theorem plaquetteOp_thetaSphere_ising_vacuum :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
        (EuclideanSpace.single (isingConfig Anyon.Ising.one Anyon.Ising.one Anyon.Ising.one) 1) =
      (4 : ℂ)⁻¹ •
        (EuclideanSpace.single (isingConfig Anyon.Ising.one Anyon.Ising.one Anyon.Ising.one) 1 +
          EuclideanSpace.single (isingConfig Anyon.Ising.ε Anyon.Ising.one Anyon.Ising.ε) 1 +
          ((√2 : ℝ) : ℂ) •
            EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.σ) 1) := by
  unfold plaquetteOp
  rw [show (Finset.univ : Finset Anyon.Ising) = {Anyon.Ising.one, Anyon.Ising.ε, Anyon.Ising.σ}
    from rfl]
  simp [loopOp_thetaSphere_ising_vacuum, qdim_ising]
  norm_num
  abel

end IsingSphere

section IsingCorners

/-- The Ising theory has no fusion multiplicities. -/
theorem subsingleton_V_ising (a b c : Anyon.Ising) : Subsingleton (ising.V a b c) :=
  ⟨fun x y => by
    cases x
    cases y
    rfl⟩

/-- The configuration `isingConfig a b c` is the configuration of the labelling of the edges
`0`, `1`, `2` by `b`, `a`, `c`. -/
theorem isingConfig_eq_edgeConfig (a b c : Anyon.Ising) :
    isingConfig a b c =
      ising.edgeConfig thetaSphere ![0, 1, 5] thetaSphere_edge_dir ![b, a, c] := by
  refine config_ext ising thetaSphere ![0, 1, 5] thetaSphere_edge_dir (fun e => ?_) fun _ => rfl
  rw [FullRegister.dartLabel_edgeConfig_dir]
  fin_cases e <;> rfl

/-- The configuration `isingConfig a b c` for a fusion channel `c` of `a` and `b`, in the form
with full vertex registers. -/
theorem decode_isingConfig (a b c : Anyon.Ising) (h : Anyon.Ising.fusion a b c) :
    FullRegister.decode ising thetaSphere ![0, 1, 5] ![2, 5] (isingConfig a b c) =
      FullRegister.isingConfig a b c h := by
  rw [isingConfig_eq_edgeConfig]
  exact FullRegister.decode_edgeConfig_of_subsingleton ising
    FullRegister.thetaSphere_isRootChoice subsingleton_V_ising _ (fun _ => rfl)
    fun _ => (FullRegister.isFullAdmissibleAt_thetaSphere ising _ _).2 ⟨rfl, rfl, rfl⟩

/-- For the Ising theory on the theta graph, start from the configuration with two vortices
fusing to the vacuum, and let `B_p^σ` insert a vortex loop in the face `2`, which lies on the
right of the edges `0` and `2`. The edge `0` then carries the vacuum or the fermion, the edge `2`
a vortex, and either matrix entry is `√2 / 2`: at both vertices the loop crosses the corner
between the second leg and the root. -/
theorem loopOp_thetaSphere_ising_two (b' : Anyon.Ising) (hb : b' ≠ Anyon.Ising.σ) :
    (ising.loopOp thetaSphere ![0, 1, 5] 2 Anyon.Ising.σ
      (EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.one) 1)).ofLp
        (isingConfig Anyon.Ising.σ b' Anyon.Ising.σ) = ((√2 / 2 : ℝ) : ℂ) := by
  have h : Anyon.Ising.fusion Anyon.Ising.σ b' Anyon.Ising.σ := by
    revert hb
    cases b' <;> decide
  rw [← FullRegister.isCompression_loopOp ising FullRegister.thetaSphere_isRootChoice 2,
    decode_isingConfig _ _ _ (by decide), decode_isingConfig _ _ _ h]
  exact FullRegister.fullLoopOp_thetaSphere_ising_two b' hb h

/-- For the Ising theory on the theta graph, start from the configuration with a vortex on the
edges `1` and `2` and the vacuum on the edge `0`, and let `B_p^σ` insert a vortex loop in the
face `0`, which lies on the left of the edge `0` and on the right of the edge `1`. The edge `0`
then carries a vortex, the edge `1` the vacuum or the fermion, and either matrix entry is
`√2 / 2`: at both vertices the loop crosses the corner between the two legs, where it turns
around, and the factor `√d_σ` of the turn enters. -/
theorem loopOp_thetaSphere_ising_zero (a' : Anyon.Ising) (ha : a' ≠ Anyon.Ising.σ) :
    (ising.loopOp thetaSphere ![0, 1, 5] 0 Anyon.Ising.σ
      (EuclideanSpace.single (isingConfig Anyon.Ising.σ Anyon.Ising.one Anyon.Ising.σ) 1)).ofLp
        (isingConfig a' Anyon.Ising.σ Anyon.Ising.σ) = ((√2 / 2 : ℝ) : ℂ) := by
  have h : Anyon.Ising.fusion a' Anyon.Ising.σ Anyon.Ising.σ := by
    revert ha
    cases a' <;> decide
  rw [← FullRegister.isCompression_loopOp ising FullRegister.thetaSphere_isRootChoice 0,
    decode_isingConfig _ _ _ (by decide), decode_isingConfig _ _ _ h]
  exact FullRegister.fullLoopOp_thetaSphere_ising_zero a' ha h

end IsingCorners

/-! ### The source's formulas (79) and (80) -/

section SourceFormula

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The F-symbol of a theory without fusion multiplicities as a function of six labels: the
entry of the matrix `F a b c u` between the left tree through `e` and the right tree through
`f`, and zero when one of the four splitting spaces is empty. -/
noncomputable def fSymbol (a b c u e f : M) : ℂ :=
  ∑ ξ : T.V a b e, ∑ η : T.V e c u, ∑ ξ' : T.V a f u, ∑ η' : T.V b c f,
    T.F a b c u ⟨e, ξ, η⟩ ⟨f, ξ', η'⟩

/-- Without fusion multiplicities the six-label F-symbol is the entry of the matrix of the
F-move between the two trees with these labels. -/
theorem fSymbol_eq (hT : ∀ a b c, Subsingleton (T.V a b c)) {a b c u e f : M} (ξ : T.V a b e)
    (η : T.V e c u) (ξ' : T.V a f u) (η' : T.V b c f) :
    fSymbol T a b c u e f = T.F a b c u ⟨e, ξ, η⟩ ⟨f, ξ', η'⟩ := by
  have := hT a b e
  have := hT e c u
  have := hT a f u
  have := hT b c f
  unfold fSymbol
  rw [Fintype.sum_subsingleton _ ξ, Fintype.sum_subsingleton _ η, Fintype.sum_subsingleton _ ξ',
    Fintype.sum_subsingleton _ η']

/-- The six-label F-symbol vanishes when one of the four splittings does not exist. -/
theorem fSymbol_eq_zero {a b c u e f : M}
    (h : IsEmpty (T.V a b e) ∨ IsEmpty (T.V e c u) ∨ IsEmpty (T.V a f u) ∨ IsEmpty (T.V b c f)) :
    fSymbol T a b c u e f = 0 := by
  unfold fSymbol
  rcases h with h | h | h | h
  · exact Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _

omit [Fintype D] [DecidableEq D] in
/-- The weights of the vertex states cancel around a closed path: if `σ` permutes the finite set
`P`, the product over `d` in `P` of the ratios of the weights of the states with labels
`j d`, `m d`, `j (σ d)` and `k d`, `m d`, `k (σ d)` is one. -/
theorem prod_vertexWeight_div (P : Finset D) (σ : Equiv.Perm D) (hσ : ∀ d, d ∈ P ↔ σ d ∈ P)
    (j k m : D → M) :
    ∏ d ∈ P, T.vertexWeight (j d) (m d) (j (σ d)) / T.vertexWeight (k d) (m d) (k (σ d)) = 1 := by
  have hq : ∀ a, 0 < T.qdim a := fun a => lt_of_lt_of_le one_pos (BasicTest.one_le_qdim T a)
  have hpos : ∀ a b c, 0 < T.vertexWeight a b c := fun a b c =>
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos (mul_pos (hq a) (hq b)) (hq c)))
  have h4 : ∀ a b c, T.vertexWeight a b c ^ 4 = T.qdim a * T.qdim b / T.qdim c := by
    intro a b c
    unfold vertexWeight
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_pos (mul_pos (hq a) (hq b)) (hq c)).le]
  refine (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun d _ =>
    div_nonneg (hpos _ _ _).le (hpos _ _ _).le) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [← Finset.prod_pow]
  have hfac : ∀ d ∈ P, (T.vertexWeight (j d) (m d) (j (σ d)) /
      T.vertexWeight (k d) (m d) (k (σ d))) ^ 4 =
        (T.qdim (j d) / T.qdim (k d)) * (T.qdim (j (σ d)) / T.qdim (k (σ d)))⁻¹ := by
    intro d _
    rw [div_pow, h4, h4]
    have := (hq (j d)).ne'
    have := (hq (k d)).ne'
    have := (hq (m d)).ne'
    have := (hq (j (σ d))).ne'
    have := (hq (k (σ d))).ne'
    field_simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_equiv σ (t := P) (g := fun d => T.qdim (j d) / T.qdim (k d)) hσ
      (fun d _ => rfl)]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun d _ =>
    (div_pos (hq _) (hq _)).ne')

/-- A face `p` lies on the left of all its sides, for an orientation `dir` of the edges, and
meets each of its vertices in one corner: every dart `d` of `p` is the direction of its edge,
and two darts of `p` with the same start are equal. -/
abbrev IsLeftFace (p : F) : Prop :=
  (∀ d, Γ.face d = p → dir (Γ.edge d) = d) ∧
    ∀ d d', Γ.face d = p → Γ.face d' = p → Γ.vert d = Γ.vert d' → d = d'

/-- A face `p` is uniform for an orientation `dir` of the edges when it lies on the left of all
its sides, it meets each of its vertices in one corner, and its outer legs point away from it:
the third dart `rot (rot d)` at the start of a dart `d` of `p` is the direction of its edge. -/
abbrev IsUniformFace (p : F) : Prop :=
  IsLeftFace Γ dir p ∧
    ∀ d, Γ.face d = p → dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)

/-- The F-symbol of the source's formula (80) at the corner of a face at the start of its side
`d`, for the loop label `s`, a configuration `c` and its image `c'`: the side `d` has the label
`j_ν` in `c` and `k_ν` in `c'`, the side `flip (rot d)` before it the labels `j_{ν-1}` and
`k_{ν-1}`, and the outer leg `rot (rot d)` the label `m_ν`. -/
noncomputable abbrev cornerSymbol (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℂ :=
  fSymbol T s (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
    (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) (T.dartLabel Γ c' d)
    (T.dartLabel Γ c (Γ.flip (Γ.rot d)))

/-- The weight of the vertex state of a configuration `c` at the corner of a face at the start
of its side `d`, when the outer leg points away: the weight `(d_j d_m / d_{j'})^(1/4)` of the
labels `j` of the side `d`, `m` of the outer leg `rot (rot d)` and `j'` of the side
`flip (rot d)` before `d`. -/
noncomputable abbrev cornerWeight (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℝ :=
  T.vertexWeight (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
    (T.dartLabel Γ c (Γ.flip (Γ.rot d)))

/-- The F-symbol at the corner of a face at the start of its side `d` when the outer leg points
towards the face, so that the side before `d` and the outer leg are fused into `d`: with the
labels `j`, `k` of `d` in `c` and `c'`, the labels `j'`, `k'` of the side `flip (rot d)` before
it, and the label `m` of the outer leg read towards the face, the entry of `F s j' m k` between
the left tree through `k'` and the right tree through `j`. -/
noncomputable abbrev fusionSymbol (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℂ :=
  fSymbol T s (T.dartLabel Γ c (Γ.flip (Γ.rot d)))
    (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dartLabel Γ c' d)
    (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) (T.dartLabel Γ c d)

/-- The weight of the vertex state of a configuration `c` at the corner of a face at the start
of its side `d`, when the outer leg points towards the face: the weight
`(d_{j'} d_m / d_j)^(1/4)` of the labels `j'` of the side `flip (rot d)` before `d`, `m` of the
outer leg read towards the face, and `j` of the side `d`. -/
noncomputable abbrev fusionWeight (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℝ :=
  T.vertexWeight (T.dartLabel Γ c (Γ.flip (Γ.rot d)))
    (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dartLabel Γ c d)

/-- The factor of the corner of a left face at the start of its side `d`, for the loop label
`s`, a configuration `c` and its image `c'`: the ratio of the weights of the two vertex states
times one F-symbol. At a corner whose outer leg points away, a splitting vertex, this is the
conjugate of the F-symbol of (80); at a corner whose outer leg points towards the face, a
fusion vertex, the F-symbol `fusionSymbol`. -/
noncomputable abbrev cornerFactor (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) : ℂ :=
  if dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) then
    ((cornerWeight T Γ c d / cornerWeight T Γ c' d : ℝ) : ℂ) * star (cornerSymbol T Γ s c c' d)
  else ((fusionWeight T Γ c d / fusionWeight T Γ c' d : ℝ) : ℂ) * fusionSymbol T Γ s c c' d

/-- The condition of `loopOp` on a family `Ψ` of fusions of a loop with label `s` in the face
`p`, from a configuration `c` to a configuration `c'`: an edge has a fusion on its left exactly
when `p` lies on its left, a fusion on its right exactly when `p` lies on its right, and the
fusions take its label in `c` to its label in `c'`. -/
abbrev IsLoopFusion (p : F) (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x')) : Prop :=
  ∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
    ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
      T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] in
/-- A corner of a face `p` that lies on the left of all its sides, with the outer leg pointing
away: at the corner of a dart `d` of `p` the previous side `flip (rot d)` of `p` comes in, so
`rot d` is the root of a splitting vertex with first leg `d` and second leg the outer leg
`rot (rot d)`, which is not a side of `p`. -/
theorem corner_of_splitting (hΓ : Γ.IsTrivalent) (p : F) (h : IsLeftFace Γ dir p) (d : D)
    (hd : Γ.face d = p) (hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)) :
    Γ.face (Γ.flip (Γ.rot d)) = p ∧ dir (Γ.edge (Γ.rot d)) = Γ.flip (Γ.rot d) ∧
      Γ.IsRoot dir (Γ.rot d) ∧ dir (Γ.edge (Γ.rot d)) ≠ Γ.rot d ∧
      Γ.firstLeg dir (Γ.rot d) = d ∧ Γ.secondLeg dir (Γ.rot d) = Γ.rot (Γ.rot d) ∧
      Γ.face (Γ.rot (Γ.rot d)) ≠ p := by
  obtain ⟨h1, h3⟩ := h
  have hface : Γ.face (Γ.flip (Γ.rot d)) = p := by
    rw [face_flip_eq, Equiv.symm_apply_apply, hd]
  have hprev : dir (Γ.edge (Γ.rot d)) = Γ.flip (Γ.rot d) := by
    rw [← edge_flip_eq]
    exact h1 _ hface
  have hne : dir (Γ.edge (Γ.rot d)) ≠ Γ.rot d := by
    rw [hprev]
    exact Γ.flip_ne _
  have h3d : Γ.rot (Γ.rot (Γ.rot d)) = d := (hΓ d).1
  refine ⟨hface, hprev, ⟨?_, ?_⟩, hne, ?_, ?_, ?_⟩
  · exact iff_of_false hne (not_not.2 hout)
  · rw [h3d]
    exact iff_of_false hne (not_not.2 (h1 d hd))
  · unfold firstLeg
    rw [if_neg hne, h3d]
  · unfold secondLeg
    rw [if_neg hne]
  · intro hf
    have h := h3 _ _ hf hd (by rw [vert_rot_eq, vert_rot_eq])
    have h' : Γ.rot d = d := by
      conv_lhs => rw [← h]
      exact h3d
    exact (hΓ d).2 h'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] in
/-- A corner of a face `p` that lies on the left of all its sides, with the outer leg pointing
towards the face: at the corner of a dart `d` of `p` the previous side `flip (rot d)` of `p`
and the outer leg come in, so `d` is the root of a fusion vertex with first leg `rot d` and
second leg the outer leg `rot (rot d)`, which is not a side of `p`. -/
theorem corner_of_fusion (hdir : ∀ e, Γ.edge (dir e) = e) (p : F) (h : IsLeftFace Γ dir p)
    (d : D) (hd : Γ.face d = p)
    (hin : dir (Γ.edge (Γ.rot (Γ.rot d))) ≠ Γ.rot (Γ.rot d)) :
    Γ.face (Γ.flip (Γ.rot d)) = p ∧ dir (Γ.edge (Γ.rot d)) = Γ.flip (Γ.rot d) ∧
      Γ.IsRoot dir d ∧ Γ.firstLeg dir d = Γ.rot d ∧ Γ.secondLeg dir d = Γ.rot (Γ.rot d) ∧
      dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.flip (Γ.rot (Γ.rot d)) ∧
      Γ.face (Γ.flip (Γ.rot (Γ.rot d))) ≠ p := by
  obtain ⟨h1, -⟩ := h
  have hface : Γ.face (Γ.flip (Γ.rot d)) = p := by
    rw [face_flip_eq, Equiv.symm_apply_apply, hd]
  have hprev : dir (Γ.edge (Γ.rot d)) = Γ.flip (Γ.rot d) := by
    rw [← edge_flip_eq]
    exact h1 _ hface
  have hne : dir (Γ.edge (Γ.rot d)) ≠ Γ.rot d := by
    rw [hprev]
    exact Γ.flip_ne _
  have hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.flip (Γ.rot (Γ.rot d)) :=
    ((Γ.edge_eq_iff (Γ.rot (Γ.rot d)) (dir (Γ.edge (Γ.rot (Γ.rot d))))).1
      (hdir _).symm).resolve_left hin
  refine ⟨hface, hprev, ⟨iff_of_true (h1 d hd) hne, iff_of_true (h1 d hd) hin⟩, ?_, ?_, hout, ?_⟩
  · unfold firstLeg
    rw [if_pos (h1 d hd)]
  · unfold secondLeg
    rw [if_pos (h1 d hd)]
  · intro hf
    rw [face_flip_eq, Equiv.symm_apply_apply] at hf
    exact hne (h1 _ hf)

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] in
/-- The fusions of a loop into the edges, for a face `p` that lies on the left of all its
sides: the loop is fused into each side of `p` on its left only, by a vector that takes the
label of the side in `c` to its label in `c'`, and into no other edge, where the two
configurations have the same label. -/
theorem fusion_of_left (hdir : ∀ e, Γ.edge (dir e) = e) (p : F) (s : M)
    (h1 : ∀ d, Γ.face d = p → dir (Γ.edge d) = d) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'))
    (hΨ : IsLoopFusion T Γ dir p s c c' Ψ) :
    (∀ e, (Ψ e).2 = none) ∧
      (∀ e, Γ.face (dir e) ≠ p →
        (Ψ e).1 = none ∧ T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e)) ∧
      ∀ d, Γ.face d = p → ∃ ψ : T.V s (T.dartLabel Γ c d) (T.dartLabel Γ c' d),
        (Ψ (Γ.edge d)).1 = some ⟨_, _, ψ⟩ := by
  have hflip : ∀ e, Γ.face (Γ.flip (dir e)) ≠ p := by
    intro e hf
    have h := h1 _ hf
    rw [edge_flip_eq, hdir] at h
    exact Γ.flip_ne (dir e) h.symm
  have hright : ∀ e, (Ψ e).2 = none := fun e =>
    Option.not_isSome_iff_eq_none.1 fun hs => hflip e ((hΨ e).2.1.1 hs)
  refine ⟨hright, fun e he => ?_, fun d hd => ?_⟩
  · have hleft : (Ψ e).1 = none :=
      Option.not_isSome_iff_eq_none.1 fun hs => he ((hΨ e).1.1 hs)
    have h := (hΨ e).2.2
    rw [hleft, hright] at h
    exact ⟨hleft, h⟩
  · have hde : dir (Γ.edge d) = d := h1 d hd
    obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1
      ((hΨ (Γ.edge d)).1.2 (by rw [hde]; exact hd))
    have h := (hΨ (Γ.edge d)).2.2
    rw [hψ, hright, hde] at h
    obtain ⟨g1, g2⟩ : x = T.dartLabel Γ c d ∧ x' = T.dartLabel Γ c' d := h
    subst g1 g2
    exact ⟨ψ, hψ⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq F] in
/-- The factor of a corner of a face `p` that lies on the left of all its sides, at a corner
whose outer leg points away, in a theory without fusion multiplicities: the sum over the states
of the two configurations at the root of the corner is the ratio of the two vertex weights
times the conjugate of one F-symbol. -/
theorem corner_sum_of_splitting (hT : ∀ a b c, Subsingleton (T.V a b c)) (hΓ : Γ.IsTrivalent)
    (hdir : ∀ e, Γ.edge (dir e) = e) (p : F) (s : M) (h : IsLeftFace Γ dir p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'))
    (hΨ : IsLoopFusion T Γ dir p s c c' Ψ)
    (d : D) (hd : Γ.face d = p)
    (h2 : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)) :
    (∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
      if T.IsStateAt Γ dir c' (Γ.rot d) x' ∧ T.IsStateAt Γ dir c (Γ.rot d) x then
        T.vertexMove s Γ dir Ψ (Γ.rot d) x' x
      else 0) =
      ((cornerWeight T Γ c d / cornerWeight T Γ c' d : ℝ) : ℂ) *
        star (cornerSymbol T Γ s c c' d) := by
  unfold cornerSymbol cornerWeight
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  obtain ⟨hface, hprev, -, hne, hfirst, hsecond, hout⟩ :=
    corner_of_splitting Γ dir hΓ p h d hd h2
  obtain ⟨hright, hoff, hon⟩ := fusion_of_left T Γ dir hdir p s h.1 c c' Ψ hΨ
  have h3d : Γ.rot (Γ.rot (Γ.rot d)) = d := (hΓ d).1
  -- the labels of the outer leg agree
  have hm : T.dartLabel Γ c' (Γ.rot (Γ.rot d)) = T.dartLabel Γ c (Γ.rot (Γ.rot d)) := by
    have h := (hoff (Γ.edge (Γ.rot (Γ.rot d))) (by rw [h2]; exact hout)).2
    rw [h2] at h
    exact h.symm
  rw [hm]
  have hl : T.stateLabels Γ dir c (Γ.rot d) = (T.dartLabel Γ c d,
      T.dartLabel Γ c (Γ.rot (Γ.rot d)), T.dartLabel Γ c (Γ.flip (Γ.rot d))) := by
    unfold stateLabels
    rw [if_neg fun h => hne h.2, h3d, dartLabel_flip]
  have hl' : T.stateLabels Γ dir c' (Γ.rot d) = (T.dartLabel Γ c' d,
      T.dartLabel Γ c (Γ.rot (Γ.rot d)), T.dartLabel Γ c' (Γ.flip (Γ.rot d))) := by
    unfold stateLabels
    rw [if_neg fun h => hne h.2, h3d, dartLabel_flip, hm]
  -- the fusions into the three edges of the corner
  obtain ⟨ψd, hψd⟩ := hon d hd
  obtain ⟨ψp, hψp⟩ := hon (Γ.flip (Γ.rot d)) hface
  rw [edge_flip_eq] at hψp
  have hΨout : (Ψ (Γ.edge (Γ.rot (Γ.rot d)))).1 = none :=
    (hoff _ (by rw [h2]; exact hout)).1
  by_cases hx : Nonempty (T.V (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
      (T.dartLabel Γ c (Γ.flip (Γ.rot d)))) ∧
        Nonempty (T.V (T.dartLabel Γ c' d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
          (T.dartLabel Γ c' (Γ.flip (Γ.rot d))))
  · obtain ⟨⟨x₀⟩, ⟨x₀'⟩⟩ := hx
    refine (sum_isStateAt_of_card_le_one T Γ hT' dir c c' (Γ.rot d)
      (T.vertexMove s Γ dir Ψ (Γ.rot d)) (x' := ⟨_, _, _, x₀'⟩) (x := ⟨_, _, _, x₀⟩)
      ((isStateAt_iff_of_card_le_one T Γ hT' dir c' _ _).2 hl'.symm)
      ((isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).2 hl.symm)).trans ?_
    rw [fSymbol_eq T hT ψd x₀' ψp x₀]
    unfold vertexMove
    rw [if_neg hne, hfirst, hsecond, hright, hright, hright, hΨout, hψd, hψp,
      show T.moveR s none none = 1 from rfl, show T.moveMid s none none = 1 from rfl, one_mul,
      one_mul]
    exact moveL_apply T s ψd ψp x₀ x₀'
  · rw [fSymbol_eq_zero T (by
      rcases not_and_or.1 hx with h | h
      · exact Or.inr (Or.inr (Or.inr (not_nonempty_iff.1 h)))
      · exact Or.inr (Or.inl (not_nonempty_iff.1 h))), star_zero, mul_zero]
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ => if_neg fun h => hx ?_
    have g := (isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).1 h.2
    have g' := (isStateAt_iff_of_card_le_one T Γ hT' dir c' _ _).1 h.1
    rw [hl, Prod.mk.injEq, Prod.mk.injEq] at g
    rw [hl', Prod.mk.injEq, Prod.mk.injEq] at g'
    obtain ⟨g1, g2, g3⟩ := g
    obtain ⟨g1', g2', g3'⟩ := g'
    constructor
    · rw [← g1, ← g2, ← g3]
      exact ⟨y.2.2.2⟩
    · rw [← g1', ← g2', ← g3']
      exact ⟨y'.2.2.2⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq F] in
/-- The factor of a corner of a face `p` that lies on the left of all its sides, at a corner
whose outer leg points towards the face, in a theory without fusion multiplicities: the sum
over the states of the two configurations at the root of the corner is the ratio of the two
vertex weights times one F-symbol, not conjugated. -/
theorem corner_sum_of_fusion (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hdir : ∀ e, Γ.edge (dir e) = e) (p : F) (s : M) (h : IsLeftFace Γ dir p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x)
    (Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'))
    (hΨ : IsLoopFusion T Γ dir p s c c' Ψ)
    (d : D) (hd : Γ.face d = p)
    (h2 : dir (Γ.edge (Γ.rot (Γ.rot d))) ≠ Γ.rot (Γ.rot d)) :
    (∑ x' : Σ a b c, T.V a b c, ∑ x : Σ a b c, T.V a b c,
      if T.IsStateAt Γ dir c' d x' ∧ T.IsStateAt Γ dir c d x then
        T.vertexMove s Γ dir Ψ d x' x
      else 0) =
      ((fusionWeight T Γ c d / fusionWeight T Γ c' d : ℝ) : ℂ) *
        fusionSymbol T Γ s c c' d := by
  unfold fusionSymbol fusionWeight
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  obtain ⟨hface, hprev, hroot, hfirst, hsecond, hout, hnot⟩ :=
    corner_of_fusion Γ dir hdir p h d hd h2
  obtain ⟨hright, hoff, hon⟩ := fusion_of_left T Γ dir hdir p s h.1 c c' Ψ hΨ
  have hdd : dir (Γ.edge d) = d := h.1 d hd
  -- the labels of the outer leg agree
  have hm : T.dartLabel Γ c' (Γ.flip (Γ.rot (Γ.rot d))) =
      T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d))) := by
    have h := (hoff (Γ.edge (Γ.rot (Γ.rot d))) (by rw [hout]; exact hnot)).2
    rw [hout] at h
    exact h.symm
  rw [hm]
  have hl : T.stateLabels Γ dir c d = (T.dartLabel Γ c (Γ.flip (Γ.rot d)),
      T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d))), T.dartLabel Γ c d) := by
    unfold stateLabels
    rw [if_pos ⟨hroot, hdd⟩, dartLabel_flip, dartLabel_flip]
  have hl' : T.stateLabels Γ dir c' d = (T.dartLabel Γ c' (Γ.flip (Γ.rot d)),
      T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d))), T.dartLabel Γ c' d) := by
    unfold stateLabels
    rw [if_pos ⟨hroot, hdd⟩, ← hm, dartLabel_flip, dartLabel_flip]
  -- the fusions into the three edges of the corner
  obtain ⟨ψd, hψd⟩ := hon d hd
  obtain ⟨ψp, hψp⟩ := hon (Γ.flip (Γ.rot d)) hface
  rw [edge_flip_eq] at hψp
  have hΨout : (Ψ (Γ.edge (Γ.rot (Γ.rot d)))).1 = none :=
    (hoff _ (by rw [hout]; exact hnot)).1
  by_cases hx : Nonempty (T.V (T.dartLabel Γ c (Γ.flip (Γ.rot d)))
      (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dartLabel Γ c d)) ∧
        Nonempty (T.V (T.dartLabel Γ c' (Γ.flip (Γ.rot d)))
          (T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d)))) (T.dartLabel Γ c' d))
  · obtain ⟨⟨x₀⟩, ⟨x₀'⟩⟩ := hx
    refine (sum_isStateAt_of_card_le_one T Γ hT' dir c c' d
      (T.vertexMove s Γ dir Ψ d) (x' := ⟨_, _, _, x₀'⟩) (x := ⟨_, _, _, x₀⟩)
      ((isStateAt_iff_of_card_le_one T Γ hT' dir c' _ _).2 hl'.symm)
      ((isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).2 hl.symm)).trans ?_
    rw [fSymbol_eq T hT ψp x₀' ψd x₀]
    unfold vertexMove
    rw [if_pos hdd, hfirst, hsecond, hright, hright, hright, hΨout, hψd, hψp,
      show T.moveR s none none = 1 from rfl, show T.moveMid s none none = 1 from rfl, one_mul,
      one_mul, Matrix.map_apply, moveL_apply T s ψp ψd x₀ x₀', star_mul', star_star,
      Complex.star_def, Complex.conj_ofReal]
  · rw [fSymbol_eq_zero T (by
      rcases not_and_or.1 hx with h | h
      · exact Or.inr (Or.inr (Or.inr (not_nonempty_iff.1 h)))
      · exact Or.inr (Or.inl (not_nonempty_iff.1 h))), mul_zero]
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun y _ => if_neg fun h => hx ?_
    have g := (isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).1 h.2
    have g' := (isStateAt_iff_of_card_le_one T Γ hT' dir c' _ _).1 h.1
    rw [hl, Prod.mk.injEq, Prod.mk.injEq] at g
    rw [hl', Prod.mk.injEq, Prod.mk.injEq] at g'
    obtain ⟨g1, g2, g3⟩ := g
    obtain ⟨g1', g2', g3'⟩ := g'
    constructor
    · rw [← g1, ← g2, ← g3]
      exact ⟨y.2.2.2⟩
    · rw [← g1', ← g2', ← g3']
      exact ⟨y'.2.2.2⟩

/-- **The operator `B_p^s` on a left face.** Let `T` be a theory without fusion multiplicities
and `p` a face of a trivalent map with a branching that lies on the left of all its sides and
meets each of its vertices in one corner. Then the matrix entry of `B_p^s` from a configuration
`c` to a configuration `c'` vanishes unless `c'` has the labels of `c` on the edges that are not
sides of `p`, and then it is the product, over the corners of `p`, of the factors
`cornerFactor`: one F-symbol for each corner, times the ratio of the weights of the two vertex
states. -/
theorem loopOp_single_apply_of_left (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) (s : M) (h : IsLeftFace Γ dir p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' =
      if ∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e) then
        ∏ d ∈ Finset.univ.filter fun d => Γ.face d = p, cornerFactor T Γ dir s c c' d
      else 0 := by
  have h1 := h.1
  have h3 := h.2
  have hT' : ∀ a b c, Fintype.card (T.V a b c) ≤ 1 := fun a b c =>
    Fintype.card_le_one_iff_subsingleton.2 (hT a b c)
  have hflip : ∀ e, Γ.face (Γ.flip (dir e)) ≠ p := by
    intro e hf
    have h := h1 _ hf
    rw [edge_flip_eq, hdir.1] at h
    exact Γ.flip_ne (dir e) h.symm
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) c' c = _
  rw [Matrix.of_apply]
  by_cases hag : ∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e)
  swap
  · rw [if_neg hag]
    refine ite_eq_right_iff.2 fun _ => Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hag ?_
    intro e he
    exact ((fusion_of_left T Γ dir hdir.1 p s h1 c c' Ψ hΨ).2.1 e he).2.symm
  rw [if_pos hag]
  by_cases hguard : ∀ d, Γ.face d = p → T.IsAdmissibleAt Γ dir c (Γ.vert d)
  swap
  · rw [if_neg hguard]
    obtain ⟨d, hd, hnad⟩ : ∃ d, Γ.face d = p ∧ ¬ T.IsAdmissibleAt Γ dir c (Γ.vert d) := by
      by_contra hcon
      exact hguard fun d hd => by_contra fun hn => hcon ⟨d, hd, hn⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩) ?_
    unfold cornerFactor cornerSymbol fusionSymbol
    by_cases hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)
    · rw [if_pos hout, fSymbol_eq_zero T (Or.inr (Or.inr (Or.inr ?_))), star_zero, mul_zero]
      refine not_nonempty_iff.1 fun ⟨x⟩ => hnad ?_
      obtain ⟨-, -, hr, hne, -, -, -⟩ := corner_of_splitting Γ dir hΓ p h d hd hout
      rw [← vert_rot_eq Γ d, isAdmissibleAt_vert_iff T Γ dir hΓ hdir c _ hr]
      have hl : T.stateLabels Γ dir c (Γ.rot d) = (T.dartLabel Γ c d,
          T.dartLabel Γ c (Γ.rot (Γ.rot d)), T.dartLabel Γ c (Γ.flip (Γ.rot d))) := by
        unfold stateLabels
        rw [if_neg fun h => hne h.2, (hΓ d).1, dartLabel_flip]
      exact ⟨⟨_, _, _, x⟩, (isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).2 hl.symm⟩
    · rw [if_neg hout, fSymbol_eq_zero T (Or.inr (Or.inr (Or.inr ?_))), mul_zero]
      refine not_nonempty_iff.1 fun ⟨x⟩ => hnad ?_
      obtain ⟨-, -, hr, -, -, -, -⟩ := corner_of_fusion Γ dir hdir.1 p h d hd hout
      rw [isAdmissibleAt_vert_iff T Γ dir hΓ hdir c _ hr]
      have hl : T.stateLabels Γ dir c d = (T.dartLabel Γ c (Γ.flip (Γ.rot d)),
          T.dartLabel Γ c (Γ.flip (Γ.rot (Γ.rot d))), T.dartLabel Γ c d) := by
        unfold stateLabels
        rw [if_pos ⟨hr, h1 d hd⟩, dartLabel_flip, dartLabel_flip]
      exact ⟨⟨_, _, _, x⟩, (isStateAt_iff_of_card_le_one T Γ hT' dir c _ _).2 hl.symm⟩
  rw [if_pos hguard]
  by_cases hne : ∀ d, Γ.face d = p → Nonempty (T.V s (T.dartLabel Γ c d) (T.dartLabel Γ c' d))
  swap
  · obtain ⟨d, hd, hemp⟩ : ∃ d, Γ.face d = p ∧
        ¬ Nonempty (T.V s (T.dartLabel Γ c d) (T.dartLabel Γ c' d)) := by
      by_contra hcon
      exact hne fun d hd => by_contra fun hn => hcon ⟨d, hd, hn⟩
    rw [Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => by
      obtain ⟨ψ, -⟩ := (fusion_of_left T Γ dir hdir.1 p s h1 c c' Ψ hΨ).2.2 d hd
      exact hemp ⟨ψ⟩]
    symm
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩) ?_
    unfold cornerFactor cornerSymbol fusionSymbol
    split_ifs
    · rw [fSymbol_eq_zero T (Or.inl (not_nonempty_iff.1 hemp)), star_zero, mul_zero]
    · rw [fSymbol_eq_zero T (Or.inr (Or.inr (Or.inl (not_nonempty_iff.1 hemp)))), mul_zero]
  -- the one way of fusing the loop into the sides of the face
  let Ψ₀ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x') := fun e =>
    if h : Γ.face (dir e) = p then (some ⟨_, _, (hne (dir e) h).some⟩, none) else (none, none)
  have hΨ₀ : ∀ e, ((Ψ₀ e).1.isSome ↔ Γ.face (dir e) = p) ∧
      ((Ψ₀ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
        T.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e)) := by
    intro e
    by_cases h : Γ.face (dir e) = p
    · have he : Ψ₀ e = (some ⟨_, _, (hne (dir e) h).some⟩, none) := dif_pos h
      rw [he]
      exact ⟨iff_of_true rfl h, iff_of_false Bool.false_ne_true (hflip e), rfl, rfl⟩
    · have he : Ψ₀ e = (none, none) := dif_neg h
      rw [he]
      exact ⟨iff_of_false Bool.false_ne_true h, iff_of_false Bool.false_ne_true (hflip e),
        (hag e h).symm⟩
  have huniq : ∀ Ψ : E → Option (Σ x x', T.V s x x') × Option (Σ x x', T.V x (T.dual s) x'),
      (∀ e, ((Ψ e).1.isSome ↔ Γ.face (dir e) = p) ∧
        ((Ψ e).2.isSome ↔ Γ.face (Γ.flip (dir e)) = p) ∧
          T.FusesTo s (Ψ e).1 (Ψ e).2 (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))) →
      Ψ = Ψ₀ := by
    intro Ψ hΨ
    obtain ⟨hr, hoff, hon⟩ := fusion_of_left T Γ dir hdir.1 p s h1 c c' Ψ hΨ
    obtain ⟨hr₀, hoff₀, hon₀⟩ := fusion_of_left T Γ dir hdir.1 p s h1 c c' Ψ₀ hΨ₀
    funext e
    refine Prod.ext ?_ ((hr e).trans (hr₀ e).symm)
    by_cases h : Γ.face (dir e) = p
    · obtain ⟨ψ, hψ⟩ := hon (dir e) h
      obtain ⟨ψ₀, hψ₀⟩ := hon₀ (dir e) h
      rw [hdir.1] at hψ hψ₀
      have := hT s (T.dartLabel Γ c (dir e)) (T.dartLabel Γ c' (dir e))
      rw [hψ, hψ₀, Subsingleton.elim ψ ψ₀]
    · exact ((hoff e h).1).trans ((hoff₀ e h).1).symm
  rw [Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
    (fun Ψ _ hΨne => if_neg fun hΨ => hΨne (huniq Ψ hΨ)), if_pos hΨ₀]
  -- the roots at the vertices of the face: `rot d` at a splitting corner, `d` at a fusion corner
  let ρ : D → D := fun d =>
    if dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) then Γ.rot d else d
  have hρ : ∀ d, Γ.face d = p → Γ.IsRoot dir (ρ d) ∧ Γ.vert (ρ d) = Γ.vert d := by
    intro d hd
    by_cases hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)
    · have he : ρ d = Γ.rot d := if_pos hout
      rw [he]
      exact ⟨(corner_of_splitting Γ dir hΓ p h d hd hout).2.2.1, vert_rot_eq Γ d⟩
    · have he : ρ d = d := if_neg hout
      rw [he]
      exact ⟨(corner_of_fusion Γ dir hdir.1 p h d hd hout).2.2.1, rfl⟩
  refine (Finset.prod_subset (s₁ := (Finset.univ.filter fun d => Γ.face d = p).image ρ)
    ?_ ?_).symm.trans ?_
  · intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hρ d (Finset.mem_filter.1 hd).2).1⟩
  · intro r hr hnot
    have hrr : Γ.IsRoot dir r := (Finset.mem_filter.1 hr).2
    have hno : ¬ ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r := by
      rintro ⟨d, hd, hv⟩
      refine hnot (Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩, ?_⟩)
      exact (existsUnique_isRoot Γ dir hΓ hdir (Γ.vert r)).unique
        ⟨(hρ d hd).2.trans hv, (hρ d hd).1⟩ ⟨rfl, hrr⟩
    rw [if_neg hno, if_pos ((subsingleton_siteBasis_vertex T Γ hT' _).elim _ _)]
  rw [Finset.prod_image fun x hx y hy hxy => h3 x y (Finset.mem_filter.1 hx).2
    (Finset.mem_filter.1 hy).2 (by
      rw [← (hρ x (Finset.mem_filter.1 hx).2).2, ← (hρ y (Finset.mem_filter.1 hy).2).2, hxy])]
  refine Finset.prod_congr rfl fun d hd => ?_
  have hd' : Γ.face d = p := (Finset.mem_filter.1 hd).2
  rw [if_pos ⟨d, hd', (hρ d hd').2.symm⟩]
  unfold cornerFactor
  by_cases hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)
  · have he : ρ d = Γ.rot d := if_pos hout
    rw [he, if_pos hout]
    exact corner_sum_of_splitting T Γ dir hT hΓ hdir.1 p s h c c' Ψ₀ hΨ₀ d hd' hout
  · have he : ρ d = d := if_neg hout
    rw [he, if_neg hout]
    exact corner_sum_of_fusion T Γ dir hT hdir.1 p s h c c' Ψ₀ hΨ₀ d hd' hout

/-- **The source's formula (80).** Let `T` be a theory without fusion multiplicities and `p` a
face of a trivalent map with a branching that lies on the left of all its sides, whose outer
legs point away from it, and that meets each of its vertices in one corner. Then the matrix
entry of `B_p^s` from a configuration `c` to a configuration `c'` vanishes unless `c'` has the
labels of `c` on the edges that are not sides of `p`, and then it is the product, over the
corners of `p`, of one F-symbol with six labels, conjugated: for the corner at the start of the
side `d`, with the side `flip (rot d)` before it and the outer leg `rot (rot d)`, the F-symbol
of the loop label `s`, the labels `j_ν`, `j_{ν-1}` of the two sides in `c`, their labels `k_ν`,
`k_{ν-1}` in `c'`, and the label `m_ν` of the outer leg. The weights of the vertex states
cancel around the face, and the product vanishes by itself when `c` or `c'` breaks a fusion
rule at a vertex of `p`. -/
theorem loopOp_single_apply_of_uniform (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) (s : M)
    (h : IsUniformFace Γ dir p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.loopOp Γ dir p s (EuclideanSpace.single c 1)).ofLp c' =
      if ∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e) then
        ∏ d ∈ Finset.univ.filter fun d => Γ.face d = p,
          star (cornerSymbol T Γ s c c' d)
      else 0 := by
  obtain ⟨hl, h2⟩ := h
  rw [loopOp_single_apply_of_left T Γ dir hT hΓ hdir p s hl c c']
  by_cases hag : ∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e)
  swap
  · rw [if_neg hag, if_neg hag]
  rw [if_pos hag, if_pos hag]
  have hfac : ∀ d ∈ Finset.univ.filter fun d => Γ.face d = p,
      cornerFactor T Γ dir s c c' d =
        ((T.vertexWeight (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
            (T.dartLabel Γ c (Γ.flip (Γ.rot d))) /
          T.vertexWeight (T.dartLabel Γ c' d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
            (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) : ℝ) : ℂ) *
          star (cornerSymbol T Γ s c c' d) := by
    intro d hd
    have hd' : Γ.face d = p := (Finset.mem_filter.1 hd).2
    have h := hag (Γ.edge (Γ.rot (Γ.rot d))) (by
      rw [h2 d hd']
      exact (corner_of_splitting Γ dir hΓ p hl d hd' (h2 d hd')).2.2.2.2.2.2)
    rw [h2 d hd'] at h
    unfold cornerFactor cornerWeight
    rw [if_pos (h2 d hd'), h]
  have hw : ∏ d ∈ Finset.univ.filter fun d => Γ.face d = p,
      T.vertexWeight (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
          (T.dartLabel Γ c (Γ.flip (Γ.rot d))) /
        T.vertexWeight (T.dartLabel Γ c' d) (T.dartLabel Γ c (Γ.rot (Γ.rot d)))
          (T.dartLabel Γ c' (Γ.flip (Γ.rot d))) = 1 :=
    prod_vertexWeight_div T _ (Γ.rot.trans Γ.flip)
      (fun d => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
        rw [face_flip_eq, Equiv.symm_apply_apply])
      (fun d => T.dartLabel Γ c d) (fun d => T.dartLabel Γ c' d)
      (fun d => T.dartLabel Γ c (Γ.rot (Γ.rot d)))
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.ofReal_prod, hw,
    Complex.ofReal_one, one_mul]

/-- **The source's formula (80) for `B_p`.** For a theory without fusion multiplicities and a
face `p` of a trivalent map with a branching that lies on the left of all its sides, whose
outer legs point away from it, and that meets each of its vertices in one corner, the matrix
entry of the plaquette operator from `c` to `c'` vanishes unless `c'` has the labels of `c` on
the edges that are not sides of `p`, and then it is `D⁻² ∑_s d_s` times the product over the
corners of `p` of the conjugated F-symbols of `loopOp_single_apply_of_uniform`. -/
theorem plaquetteOp_single_apply_of_uniform (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) (p : F)
    (h : IsUniformFace Γ b.1 p)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (T.plaquetteOp Γ b p (EuclideanSpace.single c 1)).ofLp c' =
      if ∀ e, Γ.face (b.1 e) ≠ p → T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e) then
        ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ * ∑ s, (T.qdim s : ℂ) *
          ∏ d ∈ Finset.univ.filter fun d => Γ.face d = p,
            star (cornerSymbol T Γ s c c' d)
      else 0 := by
  unfold plaquetteOp
  simp only [_root_.smul_apply, _root_.sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    loopOp_single_apply_of_uniform T Γ b.1 hT hΓ b.2 p _ h c c']
  split_ifs
  · rfl
  · rw [Finset.sum_eq_zero fun s _ => mul_zero (T.qdim s : ℂ), mul_zero]

/-- **The source's formula (80) on the source's Hilbert space.** Without fusion multiplicities
the Hilbert space is the tensor product of the spaces `ℂ^M` of the edges, with the labellings
of the edges as a basis (`edgeEquiv`). For a face `p` that lies on the left of all its sides,
whose outer legs point away from it, and that meets each of its vertices in one corner, the
operator `B_p^s` takes the labelling `l` to a combination of the labellings `l'` that agree
with `l` away from the sides of `p`, each with a product over the corners of `p` as
coefficient, as in the source's `∏_ν F^{m_ν j_ν j_{ν-1}}_{s k_{ν-1} k_ν}`. The factor of a
corner is one F-symbol with six labels: the loop label `s`, the labels `j_ν`, `j_{ν-1}` in `l`
of the side that leaves the corner and of the side that enters it, the labels `k_ν`, `k_{ν-1}`
of these sides in `l'`, and the label `m_ν` of the outer leg. In the coordinates of a fusion
theory it is the conjugate of the entry of the unitary matrix `F s j_ν m_ν k_{ν-1}` between the
left tree through `k_ν` and the right tree through `j_{ν-1}`. -/
theorem loopOp_edgeEquiv_apply_of_uniform (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (p : F) (s : M)
    (h : IsUniformFace Γ dir p)
    (l l' : E → M) :
    ((edgeEquiv T Γ dir hdir.1 hT).symm (T.loopOp Γ dir p s
      (edgeEquiv T Γ dir hdir.1 hT (EuclideanSpace.single l 1)))).ofLp l' =
      if ∀ e, Γ.face (dir e) ≠ p → l' e = l e then
        ∏ d ∈ Finset.univ.filter fun d => Γ.face d = p,
          star (fSymbol T s (l (Γ.edge d)) (l (Γ.edge (Γ.rot (Γ.rot d))))
            (l' (Γ.edge (Γ.rot d))) (l' (Γ.edge d)) (l (Γ.edge (Γ.rot d))))
      else 0 := by
  rw [← edgeEquiv_apply T Γ dir hdir.1 hT _ l', LinearIsometryEquiv.apply_symm_apply,
    edgeEquiv_single, loopOp_single_apply_of_uniform T Γ dir hT hΓ hdir p s h]
  obtain ⟨⟨h1, h3⟩, h2⟩ := h
  unfold cornerSymbol
  simp only [FullRegister.dartLabel_edgeConfig_dir]
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun d hd => ?_) rfl
  have hd' : Γ.face d = p := (Finset.mem_filter.1 hd).2
  have e1 := FullRegister.dartLabel_edgeConfig_dir T (V := V) Γ dir hdir.1 l (Γ.edge d)
  have e1' := FullRegister.dartLabel_edgeConfig_dir T (V := V) Γ dir hdir.1 l' (Γ.edge d)
  have e2 := FullRegister.dartLabel_edgeConfig_dir T (V := V) Γ dir hdir.1 l
    (Γ.edge (Γ.rot (Γ.rot d)))
  have e3 := FullRegister.dartLabel_edgeConfig_dir T (V := V) Γ dir hdir.1 l (Γ.edge (Γ.rot d))
  have e3' := FullRegister.dartLabel_edgeConfig_dir T (V := V) Γ dir hdir.1 l'
    (Γ.edge (Γ.rot d))
  rw [h1 d hd'] at e1 e1'
  rw [h2 d hd'] at e2
  rw [(corner_of_splitting Γ dir hΓ p ⟨h1, h3⟩ d hd' (h2 d hd')).2.1] at e3 e3'
  rw [e1, e1', e2, e3, e3']

omit [DecidableEq F] in
/-- **The source's formula (79) on the source's Hilbert space.** Without fusion multiplicities,
on a trivalent map with a branching, the vertex projection `Q_v` multiplies a labelling `l` of
the edges by `δ_{ijk}`, which is `1` when the labels of the three edges at `v` may fuse and `0`
otherwise: `Q_v = ∑ δ_{ijk} |ijk⟩⟨ijk|`. Here `δ_{ijk}` is the number, one or zero, of the
basis vectors of the space of splittings of the label of the edge of the root of `v` into the
labels of the two legs. -/
theorem vertexProj_edgeEquiv_single (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) (r : D)
    (hr : Γ.IsRoot b.1 r) (l : E → M) :
    T.vertexProj Γ b (Γ.vert r) (edgeEquiv T Γ b.1 b.2.1 hT (EuclideanSpace.single l 1)) =
      (Fintype.card (T.V (l (Γ.edge (Γ.firstLeg b.1 r))) (l (Γ.edge (Γ.secondLeg b.1 r)))
        (l (Γ.edge r))) : ℂ) • edgeEquiv T Γ b.1 b.2.1 hT (EuclideanSpace.single l 1) := by
  rw [edgeEquiv_single, vertexProj_single]
  have hiff := isAdmissibleAt_vert_iff_of_subsingleton T Γ b.1 hT hΓ b.2
    (T.edgeConfig Γ b.1 b.2.1 l) r hr
  simp only [FullRegister.dartLabel_edgeConfig_dir] at hiff
  by_cases h : Nonempty (T.V (l (Γ.edge (Γ.firstLeg b.1 r))) (l (Γ.edge (Γ.secondLeg b.1 r)))
      (l (Γ.edge r)))
  · have := hT (l (Γ.edge (Γ.firstLeg b.1 r))) (l (Γ.edge (Γ.secondLeg b.1 r))) (l (Γ.edge r))
    obtain ⟨x⟩ := h
    rw [if_pos (hiff.2 ⟨x⟩), Fintype.card_eq_one_iff.2 ⟨x, fun y => Subsingleton.elim y x⟩,
      Nat.cast_one, one_smul]
  · rw [if_neg fun ha => h (hiff.1 ha), Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 h),
      Nat.cast_zero, zero_smul]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] in
/-- In a theory without fusion multiplicities whose labels are their own duals and whose
F-symbols have the tetrahedral symmetry `hsym`, which exchanges the two sides of a corner, the
factor of a corner of a left face does not depend on the direction of the outer leg: at a fusion
vertex too it is the ratio of the weights times the conjugated F-symbol of (80). -/
theorem cornerFactor_eq_of_symmetric (hdual : ∀ a, T.dual a = a)
    (hsym : ∀ s j m j' k k', ((T.vertexWeight j m j' / T.vertexWeight k m k' : ℝ) : ℂ) *
        star (fSymbol T s j m k' k j') =
      ((T.vertexWeight j' m j / T.vertexWeight k' m k : ℝ) : ℂ) * fSymbol T s j' m k k' j)
    (s : M) (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D)
    (hm : T.dartLabel Γ c' (Γ.rot (Γ.rot d)) = T.dartLabel Γ c (Γ.rot (Γ.rot d))) :
    cornerFactor T Γ dir s c c' d =
      ((cornerWeight T Γ c d / cornerWeight T Γ c' d : ℝ) : ℂ) *
        star (cornerSymbol T Γ s c c' d) := by
  unfold cornerFactor
  split_ifs with hout
  · rfl
  · unfold fusionWeight fusionSymbol cornerWeight cornerSymbol
    rw [dartLabel_flip T Γ c (Γ.rot (Γ.rot d)), dartLabel_flip T Γ c' (Γ.rot (Γ.rot d)), hdual,
      hdual, hm]
    exact (hsym _ _ _ _ _ _).symm

/-- **The choice of the branching at a left face.** In a theory without fusion multiplicities
whose labels are their own duals and whose F-symbols have the tetrahedral symmetry `hsym`, the
operator `B_p^s` of a face `p` of a trivalent map is the same for any two branchings for which
`p` lies on the left of all its sides and meets each of its vertices in one corner: the
directions of the other edges, which decide where the vertices of `p` split and where they
fuse, do not matter. -/
theorem loopOp_eq_of_left (hT : ∀ a b c, Subsingleton (T.V a b c)) (hdual : ∀ a, T.dual a = a)
    (hsym : ∀ s j m j' k k', ((T.vertexWeight j m j' / T.vertexWeight k m k' : ℝ) : ℂ) *
        star (fSymbol T s j m k' k j') =
      ((T.vertexWeight j' m j / T.vertexWeight k' m k : ℝ) : ℂ) * fSymbol T s j' m k k' j)
    (hΓ : Γ.IsTrivalent) {dir dir' : E → D} (hdir : Γ.IsBranching dir)
    (hdir' : Γ.IsBranching dir') (p : F) (h : IsLeftFace Γ dir p) (h' : IsLeftFace Γ dir' p)
    (s : M) : T.loopOp Γ dir p s = T.loopOp Γ dir' p s := by
  -- the two orientations have the same edges away from the face
  have key : ∀ {dir dir' : E → D}, Γ.IsBranching dir → Γ.IsBranching dir' →
      IsLeftFace Γ dir' p → ∀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x,
      (∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e)) →
      ∀ e, Γ.face (dir' e) ≠ p → T.dartLabel Γ c' (dir' e) = T.dartLabel Γ c (dir' e) := by
    intro dir dir' hdir hdir' h' c c' H e he
    have hne : Γ.face (dir e) ≠ p := by
      intro hf
      have h := h'.1 _ hf
      rw [hdir.1] at h
      rw [h] at he
      exact he hf
    have H' := H e hne
    rcases (Γ.edge_eq_iff (dir e) (dir' e)).1 ((hdir.1 e).trans (hdir'.1 e).symm) with heq | heq
    · rw [heq]
      exact H'
    · rw [heq, dartLabel_flip, dartLabel_flip, H']
  refine clm_ext_single fun c => ?_
  ext c'
  rw [loopOp_single_apply_of_left T Γ dir hT hΓ hdir p s h c c',
    loopOp_single_apply_of_left T Γ dir' hT hΓ hdir' p s h' c c']
  by_cases hag : ∀ e, Γ.face (dir e) ≠ p → T.dartLabel Γ c' (dir e) = T.dartLabel Γ c (dir e)
  swap
  · rw [if_neg hag, if_neg fun H => hag (key hdir' hdir h c c' H)]
  rw [if_pos hag, if_pos (key hdir hdir' h' c c' hag)]
  refine Finset.prod_congr rfl fun d hd => ?_
  have hd' : Γ.face d = p := (Finset.mem_filter.1 hd).2
  have hm : T.dartLabel Γ c' (Γ.rot (Γ.rot d)) = T.dartLabel Γ c (Γ.rot (Γ.rot d)) := by
    by_cases hout : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)
    · have hd2 := hag (Γ.edge (Γ.rot (Γ.rot d))) (by
        rw [hout]
        exact (corner_of_splitting Γ dir hΓ p h d hd' hout).2.2.2.2.2.2)
      rw [hout] at hd2
      exact hd2
    · obtain ⟨-, -, -, -, -, ho, hnot⟩ := corner_of_fusion Γ dir hdir.1 p h d hd' hout
      have hd2 := hag (Γ.edge (Γ.rot (Γ.rot d))) (by
        rw [ho]
        exact hnot)
      rw [ho, dartLabel_flip, dartLabel_flip, hdual, hdual] at hd2
      exact hd2
  rw [cornerFactor_eq_of_symmetric T Γ dir hdual hsym s c c' d hm,
    cornerFactor_eq_of_symmetric T Γ dir' hdual hsym s c c' d hm]

/-- The choice of the branching at a left face, for the plaquette operator: under the
hypotheses of `loopOp_eq_of_left` the operators `B_p` of two branchings for which the face `p`
lies on the left of all its sides are equal. -/
theorem plaquetteOp_eq_of_left (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hdual : ∀ a, T.dual a = a)
    (hsym : ∀ s j m j' k k', ((T.vertexWeight j m j' / T.vertexWeight k m k' : ℝ) : ℂ) *
        star (fSymbol T s j m k' k j') =
      ((T.vertexWeight j' m j / T.vertexWeight k' m k : ℝ) : ℂ) * fSymbol T s j' m k k' j)
    (hΓ : Γ.IsTrivalent) (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F)
    (h : IsLeftFace Γ b.1 p) (h' : IsLeftFace Γ b'.1 p) :
    T.plaquetteOp Γ b p = T.plaquetteOp Γ b' p := by
  unfold plaquetteOp
  simp only [loopOp_eq_of_left T Γ hT hdual hsym hΓ b.2 b'.2 p h h']

end SourceFormula

section Prism

/-- The six-label F-symbols of the Ising theory are Kitaev's F-symbols of the Ising anyons. -/
theorem fSymbol_ising (a b c u e f : Anyon.Ising) :
    fSymbol ising a b c u e f = Anyon.Ising.kitaevF 1 a b c u e f := by
  by_cases h : Anyon.Ising.fusion a b e ∧ Anyon.Ising.fusion e c u ∧ Anyon.Ising.fusion b c f ∧
      Anyon.Ising.fusion a f u
  · rw [fSymbol_eq ising subsingleton_V_ising (PLift.up h.1) (PLift.up h.2.1) (PLift.up h.2.2.2)
      (PLift.up h.2.2.1)]
    rfl
  · have hemp : IsEmpty (ising.V a b e) ∨ IsEmpty (ising.V e c u) ∨ IsEmpty (ising.V a f u) ∨
        IsEmpty (ising.V b c f) := by
      by_contra hcon
      simp only [not_or, not_isEmpty_iff] at hcon
      obtain ⟨⟨x1⟩, ⟨x2⟩, ⟨x3⟩, ⟨x4⟩⟩ := hcon
      exact h ⟨x1.down, x2.down, x4.down, x3.down⟩
    rw [fSymbol_eq_zero ising hemp]
    exact (if_neg h).symm

/-- The triangular prism on the sphere: six vertices, nine edges, two triangles and three
squares. The vertices `0, 1, 2` are the corners of the inner triangle (the face `1`, with the
darts `1, 4, 7`), the vertices `3, 4, 5` the corners of the outer one. The dart `3 i` leaves
the corner `i` of the inner triangle along the spoke to the outer triangle, the dart `3 i + 1`
runs along the inner triangle to the next corner and the dart `3 i + 2` to the previous one. -/
def prism : CombinatorialMapB (Fin 18) (Fin 6) (Fin 9) (Fin 5) :=
  ofTables
    ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15],
      ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16], by decide, by decide⟩
    ⟨![10, 5, 7, 13, 8, 1, 16, 2, 4, 14, 0, 15, 17, 3, 9, 11, 6, 12],
      ![10, 5, 7, 13, 8, 1, 16, 2, 4, 14, 0, 15, 17, 3, 9, 11, 6, 12], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5]
    ![0, 1, 2, 3, 4, 1, 5, 2, 4, 6, 0, 7, 8, 3, 6, 7, 5, 8]
    ![0, 1, 2, 3, 1, 0, 2, 1, 3, 0, 2, 4, 3, 0, 4, 2, 3, 4] 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The prism is trivalent. -/
theorem prism_isTrivalent : prism.IsTrivalent := by
  unfold IsTrivalent
  decide

/-- The orientation of the prism in which the inner triangle is directed counterclockwise, the
spokes point outwards and the outer triangle is directed counterclockwise. -/
abbrev prismDir : Fin 9 → Fin 18 :=
  ![0, 1, 7, 3, 4, 6, 9, 15, 12]

/-- The orientation `prismDir` of the prism is a branching: the corners of the inner triangle
are splitting vertices, those of the outer one fusion vertices. -/
theorem prism_isBranching : prism.IsBranching prismDir := by
  unfold IsBranching
  decide

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The source's formula (80) for the inner triangle of the prism, in a theory without fusion
multiplicities. The sides of the triangle are the edges `1`, `4`, `2`, in this order, and the
spokes at their starting points are the edges `0`, `3`, `5`. The operator `B_p^s` takes a
labelling `l` of the nine edges to the sum of the labellings `l'` that agree with `l` on the
spokes and on the outer triangle, with the product of three F-symbols as coefficient, one for
each corner. -/
theorem loopOp_prism_edgeEquiv_apply (hT : ∀ a b c, Subsingleton (T.V a b c)) (s : M)
    (l l' : Fin 9 → M) (hl : ∀ e, e ≠ 1 → e ≠ 2 → e ≠ 4 → l' e = l e) :
    ((edgeEquiv T prism prismDir prism_isBranching.1 hT).symm
      (T.loopOp prism prismDir 1 s
        (edgeEquiv T prism prismDir prism_isBranching.1 hT
          (EuclideanSpace.single l 1)))).ofLp l' =
      star (fSymbol T s (l 1) (l 0) (l' 2) (l' 1) (l 2)) *
        star (fSymbol T s (l 4) (l 3) (l' 1) (l' 4) (l 1)) *
        star (fSymbol T s (l 2) (l 5) (l' 4) (l' 2) (l 4)) := by
  rw [loopOp_edgeEquiv_apply_of_uniform T prism _ hT prism_isTrivalent prism_isBranching 1 s
    ⟨⟨by decide, by decide⟩, by decide⟩, if_pos fun e he => hl e
      (by rintro rfl; exact he (by decide)) (by rintro rfl; exact he (by decide))
      (by rintro rfl; exact he (by decide)),
    show (Finset.univ.filter fun d => prism.face d = 1) = {1, 4, 7} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]
  rfl

/-- For the Ising theory on the prism, start from a vortex line that runs along two sides of
the inner triangle and leaves it through two spokes, and let `B_p^σ` insert a vortex loop in the
triangle. The two sides then carry the vacuum or the fermion and the third side a vortex, each
with the coefficient `1 / √2`: the F-symbol `F^{σσσ}_σ` at the first corner, the other two
corners having the F-symbol `1`. -/
theorem loopOp_prism_ising (k : Anyon.Ising) (hk : k ≠ Anyon.Ising.σ) :
    ((edgeEquiv ising prism prismDir prism_isBranching.1
        subsingleton_V_ising).symm
      (ising.loopOp prism prismDir 1 Anyon.Ising.σ
        (edgeEquiv ising prism prismDir prism_isBranching.1
          subsingleton_V_ising
          (EuclideanSpace.single ![Anyon.Ising.σ, Anyon.Ising.σ, Anyon.Ising.one,
            Anyon.Ising.one, Anyon.Ising.σ, Anyon.Ising.σ, Anyon.Ising.one, Anyon.Ising.σ,
            Anyon.Ising.one] 1)))).ofLp
      ![Anyon.Ising.σ, k, Anyon.Ising.σ, Anyon.Ising.one, k, Anyon.Ising.σ, Anyon.Ising.one,
        Anyon.Ising.σ, Anyon.Ising.one] = ((1 / √2 : ℝ) : ℂ) := by
  rw [loopOp_prism_edgeEquiv_apply ising subsingleton_V_ising _ _ _ fun e h1 h2 h4 => by
    fin_cases e <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h4]
  simp only [fSymbol_ising]
  revert hk
  cases k <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]

/-- The F-symbols of the Ising theory have the tetrahedral symmetry that exchanges the two
sides of a corner: with the weights `(d_a d_b / d_c)^(1/4)` of the vertex states, the factor of
a splitting corner is the factor of the fusion corner with the same labels. -/
theorem cornerSymmetry_ising (s j m j' k k' : Anyon.Ising) :
    ((ising.vertexWeight j m j' / ising.vertexWeight k m k' : ℝ) : ℂ) *
        star (fSymbol ising s j m k' k j') =
      ((ising.vertexWeight j' m j / ising.vertexWeight k' m k : ℝ) : ℂ) *
        fSymbol ising s j' m k k' j := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hu : (√(√2) : ℝ) * √(√2) = √2 := Real.mul_self_sqrt h2.le
  have keyR : (√(√2) : ℝ)⁻¹ = √(√2) * (√2)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by rw [mul_right_comm, hu, mul_inv_cancel₀ h2.ne'])).symm
  have key : ((√(√2) : ℝ) : ℂ)⁻¹ = ((√(√2) : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, keyR]
  rw [fSymbol_ising, fSymbol_ising]
  cases s <;> cases j <;> cases k <;>
    try (simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]; done)
  all_goals cases j' <;> cases k' <;>
    try (simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]; done)
  all_goals cases m <;>
    try (simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion, vertexWeight, qdim_ising]; done)
  all_goals simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion, vertexWeight, qdim_ising]
  all_goals first | exact key | exact key.symm

/-- **The choice of the branching, Ising theory.** On every trivalent map the operator `B_p^s`
of the Ising theory is the same for any two branchings for which the face `p` lies on the left
of all its sides and meets each of its vertices in one corner. -/
theorem loopOp_ising_eq_of_left {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]
    (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent) {dir dir' : E → D}
    (hdir : Γ.IsBranching dir) (hdir' : Γ.IsBranching dir') (p : F) (h : IsLeftFace Γ dir p)
    (h' : IsLeftFace Γ dir' p) (s : Anyon.Ising) :
    ising.loopOp Γ dir p s = ising.loopOp Γ dir' p s :=
  loopOp_eq_of_left ising Γ subsingleton_V_ising (fun _ => rfl) cornerSymmetry_ising hΓ hdir
    hdir' p h h' s

/-- The choice of the branching, Ising theory: on every trivalent map the plaquette operators
of two branchings for which the face `p` lies on the left of all its sides and meets each of its
vertices in one corner are equal. -/
theorem plaquetteOp_ising_eq_of_left {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F]
    (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F) (h : IsLeftFace Γ b.1 p)
    (h' : IsLeftFace Γ b'.1 p) : ising.plaquetteOp Γ b p = ising.plaquetteOp Γ b' p :=
  plaquetteOp_eq_of_left ising Γ subsingleton_V_ising (fun _ => rfl) cornerSymmetry_ising hΓ b
    b' p h h'

/-- The orientation of the theta graph in which the edge `1` leaves the vertex `0` and the
edges `0` and `2` enter it is a branching. -/
theorem thetaSphere_isBranching' : thetaSphere.IsBranching ![3, 1, 5] := by
  unfold IsBranching
  decide

/-- On the theta graph the plaquette operator of the Ising theory at the face `1` is the same
for the branching in which the third edge leaves the vertex `0` and for the one in which it
enters it: in the first the vertex `0` splits and the vertex `1` fuses, in the second the
vertex `0` fuses and the vertex `1` splits. -/
theorem plaquetteOp_thetaSphere_ising_eq :
    ising.plaquetteOp thetaSphere ⟨![3, 1, 5], thetaSphere_isBranching'⟩ 1 =
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 :=
  plaquetteOp_ising_eq_of_left thetaSphere (by decide) _ _ 1 ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩

/-- The orientation of the prism in which the inner and the outer triangle are directed
counterclockwise and the spokes point inwards is a branching: the corners of the inner triangle
are fusion vertices, those of the outer one splitting vertices. -/
theorem prism_isBranching' : prism.IsBranching ![10, 1, 7, 13, 4, 16, 9, 15, 12] := by
  unfold IsBranching
  decide

/-- On the prism the plaquette operator of the Ising theory at the inner triangle is the same
whether the spokes point outwards, so that its three corners split, or inwards, so that they
fuse. -/
theorem plaquetteOp_prism_ising_eq :
    ising.plaquetteOp prism ⟨![10, 1, 7, 13, 4, 16, 9, 15, 12], prism_isBranching'⟩ 1 =
      ising.plaquetteOp prism ⟨prismDir, prism_isBranching⟩ 1 :=
  plaquetteOp_ising_eq_of_left prism prism_isTrivalent _ _ 1 ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩

end Prism

/-! ### Operators given by matrices, and the ground space as a space of fixed vectors -/

section SubmatrixCLM

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)

omit [Fintype κ] [DecidableEq κ] in
/-- An operator whose matrix entries between the basis vectors of `e t` are the entries of a
matrix `N` is the operator of `N`, carried along `e`. -/
theorem eq_toEuclideanCLM_submatrix (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (N : Matrix κ κ ℂ)
    (h : ∀ t t', (A (EuclideanSpace.single (e t) 1)).ofLp (e t') = N t' t) :
    A = Matrix.toEuclideanCLM (𝕜 := ℂ) (N.submatrix e.symm e.symm) := by
  apply clm_ext_single
  intro c
  obtain ⟨t, rfl⟩ := e.surjective c
  rw [toEuclideanCLM_single]
  ext c'
  obtain ⟨t', rfl⟩ := e.surjective c'
  rw [h]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

omit [DecidableEq κ] in
/-- The coordinates of the image of a vector under the operator of a matrix carried along
`e`. -/
theorem toEuclideanCLM_submatrix_apply (N : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ ι) (t : κ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (N.submatrix e.symm e.symm) ψ).ofLp (e t) =
      ∑ t', N t t' * ψ.ofLp (e t') := by
  obtain ⟨x, rfl⟩ : ∃ x, ψ = WithLp.toLp 2 x := ⟨ψ.ofLp, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp]
  change (N.submatrix e.symm e.symm).mulVec x (e t) = _
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

omit [Fintype ι] [DecidableEq κ] in
/-- The coordinates of a combination of the basis vectors of `e t`. -/
theorem sum_smul_single_apply (W : κ → ℂ) (t : κ) :
    (∑ t', W t' • EuclideanSpace.single (e t') (1 : ℂ)).ofLp (e t) = W t := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single t]
  · simp
  · intro t' _ h
    simp [e.injective.ne h]
  · intro h
    exact absurd (Finset.mem_univ t) h

omit [DecidableEq κ] in
/-- The operator of a matrix that fixes the vector `W` fixes the combination of the basis
vectors with the coefficients `W`. -/
theorem toEuclideanCLM_submatrix_fixed (N : Matrix κ κ ℂ) (W : κ → ℂ)
    (h : ∀ t, ∑ t', N t t' * W t' = W t) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (N.submatrix e.symm e.symm)
        (∑ t, W t • EuclideanSpace.single (e t) (1 : ℂ)) =
      ∑ t, W t • EuclideanSpace.single (e t) (1 : ℂ) := by
  ext c
  obtain ⟨t, rfl⟩ := e.surjective c
  rw [toEuclideanCLM_submatrix_apply]
  simp only [sum_smul_single_apply]
  exact h t

omit [DecidableEq κ] in
/-- A vector fixed by the operator of the matrix with the entries `γ W t' W t` is a multiple
of the combination of the basis vectors with the coefficients `W`. -/
theorem eq_smul_of_toEuclideanCLM_submatrix (W : κ → ℝ) (γ : ℝ) (ψ : EuclideanSpace ℂ ι)
    (h : Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((Matrix.of fun t₂ t₀ => ((W t₂ * W t₀ * γ : ℝ) : ℂ)).submatrix e.symm e.symm) ψ = ψ) :
    ψ = (∑ t, ((W t * γ : ℝ) : ℂ) * ψ.ofLp (e t)) •
      ∑ t, ((W t : ℝ) : ℂ) • EuclideanSpace.single (e t) (1 : ℂ) := by
  ext c
  obtain ⟨t₂, rfl⟩ := e.surjective c
  rw [PiLp.smul_apply, sum_smul_single_apply, smul_eq_mul]
  conv_lhs => rw [← h]
  rw [toEuclideanCLM_submatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₀ _ => ?_
  rw [Matrix.of_apply]
  push_cast
  ring

end SubmatrixCLM

section GroundSpace

/-- A self-adjoint idempotent operator `P` satisfies `‖2 P ψ - ψ‖ = ‖ψ‖`: the operator
`2 P - 1` is unitary. -/
theorem norm_two_smul_sub_of_star_of_mul_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hs : star P = P)
    (hi : P * P = P) (ψ : E) : ‖(2 : ℂ) • P ψ - ψ‖ = ‖ψ‖ := by
  have hU : (2 : ℂ) • P - 1 ∈ unitary (E →L[ℂ] E) := by
    have h1 : star ((2 : ℂ) • P - 1) = (2 : ℂ) • P - 1 := by
      rw [star_sub, star_smul, star_one, hs]
      simp
    have h2 : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hi, mul_one, one_mul, mul_one]
      module
    exact ⟨by rw [h1, h2], by rw [h1, h2]⟩
  simpa using ContinuousLinearMap.norm_map_of_mem_unitary hU ψ


/-- **The ground space is the space of common fixed vectors.** If the plaquette operators of a
theory on a map with a branching are self-adjoint and idempotent, as the source says of them,
and some non-zero vector is fixed by all vertex projections and all plaquette operators, then
the ground space of the Levin–Wen Hamiltonian is the simultaneous `+1` eigenspace of the vertex
projections and the plaquette operators. -/
theorem coe_groundSpace_levinWenHamiltonian_of_fixed {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype F] [DecidableEq F] (T : FusionTheory M)
    (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})
    (hs : ∀ p, star (T.plaquetteOp Γ b p) = T.plaquetteOp Γ b p)
    (hi : ∀ p, T.plaquetteOp Γ b p * T.plaquetteOp Γ b p = T.plaquetteOp Γ b p)
    {ψ₀ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (h0 : ψ₀ ≠ 0)
    (hQ : ∀ v, T.vertexProj Γ b v ψ₀ = ψ₀) (hB : ∀ p, T.plaquetteOp Γ b p ψ₀ = ψ₀) :
    (Quantum.groundSpace (T.levinWenHamiltonian Γ b) :
        Set (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))) =
      {ψ | (∀ v, T.vertexProj Γ b v ψ = ψ) ∧ ∀ p, T.plaquetteOp Γ b p ψ = ψ} := by
  set P : V ⊕ F → (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    Sum.elim (T.vertexProj Γ b) (T.plaquetteOp Γ b) with hPdef
  have hH : T.levinWenHamiltonian Γ b = -∑ i, P i := by
    unfold levinWenHamiltonian
    rw [Fintype.sum_sum_type, neg_add, sub_eq_add_neg]
    rfl
  have hP : ∀ i ψ, ‖(2 : ℂ) • P i ψ - ψ‖ = ‖ψ‖ := by
    rintro (v | p) ψ
    · exact norm_two_smul_sub_of_star_of_mul_self (star_vertexProj T Γ b v)
        (vertexProj_mul_self T Γ b v) ψ
    · exact norm_two_smul_sub_of_star_of_mul_self (hs p) (hi p) ψ
  rw [hH, Quantum.groundSpace_neg_sum_of_norm_two_smul_sub P hP
    (fun i => Sum.casesOn i (star_vertexProj T Γ b) hs) ⟨ψ₀, h0, fun i => Sum.casesOn i hQ hB⟩]
  ext ψ
  exact ⟨fun h => ⟨fun v => h (Sum.inl v), fun p => h (Sum.inr p)⟩,
    fun h i => Sum.casesOn i h.1 h.2⟩

end GroundSpace

/-! ### The plaquette operators of the Ising theory on the theta graph -/

section IsingFaces

/-- The corner matrix of a vertex of the theta graph for the fusions `Ψ` of a loop into the three
edges: the edge `1` is the first leg, the edge `0` the second leg and the edge `2` the root of
both vertices. -/
noncomputable def isingMove (s : Anyon.Ising)
    (Ψ : Fin 3 → Option (Σ x x', ising.V s x x') × Option (Σ x x', ising.V x (ising.dual s) x')) :
    Matrix (Σ a b c, ising.V a b c) (Σ a b c, ising.V a b c) ℂ :=
  ising.moveR s (Ψ 0).2 (Ψ 2).2 * ising.moveMid s (Ψ 1).2 (Ψ 0).1 * ising.moveL s (Ψ 1).1 (Ψ 2).1

/-- For the Ising theory on the theta graph, the matrix entry of `B_p^s` between two admissible
configurations, for any of the three faces: the sum over the fusions of the loop into the sides
of the face of the entry of the corner matrix times its conjugate, one for each vertex. -/
theorem loopOp_thetaSphere_isingConfig_apply_sum (p : Fin 3) (s a b c a' b' c' : Anyon.Ising)
    (h : Anyon.Ising.fusion a b c) (h' : Anyon.Ising.fusion a' b' c') :
    (ising.loopOp thetaSphere ![0, 1, 5] p s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      ∑ Ψ : Fin 3 → Option (Σ x x', ising.V s x x') ×
          Option (Σ x x', ising.V x (ising.dual s) x'),
        if IsLoopFusion ising thetaSphere ![0, 1, 5] p s (isingConfig a b c)
            (isingConfig a' b' c') Ψ then
          isingMove s Ψ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩ *
            star (isingMove s Ψ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩)
        else 0 := by
  have hguard : ∀ d, thetaSphere.face d = p →
      ising.IsAdmissibleAt thetaSphere ![0, 1, 5] (isingConfig a b c) (thetaSphere.vert d) :=
    fun d _ => (isAdmissibleAt_isingConfig a b c _).2 h
  have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
  have hp : ∀ r : Fin 6, ∃ d, thetaSphere.face d = p ∧ thetaSphere.vert d = thetaSphere.vert r :=
    (by decide : ∀ p : Fin 3, ∀ r : Fin 6, ∃ d, thetaSphere.face d = p ∧
      thetaSphere.vert d = thetaSphere.vert r) p
  unfold loopOp
  rw [toEuclideanCLM_single]
  change (Matrix.of _) (isingConfig a' b' c') (isingConfig a b c) = _
  rw [Matrix.of_apply, if_pos hguard]
  refine Finset.sum_congr rfl fun Ψ _ => ?_
  split_ifs with hcond
  · rw [hroots, Finset.prod_pair (by decide), if_pos (hp 2), if_pos (hp 5)]
    refine (congrArg₂ (· * ·)
      (sum_isStateAt_of_card_le_one ising thetaSphere card_V_ising_le_one ![0, 1, 5] _ _ 2
        (ising.vertexMove s thetaSphere ![0, 1, 5] Ψ 2) (isStateAt_isingConfig h' 2 (Or.inl rfl))
        (isStateAt_isingConfig h 2 (Or.inl rfl)))
      (sum_isStateAt_of_card_le_one ising thetaSphere card_V_ising_le_one ![0, 1, 5] _ _ 5
        (ising.vertexMove s thetaSphere ![0, 1, 5] Ψ 5) (isStateAt_isingConfig h' 5 (Or.inr rfl))
        (isStateAt_isingConfig h 5 (Or.inr rfl)))).trans ?_
    have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
    have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
    have e3 : thetaSphere.edge 2 = 2 := by decide
    have f1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
    have f2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
    have f3 : thetaSphere.edge 5 = 2 := by decide
    have h2 : ising.vertexMove s thetaSphere ![0, 1, 5] Ψ 2 = isingMove s Ψ := by
      unfold vertexMove
      rw [if_neg (by decide), e1, e2, e3]
      rfl
    have h5 : ising.vertexMove s thetaSphere ![0, 1, 5] Ψ 5 = (isingMove s Ψ).map star := by
      unfold vertexMove
      rw [if_pos (by decide), f1, f2, f3]
      rfl
    rw [h2, h5, Matrix.map_apply]
  · rfl

/-- For the Ising theory on the theta graph, `B_p^s` has no matrix entry from or to a
configuration whose three labels may not fuse. -/
theorem loopOp_thetaSphere_isingConfig_apply_of_not_fusion (p : Fin 3)
    (s a b c a' b' c' : Anyon.Ising)
    (h : ¬ (Anyon.Ising.fusion a b c ∧ Anyon.Ising.fusion a' b' c')) :
    (ising.loopOp thetaSphere ![0, 1, 5] p s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') = 0 := by
  by_cases h0 : Anyon.Ising.fusion a b c
  · have h1 : ¬ Anyon.Ising.fusion a' b' c' := fun h1 => h ⟨h0, h1⟩
    have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
    have hp : ∃ d, thetaSphere.face d = p ∧ thetaSphere.vert d = thetaSphere.vert 2 :=
      (by decide : ∀ p : Fin 3, ∃ d, thetaSphere.face d = p ∧
        thetaSphere.vert d = thetaSphere.vert 2) p
    unfold loopOp
    rw [toEuclideanCLM_single]
    change (Matrix.of _) (isingConfig a' b' c') (isingConfig a b c) = 0
    rw [Matrix.of_apply]
    split_ifs with hguard
    · refine Finset.sum_eq_zero fun Ψ _ => ?_
      split_ifs with hcond
      · rw [hroots, Finset.prod_pair (by decide), if_pos hp]
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ =>
          if_neg fun hst => h1 ?_) _
        have hx' := (isStateAt_iff_of_card_le_one ising thetaSphere card_V_ising_le_one _ _ _ _).1
          hst.1
        rw [stateLabels_isingConfig a' b' c' 2 (Or.inl rfl), Prod.mk.injEq, Prod.mk.injEq] at hx'
        obtain ⟨g1, g2, g3⟩ := hx'
        rw [← g1, ← g2, ← g3]
        exact x'.2.2.2.down
      · rfl
    · rfl
  · obtain ⟨d, hd⟩ : ∃ d, thetaSphere.face d = p :=
      (by decide : ∀ p : Fin 3, ∃ d, thetaSphere.face d = p) p
    rw [loopOp_single_of_not_isAdmissibleAt ising thetaSphere ![0, 1, 5] p s _ d hd
      fun hadm => h0 ((isAdmissibleAt_isingConfig a b c _).1 hadm)]
    rfl

/-- For the Ising theory on the theta graph, every matrix entry of `B_p^s` for the face `2`,
which lies on the right of the edges `0` and `2`. The entry vanishes unless both configurations
are admissible and the second differs from the first by the fusion of `s` into these two edges:
the labels `b`, `c` become `b'`, `c'` and the label `a` of the edge `1` stays. At both vertices
the loop crosses the corner between the second leg and the root, and the entry is the square of
the ratio of the vertex weights times the squared absolute value of the F-symbol
`F^{a b s}_{c'}` between the inner labels `c` and `b'`. -/
theorem loopOp_thetaSphere_isingConfig_apply_two (s a b c a' b' c' : Anyon.Ising) :
    (ising.loopOp thetaSphere ![0, 1, 5] 2 s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ a' = a ∧ Anyon.Ising.fusion b s b' ∧
          Anyon.Ising.fusion c s c' ∧ Anyon.Ising.fusion a b' c' then
        (((ising.vertexWeight a b c / ising.vertexWeight a b' c') ^ 2 : ℝ) : ℂ) *
          (star (Anyon.Ising.kitaevF 1 a b s c' c b') * Anyon.Ising.kitaevF 1 a b s c' c b')
      else 0 := by
  by_cases hf : Anyon.Ising.fusion a b c ∧ Anyon.Ising.fusion a' b' c'
  swap
  · rw [loopOp_thetaSphere_isingConfig_apply_of_not_fusion 2 s a b c a' b' c' hf, if_neg]
    rintro ⟨h1, rfl, -, -, h5⟩
    exact hf ⟨h1, h5⟩
  obtain ⟨h, h'⟩ := hf
  rw [loopOp_thetaSphere_isingConfig_apply_sum 2 s a b c a' b' c' h h']
  by_cases hlab : a' = a ∧ Anyon.Ising.fusion b s b' ∧ Anyon.Ising.fusion c s c'
  · obtain ⟨rfl, hb, hc⟩ := hlab
    rw [if_pos ⟨h, rfl, hb, hc, h'⟩]
    set Ψ₀ : Fin 3 → Option (Σ x x', ising.V s x x') ×
        Option (Σ x x', ising.V x (ising.dual s) x') :=
      ![(none, some ⟨b, b', PLift.up hb⟩), (none, none), (none, some ⟨c, c', PLift.up hc⟩)]
      with hΨ₀
    have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', ising.V s x x') ×
        Option (Σ x x', ising.V x (ising.dual s) x'),
        (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
            ising.FusesTo s (Ψ e).1 (Ψ e).2
              (ising.dartLabel thetaSphere (isingConfig a' b c) (![0, 1, 5] e))
              (ising.dartLabel thetaSphere (isingConfig a' b' c') (![0, 1, 5] e))) → Ψ = Ψ₀ := by
      intro Ψ hΨ
      funext e
      fin_cases e
      · obtain ⟨h1, h2, h3⟩ := hΨ 0
        have hn : (Ψ 0).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
      · obtain ⟨h1, h2, -⟩ := hΨ 1
        refine Prod.ext ?_ ?_
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      · obtain ⟨h1, h2, h3⟩ := hΨ 2
        have hn : (Ψ 2).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
    have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
        ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
          ising.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2
            (ising.dartLabel thetaSphere (isingConfig a' b c) (![0, 1, 5] e))
            (ising.dartLabel thetaSphere (isingConfig a' b' c') (![0, 1, 5] e)) := by
      intro e
      fin_cases e
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
          iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
    refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun hΨ => hne (huniq Ψ hΨ))).trans ?_
    rw [if_pos hcond]
    have hM : isingMove s Ψ₀ ⟨a', b', c', PLift.up h'⟩ ⟨a', b, c, PLift.up h⟩ =
        ((ising.vertexWeight a' b c / ising.vertexWeight a' b' c' : ℝ) : ℂ) *
          Anyon.Ising.kitaevF 1 a' b s c' c b' := by
      unfold isingMove
      change (ising.moveR s (some ⟨b, b', PLift.up hb⟩) (some ⟨c, c', PLift.up hc⟩) *
        ising.moveMid s none none * ising.moveL s none none) _ _ = _
      rw [show ising.moveMid s none none = 1 from rfl, show ising.moveL s none none = 1 from rfl,
        mul_one, mul_one]
      exact moveR_apply ising s (a := a') (PLift.up hb) (PLift.up hc) (PLift.up h) (PLift.up h')
    rw [hM, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  · rw [if_neg fun hh => hlab ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hlab ⟨?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hΨ 1
      have hn1 : (Ψ 1).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      have hn2 : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      rw [hn1, hn2] at h3
      exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := hΨ 0
      have hn : (Ψ 0).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down
    · obtain ⟨h1, h2, h3⟩ := hΨ 2
      have hn : (Ψ 2).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down

/-- For the Ising theory on the theta graph, every matrix entry of `B_p^s` for the face `0`,
which lies on the left of the edge `0` and on the right of the edge `1`. The entry vanishes
unless both configurations are admissible and the second differs from the first by the fusion
of `s` into these two edges: the labels `a`, `b` become `a'`, `b'` and the label `c` of the edge
`2` stays. At both vertices the loop crosses the corner between the two legs, where it turns
around, and the entry is the square of the ratio of the vertex weights times `d_s` times the
squared absolute values of the F-symbol `F^{s s b}_b` of the turn, between the inner labels `1`
and `b'`, and of the F-symbol `F^{a s b'}_c` between the inner labels `a'` and `b`. -/
theorem loopOp_thetaSphere_isingConfig_apply_zero (s a b c a' b' c' : Anyon.Ising) :
    (ising.loopOp thetaSphere ![0, 1, 5] 0 s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ c' = c ∧ Anyon.Ising.fusion a s a' ∧
          Anyon.Ising.fusion s b b' ∧ Anyon.Ising.fusion a' b' c then
        (((ising.vertexWeight a b c / ising.vertexWeight a' b' c) ^ 2 * ising.qdim s : ℝ) : ℂ) *
          ((star (Anyon.Ising.kitaevF 1 s s b b Anyon.Ising.one b') *
              Anyon.Ising.kitaevF 1 s s b b Anyon.Ising.one b') *
            (star (Anyon.Ising.kitaevF 1 a s b' c a' b) * Anyon.Ising.kitaevF 1 a s b' c a' b))
      else 0 := by
  by_cases hf : Anyon.Ising.fusion a b c ∧ Anyon.Ising.fusion a' b' c'
  swap
  · rw [loopOp_thetaSphere_isingConfig_apply_of_not_fusion 0 s a b c a' b' c' hf, if_neg]
    rintro ⟨h1, rfl, -, -, h5⟩
    exact hf ⟨h1, h5⟩
  obtain ⟨h, h'⟩ := hf
  rw [loopOp_thetaSphere_isingConfig_apply_sum 0 s a b c a' b' c' h h']
  by_cases hlab : c' = c ∧ Anyon.Ising.fusion a s a' ∧ Anyon.Ising.fusion s b b'
  · obtain ⟨rfl, ha, hb⟩ := hlab
    rw [if_pos ⟨h, rfl, ha, hb, h'⟩]
    set Ψ₀ : Fin 3 → Option (Σ x x', ising.V s x x') ×
        Option (Σ x x', ising.V x (ising.dual s) x') :=
      ![(some ⟨b, b', PLift.up hb⟩, none), (none, some ⟨a, a', PLift.up ha⟩), (none, none)]
      with hΨ₀
    have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', ising.V s x x') ×
        Option (Σ x x', ising.V x (ising.dual s) x'),
        (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
            ising.FusesTo s (Ψ e).1 (Ψ e).2
              (ising.dartLabel thetaSphere (isingConfig a b c') (![0, 1, 5] e))
              (ising.dartLabel thetaSphere (isingConfig a' b' c') (![0, 1, 5] e))) → Ψ = Ψ₀ := by
      intro Ψ hΨ
      funext e
      fin_cases e
      · obtain ⟨h1, h2, h3⟩ := hΨ 0
        have hn : (Ψ 0).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hψ hn
      · obtain ⟨h1, h2, h3⟩ := hΨ 1
        have hn : (Ψ 1).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
      · obtain ⟨h1, h2, -⟩ := hΨ 2
        refine Prod.ext ?_ ?_
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
        ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
          ising.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2
            (ising.dartLabel thetaSphere (isingConfig a b c') (![0, 1, 5] e))
            (ising.dartLabel thetaSphere (isingConfig a' b' c') (![0, 1, 5] e)) := by
      intro e
      fin_cases e
      · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
          iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
    refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun hΨ => hne (huniq Ψ hΨ))).trans ?_
    rw [if_pos hcond]
    have hb' : Anyon.Ising.fusion s b' b :=
      (by decide : ∀ s b b' : Anyon.Ising, Anyon.Ising.fusion s b b' →
        Anyon.Ising.fusion s b' b) s b b' hb
    have hsub : Subsingleton (ising.V (ising.dual s) b' b) :=
      inferInstanceAs (Subsingleton (PLift _))
    have hM : isingMove s Ψ₀ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c', PLift.up h⟩ =
        ((ising.vertexWeight a b c' / ising.vertexWeight a' b' c' * √(ising.qdim s) : ℝ) : ℂ) *
          (Anyon.Ising.kitaevF 1 s s b b Anyon.Ising.one b' *
            star (Anyon.Ising.kitaevF 1 a s b' c' a' b)) := by
      unfold isingMove
      change (ising.moveR s none none *
        ising.moveMid s (some ⟨a, a', PLift.up ha⟩) (some ⟨b, b', PLift.up hb⟩) *
          ising.moveL s none none) _ _ = _
      rw [show ising.moveR s none none = 1 from rfl, show ising.moveL s none none = 1 from rfl,
        one_mul, mul_one]
      refine (moveMid_apply ising s (c := c') (PLift.up ha) (PLift.up hb) (PLift.up h)
        (PLift.up h')).trans ?_
      have hsum : ∀ f : ising.V (ising.dual s) b' b → ℂ, ∑ χ, f χ = f (PLift.up hb') :=
        fun f => Fintype.sum_subsingleton f _
      rw [hsum]
      rfl
    have hd : ((√(ising.qdim s) : ℝ) : ℂ) * ((√(ising.qdim s) : ℝ) : ℂ) =
        ((ising.qdim s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_trans zero_le_one (BasicTest.one_le_qdim ising s))]
    rw [hM]
    generalize Anyon.Ising.kitaevF 1 s s b b Anyon.Ising.one b' = F₁
    generalize Anyon.Ising.kitaevF 1 a s b' c' a' b = F₂
    generalize ising.vertexWeight a b c' / ising.vertexWeight a' b' c' = w
    rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    push_cast
    linear_combination (w : ℂ) ^ 2 * (F₁ * (starRingEnd ℂ) F₂ * ((starRingEnd ℂ) F₁ * F₂)) * hd
  · rw [if_neg fun hh => hlab ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hlab ⟨?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hΨ 2
      have hn1 : (Ψ 2).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      have hn2 : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      rw [hn1, hn2] at h3
      exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := hΨ 1
      have hn : (Ψ 1).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down
    · obtain ⟨h1, h2, h3⟩ := hΨ 0
      have hn : (Ψ 0).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact ψ.down

/-- The sum of the squares of the quantum dimensions of the Ising theory is `4`. -/
theorem sum_qdim_sq_ising : (∑ s, ising.qdim s * ising.qdim s : ℝ) = 4 := by
  rw [Anyon.Ising.sum_univ]
  simp [qdim_ising]
  norm_num

/-- For the Ising theory on the theta graph, every matrix entry of the plaquette operator of the
face `1`, between the edges `1` and `2`: between two admissible configurations with the same
label `b` on the edge `0`, with the labels `a`, `c` and `a'`, `c'` on the edges `1` and `2`, it
is `√(d_a d_c d_a' d_c') / (D² d_b)`, where `D² = 4`; every other entry vanishes. -/
theorem plaquetteOp_thetaSphere_isingConfig_apply (a b c a' b' c' : Anyon.Ising) :
    (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ b' = b ∧ Anyon.Ising.fusion a' b c' then
        ((√(ising.qdim a * ising.qdim c * ising.qdim a' * ising.qdim c') /
          (4 * ising.qdim b) : ℝ) : ℂ)
      else 0 := by
  have hite : ∀ s, (ising.loopOp thetaSphere ![0, 1, 5] 1 s
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ b' = b ∧ Anyon.Ising.fusion s a a' ∧
          Anyon.Ising.fusion s c c' ∧ Anyon.Ising.fusion a' b c' then
        (((ising.vertexWeight a b c / ising.vertexWeight a' b c') ^ 2 : ℝ) : ℂ) *
          (star (Anyon.Ising.kitaevF 1 s a b c' a' c) * Anyon.Ising.kitaevF 1 s a b c' a' c)
      else 0 := by
    intro s
    split_ifs with h
    · obtain ⟨h1, rfl, h2, h3, h4⟩ := h
      exact loopOp_thetaSphere_isingConfig_apply s a b' c a' c' h1 h2 h3 h4
    · exact loopOp_thetaSphere_isingConfig_apply_eq_zero s a b c a' b' c' h
  unfold plaquetteOp
  rw [sum_qdim_sq_ising]
  simp only [Anyon.Ising.sum_univ, _root_.smul_apply, _root_.add_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hite]
  by_cases hb : b' = b
  swap
  · simp [hb]
  subst hb
  by_cases h : Anyon.Ising.fusion a b' c
  swap
  · simp [h]
  by_cases h' : Anyon.Ising.fusion a' b' c'
  swap
  · simp [h']
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rfl
  have h4 : ((√(√2) : ℝ) : ℂ) * ((√(√2) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  revert h h'
  cases a <;> cases b' <;> cases c <;> cases a' <;> cases c' <;>
    first
      | (intro h; exact absurd h (by decide))
      | (intro _ h'; exact absurd h' (by decide))
      | (intro _ _
         simp [Anyon.Ising.fusion, Anyon.Ising.kitaevF, vertexWeight, qdim_ising]
         try first
           | ring1
           | (field_simp; done)
           | (rw [mul_assoc, h4, h2]
              norm_num))

/-- For the Ising theory on the theta graph, every matrix entry of the plaquette operator of the
face `2`, between the edges `0` and `2`, where the loop crosses the corners between the second
leg and the root: between two admissible configurations with the same label `a` on the edge
`1` it is `√(d_b d_c d_b' d_c') / (D² d_a)`, where `D² = 4`; every other entry vanishes. -/
theorem plaquetteOp_thetaSphere_isingConfig_apply_two (a b c a' b' c' : Anyon.Ising) :
    (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 2
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ a' = a ∧ Anyon.Ising.fusion a b' c' then
        ((√(ising.qdim b * ising.qdim c * ising.qdim b' * ising.qdim c') /
          (4 * ising.qdim a) : ℝ) : ℂ)
      else 0 := by
  unfold plaquetteOp
  rw [sum_qdim_sq_ising]
  simp only [Anyon.Ising.sum_univ, _root_.smul_apply, _root_.add_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, loopOp_thetaSphere_isingConfig_apply_two]
  by_cases ha : a' = a
  swap
  · simp [ha]
  subst ha
  by_cases h : Anyon.Ising.fusion a' b c
  swap
  · simp [h]
  by_cases h' : Anyon.Ising.fusion a' b' c'
  swap
  · simp [h']
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rfl
  have h4 : ((√(√2) : ℝ) : ℂ) * ((√(√2) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  revert h h'
  cases a' <;> cases b <;> cases c <;> cases b' <;> cases c' <;>
    first
      | (intro h; exact absurd h (by decide))
      | (intro _ h'; exact absurd h' (by decide))
      | (intro _ _
         simp [Anyon.Ising.fusion, Anyon.Ising.kitaevF, vertexWeight, qdim_ising]
         try first
           | ring1
           | (field_simp; done)
           | (rw [mul_assoc, h4, h2]
              norm_num))

/-- For the Ising theory on the theta graph, every matrix entry of the plaquette operator of the
face `0`, between the edges `0` and `1`, where the loop crosses the corners between the two
legs and turns around: between two admissible configurations with the same label `c` on the
edge `2` it is `√(d_a d_b d_a' d_b') / (D² d_c)`, where `D² = 4`; every other entry vanishes. -/
theorem plaquetteOp_thetaSphere_isingConfig_apply_zero (a b c a' b' c' : Anyon.Ising) :
    (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 0
      (EuclideanSpace.single (isingConfig a b c) 1)).ofLp (isingConfig a' b' c') =
      if Anyon.Ising.fusion a b c ∧ c' = c ∧ Anyon.Ising.fusion a' b' c then
        ((√(ising.qdim a * ising.qdim b * ising.qdim a' * ising.qdim b') /
          (4 * ising.qdim c) : ℝ) : ℂ)
      else 0 := by
  unfold plaquetteOp
  rw [sum_qdim_sq_ising]
  simp only [Anyon.Ising.sum_univ, _root_.smul_apply, _root_.add_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, loopOp_thetaSphere_isingConfig_apply_zero]
  by_cases hc : c' = c
  swap
  · simp [hc]
  subst hc
  by_cases h : Anyon.Ising.fusion a b c'
  swap
  · simp [h]
  by_cases h' : Anyon.Ising.fusion a' b' c'
  swap
  · simp [h']
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rfl
  have h4 : ((√(√2) : ℝ) : ℂ) * ((√(√2) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg 2)]
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hinv : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) / 2 := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hne, h2]
  revert h h'
  cases a <;> cases b <;> cases c' <;> cases a' <;> cases b' <;>
    first
      | (intro h; exact absurd h (by decide))
      | (intro _ h'; exact absurd h' (by decide))
      | (intro _ _
         simp [Anyon.Ising.fusion, Anyon.Ising.kitaevF, vertexWeight, qdim_ising]
         try first
           | ring1
           | (field_simp; done)
           | (rw [mul_assoc, h4, h2]
              norm_num)
           | (rw [hinv]
              linear_combination (((√2 : ℝ) : ℂ) / 8) * h2))

/-- The product `d_a d_b d_c` of the quantum dimensions of three labels of the Ising theory that
may fuse, which is a natural number: `2` if the vortex is among them and `1` if not. For three
labels that may not fuse the value is `0`. -/
def isingCount (t : Anyon.Ising × Anyon.Ising × Anyon.Ising) : ℕ :=
  if Anyon.Ising.fusion t.1 t.2.1 t.2.2 then
    if t.1 = Anyon.Ising.σ ∨ t.2.1 = Anyon.Ising.σ then 2 else 1
  else 0

/-- The label of the edge of the theta graph that is not a side of the face `p`, in the
labelling `t` of the edges `1`, `0`, `2`: the edge `2` for the face `0`, the edge `0` for the
face `1` and the edge `1` for the face `2`. -/
def isingOuter (p : Fin 3) (t : Anyon.Ising × Anyon.Ising × Anyon.Ising) : Anyon.Ising :=
  ![t.2.2, t.2.1, t.1] p

/-- The number `8 / (D² d_o²)`, with `D² = 4`, for two labellings of the edges of the theta
graph with the same label `o` on the edge that is not a side of the face `p`: `1` for the
vortex and `2` for the other two labels. For two labellings that differ there it is `0`. -/
def isingCoeff (p : Fin 3) (t' t : Anyon.Ising × Anyon.Ising × Anyon.Ising) : ℕ :=
  if isingOuter p t' = isingOuter p t then
    if isingOuter p t = Anyon.Ising.σ then 1 else 2
  else 0

/-- The weight `√(d_a d_b d_c)` of a labelling of the three edges of the theta graph by labels
of the Ising theory that may fuse, and `0` if they may not. -/
noncomputable def isingWeight (t : Anyon.Ising × Anyon.Ising × Anyon.Ising) : ℝ :=
  if Anyon.Ising.fusion t.1 t.2.1 t.2.2 then
    √(ising.qdim t.1 * ising.qdim t.2.1 * ising.qdim t.2.2)
  else 0

/-- The square of the weight of a labelling is the natural number `isingCount`. -/
theorem isingWeight_mul_self (t : Anyon.Ising × Anyon.Ising × Anyon.Ising) :
    isingWeight t * isingWeight t = (isingCount t : ℝ) := by
  obtain ⟨a, b, c⟩ := t
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  unfold isingWeight isingCount
  cases a <;> cases b <;> cases c <;>
    simp [Anyon.Ising.fusion, qdim_ising, h2]

/-- For a label `o` of the Ising theory, `√(P P') / (4 d_o) = √(P d_o) √(P' d_o) k / 8` with
`k = 1` for the vortex and `k = 2` for the other two labels, since `d_o² k = 2`. -/
theorem sqrt_mul_div_qdim_ising (o : Anyon.Ising) {P P' : ℝ} (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    √(P * P') / (4 * ising.qdim o) =
      √(P * ising.qdim o) * √(P' * ising.qdim o) *
        ((if o = Anyon.Ising.σ then 1 else 2 : ℕ) : ℝ) / 8 := by
  have hd : 0 < ising.qdim o := lt_of_lt_of_le one_pos (BasicTest.one_le_qdim ising o)
  have hk : ising.qdim o * ising.qdim o * ((if o = Anyon.Ising.σ then 1 else 2 : ℕ) : ℝ) = 2 := by
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    cases o <;> simp [qdim_ising, h2]
  have hs : √(ising.qdim o) * √(ising.qdim o) = ising.qdim o := Real.mul_self_sqrt hd.le
  rw [Real.sqrt_mul hP, Real.sqrt_mul hP, Real.sqrt_mul hP']
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-(4 * √P * √P')) * hk - (4 * √P * √P' * ising.qdim o *
    ((if o = Anyon.Ising.σ then 1 else 2 : ℕ) : ℝ)) * hs

set_option maxRecDepth 100000 in
/-- The sum over the labellings that enters the square of a plaquette operator of the Ising
theory on the theta graph: a finite check. -/
theorem sum_isingCount_mul_isingCoeff_self : ∀ (p : Fin 3)
    (t₂ t₀ : Anyon.Ising × Anyon.Ising × Anyon.Ising),
    ∑ t₁, isingCount t₁ * isingCoeff p t₂ t₁ * isingCoeff p t₁ t₀ = 8 * isingCoeff p t₂ t₀ := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sums over the labellings that enter the two products of two plaquette operators of the
Ising theory on the theta graph agree: a finite check. -/
theorem sum_isingCount_mul_isingCoeff_comm : ∀ (p q : Fin 3)
    (t₂ t₀ : Anyon.Ising × Anyon.Ising × Anyon.Ising),
    ∑ t₁, isingCount t₁ * isingCoeff p t₂ t₁ * isingCoeff q t₁ t₀ =
      ∑ t₁, isingCount t₁ * isingCoeff q t₂ t₁ * isingCoeff p t₁ t₀ := by
  decide +kernel

/-- The coefficient `isingCoeff` is symmetric in the two labellings. -/
theorem isingCoeff_comm : ∀ (p : Fin 3) (t' t : Anyon.Ising × Anyon.Ising × Anyon.Ising),
    isingCoeff p t' t = isingCoeff p t t' := by
  decide +kernel

/-- The configurations of the Ising theory on the theta graph are the triples of labels of the
edges `1`, `0`, `2`. -/
noncomputable def isingConfigEquiv : Anyon.Ising × Anyon.Ising × Anyon.Ising ≃
    ((x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x) where
  toFun t := isingConfig t.1 t.2.1 t.2.2
  invFun c := (ising.dartLabel thetaSphere c 1, ising.dartLabel thetaSphere c 0,
    ising.dartLabel thetaSphere c 5)
  left_inv _ := rfl
  right_inv c := (eq_isingConfig c).symm

/-- For the Ising theory on the theta graph, the matrix entry of the plaquette operator of the
face `p` between two labellings `t`, `t'` of the edges `1`, `0`, `2`: the product of their
weights times `1 / (D² d_o²)` if they have the same label `o` on the edge that is not a side of
`p`, and zero if not. This is the common form of the entries of the three faces. -/
theorem plaquetteOp_thetaSphere_ising_entry (p : Fin 3)
    (t t' : Anyon.Ising × Anyon.Ising × Anyon.Ising) :
    (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p
      (EuclideanSpace.single (isingConfigEquiv t) 1)).ofLp (isingConfigEquiv t') =
      ((isingWeight t' * isingWeight t * (isingCoeff p t' t : ℝ) / 8 : ℝ) : ℂ) := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  have hq : ∀ x, 0 ≤ ising.qdim x := fun x =>
    le_trans zero_le_one (BasicTest.one_le_qdim ising x)
  match p with
  | 0 =>
    refine (plaquetteOp_thetaSphere_isingConfig_apply_zero a b c a' b' c').trans ?_
    change _ = (((if a'.fusion b' c' then √(ising.qdim a' * ising.qdim b' * ising.qdim c') else 0) *
      (if a.fusion b c then √(ising.qdim a * ising.qdim b * ising.qdim c) else 0) *
      ((if c' = c then (if c = Anyon.Ising.σ then 1 else 2) else 0 : ℕ) : ℝ) / 8 : ℝ) : ℂ)
    by_cases hc : c' = c
    · subst hc
      by_cases h : a.fusion b c'
      · by_cases h' : a'.fusion b' c'
        · rw [if_pos ⟨h, rfl, h'⟩, if_pos h', if_pos h, if_pos rfl]
          congr 1
          rw [show ising.qdim a * ising.qdim b * ising.qdim a' * ising.qdim b' =
            ising.qdim a' * ising.qdim b' * (ising.qdim a * ising.qdim b) by ring]
          exact sqrt_mul_div_qdim_ising c' (mul_nonneg (hq _) (hq _)) (mul_nonneg (hq _) (hq _))
        · rw [if_neg fun hh => h' hh.2.2, if_neg h']
          simp
      · rw [if_neg fun hh => h hh.1, if_neg h]
        simp
    · rw [if_neg fun hh => hc hh.2.1, if_neg hc]
      simp
  | 1 =>
    refine (plaquetteOp_thetaSphere_isingConfig_apply a b c a' b' c').trans ?_
    change _ = (((if a'.fusion b' c' then √(ising.qdim a' * ising.qdim b' * ising.qdim c') else 0) *
      (if a.fusion b c then √(ising.qdim a * ising.qdim b * ising.qdim c) else 0) *
      ((if b' = b then (if b = Anyon.Ising.σ then 1 else 2) else 0 : ℕ) : ℝ) / 8 : ℝ) : ℂ)
    by_cases hb : b' = b
    · subst hb
      by_cases h : a.fusion b' c
      · by_cases h' : a'.fusion b' c'
        · rw [if_pos ⟨h, rfl, h'⟩, if_pos h', if_pos h, if_pos rfl]
          congr 1
          rw [show ising.qdim a * ising.qdim c * ising.qdim a' * ising.qdim c' =
            ising.qdim a' * ising.qdim c' * (ising.qdim a * ising.qdim c) by ring,
            show ising.qdim a' * ising.qdim b' * ising.qdim c' =
              ising.qdim a' * ising.qdim c' * ising.qdim b' by ring,
            show ising.qdim a * ising.qdim b' * ising.qdim c =
              ising.qdim a * ising.qdim c * ising.qdim b' by ring]
          exact sqrt_mul_div_qdim_ising b' (mul_nonneg (hq _) (hq _)) (mul_nonneg (hq _) (hq _))
        · rw [if_neg fun hh => h' hh.2.2, if_neg h']
          simp
      · rw [if_neg fun hh => h hh.1, if_neg h]
        simp
    · rw [if_neg fun hh => hb hh.2.1, if_neg hb]
      simp
  | 2 =>
    refine (plaquetteOp_thetaSphere_isingConfig_apply_two a b c a' b' c').trans ?_
    change _ = (((if a'.fusion b' c' then √(ising.qdim a' * ising.qdim b' * ising.qdim c') else 0) *
      (if a.fusion b c then √(ising.qdim a * ising.qdim b * ising.qdim c) else 0) *
      ((if a' = a then (if a = Anyon.Ising.σ then 1 else 2) else 0 : ℕ) : ℝ) / 8 : ℝ) : ℂ)
    by_cases ha : a' = a
    · subst ha
      by_cases h : a'.fusion b c
      · by_cases h' : a'.fusion b' c'
        · rw [if_pos ⟨h, rfl, h'⟩, if_pos h', if_pos h, if_pos rfl]
          congr 1
          rw [show ising.qdim b * ising.qdim c * ising.qdim b' * ising.qdim c' =
            ising.qdim b' * ising.qdim c' * (ising.qdim b * ising.qdim c) by ring,
            show ising.qdim a' * ising.qdim b' * ising.qdim c' =
              ising.qdim b' * ising.qdim c' * ising.qdim a' by ring,
            show ising.qdim a' * ising.qdim b * ising.qdim c =
              ising.qdim b * ising.qdim c * ising.qdim a' by ring]
          exact sqrt_mul_div_qdim_ising a' (mul_nonneg (hq _) (hq _)) (mul_nonneg (hq _) (hq _))
        · rw [if_neg fun hh => h' hh.2.2, if_neg h']
          simp
      · rw [if_neg fun hh => h hh.1, if_neg h]
        simp
    · rw [if_neg fun hh => ha hh.2.1, if_neg ha]
      simp

/-- The matrix of the plaquette operator of the face `p` of the theta graph for the Ising theory,
in the labellings of the edges `1`, `0`, `2`: the entry between two labellings is the product
of their weights times `1 / (D² d_o²)` if they have the same label `o` on the edge that is not
a side of `p`, and zero if not. -/
noncomputable def isingMatrix (p : Fin 3) :
    Matrix (Anyon.Ising × Anyon.Ising × Anyon.Ising) (Anyon.Ising × Anyon.Ising × Anyon.Ising) ℂ :=
  Matrix.of fun t' t => ((isingWeight t' * isingWeight t * (isingCoeff p t' t : ℝ) / 8 : ℝ) : ℂ)

/-- The product of the matrices of two faces: the entry between two labellings is the product
of their weights times a sum over the labellings in between, a natural number, over `64`. -/
theorem isingMatrix_mul (p q : Fin 3) :
    isingMatrix p * isingMatrix q = Matrix.of fun t₂ t₀ =>
      ((isingWeight t₂ * isingWeight t₀ *
        ((∑ t₁, isingCount t₁ * isingCoeff p t₂ t₁ * isingCoeff q t₁ t₀ : ℕ) : ℝ) /
          64 : ℝ) : ℂ) := by
  ext t₂ t₀
  rw [Matrix.mul_apply]
  simp only [isingMatrix, Matrix.of_apply, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  push_cast
  linear_combination (isingWeight t₂ * isingWeight t₀ * (isingCoeff p t₂ t₁ : ℝ) *
    (isingCoeff q t₁ t₀ : ℝ) / 64) * isingWeight_mul_self t₁

/-- The matrices of two faces commute. -/
theorem isingMatrix_comm (p q : Fin 3) :
    isingMatrix p * isingMatrix q = isingMatrix q * isingMatrix p := by
  rw [isingMatrix_mul, isingMatrix_mul]
  ext t₂ t₀
  rw [Matrix.of_apply, Matrix.of_apply, sum_isingCount_mul_isingCoeff_comm p q t₂ t₀]

/-- The matrix of a face is idempotent. -/
theorem isingMatrix_mul_self (p : Fin 3) : isingMatrix p * isingMatrix p = isingMatrix p := by
  rw [isingMatrix_mul]
  ext t₂ t₀
  rw [isingMatrix, Matrix.of_apply, Matrix.of_apply, sum_isingCount_mul_isingCoeff_self p t₂ t₀]
  congr 1
  push_cast
  ring

/-- The matrix of a face is Hermitian. -/
theorem isingMatrix_conjTranspose (p : Fin 3) :
    (isingMatrix p).conjTranspose = isingMatrix p := by
  ext t t'
  rw [Matrix.conjTranspose_apply, isingMatrix, Matrix.of_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, isingCoeff_comm p t' t]
  congr 1
  ring

/-- For the Ising theory on the theta graph, the plaquette operator of the face `p` is the
operator of the matrix `isingMatrix p`, in the basis of the configurations given by the
labellings of the three edges. -/
theorem plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM (p : Fin 3) :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((isingMatrix p).submatrix isingConfigEquiv.symm isingConfigEquiv.symm) := by
  apply clm_ext_single
  intro c
  obtain ⟨t, rfl⟩ := isingConfigEquiv.surjective c
  rw [toEuclideanCLM_single]
  ext c'
  obtain ⟨t', rfl⟩ := isingConfigEquiv.surjective c'
  rw [plaquetteOp_thetaSphere_ising_entry]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, isingMatrix, Matrix.of_apply]

/-- For the Ising theory on the theta graph, the plaquette operator of each of the three faces
is idempotent: with `star_plaquetteOp_thetaSphere_ising` it is an orthogonal projection. At the
three faces the loop crosses the three kinds of corners. -/
theorem plaquetteOp_thetaSphere_ising_mul_self (p : Fin 3) :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p *
        ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p =
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM, ← map_mul, Matrix.submatrix_mul_equiv,
    isingMatrix_mul_self]

/-- For the Ising theory on the theta graph, the plaquette operator of each of the three faces
is self-adjoint. -/
theorem star_plaquetteOp_thetaSphere_ising (p : Fin 3) :
    star (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p) =
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, isingMatrix_conjTranspose]

/-- For the Ising theory on the theta graph, the plaquette operators of any two of the three
faces commute. -/
theorem plaquetteOp_thetaSphere_ising_comm (p q : Fin 3) :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p *
        ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ q =
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ q *
        ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM p,
    plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM q, ← map_mul, ← map_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, isingMatrix_comm]

end IsingFaces

/-! ### The ground state of the Ising theory on the theta graph -/

section IsingGroundSpace

/-- The sum over the labellings that enters the action of a plaquette operator of the Ising
theory on the theta graph on the vector `isingGroundState`: a finite check. -/
theorem sum_isingCount_mul_isingCoeff : ∀ (p : Fin 3)
    (t' : Anyon.Ising × Anyon.Ising × Anyon.Ising),
    ∑ t, isingCount t * isingCoeff p t' t = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sum over the labellings that enters the product of the plaquette operators of the faces
`1` and `2` of the theta graph for the Ising theory: a finite check. -/
theorem sum_isingCount_mul_isingCoeff_one_two :
    ∀ t₂ t₀ : Anyon.Ising × Anyon.Ising × Anyon.Ising,
      ∑ t₁, isingCount t₁ * isingCoeff 1 t₂ t₁ * isingCoeff 2 t₁ t₀ = 4 := by
  decide +kernel

/-- The ground state of the Levin–Wen model of the Ising theory on the theta graph on the
sphere: the labelling of the edges `1`, `0`, `2` by labels `a`, `b`, `c` that may fuse has the
coefficient `√(d_a d_b d_c)`, and every other labelling the coefficient zero. -/
noncomputable def isingGroundState :
    EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x) :=
  ∑ t, ((isingWeight t : ℝ) : ℂ) • EuclideanSpace.single (isingConfigEquiv t) 1

/-- The coefficients of the vector `isingGroundState`. -/
theorem isingGroundState_apply (t : Anyon.Ising × Anyon.Ising × Anyon.Ising) :
    isingGroundState.ofLp (isingConfigEquiv t) = ((isingWeight t : ℝ) : ℂ) := by
  unfold isingGroundState
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single t]
  · simp
  · intro t' _ h
    simp [isingConfigEquiv.injective.ne h]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- For the Ising theory on the theta graph, the plaquette operator of each of the three faces
fixes the vector `isingGroundState`. -/
theorem plaquetteOp_thetaSphere_ising_groundState (p : Fin 3) :
    ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p isingGroundState =
      isingGroundState := by
  ext c
  obtain ⟨t, rfl⟩ := isingConfigEquiv.surjective c
  rw [plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM, toEuclideanCLM_submatrix_apply]
  simp only [isingGroundState_apply, isingMatrix, Matrix.of_apply, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum]
  congr 1
  have h8 : ((∑ t', isingCount t' * isingCoeff p t t' : ℕ) : ℝ) = 8 := by
    rw [sum_isingCount_mul_isingCoeff p t]
    norm_num
  rw [Nat.cast_sum] at h8
  have hterm : ∀ t', isingWeight t * isingWeight t' * (isingCoeff p t t' : ℝ) / 8 *
      isingWeight t' = isingWeight t / 8 * ((isingCount t' * isingCoeff p t t' : ℕ) : ℝ) := by
    intro t'
    push_cast
    linear_combination (isingWeight t * (isingCoeff p t t' : ℝ) / 8) * isingWeight_mul_self t'
  rw [Finset.sum_congr rfl fun t' _ => hterm t', ← Finset.mul_sum, h8]
  ring

/-- For the Ising theory on the theta graph, the vertex projections fix the vector
`isingGroundState`: it is a combination of admissible configurations. -/
theorem vertexProj_thetaSphere_ising_groundState (v : Fin 2) :
    ising.vertexProj thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ v isingGroundState =
      isingGroundState := by
  unfold isingGroundState
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, vertexProj_single]
  by_cases h : Anyon.Ising.fusion t.1 t.2.1 t.2.2
  · exact congrArg _ (if_pos ((isAdmissibleAt_isingConfig t.1 t.2.1 t.2.2 v).2 h))
  · have h0 : isingWeight t = 0 := if_neg h
    rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]

/-- For the Ising theory on the theta graph, a vector fixed by the plaquette operators of the
faces `1` and `2` is a multiple of the vector `isingGroundState`: the product of these two
operators is the orthogonal projection onto its line. -/
theorem eq_smul_isingGroundState
    (ψ : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → ising.SiteBasis thetaSphere x))
    (h1 : ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 ψ = ψ)
    (h2 : ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 2 ψ = ψ) :
    ψ = (∑ t, ((isingWeight t / 16 : ℝ) : ℂ) * ψ.ofLp (isingConfigEquiv t)) •
      isingGroundState := by
  have h12 : (ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 1 *
      ising.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ 2) ψ = ψ := by
    rw [_root_.mul_apply_eq_comp, h2, h1]
  ext c
  obtain ⟨t₂, rfl⟩ := isingConfigEquiv.surjective c
  rw [PiLp.smul_apply, isingGroundState_apply, smul_eq_mul]
  conv_lhs => rw [← h12]
  rw [plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM 1,
    plaquetteOp_thetaSphere_ising_eq_toEuclideanCLM 2, ← map_mul, Matrix.submatrix_mul_equiv,
    toEuclideanCLM_submatrix_apply, isingMatrix_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₀ _ => ?_
  rw [Matrix.of_apply, sum_isingCount_mul_isingCoeff_one_two t₂ t₀]
  push_cast
  ring

/-- The ground state is not zero: its coefficient at the vacuum configuration is `1`. -/
theorem isingGroundState_ne_zero : isingGroundState ≠ 0 := by
  intro h
  have h1 := congrArg (fun ψ : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) →
    ising.SiteBasis thetaSphere x) => ψ.ofLp (isingConfigEquiv
      (Anyon.Ising.one, Anyon.Ising.one, Anyon.Ising.one))) h
  simp only [isingGroundState_apply] at h1
  have h2 : isingWeight (Anyon.Ising.one, Anyon.Ising.one, Anyon.Ising.one) = 1 := by
    simp [isingWeight, Anyon.Ising.fusion, qdim_ising]
  rw [h2] at h1
  simp at h1

/-- The ground space of the Levin–Wen Hamiltonian of the Ising theory on the theta graph on the
sphere is the line spanned by the vector with the coefficients `√(d_a d_b d_c)` on the
labellings of the three edges that obey the fusion rule, and zero on the others. The
Hamiltonian is minus the sum of the two vertex projections and the three plaquette operators,
which are orthogonal projections, and this is the line of their common fixed vectors. -/
theorem groundSpace_levinWenHamiltonian_ising_thetaSphere :
    Quantum.groundSpace
        (ising.levinWenHamiltonian thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩) =
      Submodule.span ℂ {isingGroundState} := by
  apply SetLike.coe_injective
  rw [coe_groundSpace_levinWenHamiltonian_of_fixed ising thetaSphere _
    star_plaquetteOp_thetaSphere_ising plaquetteOp_thetaSphere_ising_mul_self
    isingGroundState_ne_zero vertexProj_thetaSphere_ising_groundState
    plaquetteOp_thetaSphere_ising_groundState]
  ext ψ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨-, hp⟩
    exact ⟨_, (eq_smul_isingGroundState ψ (hp 1) (hp 2)).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun v => by rw [map_smul, vertexProj_thetaSphere_ising_groundState v],
      fun p => by rw [map_smul, plaquetteOp_thetaSphere_ising_groundState p]⟩

/-- The ground space of the Levin–Wen Hamiltonian of the Ising theory on the theta graph on the
sphere has dimension one: on the sphere the model has a unique ground state. -/
theorem finrank_groundSpace_levinWenHamiltonian_ising_thetaSphere :
    Module.finrank ℂ (Quantum.groundSpace
      (ising.levinWenHamiltonian thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩)) = 1 := by
  rw [groundSpace_levinWenHamiltonian_ising_thetaSphere]
  exact finrank_span_singleton isingGroundState_ne_zero

end IsingGroundSpace

/-! ### The Fibonacci code on the theta graph -/

section BlockMatrix

variable {κ β : Type*} [Fintype κ] [DecidableEq β]

/-- The real symmetric matrix with the entry `W t' W t g(o)` between two indices `t'`, `t` with
the same value `o` of `O`, and zero between two indices with different values. -/
noncomputable def blockMatrix (W : κ → ℝ) (O : κ → β) (g : β → ℝ) : Matrix κ κ ℂ :=
  Matrix.of fun t' t => if O t' = O t then ((W t' * W t * g (O t) : ℝ) : ℂ) else 0

/-- The product of two such matrices with the same weights. -/
theorem blockMatrix_mul (W : κ → ℝ) (O O' : κ → β) (g g' : β → ℝ) :
    blockMatrix W O g * blockMatrix W O' g' = Matrix.of fun t₂ t₀ =>
      ((W t₂ * W t₀ * (g (O t₂) * g' (O' t₀) *
        ∑ t₁, if O t₁ = O t₂ ∧ O' t₁ = O' t₀ then W t₁ ^ 2 else 0) : ℝ) : ℂ) := by
  ext t₂ t₀
  rw [Matrix.mul_apply]
  simp only [blockMatrix, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  by_cases h1 : O t₁ = O t₂
  · by_cases h2 : O' t₁ = O' t₀
    · rw [if_pos h1.symm, if_pos h2, if_pos ⟨h1, h2⟩, h1]
      push_cast
      ring
    · rw [if_neg h2, if_neg fun h : O t₁ = O t₂ ∧ O' t₁ = O' t₀ => h2 h.2]
      simp
  · rw [if_neg fun h : O t₂ = O t₁ => h1 h.symm,
      if_neg fun h : O t₁ = O t₂ ∧ O' t₁ = O' t₀ => h1 h.1]
    simp

/-- Such a matrix is idempotent when the squares of the weights of each block sum to the
inverse of its factor. -/
theorem blockMatrix_mul_self (W : κ → ℝ) (O : κ → β) (g : β → ℝ)
    (hS : ∀ t, g (O t) * ∑ t₁, (if O t₁ = O t then W t₁ ^ 2 else 0) = 1) :
    blockMatrix W O g * blockMatrix W O g = blockMatrix W O g := by
  rw [blockMatrix_mul]
  ext t₂ t₀
  rw [Matrix.of_apply, blockMatrix, Matrix.of_apply]
  by_cases h : O t₂ = O t₀
  · rw [if_pos h, h]
    have hsum : (∑ t₁, if O t₁ = O t₀ ∧ O t₁ = O t₀ then W t₁ ^ 2 else 0) =
        ∑ t₁, if O t₁ = O t₀ then W t₁ ^ 2 else 0 :=
      Finset.sum_congr rfl fun t₁ _ => if_congr and_self_iff rfl rfl
    rw [hsum, mul_assoc (g (O t₀)), hS t₀, mul_one]
  · rw [if_neg h, Finset.sum_eq_zero fun t₁ _ => if_neg fun h' => h (h'.1.symm.trans h'.2)]
    simp

/-- The product of two such matrices is a multiple of the matrix with the entries `W t' W t`
when the sums of the squares of the weights over the intersections of their blocks are
proportional to the inverses of the products of their factors. -/
theorem blockMatrix_mul_of_sum (W : κ → ℝ) (O O' : κ → β) (g g' : β → ℝ) (γ : ℝ)
    (hC : ∀ t₂ t₀, g (O t₂) * g' (O' t₀) *
      ∑ t₁, (if O t₁ = O t₂ ∧ O' t₁ = O' t₀ then W t₁ ^ 2 else 0) = γ) :
    blockMatrix W O g * blockMatrix W O' g' =
      Matrix.of fun t₂ t₀ => ((W t₂ * W t₀ * γ : ℝ) : ℂ) := by
  rw [blockMatrix_mul]
  ext t₂ t₀
  rw [Matrix.of_apply, Matrix.of_apply, hC]

omit [Fintype κ] in
/-- Such a matrix is Hermitian. -/
theorem blockMatrix_conjTranspose (W : κ → ℝ) (O : κ → β) (g : β → ℝ) :
    (blockMatrix W O g).conjTranspose = blockMatrix W O g := by
  ext t t'
  rw [Matrix.conjTranspose_apply, blockMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases h : O t' = O t
  · rw [if_pos h, if_pos h.symm, Complex.star_def, Complex.conj_ofReal, h, mul_comm (W t')]
  · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

/-- Such a matrix fixes the vector of the weights when the squares of the weights of each block
sum to the inverse of its factor. -/
theorem blockMatrix_mulVec (W : κ → ℝ) (O : κ → β) (g : β → ℝ)
    (hS : ∀ t, g (O t) * ∑ t₁, (if O t₁ = O t then W t₁ ^ 2 else 0) = 1) (t : κ) :
    ∑ t₁, blockMatrix W O g t t₁ * ((W t₁ : ℝ) : ℂ) = ((W t : ℝ) : ℂ) := by
  simp only [blockMatrix, Matrix.of_apply]
  have hterm : ∀ t₁, (if O t = O t₁ then ((W t * W t₁ * g (O t₁) : ℝ) : ℂ) else 0) *
      ((W t₁ : ℝ) : ℂ) = ((W t * g (O t) * (if O t₁ = O t then W t₁ ^ 2 else 0) : ℝ) : ℂ) := by
    intro t₁
    by_cases h : O t₁ = O t
    · rw [if_pos h.symm, if_pos h, h]
      push_cast
      ring
    · rw [if_neg fun h' => h h'.symm, if_neg h]
      simp
  rw [Finset.sum_congr rfl fun t₁ _ => hterm t₁, ← Complex.ofReal_sum, ← Finset.mul_sum,
    mul_assoc, hS t, mul_one]

end BlockMatrix

section FibonacciFaces

/-- A splitting space of the Fibonacci theory has at most one basis vector. -/
theorem card_V_fibonacci_le_one (a b c : Bool) : Fintype.card (fibonacci.V a b c) ≤ 1 :=
  Fintype.card_le_one_iff_subsingleton.2 (subsingleton_V_fibonacci a b c)

/-- The configuration of the Fibonacci theory on the theta graph with the labels `a`, `b`, `c` on
the edges `1`, `0`, `2`. The labels are their own duals, so both darts of an edge carry its
label; the theory has no fusion multiplicities, so the vertices are blank. -/
def fibonacciConfig (a b c : Bool) : (x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x
  | Sum.inl e => ⟨fun _ => ![b, a, c] e, fun _ => rfl⟩
  | Sum.inr _ => none

/-- The configurations of the Fibonacci theory on the theta graph are the labellings of its
three edges: one qubit on each edge, as in the source. -/
theorem bijective_fibonacciConfig :
    Function.Bijective fun t : Bool × Bool × Bool => fibonacciConfig t.1 t.2.1 t.2.2 := by
  constructor
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have h1 := congrArg (fun c => fibonacci.dartLabel thetaSphere c 1) h
    have h0 := congrArg (fun c => fibonacci.dartLabel thetaSphere c 0) h
    have h5 := congrArg (fun c => fibonacci.dartLabel thetaSphere c 5) h
    exact Prod.ext h1 (Prod.ext h0 h5)
  · intro c
    refine ⟨(fibonacci.dartLabel thetaSphere c 1, fibonacci.dartLabel thetaSphere c 0,
      fibonacci.dartLabel thetaSphere c 5), ?_⟩
    refine config_ext fibonacci thetaSphere ![0, 1, 5] (by decide) (fun e => ?_) fun v => ?_
    · fin_cases e <;> rfl
    · exact (subsingleton_siteBasis_vertex fibonacci thetaSphere card_V_fibonacci_le_one v).elim
        _ _

/-- The labels that the edges of the theta graph show at the roots `2` and `5` of its two
vertices in the configuration `fibonacciConfig a b c`. -/
theorem stateLabels_fibonacciConfig (a b c : Bool) (r : Fin 6) (hr : r = 2 ∨ r = 5) :
    fibonacci.stateLabels thetaSphere ![0, 1, 5] (fibonacciConfig a b c) r = (a, b, c) := by
  rcases hr with rfl | rfl
  · unfold stateLabels
    rw [if_neg (by decide)]
    rfl
  · unfold stateLabels
    rw [if_pos (by decide)]
    rfl

/-- The state of the configuration `fibonacciConfig a b c` at the roots of the two vertices. -/
theorem isStateAt_fibonacciConfig {a b c : Bool} (h : Anyon.fibN a b c) (r : Fin 6)
    (hr : r = 2 ∨ r = 5) :
    fibonacci.IsStateAt thetaSphere ![0, 1, 5] (fibonacciConfig a b c) r ⟨a, b, c, PLift.up h⟩ :=
  (isStateAt_iff_of_card_le_one fibonacci thetaSphere card_V_fibonacci_le_one _ _ _ _).2
    (stateLabels_fibonacciConfig a b c r hr).symm

/-- The configuration `fibonacciConfig a b c` is admissible at a vertex of the theta graph
exactly when `c` occurs in the fusion of `a` and `b`. -/
theorem isAdmissibleAt_fibonacciConfig (a b c : Bool) (v : Fin 2) :
    fibonacci.IsAdmissibleAt thetaSphere ![0, 1, 5] (fibonacciConfig a b c) v ↔
      Anyon.fibN a b c := by
  unfold IsAdmissibleAt
  constructor
  · intro h
    obtain ⟨r, hr, hv, hroot⟩ := (by decide : ∀ v : Fin 2, ∃ r : Fin 6, (r = 2 ∨ r = 5) ∧
      thetaSphere.vert r = v ∧ thetaSphere.IsRoot ![0, 1, 5] r) v
    obtain ⟨x, hx⟩ := h r hv (Or.inl hroot)
    rw [isStateAt_iff_of_card_le_one fibonacci thetaSphere card_V_fibonacci_le_one,
      stateLabels_fibonacciConfig a b c r hr, Prod.mk.injEq, Prod.mk.injEq] at hx
    obtain ⟨g1, g2, g3⟩ := hx
    rw [← g1, ← g2, ← g3]
    exact x.2.2.2.down
  · intro h r hr hroot
    have hr2 : r = 2 ∨ r = 5 := by
      rcases hroot with hroot | hno
      · exact (by decide : ∀ r : Fin 6, thetaSphere.IsRoot ![0, 1, 5] r → r = 2 ∨ r = 5) r hroot
      · exact absurd hno ((by decide : ∀ v : Fin 2, ¬ ∀ r' : Fin 6, thetaSphere.vert r' = v →
          ¬ thetaSphere.IsRoot ![0, 1, 5] r') v)
    exact ⟨_, isStateAt_fibonacciConfig h r hr2⟩


/-- The corner matrix of a vertex of the theta graph for the fusions `Ψ` of a loop of the
Fibonacci theory into the three edges: the edge `1` is the first leg, the edge `0` the second
leg and the edge `2` the root of both vertices. -/
noncomputable def fibonacciMove (s : Bool)
    (Ψ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
      Option (Σ x x', fibonacci.V x (fibonacci.dual s) x')) :
    Matrix (Σ a b c, fibonacci.V a b c) (Σ a b c, fibonacci.V a b c) ℂ :=
  fibonacci.moveR s (Ψ 0).2 (Ψ 2).2 * fibonacci.moveMid s (Ψ 1).2 (Ψ 0).1 *
    fibonacci.moveL s (Ψ 1).1 (Ψ 2).1

/-- The sum over the fusions of a loop with label `s` in the face `p` of the theta graph into
the sides of the face, from the labels `a`, `b`, `c` of the edges `1`, `0`, `2` to the labels
`a'`, `b'`, `c'`, of the entry of the corner matrix times its conjugate, one for each vertex. -/
noncomputable def fibonacciLoopSum (p : Fin 3) (s a b c a' b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c') : ℂ :=
  ∑ Ψ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
      Option (Σ x x', fibonacci.V x (fibonacci.dual s) x'),
    if ∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = p) ∧
        ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = p) ∧
          fibonacci.FusesTo s (Ψ e).1 (Ψ e).2 (![b, a, c] e) (![b', a', c'] e) then
      fibonacciMove s Ψ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩ *
        star (fibonacciMove s Ψ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c, PLift.up h⟩)
    else 0

/-- The sum `fibonacciLoopSum` for the face `2`, which lies on the right of the edges `0` and
`2`: it vanishes unless the labels `b`, `c` of these edges become `b'`, `c'` by the fusion of
`s` and the label `a` of the edge `1` stays. At both vertices the loop crosses the corner
between the second leg and the root, and the sum is the square of the ratio of the vertex
weights times the squared absolute value of the F-symbol `F^{a b s}_{c'}` between the inner
labels `c` and `b'`. -/
theorem fibonacciLoopSum_two (s a b c a' b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c') :
    fibonacciLoopSum 2 s a b c a' b' c' h h' =
      if a' = a ∧ Anyon.fibN b s b' ∧ Anyon.fibN c s c' then
        (((fibonacci.vertexWeight a b c / fibonacci.vertexWeight a b' c') ^ 2 : ℝ) : ℂ) *
          (star (Anyon.fibF a b s c' c b') * Anyon.fibF a b s c' c b')
      else 0 := by
  unfold fibonacciLoopSum
  by_cases hlab : a' = a ∧ Anyon.fibN b s b' ∧ Anyon.fibN c s c'
  · obtain ⟨rfl, hb, hc⟩ := hlab
    rw [if_pos ⟨rfl, hb, hc⟩]
    set Ψ₀ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x') :=
      ![(none, some ⟨b, b', PLift.up hb⟩), (none, none), (none, some ⟨c, c', PLift.up hc⟩)]
      with hΨ₀
    have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x'),
        (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
            fibonacci.FusesTo s (Ψ e).1 (Ψ e).2 (![b, a', c] e) (![b', a', c'] e)) → Ψ = Ψ₀ := by
      intro Ψ hΨ
      funext e
      fin_cases e
      · obtain ⟨h1, h2, h3⟩ := hΨ 0
        have hn : (Ψ 0).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
      · obtain ⟨h1, h2, -⟩ := hΨ 1
        refine Prod.ext ?_ ?_
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      · obtain ⟨h1, h2, h3⟩ := hΨ 2
        have hn : (Ψ 2).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
    have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 2) ∧
        ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 2) ∧
          fibonacci.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (![b, a', c] e) (![b', a', c'] e) := by
      intro e
      fin_cases e
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
          iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
    refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun hΨ => hne (huniq Ψ hΨ))).trans ?_
    rw [if_pos hcond]
    have hM : fibonacciMove s Ψ₀ ⟨a', b', c', PLift.up h'⟩ ⟨a', b, c, PLift.up h⟩ =
        ((fibonacci.vertexWeight a' b c / fibonacci.vertexWeight a' b' c' : ℝ) : ℂ) *
          Anyon.fibF a' b s c' c b' := by
      unfold fibonacciMove
      change (fibonacci.moveR s (some ⟨b, b', PLift.up hb⟩) (some ⟨c, c', PLift.up hc⟩) *
        fibonacci.moveMid s none none * fibonacci.moveL s none none) _ _ = _
      rw [show fibonacci.moveMid s none none = 1 from rfl,
        show fibonacci.moveL s none none = 1 from rfl, mul_one, mul_one]
      exact moveR_apply fibonacci s (a := a') (PLift.up hb) (PLift.up hc) (PLift.up h)
        (PLift.up h')
    rw [hM, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  · rw [if_neg hlab]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hlab ⟨?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hΨ 1
      have hn1 : (Ψ 1).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      have hn2 : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      rw [hn1, hn2] at h3
      exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := hΨ 0
      have hn : (Ψ 0).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down
    · obtain ⟨h1, h2, h3⟩ := hΨ 2
      have hn : (Ψ 2).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down


/-- The sum `fibonacciLoopSum` for the face `0`, which lies on the left of the edge `0` and on
the right of the edge `1`: it vanishes unless the labels `a`, `b` of these edges become `a'`,
`b'` by the fusion of `s` and the label `c` of the edge `2` stays. At both vertices the loop
crosses the corner between the two legs, where it turns around, and the sum is the square of
the ratio of the vertex weights times `d_s` times the squared absolute values of the F-symbol
`F^{s s b}_b` of the turn, between the inner labels `1` and `b'`, and of the F-symbol
`F^{a s b'}_c` between the inner labels `a'` and `b`. -/
theorem fibonacciLoopSum_zero (s a b c a' b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c') :
    fibonacciLoopSum 0 s a b c a' b' c' h h' =
      if c' = c ∧ Anyon.fibN a s a' ∧ Anyon.fibN s b b' then
        (((fibonacci.vertexWeight a b c / fibonacci.vertexWeight a' b' c) ^ 2 *
            fibonacci.qdim s : ℝ) : ℂ) *
          ((star (Anyon.fibF s s b b false b') * Anyon.fibF s s b b false b') *
            (star (Anyon.fibF a s b' c a' b) * Anyon.fibF a s b' c a' b))
      else 0 := by
  unfold fibonacciLoopSum
  by_cases hlab : c' = c ∧ Anyon.fibN a s a' ∧ Anyon.fibN s b b'
  · obtain ⟨rfl, ha, hb⟩ := hlab
    rw [if_pos ⟨rfl, ha, hb⟩]
    set Ψ₀ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x') :=
      ![(some ⟨b, b', PLift.up hb⟩, none), (none, some ⟨a, a', PLift.up ha⟩), (none, none)]
      with hΨ₀
    have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x'),
        (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
            fibonacci.FusesTo s (Ψ e).1 (Ψ e).2 (![b, a, c'] e) (![b', a', c'] e)) → Ψ = Ψ₀ := by
      intro Ψ hΨ
      funext e
      fin_cases e
      · obtain ⟨h1, h2, h3⟩ := hΨ 0
        have hn : (Ψ 0).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hψ hn
      · obtain ⟨h1, h2, h3⟩ := hΨ 1
        have hn : (Ψ 1).1 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
        rw [hχ, hn] at h3
        obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hn hχ
      · obtain ⟨h1, h2, -⟩ := hΨ 2
        refine Prod.ext ?_ ?_
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
    have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 0) ∧
        ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 0) ∧
          fibonacci.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (![b, a, c'] e) (![b', a', c'] e) := by
      intro e
      fin_cases e
      · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide), iff_of_true rfl (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
          iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
    refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun hΨ => hne (huniq Ψ hΨ))).trans ?_
    rw [if_pos hcond]
    have hb' : Anyon.fibN s b' b :=
      (by decide : ∀ s b b' : Bool, Anyon.fibN s b b' → Anyon.fibN s b' b) s b b' hb
    have hsub : Subsingleton (fibonacci.V (fibonacci.dual s) b' b) :=
      inferInstanceAs (Subsingleton (PLift _))
    have hM : fibonacciMove s Ψ₀ ⟨a', b', c', PLift.up h'⟩ ⟨a, b, c', PLift.up h⟩ =
        ((fibonacci.vertexWeight a b c' / fibonacci.vertexWeight a' b' c' *
            √(fibonacci.qdim s) : ℝ) : ℂ) *
          (Anyon.fibF s s b b false b' * star (Anyon.fibF a s b' c' a' b)) := by
      unfold fibonacciMove
      change (fibonacci.moveR s none none *
        fibonacci.moveMid s (some ⟨a, a', PLift.up ha⟩) (some ⟨b, b', PLift.up hb⟩) *
          fibonacci.moveL s none none) _ _ = _
      rw [show fibonacci.moveR s none none = 1 from rfl,
        show fibonacci.moveL s none none = 1 from rfl, one_mul, mul_one]
      refine (moveMid_apply fibonacci s (c := c') (PLift.up ha) (PLift.up hb) (PLift.up h)
        (PLift.up h')).trans ?_
      have hsum : ∀ f : fibonacci.V (fibonacci.dual s) b' b → ℂ, ∑ χ, f χ = f (PLift.up hb') :=
        fun f => Fintype.sum_subsingleton f _
      rw [hsum]
      rfl
    have hd : ((√(fibonacci.qdim s) : ℝ) : ℂ) * ((√(fibonacci.qdim s) : ℝ) : ℂ) =
        ((fibonacci.qdim s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_trans zero_le_one (BasicTest.one_le_qdim fibonacci s))]
    rw [hM]
    generalize Anyon.fibF s s b b false b' = F₁
    generalize Anyon.fibF a s b' c' a' b = F₂
    generalize fibonacci.vertexWeight a b c' / fibonacci.vertexWeight a' b' c' = w
    rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    push_cast
    linear_combination (w : ℂ) ^ 2 * (F₁ * (starRingEnd ℂ) F₂ * ((starRingEnd ℂ) F₁ * F₂)) * hd
  · rw [if_neg hlab]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hlab ⟨?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hΨ 2
      have hn1 : (Ψ 2).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      have hn2 : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      rw [hn1, hn2] at h3
      exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := hΨ 1
      have hn : (Ψ 1).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      obtain ⟨⟨x, x', χ⟩, hχ⟩ := Option.isSome_iff_exists.1 (h2.2 (by decide))
      rw [hχ, hn] at h3
      obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact χ.down
    · obtain ⟨h1, h2, h3⟩ := hΨ 0
      have hn : (Ψ 0).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨g1, g2⟩ : b = x ∧ b' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact ψ.down

/-- The sum `fibonacciLoopSum` for the face `1`, which lies on the left of the edges `1` and
`2`: it vanishes unless the labels `a`, `c` of these edges become `a'`, `c'` by the fusion of
`s` and the label `b` of the edge `0` stays. At both vertices the loop crosses the corner
between the first leg and the root, and the sum is the square of the ratio of the vertex
weights times the squared absolute value of the F-symbol `F^{s a b}_{c'}` between the inner
labels `a'` and `c`. -/
theorem fibonacciLoopSum_one (s a b c a' b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c') :
    fibonacciLoopSum 1 s a b c a' b' c' h h' =
      if b' = b ∧ Anyon.fibN s a a' ∧ Anyon.fibN s c c' then
        (((fibonacci.vertexWeight a b c / fibonacci.vertexWeight a' b c') ^ 2 : ℝ) : ℂ) *
          (star (Anyon.fibF s a b c' a' c) * Anyon.fibF s a b c' a' c)
      else 0 := by
  unfold fibonacciLoopSum
  by_cases hlab : b' = b ∧ Anyon.fibN s a a' ∧ Anyon.fibN s c c'
  · obtain ⟨rfl, ha, hc⟩ := hlab
    rw [if_pos ⟨rfl, ha, hc⟩]
    set Ψ₀ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x') :=
      ![(none, none), (some ⟨a, a', PLift.up ha⟩, none), (some ⟨c, c', PLift.up hc⟩, none)]
      with hΨ₀
    have huniq : ∀ Ψ : Fin 3 → Option (Σ x x', fibonacci.V s x x') ×
        Option (Σ x x', fibonacci.V x (fibonacci.dual s) x'),
        (∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
            fibonacci.FusesTo s (Ψ e).1 (Ψ e).2 (![b', a, c] e) (![b', a', c'] e)) → Ψ = Ψ₀ := by
      intro Ψ hΨ
      funext e
      fin_cases e
      · obtain ⟨h1, h2, -⟩ := hΨ 0
        refine Prod.ext ?_ ?_
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
        · exact Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      · obtain ⟨h1, h2, h3⟩ := hΨ 1
        have hn : (Ψ 1).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hψ hn
      · obtain ⟨h1, h2, h3⟩ := hΨ 2
        have hn : (Ψ 2).2 = none :=
          Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
        obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
        rw [hψ, hn] at h3
        obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
        subst g1 g2
        exact Prod.ext hψ hn
    have hcond : ∀ e, ((Ψ₀ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = 1) ∧
        ((Ψ₀ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = 1) ∧
          fibonacci.FusesTo s (Ψ₀ e).1 (Ψ₀ e).2 (![b', a, c] e) (![b', a', c'] e) := by
      intro e
      fin_cases e
      · exact ⟨iff_of_false (by simp [hΨ₀]) (by decide),
          iff_of_false (by simp [hΨ₀]) (by decide), rfl⟩
      · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
          rfl, rfl⟩
      · exact ⟨iff_of_true rfl (by decide), iff_of_false (by simp [hΨ₀]) (by decide),
          rfl, rfl⟩
    refine (Finset.sum_eq_single_of_mem Ψ₀ (Finset.mem_univ _)
      (fun Ψ _ hne => if_neg fun hΨ => hne (huniq Ψ hΨ))).trans ?_
    rw [if_pos hcond]
    have hM : fibonacciMove s Ψ₀ ⟨a', b', c', PLift.up h'⟩ ⟨a, b', c, PLift.up h⟩ =
        ((fibonacci.vertexWeight a b' c / fibonacci.vertexWeight a' b' c' : ℝ) : ℂ) *
          star (Anyon.fibF s a b' c' a' c) := by
      unfold fibonacciMove
      change (fibonacci.moveR s none none * fibonacci.moveMid s none none *
        fibonacci.moveL s (some ⟨a, a', PLift.up ha⟩) (some ⟨c, c', PLift.up hc⟩)) _ _ = _
      rw [show fibonacci.moveR s none none = 1 from rfl,
        show fibonacci.moveMid s none none = 1 from rfl, one_mul, one_mul]
      exact moveL_apply fibonacci s (b := b') (PLift.up ha) (PLift.up hc) (PLift.up h)
        (PLift.up h')
    rw [hM, star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  · rw [if_neg hlab]
    refine Finset.sum_eq_zero fun Ψ _ => if_neg fun hΨ => hlab ⟨?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hΨ 0
      have hn1 : (Ψ 0).1 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h1.1 hs) (by decide)
      have hn2 : (Ψ 0).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      rw [hn1, hn2] at h3
      exact h3.symm
    · obtain ⟨h1, h2, h3⟩ := hΨ 1
      have hn : (Ψ 1).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨g1, g2⟩ : a = x ∧ a' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact ψ.down
    · obtain ⟨h1, h2, h3⟩ := hΨ 2
      have hn : (Ψ 2).2 = none :=
        Option.not_isSome_iff_eq_none.1 fun hs => absurd (h2.1 hs) (by decide)
      obtain ⟨⟨x, x', ψ⟩, hψ⟩ := Option.isSome_iff_exists.1 (h1.2 (by decide))
      rw [hψ, hn] at h3
      obtain ⟨g1, g2⟩ : c = x ∧ c' = x' := ⟨h3.1.symm, h3.2.symm⟩
      subst g1 g2
      exact ψ.down



/-- The squared absolute values of the F-symbols of the Fibonacci theory: `φ⁻²` for the two
diagonal entries of the matrix of `τ τ τ` with total charge `τ`, `φ⁻¹` for the other two, and
`1` for every other admissible entry. -/
theorem normSq_fibF (a b c u e f : Bool) :
    Complex.normSq (Anyon.fibF a b c u e f) =
      if Anyon.fibN a b e ∧ Anyon.fibN e c u ∧ Anyon.fibN b c f ∧ Anyon.fibN a f u then
        if a = true ∧ b = true ∧ c = true ∧ u = true then
          if e = f then Real.goldenRatio⁻¹ ^ 2 else Real.goldenRatio⁻¹
        else 1
      else 0 := by
  have hφ : (0 : ℝ) ≤ Real.goldenRatio := Real.goldenRatio_pos.le
  unfold Anyon.fibF
  generalize Real.goldenRatio = g at hφ ⊢
  have hs : √g * √g = g := Real.mul_self_sqrt hφ
  split_ifs with h1 h2 h3 h4 h5 <;>
    first
      | (simp [sq, hs]; done)
      | (exfalso; cases e <;> cases f <;> simp_all)

theorem sum_qdim_mul_normSq_fibF_two (a b c b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a b' c') :
    ∑ s, fibonacci.qdim s * (if Anyon.fibN b s b' ∧ Anyon.fibN c s c' then
      Complex.normSq (Anyon.fibF a b s c' c b') else 0) =
        fibonacci.qdim c * fibonacci.qdim b' / fibonacci.qdim a := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  simp only [normSq_fibF, qdim_fibonacci, Fintype.sum_bool]
  generalize Real.goldenRatio = g at hsq hpos ⊢
  revert h h'
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * hsq
  cases a <;> cases b <;> cases c <;> cases b' <;> cases c' <;> simp [Anyon.fibN] <;>
    field_simp <;> linarith

theorem sum_qdim_mul_normSq_fibF_one (a b c a' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b c') :
    ∑ s, fibonacci.qdim s * (if Anyon.fibN s a a' ∧ Anyon.fibN s c c' then
      Complex.normSq (Anyon.fibF s a b c' a' c) else 0) =
        fibonacci.qdim c * fibonacci.qdim a' / fibonacci.qdim b := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  simp only [normSq_fibF, qdim_fibonacci, Fintype.sum_bool]
  generalize Real.goldenRatio = g at hsq hpos ⊢
  revert h h'
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * hsq
  cases a <;> cases b <;> cases c <;> cases a' <;> cases c' <;> simp [Anyon.fibN] <;>
    field_simp <;> linarith

theorem sum_qdim_mul_normSq_fibF_zero (a b c a' b' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c) :
    ∑ s, fibonacci.qdim s * (if Anyon.fibN a s a' ∧ Anyon.fibN s b b' then
      fibonacci.qdim s * (Complex.normSq (Anyon.fibF s s b b false b') *
        Complex.normSq (Anyon.fibF a s b' c a' b)) else 0) =
        fibonacci.qdim a' * fibonacci.qdim b' / fibonacci.qdim c := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  simp only [normSq_fibF, qdim_fibonacci, Fintype.sum_bool]
  generalize Real.goldenRatio = g at hsq hpos ⊢
  revert h h'
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * hsq
  have h4 : g ^ 4 = 3 * g + 2 := by linear_combination (g ^ 2 + g + 2) * hsq
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> simp [Anyon.fibN] <;>
    field_simp <;> linarith


/-- The matrix entry of `B_p^s` of the Fibonacci theory on the theta graph, from the labels
`a`, `b`, `c` of the edges `1`, `0`, `2` to the labels `a'`, `b'`, `c'`, for the faces `0`, `1`,
`2`: the label of the edge that is not a side of the face stays, the other two labels change by
the fusion of `s`, both labellings obey the fusion rule, and the entry is the square of the
ratio of the vertex weights times the squared absolute value of one F-symbol; at the face `0`,
where the loop turns around at both vertices, times `d_s` and the squared absolute value of the
F-symbol of the turn. -/
noncomputable def fibonacciLoopEntry (p : Fin 3) (s a b c a' b' c' : Bool) : ℝ :=
  ![if Anyon.fibN a b c ∧ c' = c ∧ Anyon.fibN a s a' ∧ Anyon.fibN s b b' ∧
        Anyon.fibN a' b' c then
      (fibonacci.vertexWeight a b c / fibonacci.vertexWeight a' b' c) ^ 2 * fibonacci.qdim s *
        (Complex.normSq (Anyon.fibF s s b b false b') *
          Complex.normSq (Anyon.fibF a s b' c a' b))
    else 0,
    if Anyon.fibN a b c ∧ b' = b ∧ Anyon.fibN s a a' ∧ Anyon.fibN s c c' ∧
        Anyon.fibN a' b c' then
      (fibonacci.vertexWeight a b c / fibonacci.vertexWeight a' b c') ^ 2 *
        Complex.normSq (Anyon.fibF s a b c' a' c)
    else 0,
    if Anyon.fibN a b c ∧ a' = a ∧ Anyon.fibN b s b' ∧ Anyon.fibN c s c' ∧
        Anyon.fibN a b' c' then
      (fibonacci.vertexWeight a b c / fibonacci.vertexWeight a b' c') ^ 2 *
        Complex.normSq (Anyon.fibF a b s c' c b')
    else 0] p

/-- The sum `fibonacciLoopSum` is the entry `fibonacciLoopEntry`, for each of the three faces. -/
theorem fibonacciLoopSum_eq (p : Fin 3) (s a b c a' b' c' : Bool) (h : Anyon.fibN a b c)
    (h' : Anyon.fibN a' b' c') :
    fibonacciLoopSum p s a b c a' b' c' h h' =
      ((fibonacciLoopEntry p s a b c a' b' c' : ℝ) : ℂ) := by
  match p with
  | 0 =>
    rw [fibonacciLoopSum_zero]
    change _ = ((ite _ _ _ : ℝ) : ℂ)
    by_cases hlab : c' = c ∧ Anyon.fibN a s a' ∧ Anyon.fibN s b b'
    · obtain ⟨rfl, ha, hb⟩ := hlab
      rw [if_pos ⟨rfl, ha, hb⟩, if_pos ⟨h, rfl, ha, hb, h'⟩]
      simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    · rw [if_neg hlab, if_neg fun hh => hlab ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩, Complex.ofReal_zero]
  | 1 =>
    rw [fibonacciLoopSum_one]
    change _ = ((ite _ _ _ : ℝ) : ℂ)
    by_cases hlab : b' = b ∧ Anyon.fibN s a a' ∧ Anyon.fibN s c c'
    · obtain ⟨rfl, ha, hc⟩ := hlab
      rw [if_pos ⟨rfl, ha, hc⟩, if_pos ⟨h, rfl, ha, hc, h'⟩]
      simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    · rw [if_neg hlab, if_neg fun hh => hlab ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩, Complex.ofReal_zero]
  | 2 =>
    rw [fibonacciLoopSum_two]
    change _ = ((ite _ _ _ : ℝ) : ℂ)
    by_cases hlab : a' = a ∧ Anyon.fibN b s b' ∧ Anyon.fibN c s c'
    · obtain ⟨rfl, hb, hc⟩ := hlab
      rw [if_pos ⟨rfl, hb, hc⟩, if_pos ⟨h, rfl, hb, hc, h'⟩]
      simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    · rw [if_neg hlab, if_neg fun hh => hlab ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1⟩, Complex.ofReal_zero]

/-- The entry `fibonacciLoopEntry` vanishes unless both labellings obey the fusion rule. -/
theorem fibonacciLoopEntry_eq_zero (p : Fin 3) (s a b c a' b' c' : Bool)
    (hf : ¬ (Anyon.fibN a b c ∧ Anyon.fibN a' b' c')) :
    fibonacciLoopEntry p s a b c a' b' c' = 0 := by
  match p with
  | 0 =>
    refine if_neg ?_
    rintro ⟨h1, rfl, -, -, h5⟩
    exact hf ⟨h1, h5⟩
  | 1 =>
    refine if_neg ?_
    rintro ⟨h1, rfl, -, -, h5⟩
    exact hf ⟨h1, h5⟩
  | 2 =>
    refine if_neg ?_
    rintro ⟨h1, rfl, -, -, h5⟩
    exact hf ⟨h1, h5⟩

/-- **The operators `B_p^s` of the Fibonacci theory on the theta graph.** Every matrix entry of
`B_p^s`, for each of the three faces and both labels `s`, between the labellings of the three
edges: the entry `fibonacciLoopEntry`, a product of squared absolute values of F-symbols and of
ratios of vertex weights. -/
theorem loopOp_thetaSphere_fibonacciConfig_apply (p : Fin 3) (s a b c a' b' c' : Bool) :
    (fibonacci.loopOp thetaSphere ![0, 1, 5] p s
      (EuclideanSpace.single (fibonacciConfig a b c) 1)).ofLp (fibonacciConfig a' b' c') =
      ((fibonacciLoopEntry p s a b c a' b' c' : ℝ) : ℂ) := by
  by_cases hf : Anyon.fibN a b c ∧ Anyon.fibN a' b' c'
  · obtain ⟨h, h'⟩ := hf
    rw [← fibonacciLoopSum_eq p s a b c a' b' c' h h']
    have hguard : ∀ d, thetaSphere.face d = p →
        fibonacci.IsAdmissibleAt thetaSphere ![0, 1, 5] (fibonacciConfig a b c)
          (thetaSphere.vert d) :=
      fun d _ => (isAdmissibleAt_fibonacciConfig a b c _).2 h
    have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
    have hp : ∀ r : Fin 6, ∃ d, thetaSphere.face d = p ∧
        thetaSphere.vert d = thetaSphere.vert r :=
      (by decide : ∀ p : Fin 3, ∀ r : Fin 6, ∃ d, thetaSphere.face d = p ∧
        thetaSphere.vert d = thetaSphere.vert r) p
    unfold loopOp fibonacciLoopSum
    rw [toEuclideanCLM_single]
    change (Matrix.of _) (fibonacciConfig a' b' c') (fibonacciConfig a b c) = _
    rw [Matrix.of_apply, if_pos hguard]
    refine Finset.sum_congr rfl fun Ψ _ => ?_
    have hiff : IsLoopFusion fibonacci thetaSphere ![0, 1, 5] p s (fibonacciConfig a b c)
        (fibonacciConfig a' b' c') Ψ ↔
        ∀ e, ((Ψ e).1.isSome ↔ thetaSphere.face (![0, 1, 5] e) = p) ∧
          ((Ψ e).2.isSome ↔ thetaSphere.face (thetaSphere.flip (![0, 1, 5] e)) = p) ∧
            fibonacci.FusesTo s (Ψ e).1 (Ψ e).2 (![b, a, c] e) (![b', a', c'] e) := by
      refine forall_congr' fun e => ?_
      fin_cases e <;> exact Iff.rfl
    simp only [hiff]
    split_ifs with hcond
    · rw [hroots, Finset.prod_pair (by decide), if_pos (hp 2), if_pos (hp 5)]
      refine (congrArg₂ (· * ·)
        (sum_isStateAt_of_card_le_one fibonacci thetaSphere card_V_fibonacci_le_one
          ![0, 1, 5] _ _ 2 (fibonacci.vertexMove s thetaSphere ![0, 1, 5] Ψ 2)
          (isStateAt_fibonacciConfig h' 2 (Or.inl rfl))
          (isStateAt_fibonacciConfig h 2 (Or.inl rfl)))
        (sum_isStateAt_of_card_le_one fibonacci thetaSphere card_V_fibonacci_le_one
          ![0, 1, 5] _ _ 5 (fibonacci.vertexMove s thetaSphere ![0, 1, 5] Ψ 5)
          (isStateAt_fibonacciConfig h' 5 (Or.inr rfl))
          (isStateAt_fibonacciConfig h 5 (Or.inr rfl)))).trans ?_
      have e1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 2) = 1 := by decide
      have e2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 2) = 0 := by decide
      have e3 : thetaSphere.edge 2 = 2 := by decide
      have f1 : thetaSphere.edge (thetaSphere.firstLeg ![0, 1, 5] 5) = 1 := by decide
      have f2 : thetaSphere.edge (thetaSphere.secondLeg ![0, 1, 5] 5) = 0 := by decide
      have f3 : thetaSphere.edge 5 = 2 := by decide
      have h2 : fibonacci.vertexMove s thetaSphere ![0, 1, 5] Ψ 2 = fibonacciMove s Ψ := by
        unfold vertexMove
        rw [if_neg (by decide), e1, e2, e3]
        rfl
      have h5 : fibonacci.vertexMove s thetaSphere ![0, 1, 5] Ψ 5 =
          (fibonacciMove s Ψ).map star := by
        unfold vertexMove
        rw [if_pos (by decide), f1, f2, f3]
        rfl
      rw [h2, h5, Matrix.map_apply]
    · rfl
  · rw [fibonacciLoopEntry_eq_zero p s a b c a' b' c' hf, Complex.ofReal_zero]
    by_cases h0 : Anyon.fibN a b c
    · have h1 : ¬ Anyon.fibN a' b' c' := fun h1 => hf ⟨h0, h1⟩
      have hroots : Finset.univ.filter (thetaSphere.IsRoot ![0, 1, 5]) = {2, 5} := by decide
      have hp : ∃ d, thetaSphere.face d = p ∧ thetaSphere.vert d = thetaSphere.vert 2 :=
        (by decide : ∀ p : Fin 3, ∃ d, thetaSphere.face d = p ∧
          thetaSphere.vert d = thetaSphere.vert 2) p
      unfold loopOp
      rw [toEuclideanCLM_single]
      change (Matrix.of _) (fibonacciConfig a' b' c') (fibonacciConfig a b c) = 0
      rw [Matrix.of_apply]
      split_ifs with hguard
      · refine Finset.sum_eq_zero fun Ψ _ => ?_
        split_ifs with hcond
        · rw [hroots, Finset.prod_pair (by decide), if_pos hp]
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ =>
            if_neg fun hst => h1 ?_) _
          have hx' := (isStateAt_iff_of_card_le_one fibonacci thetaSphere
            card_V_fibonacci_le_one _ _ _ _).1 hst.1
          rw [stateLabels_fibonacciConfig a' b' c' 2 (Or.inl rfl), Prod.mk.injEq,
            Prod.mk.injEq] at hx'
          obtain ⟨g1, g2, g3⟩ := hx'
          rw [← g1, ← g2, ← g3]
          exact x'.2.2.2.down
        · rfl
      · rfl
    · obtain ⟨d, hd⟩ : ∃ d, thetaSphere.face d = p :=
        (by decide : ∀ p : Fin 3, ∃ d, thetaSphere.face d = p) p
      rw [loopOp_single_of_not_isAdmissibleAt fibonacci thetaSphere ![0, 1, 5] p s _ d hd
        fun hadm => h0 ((isAdmissibleAt_fibonacciConfig a b c _).1 hadm)]
      rfl


/-- The square of the ratio of the weights of two vertex states. -/
theorem sq_vertexWeight_div {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    (a b c a' b' c' : M) :
    (T.vertexWeight a b c / T.vertexWeight a' b' c') ^ 2 =
      √(T.qdim a * T.qdim b * T.qdim c' / (T.qdim c * T.qdim a' * T.qdim b')) := by
  have hq : ∀ x, 0 < T.qdim x := fun x => lt_of_lt_of_le one_pos (BasicTest.one_le_qdim T x)
  have := hq a
  have := hq b
  have := hq c
  have := hq a'
  have := hq b'
  have := hq c'
  unfold vertexWeight
  rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
    ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- For nonnegative reals, `√X Z = √N / E` when `X Z² E² = N`. -/
theorem sqrt_mul_eq_sqrt_div {X Z N E : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hE : 0 < E)
    (h : X * Z ^ 2 * E ^ 2 = N) : √X * Z = √N / E := by
  rw [eq_div_iff hE.ne', ← h, Real.sqrt_mul (by positivity), Real.sqrt_mul hX, Real.sqrt_sq hZ,
    Real.sqrt_sq hE.le]

/-- For the Fibonacci theory on the theta graph, start from the labelling of the three edges by
the particle `τ` and let `B_p^τ` insert a loop `τ` in the face `1`, between the edges `1` and
`2`. The result is the same labelling with the coefficient `φ⁻²`, and the two labellings in
which one of these two edges carries the vacuum, each with the coefficient `φ^(-1/2)`: the
squared absolute values `φ⁻²`, `φ⁻¹` of the entries of the F-matrix of the source, times the
ratios of the vertex weights. -/
theorem loopOp_thetaSphere_fibonacci :
    fibonacci.loopOp thetaSphere ![0, 1, 5] 1 true
        (EuclideanSpace.single (fibonacciConfig true true true) 1) =
      ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) •
          EuclideanSpace.single (fibonacciConfig true true true) 1 +
        (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ) •
          (EuclideanSpace.single (fibonacciConfig false true true) 1 +
            EuclideanSpace.single (fibonacciConfig true true false) 1) := by
  ext c'
  obtain ⟨⟨a', b', c''⟩, rfl⟩ := bijective_fibonacciConfig.2 c'
  have hs : ∀ a b c : Bool, (EuclideanSpace.single (fibonacciConfig a b c) (1 : ℂ)).ofLp
      (fibonacciConfig a' b' c'') = if (a', b', c'') = (a, b, c) then 1 else 0 := fun a b c =>
    (PiLp.single_apply 2 ℂ _ _ _).trans
      (if_congr (bijective_fibonacciConfig.1.eq_iff (a := (a', b', c'')) (b := (a, b, c))) rfl rfl)
  change (fibonacci.loopOp thetaSphere ![0, 1, 5] 1 true
    (EuclideanSpace.single (fibonacciConfig true true true) 1)).ofLp (fibonacciConfig a' b' c'') =
    _
  rw [loopOp_thetaSphere_fibonacciConfig_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, hs, smul_eq_mul]
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  unfold fibonacciLoopEntry
  simp only [normSq_fibF, sq_vertexWeight_div, qdim_fibonacci]
  generalize Real.goldenRatio = g at hpos ⊢
  have hg0 : √g ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have r1 : √(g * g * g / (g * g)) * g⁻¹ = (√g)⁻¹ := by
    rw [show g * g * g / (g * g) = g by field_simp]
    field_simp
    exact Real.sq_sqrt hpos.le
  have r2 : √(g * g / (g * g * g)) = (√g)⁻¹ := by
    rw [show g * g / (g * g * g) = g⁻¹ by field_simp, Real.sqrt_inv]
  have r3 : √(g * g * g / (g * g * g)) * (g ^ 2)⁻¹ = (g ^ 2)⁻¹ := by
    rw [div_self (by positivity), Real.sqrt_one, one_mul]
  cases a' <;> cases b' <;> cases c'' <;> simp [Anyon.fibN] <;>
    first | exact_mod_cast r1 | exact_mod_cast r2 | exact_mod_cast r3

/-- The sum over `s` of `d_s` times the entry of `B_p^s` of the Fibonacci theory on the theta
graph between two labellings of the edges: `√(d_a d_b d_c d_a' d_b' d_c') / d_o²` if both obey
the fusion rule and have the same label `o` on the edge that is not a side of `p`, and zero if
not. -/
theorem sum_qdim_mul_fibonacciLoopEntry (p : Fin 3) (a b c a' b' c' : Bool) :
    ∑ s, fibonacci.qdim s * fibonacciLoopEntry p s a b c a' b' c' =
      if Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ ![c', b', a'] p = ![c, b, a] p then
        √(fibonacci.qdim a * fibonacci.qdim b * fibonacci.qdim c *
          (fibonacci.qdim a' * fibonacci.qdim b' * fibonacci.qdim c')) /
            fibonacci.qdim (![c, b, a] p) ^ 2
      else 0 := by
  have hq : ∀ x, 0 < fibonacci.qdim x := fun x =>
    lt_of_lt_of_le one_pos (BasicTest.one_le_qdim fibonacci x)
  have := hq a
  have := hq b
  have := hq c
  have := hq a'
  have := hq b'
  have := hq c'
  match p with
  | 0 =>
    by_cases hG : Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ c' = c
    · obtain ⟨h, h', rfl⟩ := hG
      rw [if_pos (show _ ∧ _ ∧ ![c', b', a'] (0 : Fin 3) = ![c', b, a] 0 from ⟨h, h', rfl⟩)]
      have hterm : ∀ s, fibonacci.qdim s * fibonacciLoopEntry 0 s a b c' a' b' c' =
          (fibonacci.vertexWeight a b c' / fibonacci.vertexWeight a' b' c') ^ 2 *
            (fibonacci.qdim s * (if Anyon.fibN a s a' ∧ Anyon.fibN s b b' then
              fibonacci.qdim s * (Complex.normSq (Anyon.fibF s s b b false b') *
                Complex.normSq (Anyon.fibF a s b' c' a' b)) else 0)) := by
        intro s
        by_cases hs : Anyon.fibN a s a' ∧ Anyon.fibN s b b'
        · rw [show fibonacciLoopEntry 0 s a b c' a' b' c' = _ from
            if_pos ⟨h, rfl, hs.1, hs.2, h'⟩, if_pos hs]
          ring
        · rw [show fibonacciLoopEntry 0 s a b c' a' b' c' = 0 from
            if_neg fun hh => hs ⟨hh.2.2.1, hh.2.2.2.1⟩, if_neg hs]
          ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum,
        sum_qdim_mul_normSq_fibF_zero a b c' a' b' h h', sq_vertexWeight_div]
      change _ = _ / fibonacci.qdim c' ^ 2
      refine sqrt_mul_eq_sqrt_div (by positivity) (by positivity) (by positivity) ?_
      field_simp
    · rw [if_neg (show ¬ (_ ∧ _ ∧ ![c', b', a'] (0 : Fin 3) = ![c, b, a] 0) from hG)]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show fibonacciLoopEntry 0 s a b c a' b' c' = 0 from
        if_neg fun hh => hG ⟨hh.1, by rw [hh.2.1]; exact hh.2.2.2.2, hh.2.1⟩, mul_zero]
  | 1 =>
    by_cases hG : Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ b' = b
    · obtain ⟨h, h', rfl⟩ := hG
      rw [if_pos (show _ ∧ _ ∧ ![c', b', a'] (1 : Fin 3) = ![c, b', a] 1 from ⟨h, h', rfl⟩)]
      have hterm : ∀ s, fibonacci.qdim s * fibonacciLoopEntry 1 s a b' c a' b' c' =
          (fibonacci.vertexWeight a b' c / fibonacci.vertexWeight a' b' c') ^ 2 *
            (fibonacci.qdim s * (if Anyon.fibN s a a' ∧ Anyon.fibN s c c' then
              Complex.normSq (Anyon.fibF s a b' c' a' c) else 0)) := by
        intro s
        by_cases hs : Anyon.fibN s a a' ∧ Anyon.fibN s c c'
        · rw [show fibonacciLoopEntry 1 s a b' c a' b' c' = _ from
            if_pos ⟨h, rfl, hs.1, hs.2, h'⟩, if_pos hs]
          ring
        · rw [show fibonacciLoopEntry 1 s a b' c a' b' c' = 0 from
            if_neg fun hh => hs ⟨hh.2.2.1, hh.2.2.2.1⟩, if_neg hs]
          ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum,
        sum_qdim_mul_normSq_fibF_one a b' c a' c' h h', sq_vertexWeight_div]
      change _ = _ / fibonacci.qdim b' ^ 2
      refine sqrt_mul_eq_sqrt_div (by positivity) (by positivity) (by positivity) ?_
      field_simp
    · rw [if_neg (show ¬ (_ ∧ _ ∧ ![c', b', a'] (1 : Fin 3) = ![c, b, a] 1) from hG)]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show fibonacciLoopEntry 1 s a b c a' b' c' = 0 from
        if_neg fun hh => hG ⟨hh.1, by rw [hh.2.1]; exact hh.2.2.2.2, hh.2.1⟩, mul_zero]
  | 2 =>
    by_cases hG : Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ a' = a
    · obtain ⟨h, h', rfl⟩ := hG
      rw [if_pos (show _ ∧ _ ∧ ![c', b', a'] (2 : Fin 3) = ![c, b, a'] 2 from ⟨h, h', rfl⟩)]
      have hterm : ∀ s, fibonacci.qdim s * fibonacciLoopEntry 2 s a' b c a' b' c' =
          (fibonacci.vertexWeight a' b c / fibonacci.vertexWeight a' b' c') ^ 2 *
            (fibonacci.qdim s * (if Anyon.fibN b s b' ∧ Anyon.fibN c s c' then
              Complex.normSq (Anyon.fibF a' b s c' c b') else 0)) := by
        intro s
        by_cases hs : Anyon.fibN b s b' ∧ Anyon.fibN c s c'
        · rw [show fibonacciLoopEntry 2 s a' b c a' b' c' = _ from
            if_pos ⟨h, rfl, hs.1, hs.2, h'⟩, if_pos hs]
          ring
        · rw [show fibonacciLoopEntry 2 s a' b c a' b' c' = 0 from
            if_neg fun hh => hs ⟨hh.2.2.1, hh.2.2.2.1⟩, if_neg hs]
          ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum,
        sum_qdim_mul_normSq_fibF_two a' b c b' c' h h', sq_vertexWeight_div]
      change _ = _ / fibonacci.qdim a' ^ 2
      refine sqrt_mul_eq_sqrt_div (by positivity) (by positivity) (by positivity) ?_
      field_simp
    · rw [if_neg (show ¬ (_ ∧ _ ∧ ![c', b', a'] (2 : Fin 3) = ![c, b, a] 2) from hG)]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show fibonacciLoopEntry 2 s a b c a' b' c' = 0 from
        if_neg fun hh => hG ⟨hh.1, by rw [hh.2.1]; exact hh.2.2.2.2, hh.2.1⟩, mul_zero]


/-- **The plaquette operators of the Fibonacci theory on the theta graph.** Every matrix entry
of `B_p`, for each of the three faces, between the labellings `(a, b, c)` and `(a', b', c')` of
the edges `1`, `0`, `2`: if both obey the fusion rule and have the same label `o` on the edge
that is not a side of `p`, the edge `2`, `0`, `1` for the face `0`, `1`, `2`, the entry is
`√(d_a d_b d_c d_a' d_b' d_c') / (D² d_o²)` with `D² = 1 + φ²`; every other entry vanishes. -/
theorem plaquetteOp_thetaSphere_fibonacciConfig_apply (p : Fin 3) (a b c a' b' c' : Bool) :
    (fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p
      (EuclideanSpace.single (fibonacciConfig a b c) 1)).ofLp (fibonacciConfig a' b' c') =
      if Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ ![c', b', a'] p = ![c, b, a] p then
        ((√(fibonacci.qdim a * fibonacci.qdim b * fibonacci.qdim c *
            (fibonacci.qdim a' * fibonacci.qdim b' * fibonacci.qdim c')) /
          ((1 + Real.goldenRatio ^ 2) * fibonacci.qdim (![c, b, a] p) ^ 2) : ℝ) : ℂ)
      else 0 := by
  have hD : (∑ s, fibonacci.qdim s * fibonacci.qdim s : ℝ) = 1 + Real.goldenRatio ^ 2 := by
    simp only [Fintype.sum_bool, qdim_fibonacci]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  unfold plaquetteOp
  rw [hD]
  simp only [_root_.smul_apply, _root_.sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, loopOp_thetaSphere_fibonacciConfig_apply,
    ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, sum_qdim_mul_fibonacciLoopEntry, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  split_ifs with h
  · congr 1
    rw [div_mul_eq_div_div_swap, inv_mul_eq_div]
  · simp



/-- The weight `√(d_a d_b d_c)` of a labelling of the edges `1`, `0`, `2` of the theta graph by
labels of the Fibonacci theory that may fuse, and `0` if they may not. -/
noncomputable def fibonacciWeight (t : Bool × Bool × Bool) : ℝ :=
  if Anyon.fibN t.1 t.2.1 t.2.2 then
    √(fibonacci.qdim t.1 * fibonacci.qdim t.2.1 * fibonacci.qdim t.2.2)
  else 0

/-- The square of the weight of a labelling. -/
theorem fibonacciWeight_sq (t : Bool × Bool × Bool) :
    fibonacciWeight t ^ 2 =
      if Anyon.fibN t.1 t.2.1 t.2.2 then
        fibonacci.qdim t.1 * fibonacci.qdim t.2.1 * fibonacci.qdim t.2.2
      else 0 := by
  have hq : ∀ x, 0 ≤ fibonacci.qdim x := fun x =>
    le_trans zero_le_one (BasicTest.one_le_qdim fibonacci x)
  unfold fibonacciWeight
  split_ifs
  · exact Real.sq_sqrt (mul_nonneg (mul_nonneg (hq _) (hq _)) (hq _))
  · exact zero_pow two_ne_zero

/-- The matrix of the plaquette operator of the face `p` of the theta graph for the Fibonacci
theory, in the labellings of the edges `1`, `0`, `2`: the entry between two labellings is the
product of their weights times `1 / (D² d_o²)`, with `D² = 1 + φ²`, if they have the same label
`o` on the edge that is not a side of `p`, and zero if not. -/
noncomputable def fibonacciMatrix (p : Fin 3) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) ℂ :=
  blockMatrix fibonacciWeight (fun t => ![t.2.2, t.2.1, t.1] p)
    fun o => ((1 + Real.goldenRatio ^ 2) * fibonacci.qdim o ^ 2)⁻¹

/-- The squares of the weights of the labellings with a given label `o` on the edge that is not
a side of the face `p` sum to `D² d_o²`, where `D² = 1 + φ²`. -/
theorem sum_sq_fibonacciWeight (p : Fin 3) (o : Bool) :
    ∑ t : Bool × Bool × Bool,
      (if ![t.2.2, t.2.1, t.1] p = o then fibonacciWeight t ^ 2 else 0) =
        (1 + Real.goldenRatio ^ 2) * fibonacci.qdim o ^ 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  simp only [fibonacciWeight_sq, Fintype.sum_prod_type, Fintype.sum_bool, qdim_fibonacci]
  generalize Real.goldenRatio = g at hsq ⊢
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * hsq
  have h4 : g ^ 4 = 3 * g + 2 := by linear_combination (g ^ 2 + g + 2) * hsq
  fin_cases p <;> cases o <;> simp [Anyon.fibN] <;> linarith

/-- The squares of the weights of the labellings with given labels `u`, `v` on the edges that
are not sides of two different faces `p`, `q` sum to `d_u² d_v²`. -/
theorem sum_sq_fibonacciWeight_pair (p q : Fin 3) (hpq : p ≠ q) (u v : Bool) :
    ∑ t : Bool × Bool × Bool,
      (if ![t.2.2, t.2.1, t.1] p = u ∧ ![t.2.2, t.2.1, t.1] q = v then fibonacciWeight t ^ 2
        else 0) = fibonacci.qdim u ^ 2 * fibonacci.qdim v ^ 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  simp only [fibonacciWeight_sq, Fintype.sum_prod_type, Fintype.sum_bool, qdim_fibonacci]
  generalize Real.goldenRatio = g at hsq ⊢
  have h3 : g ^ 3 = 2 * g + 1 := by linear_combination (g + 1) * hsq
  have h4 : g ^ 4 = 3 * g + 2 := by linear_combination (g ^ 2 + g + 2) * hsq
  fin_cases p <;> fin_cases q <;> first
    | exact absurd rfl hpq
    | (cases u <;> cases v <;> simp [Anyon.fibN] <;> linarith)


/-- The matrix of a face is idempotent. -/
theorem fibonacciMatrix_mul_self (p : Fin 3) :
    fibonacciMatrix p * fibonacciMatrix p = fibonacciMatrix p := by
  have hq : ∀ x, 0 < fibonacci.qdim x := fun x =>
    lt_of_lt_of_le one_pos (BasicTest.one_le_qdim fibonacci x)
  refine blockMatrix_mul_self _ _ _ fun t => ?_
  have := hq (![t.2.2, t.2.1, t.1] p)
  rw [sum_sq_fibonacciWeight]
  exact inv_mul_cancel₀ (by positivity)

/-- The product of the matrices of two different faces: the entry between two labellings is
the product of their weights over `D⁴`. -/
theorem fibonacciMatrix_mul (p q : Fin 3) (hpq : p ≠ q) :
    fibonacciMatrix p * fibonacciMatrix q = Matrix.of fun t₂ t₀ =>
      ((fibonacciWeight t₂ * fibonacciWeight t₀ * ((1 + Real.goldenRatio ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hq : ∀ x, 0 < fibonacci.qdim x := fun x =>
    lt_of_lt_of_le one_pos (BasicTest.one_le_qdim fibonacci x)
  refine blockMatrix_mul_of_sum _ _ _ _ _ _ fun t₂ t₀ => ?_
  have := hq (![t₂.2.2, t₂.2.1, t₂.1] p)
  have := hq (![t₀.2.2, t₀.2.1, t₀.1] q)
  rw [sum_sq_fibonacciWeight_pair p q hpq]
  field_simp

/-- The matrices of two faces commute. -/
theorem fibonacciMatrix_comm (p q : Fin 3) :
    fibonacciMatrix p * fibonacciMatrix q = fibonacciMatrix q * fibonacciMatrix p := by
  by_cases hpq : p = q
  · rw [hpq]
  · rw [fibonacciMatrix_mul p q hpq, fibonacciMatrix_mul q p (Ne.symm hpq)]

/-- The entries of the matrix of a face. -/
theorem fibonacciMatrix_apply (p : Fin 3) (a b c a' b' c' : Bool) :
    fibonacciMatrix p (a', b', c') (a, b, c) =
      if Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ ![c', b', a'] p = ![c, b, a] p then
        ((√(fibonacci.qdim a * fibonacci.qdim b * fibonacci.qdim c *
            (fibonacci.qdim a' * fibonacci.qdim b' * fibonacci.qdim c')) /
          ((1 + Real.goldenRatio ^ 2) * fibonacci.qdim (![c, b, a] p) ^ 2) : ℝ) : ℂ)
      else 0 := by
  have hq : ∀ x, 0 ≤ fibonacci.qdim x := fun x =>
    le_trans zero_le_one (BasicTest.one_le_qdim fibonacci x)
  have hW : ∀ a b c : Bool, fibonacciWeight (a, b, c) =
      if Anyon.fibN a b c then √(fibonacci.qdim a * fibonacci.qdim b * fibonacci.qdim c)
      else 0 := fun _ _ _ => rfl
  change (if ![c', b', a'] p = ![c, b, a] p then
    ((fibonacciWeight (a', b', c') * fibonacciWeight (a, b, c) *
      ((1 + Real.goldenRatio ^ 2) * fibonacci.qdim (![c, b, a] p) ^ 2)⁻¹ : ℝ) : ℂ) else 0) = _
  rw [hW, hW]
  by_cases hG : Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ ![c', b', a'] p = ![c, b, a] p
  · rw [if_pos hG, if_pos hG.2.2, if_pos hG.1, if_pos hG.2.1,
      Real.sqrt_mul (mul_nonneg (mul_nonneg (hq _) (hq _)) (hq _))]
    congr 1
    rw [div_eq_mul_inv]
    ring
  · rw [if_neg hG]
    by_cases ho : ![c', b', a'] p = ![c, b, a] p
    · rw [if_pos ho]
      by_cases h : Anyon.fibN a b c
      · rw [if_neg fun h' : Anyon.fibN a' b' c' => hG ⟨h, h', ho⟩]
        simp
      · rw [if_neg h]
        simp
    · rw [if_neg ho]

/-- The vector of the weights is fixed by the matrix of a face. -/
theorem fibonacciMatrix_mulVec (p : Fin 3) (t : Bool × Bool × Bool) :
    ∑ t₁, fibonacciMatrix p t t₁ * ((fibonacciWeight t₁ : ℝ) : ℂ) =
      ((fibonacciWeight t : ℝ) : ℂ) := by
  have hq : ∀ x, 0 < fibonacci.qdim x := fun x =>
    lt_of_lt_of_le one_pos (BasicTest.one_le_qdim fibonacci x)
  refine blockMatrix_mulVec _ _ _ (fun t => ?_) t
  have := hq (![t.2.2, t.2.1, t.1] p)
  rw [sum_sq_fibonacciWeight]
  exact inv_mul_cancel₀ (by positivity)

/-- An operator with the matrix entries of the plaquette operator of the face `p` of the theta
graph for the Fibonacci theory is the operator of the matrix `fibonacciMatrix p`. -/
theorem eq_toEuclideanCLM_fibonacciMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Bool × Bool × Bool ≃ ι) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (p : Fin 3)
    (h : ∀ a b c a' b' c', (A (EuclideanSpace.single (e (a, b, c)) 1)).ofLp (e (a', b', c')) =
      if Anyon.fibN a b c ∧ Anyon.fibN a' b' c' ∧ ![c', b', a'] p = ![c, b, a] p then
        ((√(fibonacci.qdim a * fibonacci.qdim b * fibonacci.qdim c *
            (fibonacci.qdim a' * fibonacci.qdim b' * fibonacci.qdim c')) /
          ((1 + Real.goldenRatio ^ 2) * fibonacci.qdim (![c, b, a] p) ^ 2) : ℝ) : ℂ)
      else 0) :
    A = Matrix.toEuclideanCLM (𝕜 := ℂ) ((fibonacciMatrix p).submatrix e.symm e.symm) :=
  eq_toEuclideanCLM_submatrix e A _ fun t t' =>
    (h t.1 t.2.1 t.2.2 t'.1 t'.2.1 t'.2.2).trans
      (fibonacciMatrix_apply p t.1 t.2.1 t.2.2 t'.1 t'.2.1 t'.2.2).symm

/-- For the Fibonacci theory on the theta graph, the plaquette operator of each of the three
faces is idempotent: with `star_plaquetteOp_thetaSphere_fibonacci` it is an orthogonal
projection, as the source says of the plaquette operators of the Fibonacci code. -/
theorem plaquetteOp_thetaSphere_fibonacci_mul_self (p : Fin 3) :
    fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p *
        fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p =
      fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [eq_toEuclideanCLM_fibonacciMatrix (Equiv.ofBijective _ bijective_fibonacciConfig) _ p
    (plaquetteOp_thetaSphere_fibonacciConfig_apply p), ← map_mul, Matrix.submatrix_mul_equiv,
    fibonacciMatrix_mul_self]

/-- For the Fibonacci theory on the theta graph, the plaquette operator of each of the three
faces is self-adjoint. -/
theorem star_plaquetteOp_thetaSphere_fibonacci (p : Fin 3) :
    star (fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p) =
      fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [eq_toEuclideanCLM_fibonacciMatrix (Equiv.ofBijective _ bijective_fibonacciConfig) _ p
    (plaquetteOp_thetaSphere_fibonacciConfig_apply p), ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, fibonacciMatrix, blockMatrix_conjTranspose]

/-- For the Fibonacci theory on the theta graph, the plaquette operators of any two of the
three faces commute. -/
theorem plaquetteOp_thetaSphere_fibonacci_comm (p q : Fin 3) :
    fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p *
        fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ q =
      fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ q *
        fibonacci.plaquetteOp thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩ p := by
  rw [eq_toEuclideanCLM_fibonacciMatrix (Equiv.ofBijective _ bijective_fibonacciConfig) _ p
    (plaquetteOp_thetaSphere_fibonacciConfig_apply p),
    eq_toEuclideanCLM_fibonacciMatrix (Equiv.ofBijective _ bijective_fibonacciConfig) _ q
    (plaquetteOp_thetaSphere_fibonacciConfig_apply q), ← map_mul, ← map_mul,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, fibonacciMatrix_comm]

/-- The ground state of the Fibonacci code on the theta graph on the sphere: the labelling of
the edges `1`, `0`, `2` by labels `a`, `b`, `c` that may fuse has the coefficient
`√(d_a d_b d_c)`, and every other labelling the coefficient zero. -/
noncomputable def fibonacciGroundState :
    EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x) :=
  ∑ t : Bool × Bool × Bool, ((fibonacciWeight t : ℝ) : ℂ) •
    EuclideanSpace.single (fibonacciConfig t.1 t.2.1 t.2.2) 1

/-- The vector `fibonacciGroundState` is not zero: its coefficient at the vacuum labelling
is `1`. -/
theorem fibonacciGroundState_ne_zero : fibonacciGroundState ≠ 0 := by
  let e : Bool × Bool × Bool ≃ ((x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x) :=
    Equiv.ofBijective _ bijective_fibonacciConfig
  intro h
  have h1 := congrArg (fun ψ : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) →
    fibonacci.SiteBasis thetaSphere x) => ψ.ofLp (e (false, false, false))) h
  have hΩ : fibonacciGroundState = ∑ t, ((fibonacciWeight t : ℝ) : ℂ) •
      EuclideanSpace.single (e t) (1 : ℂ) := rfl
  rw [hΩ] at h1
  simp only [sum_smul_single_apply] at h1
  have h2 : fibonacciWeight (false, false, false) = 1 := by
    simp [fibonacciWeight, Anyon.fibN, qdim_fibonacci]
  rw [h2] at h1
  simp at h1

/-- **The Fibonacci code on the sphere.** The ground space of the Levin–Wen Hamiltonian of the
Fibonacci theory on the theta graph on the sphere is the line spanned by the vector with the
coefficients `√(d_a d_b d_c)` on the labellings of the three edges that obey the fusion rule:
`1` on the vacuum labelling, `φ` on the three labellings with two particles `τ` and `φ^(3/2)` on
the labelling with three. It is the space of the vectors fixed by the two vertex projections
and the three plaquette operators, as the source says of the code space. -/
theorem groundSpace_levinWenHamiltonian_fibonacci_thetaSphere :
    Quantum.groundSpace
        (fibonacci.levinWenHamiltonian thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩) =
      Submodule.span ℂ {fibonacciGroundState} := by
  set b : {dir : Fin 3 → Fin 6 // thetaSphere.IsBranching dir} :=
    ⟨![0, 1, 5], thetaSphere_isBranching⟩ with hb
  let e : Bool × Bool × Bool ≃ ((x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x) :=
    Equiv.ofBijective _ bijective_fibonacciConfig
  have hB : ∀ p, fibonacci.plaquetteOp thetaSphere b p = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((fibonacciMatrix p).submatrix e.symm e.symm) := fun p =>
    eq_toEuclideanCLM_fibonacciMatrix e _ p (plaquetteOp_thetaSphere_fibonacciConfig_apply p)
  have hΩ : fibonacciGroundState = ∑ t, ((fibonacciWeight t : ℝ) : ℂ) •
      EuclideanSpace.single (e t) (1 : ℂ) := rfl
  have hfixB : ∀ p, fibonacci.plaquetteOp thetaSphere b p fibonacciGroundState =
      fibonacciGroundState := fun p => by
    rw [hB p, hΩ]
    exact toEuclideanCLM_submatrix_fixed e (fibonacciMatrix p)
      (fun t => ((fibonacciWeight t : ℝ) : ℂ)) (fibonacciMatrix_mulVec p)
  have hfixQ : ∀ v, fibonacci.vertexProj thetaSphere b v fibonacciGroundState =
      fibonacciGroundState := fun v => by
    unfold fibonacciGroundState
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, vertexProj_single]
    by_cases h : Anyon.fibN t.1 t.2.1 t.2.2
    · exact congrArg _ (if_pos ((isAdmissibleAt_fibonacciConfig t.1 t.2.1 t.2.2 v).2 h))
    · have h0 : fibonacciWeight t = 0 := if_neg h
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
  apply SetLike.coe_injective
  rw [coe_groundSpace_levinWenHamiltonian_of_fixed fibonacci thetaSphere b
    star_plaquetteOp_thetaSphere_fibonacci plaquetteOp_thetaSphere_fibonacci_mul_self
    fibonacciGroundState_ne_zero hfixQ hfixB]
  ext ψ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨-, hp⟩
    have h12 : Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((Matrix.of fun t₂ t₀ => ((fibonacciWeight t₂ * fibonacciWeight t₀ *
          ((1 + Real.goldenRatio ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)).submatrix e.symm e.symm) ψ =
              ψ := by
      rw [← fibonacciMatrix_mul 1 2 (by decide),
        ← Matrix.submatrix_mul_equiv (fibonacciMatrix 1) (fibonacciMatrix 2) _ e.symm _,
        map_mul, ← hB 1,
        ← hB 2, _root_.mul_apply_eq_comp, hp 2, hp 1]
    exact ⟨_, (eq_smul_of_toEuclideanCLM_submatrix e fibonacciWeight _ ψ h12).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun v => by rw [map_smul, hfixQ v], fun p => by rw [map_smul, hfixB p]⟩

/-- The Fibonacci code on the theta graph on the sphere has dimension one: on the sphere the
model has a unique ground state. -/
theorem finrank_groundSpace_levinWenHamiltonian_fibonacci_thetaSphere :
    Module.finrank ℂ (Quantum.groundSpace
      (fibonacci.levinWenHamiltonian thetaSphere ⟨![0, 1, 5], thetaSphere_isBranching⟩)) = 1 := by
  rw [groundSpace_levinWenHamiltonian_fibonacci_thetaSphere]
  exact finrank_span_singleton fibonacciGroundState_ne_zero

end FibonacciFaces

/-! ### The choice of the branching -/

section SymmetricFusion

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In a theory without fusion multiplicities whose labels are their own duals and whose fusion
rules are symmetric in the three labels, as the Ising theory, admissibility at a vertex of a
trivalent map does not depend on the branching: a configuration is admissible at the vertex of
a dart `d` exactly when the labels of the three edges at the vertex may fuse. -/
theorem isAdmissibleAt_iff_of_symmetric (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hdual : ∀ a, T.dual a = a)
    (hswap : ∀ a b c, Nonempty (T.V a b c) → Nonempty (T.V b a c))
    (hcyc : ∀ a b c, Nonempty (T.V a b c) → Nonempty (T.V b c a))
    (hΓ : Γ.IsTrivalent) {dir : E → D} (hdir : Γ.IsBranching dir)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.IsAdmissibleAt Γ dir c (Γ.vert d) ↔
      Nonempty (T.V (T.dartLabel Γ c d) (T.dartLabel Γ c (Γ.rot d))
        (T.dartLabel Γ c (Γ.rot (Γ.rot d)))) := by
  have hlab : ∀ x, T.dartLabel Γ c (dir (Γ.edge x)) = T.dartLabel Γ c x := by
    intro x
    rcases (Γ.edge_eq_iff x (dir (Γ.edge x))).1 (hdir.1 (Γ.edge x)).symm with h | h
    · rw [h]
    · rw [h, dartLabel_flip, hdual]
  have hc3 : ∀ a b c, Nonempty (T.V a b c) ↔ Nonempty (T.V b c a) := fun a b c =>
    ⟨hcyc a b c, fun h => hcyc _ _ _ (hcyc _ _ _ h)⟩
  have hsw : ∀ a b c, Nonempty (T.V a b c) ↔ Nonempty (T.V b a c) := fun a b c =>
    ⟨hswap a b c, hswap b a c⟩
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir (Γ.vert d)
  rw [← hrv, isAdmissibleAt_vert_iff_of_subsingleton T Γ dir hT hΓ hdir c r hr, hlab, hlab, hlab]
  unfold firstLeg secondLeg
  rcases (BranchingTest.vert_eq_iff_of_isTrivalent Γ hΓ d r).1 hrv with rfl | rfl | rfl
  · by_cases h : dir (Γ.edge r) = r
    · rw [if_pos h, if_pos h]
      exact (hc3 _ _ _).symm
    · rw [if_neg h, if_neg h]
      exact (hsw _ _ _).trans (hc3 _ _ _).symm
  · by_cases h : dir (Γ.edge (Γ.rot d)) = Γ.rot d
    · rw [if_pos h, if_pos h, (hΓ d).1]
      exact hc3 _ _ _
    · rw [if_neg h, if_neg h, (hΓ d).1]
      exact (hsw _ _ _).trans (hc3 _ _ _)
  · by_cases h : dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)
    · rw [if_pos h, if_pos h, (hΓ d).1]
    · rw [if_neg h, if_neg h, (hΓ d).1]
      exact hsw _ _ _

/-- The choice of the branching is harmless for the vertex projections of a theory without
fusion multiplicities whose labels are their own duals and whose fusion rules are symmetric in
the three labels: on a trivalent map the vertex projections of any two branchings are equal. -/
theorem vertexProj_eq_of_symmetric (hT : ∀ a b c, Subsingleton (T.V a b c))
    (hdual : ∀ a, T.dual a = a)
    (hswap : ∀ a b c, Nonempty (T.V a b c) → Nonempty (T.V b a c))
    (hcyc : ∀ a b c, Nonempty (T.V a b c) → Nonempty (T.V b c a))
    (hΓ : Γ.IsTrivalent) (b b' : {dir : E → D // Γ.IsBranching dir}) (v : V) :
    T.vertexProj Γ b v = T.vertexProj Γ b' v := by
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  apply clm_ext_single
  intro c
  have h := (isAdmissibleAt_iff_of_symmetric T Γ hT hdual hswap hcyc hΓ b.2 c d).trans
    (isAdmissibleAt_iff_of_symmetric T Γ hT hdual hswap hcyc hΓ b'.2 c d).symm
  rw [vertexProj_single, vertexProj_single]
  by_cases h' : T.IsAdmissibleAt Γ b.1 c (Γ.vert d)
  · rw [if_pos h', if_pos (h.1 h')]
  · rw [if_neg h', if_neg fun h'' => h' (h.2 h'')]

end SymmetricFusion

section IsingBranching

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F)

/-- The choice of the branching is harmless for the vertex projections of the Ising theory: on
every trivalent map the vertex projections of any two branchings are equal. -/
theorem vertexProj_ising_eq (hΓ : Γ.IsTrivalent) (b b' : {dir : E → D // Γ.IsBranching dir})
    (v : V) : ising.vertexProj Γ b v = ising.vertexProj Γ b' v :=
  vertexProj_eq_of_symmetric ising Γ subsingleton_V_ising (fun _ => rfl)
    (fun a b c ⟨x⟩ => ⟨PLift.up ((by decide : ∀ a b c : Anyon.Ising,
      Anyon.Ising.fusion a b c → Anyon.Ising.fusion b a c) a b c x.down)⟩)
    (fun a b c ⟨x⟩ => ⟨PLift.up ((by decide : ∀ a b c : Anyon.Ising,
      Anyon.Ising.fusion a b c → Anyon.Ising.fusion b c a) a b c x.down)⟩) hΓ b b' v

end IsingBranching

/-! ### Locality of the loop and plaquette operators -/

section Locality

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The label of a dart depends only on the state of its edge. -/
theorem dartLabel_congr {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (d : D)
    (h : c (Sum.inl (Γ.edge d)) = c' (Sum.inl (Γ.edge d))) :
    T.dartLabel Γ c d = T.dartLabel Γ c' d :=
  congrArg (fun z : T.SiteBasis Γ (Sum.inl (Γ.edge d)) => z.1 ⟨d, rfl⟩) h

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The state of an edge is determined by the label of one of its darts. -/
theorem site_edge_ext (hdir : ∀ e, Γ.edge (dir e) = e) {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (e : E) (h : T.dartLabel Γ c (dir e) = T.dartLabel Γ c' (dir e)) :
    c (Sum.inl e) = c' (Sum.inl e) := by
  apply Subtype.ext
  funext d
  obtain ⟨d, hd⟩ := d
  rw [dartLabel_eq T Γ c (hdir e), dartLabel_eq T Γ c' (hdir e)] at h
  rcases (Γ.edge_eq_iff (dir e) d).1 ((hdir e).trans hd.symm) with rfl | rfl
  · exact h
  · have h1 := (c (Sum.inl e)).2 ⟨dir e, hdir e⟩
    have h2 := (c' (Sum.inl e)).2 ⟨dir e, hdir e⟩
    exact h1.trans ((congrArg T.dual h).trans h2.symm)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The state of a configuration at a dart depends only on the states of the vertex of the dart
and of the edges at this vertex. -/
theorem isStateAt_congr {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (r : D)
    (hv : c (Sum.inr (Γ.vert r)) = c' (Sum.inr (Γ.vert r)))
    (he : ∀ d, Γ.vert d = Γ.vert r → c (Sum.inl (Γ.edge d)) = c' (Sum.inl (Γ.edge d)))
    (x : Σ a b c, T.V a b c) : T.IsStateAt Γ dir c r x ↔ T.IsStateAt Γ dir c' r x := by
  have h1 : Γ.vert (Γ.rot r) = Γ.vert r := ((Γ.vert_eq_iff r (Γ.rot r)).2 ⟨1, by simp⟩).symm
  have h2 : Γ.vert (Γ.rot (Γ.rot r)) = Γ.vert r :=
    (((Γ.vert_eq_iff (Γ.rot r) (Γ.rot (Γ.rot r))).2 ⟨1, by simp⟩).symm).trans h1
  unfold IsStateAt stateLabels
  rw [dartLabel_congr T r (he r rfl), dartLabel_congr T (Γ.rot r) (he _ h1),
    dartLabel_congr T (Γ.rot (Γ.rot r)) (he _ h2), hv]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Whether a configuration is admissible at a vertex depends only on the states of the vertex
and of the edges at it. -/
theorem isAdmissibleAt_congr {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (v : V)
    (hv : c (Sum.inr v) = c' (Sum.inr v))
    (he : ∀ d, Γ.vert d = v → c (Sum.inl (Γ.edge d)) = c' (Sum.inl (Γ.edge d))) :
    T.IsAdmissibleAt Γ dir c v ↔ T.IsAdmissibleAt Γ dir c' v := by
  unfold IsAdmissibleAt
  refine forall_congr' fun r => forall_congr' fun hr => forall_congr' fun _ => ?_
  subst hr
  exact exists_congr fun x => isStateAt_congr T r hv he x

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The label of a dart depends only on the state of its edge. -/
theorem dartLabel_congr_of_edge {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D} {e : E}
    (hd : Γ.edge d = e) (h : c (Sum.inl e) = c' (Sum.inl e)) :
    T.dartLabel Γ c d = T.dartLabel Γ c' d := by
  subst hd
  exact dartLabel_congr T d h

/-- The matrix entry of an operator at a pair of configurations is the component of the image
of a basis vector. -/
theorem toEuclideanCLM_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (O : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (x y : n) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = (O (EuclideanSpace.single y 1)).ofLp x := by
  have hO : O = Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm O) :=
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply O).symm
  conv_rhs => rw [hO, toEuclideanCLM_single]

/-- **Locality of `B_p^s`.** On a trivalent map with a branching the operator `B_p^s` acts only
on the vertices of the face `p` and on the edges at these vertices: for a set `S` of sites that
holds exactly these, it is an operator on the tensor factors in `S` tensored with the identity
on all other edges and vertices. -/
theorem exists_loopOp_eq_localOpOn [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : M) (S : Finset (E ⊕ V))
    (hS : ∀ x, x ∈ S ↔ ∃ d, Γ.face d = p ∧
      (x = Sum.inr (Γ.vert d) ∨ ∃ d', Γ.vert d' = Γ.vert d ∧ x = Sum.inl (Γ.edge d'))) :
    ∃ A, T.loopOp Γ dir p s = Quantum.localOpOn S A := by
  have hvS : ∀ d, Γ.face d = p → (Sum.inr (Γ.vert d) : E ⊕ V) ∈ S := fun d hd =>
    (hS _).2 ⟨d, hd, Or.inl rfl⟩
  have heS : ∀ d d', Γ.face d = p → Γ.vert d' = Γ.vert d → (Sum.inl (Γ.edge d') : E ⊕ V) ∈ S :=
    fun d d' hd hd' => (hS _).2 ⟨d, hd, Or.inr ⟨d', hd', rfl⟩⟩
  have hvS' : ∀ v : V, (Sum.inr v : E ⊕ V) ∉ S → ¬ ∃ d, Γ.face d = p ∧ Γ.vert d = v := by
    rintro v hv ⟨d, hd, rfl⟩
    exact hv (hvS d hd)
  have heS' : ∀ e : E, (Sum.inl e : E ⊕ V) ∉ S →
      Γ.face (dir e) ≠ p ∧ Γ.face (Γ.flip (dir e)) ≠ p := by
    intro e he
    refine ⟨fun h => he ?_, fun h => he ?_⟩
    · have := heS (dir e) (dir e) h rfl
      rwa [hdir.1 e] at this
    · have := heS (Γ.flip (dir e)) (Γ.flip (dir e)) h rfl
      rwa [((Γ.edge_eq_iff (dir e) (Γ.flip (dir e))).2 (Or.inr rfl)).symm, hdir.1 e] at this
  refine (Quantum.SiteOperatorTest.exists_eq_localOpOn_iff S _).2 ⟨?_, ?_⟩
  · intro x y hxy
    rw [toEuclideanCLM_symm_apply]
    push Not at hxy
    obtain ⟨i, hi, hne⟩ := hxy
    rcases i with e | v
    · obtain ⟨h1, h2⟩ := heS' e hi
      exact loopOp_apply_of_dartLabel_ne T Γ dir p s y x e h1 h2 fun h =>
        hne (site_edge_ext T hdir.1 e h).symm
    · obtain ⟨r, ⟨hr, hroot⟩, -⟩ := existsUnique_isRoot Γ dir hΓ hdir v
      subst hr
      have hnot := hvS' _ hi
      unfold loopOp
      rw [toEuclideanCLM_single]
      change (Matrix.of _) x y = 0
      rw [Matrix.of_apply]
      split_ifs
      · refine Finset.sum_eq_zero fun Ψ _ => ?_
        split_ifs
        · refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ r, hroot⟩) ?_
          rw [if_neg hnot, if_neg hne]
        · rfl
      · rfl
  · intro x y x' y' hx hy hxy hxy'
    rw [toEuclideanCLM_symm_apply, toEuclideanCLM_symm_apply]
    unfold loopOp
    rw [toEuclideanCLM_single, toEuclideanCLM_single]
    change (Matrix.of _) x y = (Matrix.of _) x' y'
    rw [Matrix.of_apply, Matrix.of_apply]
    refine if_congr (forall_congr' fun d => imp_congr_right fun hd =>
      isAdmissibleAt_congr T _ (hy _ (hvS d hd)) fun d' hd' => hy _ (heS d d' hd hd'))
      (Finset.sum_congr rfl fun Ψ _ => if_congr (forall_congr' fun e => and_congr_right fun h1 =>
        and_congr_right fun h2 => ?_) (Finset.prod_congr rfl fun r _ => ?_) rfl) rfl
    · by_cases he : (Sum.inl e : E ⊕ V) ∈ S
      · rw [dartLabel_congr_of_edge T (hdir.1 e) (hy _ he),
          dartLabel_congr_of_edge T (hdir.1 e) (hx _ he)]
      · obtain ⟨g1, g2⟩ := heS' e he
        have n1 : (Ψ e).1 = none := Option.not_isSome_iff_eq_none.1 fun hs => g1 (h1.1 hs)
        have n2 : (Ψ e).2 = none := Option.not_isSome_iff_eq_none.1 fun hs => g2 (h2.1 hs)
        rw [n1, n2]
        exact iff_of_true (dartLabel_congr_of_edge T (hdir.1 e) (hxy _ he).symm)
          (dartLabel_congr_of_edge T (hdir.1 e) (hxy' _ he).symm)
    · by_cases hr : ∃ d, Γ.face d = p ∧ Γ.vert d = Γ.vert r
      · rw [if_pos hr, if_pos hr]
        obtain ⟨d, hd, hv⟩ := hr
        have hvr : (Sum.inr (Γ.vert r) : E ⊕ V) ∈ S := hv ▸ hvS d hd
        have her : ∀ d', Γ.vert d' = Γ.vert r → (Sum.inl (Γ.edge d') : E ⊕ V) ∈ S :=
          fun d' hd' => heS d d' hd (hd'.trans hv.symm)
        refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => if_congr
          (and_congr (isStateAt_congr T r (hx _ hvr) (fun d' hd' => hx _ (her d' hd')) z')
            (isStateAt_congr T r (hy _ hvr) (fun d' hd' => hy _ (her d' hd')) z)) rfl rfl
      · have hvr : (Sum.inr (Γ.vert r) : E ⊕ V) ∉ S := fun h => by
          obtain ⟨d, hd, h' | ⟨d', -, h'⟩⟩ := (hS _).1 h
          · exact hr ⟨d, hd, (Sum.inr.inj h').symm⟩
          · exact Sum.inr_ne_inl h'
        rw [if_neg hr, if_neg hr, if_pos (hxy _ hvr), if_pos (hxy' _ hvr)]

/-- `A ↦ A ⊗ Id` commutes with finite sums. -/
theorem localOpOn_sum {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*}
    [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] (S : Finset X) {ι : Type*} (t : Finset ι)
    (A : ι → Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    Quantum.localOpOn S (∑ i ∈ t, A i) = ∑ i ∈ t, Quantum.localOpOn S (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h := Quantum.SiteOperatorTest.localOpOn_smul S 0 (0 : Matrix (∀ i : S, L i) _ ℂ)
    rw [zero_smul] at h
    rw [Finset.sum_empty, Finset.sum_empty, h]
    exact zero_smul ℂ (Quantum.localOpOn S (0 : Matrix (∀ i : S, L i) _ ℂ))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Quantum.SiteOperatorTest.localOpOn_add, ih]

/-- **Locality of `B_p`.** On a trivalent map with a branching the plaquette operator acts only
on the vertices of the face `p` and on the edges at these vertices, as the source says of it: its
support, in the tensor product of the local spaces of all edges and vertices, lies in this set of
sites. In particular it does not test the constraint of a vertex away from `p`. -/
theorem support_plaquetteOp_subset [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F) :
    Quantum.support (T.plaquetteOp Γ b p) ⊆
      {x | ∃ d, Γ.face d = p ∧
        (x = Sum.inr (Γ.vert d) ∨ ∃ d', Γ.vert d' = Γ.vert d ∧ x = Sum.inl (Γ.edge d'))} := by
  classical
  set S : Finset (E ⊕ V) := Finset.univ.filter fun x => ∃ d, Γ.face d = p ∧
    (x = Sum.inr (Γ.vert d) ∨ ∃ d', Γ.vert d' = Γ.vert d ∧ x = Sum.inl (Γ.edge d')) with hSdef
  have hS : ∀ x, x ∈ S ↔ ∃ d, Γ.face d = p ∧
      (x = Sum.inr (Γ.vert d) ∨ ∃ d', Γ.vert d' = Γ.vert d ∧ x = Sum.inl (Γ.edge d')) :=
    fun x => by rw [hSdef, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
  choose A hA using fun s => exists_loopOp_eq_localOpOn T hΓ b.2 p s S hS
  have h : T.plaquetteOp Γ b p = Quantum.localOpOn S
      (((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ • ∑ s : M, (T.qdim s : ℂ) • A s) := by
    unfold plaquetteOp
    rw [Quantum.SiteOperatorTest.localOpOn_smul, localOpOn_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Quantum.SiteOperatorTest.localOpOn_smul, hA s]
  intro x hx
  exact (hS x).1 (Finset.mem_coe.1
    ((Quantum.SiteOperatorTest.support_subset_iff _ S).2 ⟨_, h⟩ hx))

end Locality

section GroundSpace

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- For every theory, trivalent map and branching the Hamiltonian is self-adjoint and its ground
space is not zero. -/
theorem levinWenHamiltonian_hasGroundSpace (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) :
    IsSelfAdjoint (T.levinWenHamiltonian Γ b) ∧
      Quantum.groundSpace (T.levinWenHamiltonian Γ b) ≠ ⊥ :=
  isSelfAdjoint_and_groundSpace_levinWenHamiltonian_ne_bot T hΓ b

end GroundSpace

end LevinWenTest

end FusionTheory
