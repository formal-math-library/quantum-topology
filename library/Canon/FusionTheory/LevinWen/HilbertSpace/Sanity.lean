import Canon.FusionTheory.LevinWen.HilbertSpace
import Canon.FusionTheory.LevinWen.Sanity
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Tests of the Hilbert space of the Levin–Wen model

The Hilbert space `T.LevinWenSpace Γ` is tested as a tensor product of the local spaces of the
sites of `Γ`.

* Its dimension is the product of the dimensions of the local spaces
  (`finrank_levinWenSpace`); without fusion multiplicities it is `N ^ |E|`, for `N` labels and
  the set `E` of edges (`finrank_levinWenSpace_of_subsingleton`). The Fibonacci theory, the
  model of Section 4 of the source, has a space of dimension `2 ^ 6 = 64` on the tetrahedron and
  of dimension `8` on the theta graph, and the trivial theory has a line.
* The pointed theory of a finite group `G`, the theory of the `G`-graded vector spaces, has
  `|G| ^ |E|` dimensions (`finrank_levinWenSpace_pointed`), and so has the theory of the
  representations of an abelian group `G` (`finrank_levinWenSpace_characters`).
* The local spaces in general: an edge has the labels as basis states, and a vertex has the
  blank state and the basis vectors of the splitting spaces of the triples of labels that have
  more than one, `m` of them in all. So the dimension is `N ^ |E| * (1 + m) ^ |V|`
  (`finrank_levinWenSpace_eq_pow_mul_pow`), and a theory with a fusion multiplicity has a
  larger space than the qudits of the edges (`pow_card_lt_finrank_levinWenSpace`).
* A product state has the product of the components of its factors as components, and the inner
  product of two product states is the product of the inner products of their factors
  (`inner_productState`); the product states of basis states are the basis vectors of the
  configurations (`productState_single`), which are orthonormal and span the space
  (`orthonormal_basisVector`, `span_range_basisVector`).
* Reversing the direction of an edge conjugates its label: the labelling `l` along one direction
  of the edges and the labelling with the dual labels on the reversed edges along another give
  the same basis vector (`basisVector_edgeConfig_reverse`).
* The operators of the model act on the space: the vertex operator of a vertex fixes the basis
  vectors of the configurations that are admissible at the vertex and kills the others
  (`vertexProj_basisVector`).
* Without fusion multiplicities the space is the space of the source, with one qudit for each
  edge: an isometric isomorphism from `EuclideanSpace ℂ (E → M)` takes the basis vector of a
  labelling of the edges to the basis vector of the configuration that has these labels along
  a chosen direction of the edges (`exists_linearIsometryEquiv_of_subsingleton`). On the
  hexagonal lattice with one hexagon on the torus the Fibonacci theory has three qubits, one
  at each vertex of the kagome lattice (`exists_linearIsometryEquiv_fibonacci_thetaTorus`).
* The plaquette operators act on the space. They vanish off the subspace of the vertex
  constraints (`plaquetteOp_basisVector_of_not_isAdmissibleAt`), are projections
  (`plaquetteOp_plaquetteOp_apply`) and commute with each other (`plaquetteOp_comm_apply`) and
  with the vertex operators (`plaquetteOp_vertexProj_apply`), for every theory and every
  trivalent map; on the theta graph the operator of a face adds
  a vacuum loop, with the weights `d_s / D²`
  (`inner_basisVector_plaquetteOp_thetaSphere_vacuumConfig`,
  `plaquetteOp_thetaSphere_semion_basisVector`).
* The code space lies in the space: for `ℤ/2` on the torus, four dimensions of eight
  (`finrank_groundSpace_zmodTwo_thetaTorus`).
-/

namespace FusionTheory

namespace LevinWenSpaceTest

open CombinatorialMapB hiding star

universe u

section General

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F)

/-- The dimension of the Hilbert space of the model is the product of the dimensions of the
local spaces of the edges and of the vertices. -/
theorem finrank_levinWenSpace :
    Module.finrank ℂ (T.LevinWenSpace Γ) = ∏ x : E ⊕ V, Fintype.card (T.SiteBasis Γ x) := by
  change Module.finrank ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) = _
  rw [finrank_euclideanSpace, Fintype.card_pi]

/-- In a theory without fusion multiplicities the Hilbert space of the model has the dimension
`N ^ |E|` of the source's space, for `N` labels and the set `E` of edges. -/
theorem finrank_levinWenSpace_of_subsingleton (hT : ∀ a b c, Subsingleton (T.V a b c)) :
    Module.finrank ℂ (T.LevinWenSpace Γ) = Fintype.card M ^ Fintype.card E := by
  change Module.finrank ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) = _
  rw [finrank_euclideanSpace, ← Fintype.card_congr (EdgeSpace.edgeConfigEquiv T Γ
    (Function.surjInv Γ.edge_surjective) (Function.surjInv_eq Γ.edge_surjective) hT),
    Fintype.card_fun]

/-- The product state of a family of vectors of the local spaces: its component at a
configuration is the product of the components of the factors. -/
noncomputable def productState (ψ : (x : E ⊕ V) → EuclideanSpace ℂ (T.SiteBasis Γ x)) :
    T.LevinWenSpace Γ :=
  WithLp.toLp 2 fun c => ∏ x, (ψ x).ofLp (c x)

/-- The inner product of two product states is the product of the inner products of their
factors: the Hilbert space of the model is the tensor product of the local spaces. -/
theorem inner_productState (ψ φ : (x : E ⊕ V) → EuclideanSpace ℂ (T.SiteBasis Γ x)) :
    inner ℂ (productState T Γ ψ) (productState T Γ φ) = ∏ x, inner ℂ (ψ x) (φ x) := by
  change inner ℂ (WithLp.toLp 2 (fun c => ∏ x, (ψ x).ofLp (c x)) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
      (WithLp.toLp 2 fun c => ∏ x, (φ x).ofLp (c x)) = _
  simp only [ PiLp.inner_apply, RCLike.inner_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun x s => (φ x).ofLp s * (starRingEnd ℂ) ((ψ x).ofLp s))).symm

/-- The basis vector of a configuration: the function that is `1` at the configuration and `0`
at the others. -/
noncomputable def basisVector (c : (x : E ⊕ V) → T.SiteBasis Γ x) : T.LevinWenSpace Γ :=
  EuclideanSpace.single c (1 : ℂ)

omit [DecidableEq V] in
/-- The product state of the basis states of a configuration is the basis vector of the
configuration. -/
theorem productState_single (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    productState T Γ (fun x => EuclideanSpace.single (c x) 1) = basisVector T Γ c := by
  change (WithLp.toLp 2 (fun c' => ∏ x, (EuclideanSpace.single (c x) (1 : ℂ)).ofLp (c' x)) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) = EuclideanSpace.single c 1
  ext c'
  simp only [PiLp.single_apply]
  by_cases h : c' = c
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)

/-- The basis vectors of the configurations are orthonormal. -/
theorem orthonormal_basisVector : Orthonormal ℂ (basisVector T Γ) :=
  EuclideanSpace.orthonormal_single

/-- The basis vectors of the configurations span the Hilbert space of the model. -/
theorem span_range_basisVector : Submodule.span ℂ (Set.range (basisVector T Γ)) = ⊤ := by
  have h := (EuclideanSpace.basisFun ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ).toBasis.span_eq
  change Submodule.span ℂ (Set.range fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
    (EuclideanSpace.single c 1 : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))) = ⊤
  rwa [show ⇑(EuclideanSpace.basisFun ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ).toBasis =
    fun c => (EuclideanSpace.single c 1 :
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) from funext fun c => by simp] at h

/-- In a theory without fusion multiplicities the Hilbert space of the model is the space of the
source, with one qudit for each edge: for a direction `dir` of the edges there is an isometric
isomorphism from the space with the labellings of the edges as an orthonormal basis that takes
the basis vector of a labelling to the basis vector of the configuration with these labels
along `dir`. -/
theorem exists_linearIsometryEquiv_of_subsingleton (hT : ∀ a b c, Subsingleton (T.V a b c))
    (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e) :
    ∃ Φ : EuclideanSpace ℂ (E → M) ≃ₗᵢ[ℂ] T.LevinWenSpace Γ, ∀ l : E → M,
      (∀ e, T.dartLabel Γ (T.edgeConfig (V := V) Γ dir hdir l) (dir e) = l e) ∧
        Φ (EuclideanSpace.single l 1) = basisVector T Γ (T.edgeConfig Γ dir hdir l) :=
  ⟨EdgeSpace.edgeEquiv T Γ dir hdir hT, fun l =>
    ⟨fun e => FullRegister.dartLabel_edgeConfig_dir T Γ dir hdir l e,
      EdgeSpace.edgeEquiv_single T Γ dir hdir hT l⟩⟩

omit [DecidableEq V] in
/-- Basis vectors are written by directing the edges and labelling them, and reversing the
direction of an edge conjugates its label: for two directions `dir` and `dir'` of the edges, a
labelling `l` along `dir` gives the same basis vector as the labelling along `dir'` that has the
label of `l` on the edges where the directions agree and the dual label on the others. -/
theorem basisVector_edgeConfig_reverse (dir dir' : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)
    (hdir' : ∀ e, Γ.edge (dir' e) = e) (l : E → M) :
    basisVector T Γ (T.edgeConfig Γ dir' hdir'
      fun e => if dir' e = dir e then l e else T.dual (l e)) =
      basisVector T Γ (T.edgeConfig Γ dir hdir l) := by
  congr 1
  refine FullRegister.config_ext T Γ
    (FullRegister.dartLabel_eq_of_dir T Γ dir' hdir' fun e => ?_) fun v => rfl
  rw [FullRegister.dartLabel_edgeConfig_dir]
  by_cases h : dir' e = dir e
  · rw [if_pos h, h, FullRegister.dartLabel_edgeConfig_dir]
  · have h2 : dir' e = Γ.flip (dir e) :=
      ((Γ.edge_eq_iff (dir e) (dir' e)).1 ((hdir e).trans (hdir' e).symm)).resolve_left h
    rw [if_neg h, h2, FullRegister.dartLabel_flip, FullRegister.dartLabel_edgeConfig_dir]

/-- The operators of the model act on this space. The vertex operator of `v` takes the basis
vector of a configuration to itself if the configuration is admissible at `v`, and to `0` if it
is not. -/
theorem vertexProj_basisVector (b : {dir : E → D // Γ.IsBranching dir}) (v : V)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    T.vertexProj Γ b v (basisVector T Γ c) =
      if T.IsAdmissibleAt Γ b.1 c v then basisVector T Γ c else 0 :=
  LevinWenTest.vertexProj_single T Γ b v c

/-- A configuration is a labelling of the edges, read along a direction `dir` of the edges,
together with a state of every vertex. -/
def configEquiv (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e) :
    ((x : E ⊕ V) → T.SiteBasis Γ x) ≃
      (E → M) × ((v : V) → T.SiteBasis Γ (Sum.inr v : E ⊕ V)) where
  toFun c := (fun e => T.dartLabel Γ c (dir e), fun v => c (Sum.inr v))
  invFun p x :=
    match x with
    | Sum.inl e => T.edgeConfig (V := V) Γ dir hdir p.1 (Sum.inl e)
    | Sum.inr v => p.2 v
  left_inv c := by
    refine FullRegister.config_ext T Γ (FullRegister.dartLabel_eq_of_dir T Γ dir hdir fun e => ?_)
      fun v => rfl
    exact FullRegister.dartLabel_edgeConfig_dir T Γ dir hdir _ e
  right_inv p := by
    refine Prod.ext (funext fun e => ?_) rfl
    exact FullRegister.dartLabel_edgeConfig_dir T Γ dir hdir p.1 e

/-- The dimension of the Hilbert space of the model is `N ^ |E| * (1 + m) ^ |V|`, for `N`
labels, the sets `E` of edges and `V` of vertices, and the number `m` of the basis vectors of
the splitting spaces of the triples of labels that have more than one. So an edge has a qudit
with the labels as basis states, and a vertex has the blank state and one state for each of
these splitting vectors. -/
theorem finrank_levinWenSpace_eq_pow_mul_pow :
    Module.finrank ℂ (T.LevinWenSpace Γ) =
      Fintype.card M ^ Fintype.card E *
        (1 + Fintype.card
          {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}) ^
            Fintype.card V := by
  change Module.finrank ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) = _
  rw [finrank_euclideanSpace, Fintype.card_congr (configEquiv T Γ
    (Function.surjInv Γ.edge_surjective) (Function.surjInv_eq Γ.edge_surjective)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  congr 1
  have h : ∀ v : V, Fintype.card (T.SiteBasis Γ (Sum.inr v : E ⊕ V)) = 1 + Fintype.card
      {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} := fun v => by
    rw [add_comm, ← Fintype.card_option]
    exact Fintype.card_congr (Equiv.refl _)
  simp only [h, Finset.prod_const, Finset.card_univ]

/-- In a theory with a fusion multiplicity the vertices carry qudits: on a map with a vertex
the Hilbert space of the model is larger than the tensor product of the spaces of the edges. -/
theorem pow_card_lt_finrank_levinWenSpace [Nonempty V] (a b c : M)
    (h : 1 < Fintype.card (T.V a b c)) :
    Fintype.card M ^ Fintype.card E < Module.finrank ℂ (T.LevinWenSpace Γ) := by
  rw [finrank_levinWenSpace_eq_pow_mul_pow]
  have : Nonempty M := ⟨T.one⟩
  have : Nonempty (T.V a b c) := Fintype.card_pos_iff.1 (by omega)
  have hm : 0 < Fintype.card
      {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} :=
    Fintype.card_pos_iff.2 ⟨⟨⟨a, b, c, Classical.arbitrary _⟩, h⟩⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have h2 : 1 < (1 + Fintype.card
      {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)}) ^ Fintype.card V :=
    Nat.one_lt_pow (by omega) (by omega)
  exact lt_mul_of_one_lt_right (pow_pos Fintype.card_pos _) h2

end General

section Examples

/-- The Fibonacci theory on the tetrahedron, with its six edges, has a Hilbert space of
dimension `2 ^ 6`: one qubit for each edge. -/
theorem finrank_levinWenSpace_fibonacci_tetrahedron :
    Module.finrank ℂ (fibonacci.LevinWenSpace tetrahedron) = 64 := by
  rw [finrank_levinWenSpace_of_subsingleton fibonacci tetrahedron fun a b c => inferInstance]
  simp

/-- The Fibonacci theory on the theta graph on the sphere has a Hilbert space of dimension
`2 ^ 3`. -/
theorem finrank_levinWenSpace_fibonacci_thetaSphere :
    Module.finrank ℂ (fibonacci.LevinWenSpace thetaSphere) = 8 := by
  rw [finrank_levinWenSpace_of_subsingleton fibonacci thetaSphere fun a b c => inferInstance]
  simp

/-- The trivial theory, with one label, has a Hilbert space of dimension one on every map. -/
theorem finrank_levinWenSpace_trivial {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F) :
    Module.finrank ℂ (trivial.LevinWenSpace Γ) = 1 := by
  rw [finrank_levinWenSpace_of_subsingleton trivial Γ fun a b c =>
    inferInstanceAs (Subsingleton Unit)]
  simp

/-- The Fibonacci theory on the theta graph on the torus, the hexagonal lattice with one
hexagon, has a Hilbert space of dimension `2 ^ 3`. The midpoints of the three edges are the
vertices of the kagome lattice of this torus: the space has one qubit at each of them. -/
theorem finrank_levinWenSpace_fibonacci_thetaTorus :
    Module.finrank ℂ (fibonacci.LevinWenSpace thetaTorus) = 8 := by
  rw [finrank_levinWenSpace_of_subsingleton fibonacci thetaTorus fun a b c => inferInstance]
  simp

/-- The space of the Fibonacci theory on the hexagonal lattice with one hexagon on the torus is
the space of three qubits, one for each edge: an isometric isomorphism takes the basis vector
of a bit string to the basis vector of the configuration with these labels on the edges. The
Fibonacci labels are their own duals, so no direction of the edges enters. -/
theorem exists_linearIsometryEquiv_fibonacci_thetaTorus :
    ∃ Φ : EuclideanSpace ℂ (Fin 3 → Bool) ≃ₗᵢ[ℂ] fibonacci.LevinWenSpace thetaTorus,
      ∀ l : Fin 3 → Bool, ∃ c : (x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaTorus x,
        (∀ d, fibonacci.dartLabel thetaTorus c d = l (thetaTorus.edge d)) ∧
          Φ (EuclideanSpace.single l 1) = basisVector fibonacci thetaTorus c := by
  have hdir : ∀ e : Fin 3, thetaTorus.edge ((![0, 1, 5] : Fin 3 → Fin 6) e) = e := by decide
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_of_subsingleton fibonacci thetaTorus
    (fun a b c => inferInstance) ![0, 1, 5] hdir
  refine ⟨Φ, fun l => ⟨_, fun d => ?_, (hΦ l).2⟩⟩
  rcases (thetaTorus.edge_eq_iff ((![0, 1, 5] : Fin 3 → Fin 6) (thetaTorus.edge d)) d).1
    (hdir _) with h | h
  · have h1 := (hΦ l).1 (thetaTorus.edge d)
    rwa [← h] at h1
  · have h1 := FullRegister.dartLabel_flip fibonacci thetaTorus
      (fibonacci.edgeConfig thetaTorus ![0, 1, 5] hdir l)
      ((![0, 1, 5] : Fin 3 → Fin 6) (thetaTorus.edge d))
    rw [(hΦ l).1, dual_fibonacci, ← h] at h1
    exact h1

/-- For the pointed theory of a finite group `G`, commutative or not, whose model is the lattice
gauge theory of `G`, the space has one copy of `ℂ^|G|` for each edge: its dimension is
`|G| ^ |E|`. -/
theorem finrank_levinWenSpace_pointed (G : Type) [Group G] [Fintype G] [DecidableEq G] {D : Type}
    {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (Γ : CombinatorialMapB D V E F) :
    Module.finrank ℂ ((pointed G).LevinWenSpace Γ) = Fintype.card G ^ Fintype.card E :=
  finrank_levinWenSpace_of_subsingleton (pointed G) Γ fun a b c =>
    inferInstanceAs (Subsingleton (PLift (a * b = c)))

/-- For the theory of the representations of a finite abelian group `A`, whose labels are the
characters of `A` with their products as fusion rules, the space has one copy of `ℂ^|A|` for
each edge: its dimension is `|A| ^ |E|`. -/
theorem finrank_levinWenSpace_characters (A : Type) [CommGroup A] [Finite A]
    [Fintype (A →* ℂˣ)] [DecidableEq (A →* ℂˣ)] {D : Type} {V E F : Type*} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Γ : CombinatorialMapB D V E F) :
    Module.finrank ℂ ((pointed (A →* ℂˣ)).LevinWenSpace Γ) = Nat.card A ^ Fintype.card E := by
  have : NeZero (Monoid.exponent A : ℂ) :=
    ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite (G := A))⟩
  rw [finrank_levinWenSpace_pointed, ← Nat.card_eq_fintype_card,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

/-- The pointed theory of the symmetric group on three letters has a space of dimension `6 ^ 3`
on the hexagonal lattice with one hexagon on the torus. -/
theorem finrank_levinWenSpace_pointed_perm_thetaTorus :
    Module.finrank ℂ ((pointed (Equiv.Perm (Fin 3))).LevinWenSpace thetaTorus) = 216 := by
  rw [finrank_levinWenSpace_pointed]
  simp [Fintype.card_perm]
  rfl

end Examples

section Plaquette

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq F] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F)

/-- The plaquette operators act on this space, and they are supported on the subspace of the
vertex constraints: the operator of a face `p` takes to `0` the basis vector of a configuration
that is not admissible at a vertex of `p`. -/
theorem plaquetteOp_basisVector_of_not_isAdmissibleAt (b : {dir : E → D // Γ.IsBranching dir})
    (p : F) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) (hd : Γ.face d = p)
    (h : ¬ T.IsAdmissibleAt Γ b.1 c (Γ.vert d)) :
    T.plaquetteOp Γ b p (basisVector T Γ c) = 0 :=
  LevinWenTest.plaquetteOp_single_of_not_isAdmissibleAt T Γ b p c d hd h

/-- On a trivalent map the plaquette operators commute with the vertex operators, as operators
on this space. -/
theorem plaquetteOp_vertexProj_apply (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F) (v : V) (ψ : T.LevinWenSpace Γ) :
    T.plaquetteOp Γ b p (T.vertexProj Γ b v ψ) = T.vertexProj Γ b v (T.plaquetteOp Γ b p ψ) :=
  congrArg (fun A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) => A ψ)
    (LevinWenTest.plaquetteOp_comm_vertexProj T hΓ b.2 p v)

/-- On a trivalent map the plaquette operators commute with each other, as operators on this
space. -/
theorem plaquetteOp_comm_apply (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
    (p q : F) (ψ : T.LevinWenSpace Γ) :
    T.plaquetteOp Γ b p (T.plaquetteOp Γ b q ψ) = T.plaquetteOp Γ b q (T.plaquetteOp Γ b p ψ) :=
  congrArg (fun A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) => A ψ)
    (LatticeConjectures.LevinWenNet.commute_plaquetteOp hΓ b p q).eq

/-- On a trivalent map each plaquette operator is a projection of this space: applying it twice
is applying it once. -/
theorem plaquetteOp_plaquetteOp_apply (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : F) (ψ : T.LevinWenSpace Γ) :
    T.plaquetteOp Γ b p (T.plaquetteOp Γ b p ψ) = T.plaquetteOp Γ b p ψ :=
  congrArg (fun A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) => A ψ)
    (LatticeConjectures.LevinWenNet.plaquetteOp_mul_self hΓ b p)

end Plaquette

section ThetaSphere

/-- The plaquette operator adds a vacuum loop. On the theta graph on the sphere, for any
fusion theory, the plaquette operator of the face `1` takes the basis vector of the vacuum
configuration to a vector whose inner product with the basis vector of the configuration with
a loop with label `s` around that face is `d_s / D²`, where `D²` is the sum of the squares of
the quantum dimensions. -/
theorem inner_basisVector_plaquetteOp_thetaSphere_vacuumConfig {M : Type} [Fintype M]
    [DecidableEq M] (T : FusionTheory M) (s : M) :
    inner ℂ (basisVector T thetaSphere (LevinWenTest.loopConfig T s))
        (T.plaquetteOp thetaSphere ⟨![0, 1, 5], LevinWenTest.thetaSphere_isBranching⟩ 1
          (basisVector T thetaSphere (LevinWenTest.vacuumConfig T))) =
      ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) := by
  have h := LevinWenTest.plaquetteOp_thetaSphere_vacuumConfig T s
  change inner ℂ (EuclideanSpace.single (LevinWenTest.loopConfig T s) (1 : ℂ))
    (T.plaquetteOp thetaSphere ⟨![0, 1, 5], LevinWenTest.thetaSphere_isBranching⟩ 1
      (EuclideanSpace.single (LevinWenTest.vacuumConfig T) 1)) = _
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  exact h

/-- For the semion theory on the theta graph on the sphere, the plaquette operator of the face
`1` takes the basis vector of the configuration with the labels `a`, `b` on the edges `1`, `0`
to half the sum of this basis vector and the basis vector of the configuration in which the
two edges around the face have changed their labels: the configuration with `-a`, `b`. -/
theorem plaquetteOp_thetaSphere_semion_basisVector (a b : ℤˣ) :
    semion.plaquetteOp thetaSphere ⟨![0, 1, 5], LevinWenTest.thetaSphere_isBranching⟩ 1
        (basisVector semion thetaSphere (LevinWenTest.semionConfig a b)) =
      (1 / 2 : ℂ) • (basisVector semion thetaSphere (LevinWenTest.semionConfig a b) +
        basisVector semion thetaSphere (LevinWenTest.semionConfig (-a) b)) :=
  LevinWenTest.plaquetteOp_thetaSphere_semionConfig a b

/-- The code space is a subspace of this space. For the theory of `ℤ/2` on the hexagonal
lattice with one hexagon on the torus the space has dimension `8`, three qubits, and the
ground space of the Hamiltonian, the space of the vectors fixed by all the vertex operators
and all the plaquette operators, has dimension `4`: the two encoded qubits of the toric code. -/
theorem finrank_groundSpace_zmodTwo_thetaTorus :
    Module.finrank ℂ (zmodTwo.LevinWenSpace thetaTorus) = 8 ∧
      Module.finrank ℂ (Quantum.groundSpace (zmodTwo.levinWenHamiltonian thetaTorus
        ⟨![0, 1, 5], LevinWenTest.thetaTorus_isBranching⟩) :
          Submodule ℂ (zmodTwo.LevinWenSpace thetaTorus)) = 4 := by
  refine ⟨?_, LevinWenTest.finrank_groundSpace_zmodTwo_thetaTorus⟩
  rw [finrank_levinWenSpace_of_subsingleton zmodTwo thetaTorus
    LevinWenTest.subsingleton_V_zmodTwo]
  simp

end ThetaSphere

end LevinWenSpaceTest

end FusionTheory
