import Canon.BruhatTits.Tree
import Canon.Lemmas.BruhatTits.Vertex
import Canon.Manifold3.TreeAction
import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Other.Proofs.CharacterVariety.BassSerreTree

/-!
# The trees of `SL₂` of the two parts of the library

For an isomorphism of fields `e : F ≃+* F'` carrying a valuation subring `O` onto a discrete
valuation ring `O'`, the graph `Canon.BassSerreTree.graph O` and the tree `BruhatTitsB.tree O' F'`
are the same, equivariantly for `SL₂`. Fixed vertices, fixed edges, edge stabilisers and the
associated surfaces therefore agree for two representations that correspond under `e`.

## Main results

* `BruhatTitsB.vertexEquiv`: the bijection of vertices; `vertexEquiv_adj_iff`, `vertexEquiv_smul`.
* `BruhatTitsB.fixesVertex_iff`, `BruhatTitsB.fixesEdge_iff`,
  `BruhatTitsB.isNontrivialAction_iff`, `BruhatTitsB.comap_edgeStabilizer_eq`.
* `Manifold3.hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges`.
-/

noncomputable section

open scoped Pointwise MatrixGroups

namespace BruhatTitsB

open Canon.BassSerreTree (PlaneLattice matrixMap)

variable {F F' : Type*} [Field F] [Field F'] {O : ValuationSubring F} {O' : ValuationSubring F'}
  (e : F ≃+* F')

/-- The ring membership condition read along the inverse isomorphism. -/
theorem mem_iff_symm_mem (h : ∀ x, x ∈ O ↔ e x ∈ O') (x : F') : x ∈ O' ↔ e.symm x ∈ O := by
  rw [h, e.apply_symm_apply]

/-- Applying `e.symm` after `e` in each coordinate gives the vector back. -/
theorem symm_comp_comp (v : Fin 2 → F) : e.symm ∘ (e ∘ v) = v :=
  funext fun i => e.symm_apply_apply (v i)

/-- Applying `e` after `e.symm` in each coordinate gives the vector back. -/
theorem comp_symm_comp (v : Fin 2 → F') : e ∘ (e.symm ∘ v) = v :=
  funext fun i => e.apply_symm_apply (v i)

variable {e} (h : ∀ x, x ∈ O ↔ e x ∈ O')

/-- A submodule of the plane over `O` carried to the plane over `O'` by `e` in each coordinate. -/
def transferSubmodule (L : Submodule O (Fin 2 → F)) : Submodule O' (Fin 2 → F') where
  carrier := {v | e.symm ∘ v ∈ L}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    convert L.zero_mem
    ext i
    simp
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq] at hv hw ⊢
    convert L.add_mem hv hw
    ext i
    simp
  smul_mem' r v hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    convert L.smul_mem ⟨e.symm r.1, (mem_iff_symm_mem e h _).1 r.2⟩ hv
    ext i
    change e.symm ((r : F') * v i) = e.symm (r : F') * e.symm (v i)
    exact map_mul _ _ _

/-- Membership in a transferred submodule. -/
theorem mem_transferSubmodule {L : Submodule O (Fin 2 → F)} {v : Fin 2 → F'} :
    v ∈ transferSubmodule h L ↔ e.symm ∘ v ∈ L :=
  Iff.rfl

/-- The image of a vector lies in the transferred submodule exactly when the vector lies in the
submodule. -/
theorem comp_mem_transferSubmodule {L : Submodule O (Fin 2 → F)} {v : Fin 2 → F} :
    e ∘ v ∈ transferSubmodule h L ↔ v ∈ L := by
  rw [mem_transferSubmodule, symm_comp_comp e]

/-- Transfer preserves and reflects inclusions. -/
theorem transferSubmodule_le_iff {L L' : Submodule O (Fin 2 → F)} :
    transferSubmodule h L ≤ transferSubmodule h L' ↔ L ≤ L' :=
  ⟨fun hle _ hv => (comp_mem_transferSubmodule h).1 (hle ((comp_mem_transferSubmodule h).2 hv)),
    fun hle _ hv => hle hv⟩

/-- Transfer preserves and reflects strict inclusions. -/
theorem transferSubmodule_lt_iff {L L' : Submodule O (Fin 2 → F)} :
    transferSubmodule h L < transferSubmodule h L' ↔ L < L' := by
  simp only [lt_iff_le_not_ge, transferSubmodule_le_iff]

/-- Transferring back gives the submodule. -/
theorem transferSubmodule_symm (L : Submodule O (Fin 2 → F)) :
    transferSubmodule (e := e.symm) (mem_iff_symm_mem e h) (transferSubmodule h L) = L := by
  ext v
  rw [mem_transferSubmodule, RingEquiv.symm_symm, comp_mem_transferSubmodule]

/-- Transfer turns multiples by `c` into multiples by `e c`. -/
theorem transferSubmodule_smul {c : F} (hc : c ≠ 0) (L : Submodule O (Fin 2 → F)) :
    transferSubmodule h (c • L) = e c • transferSubmodule h L := by
  ext v
  rw [mem_transferSubmodule, mem_smul_iff₀ hc, mem_smul_iff₀ ((map_ne_zero_iff _ e.injective).2 hc),
    mem_transferSubmodule]
  have : e.symm ∘ ((e c)⁻¹ • v) = c⁻¹ • (e.symm ∘ v) := by
    ext i
    simp
  rw [this]

/-- Transfer turns the image under `g` into the image under `g` transported along `e`. -/
theorem transferSubmodule_map (g : SL(2, F)) (L : Submodule O (Fin 2 → F)) :
    transferSubmodule h (L.map (matrixMap g)) =
      mapMat (Matrix.SpecialLinearGroup.map e.toRingHom g : Matrix (Fin 2) (Fin 2) F')
        (transferSubmodule h L) := by
  have key : ∀ w : Fin 2 → F,
      e ∘ (g : Matrix (Fin 2) (Fin 2) F).mulVec w =
        (Matrix.SpecialLinearGroup.map e.toRingHom g : Matrix (Fin 2) (Fin 2) F').mulVec (e ∘ w) :=
    fun w => funext fun i => e.toRingHom.map_mulVec (g : Matrix (Fin 2) (Fin 2) F) w i
  ext v
  rw [mem_transferSubmodule, Submodule.mem_map, mem_mapMat]
  constructor
  · rintro ⟨w, hw, hv⟩
    refine ⟨e ∘ w, (comp_mem_transferSubmodule h).2 hw, ?_⟩
    rw [Canon.BassSerreTree.matrixMap_apply] at hv
    rw [← key, hv, comp_symm_comp e]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e.symm ∘ w, hw, ?_⟩
    rw [Canon.BassSerreTree.matrixMap_apply]
    have := key (e.symm ∘ w)
    rw [comp_symm_comp e] at this
    rw [← this, symm_comp_comp e]

/-- The isomorphism of valuation rings given by `e`. -/
def valuationRingEquiv : O ≃+* O' where
  toFun x := ⟨e (x : F), (h x).1 x.2⟩
  invFun x := ⟨e.symm (x : F'), (mem_iff_symm_mem e h x).1 x.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : F))
  right_inv x := Subtype.ext (e.apply_symm_apply (x : F'))
  map_mul' x y := Subtype.ext (map_mul e (x : F) y)
  map_add' x y := Subtype.ext (map_add e (x : F) y)

/-- The isomorphism of valuation rings matches the maximal ideals. -/
theorem valuationRingEquiv_mem_maximalIdeal (r : O) :
    valuationRingEquiv h r ∈ IsLocalRing.maximalIdeal O' ↔ r ∈ IsLocalRing.maximalIdeal O := by
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- Transfer commutes with multiplication by the maximal ideals. -/
theorem transferSubmodule_maximalIdeal_smul (L : Submodule O (Fin 2 → F)) :
    transferSubmodule h (IsLocalRing.maximalIdeal O • L) =
      IsLocalRing.maximalIdeal O' • transferSubmodule h L := by
  apply le_antisymm
  · intro v hv
    have key : ∀ x ∈ IsLocalRing.maximalIdeal O • L,
        e ∘ x ∈ IsLocalRing.maximalIdeal O' • transferSubmodule h L := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun r hr n hn => ?_) (fun x y hx hy => ?_)
      · have : e ∘ (r • n) = valuationRingEquiv h r • (e ∘ n) :=
          funext fun i => map_mul e (r : F) (n i)
        rw [this]
        exact Submodule.smul_mem_smul ((valuationRingEquiv_mem_maximalIdeal h r).2 hr)
          ((comp_mem_transferSubmodule h).2 hn)
      · convert Submodule.add_mem _ hx hy
        ext i
        simp
    have := key _ hv
    rwa [comp_symm_comp e] at this
  · intro v hv
    refine Submodule.smul_induction_on hv (fun r hr n hn => ?_) (fun x y hx hy => add_mem hx hy)
    have : e.symm ∘ (r • n) = (valuationRingEquiv h).symm r • (e.symm ∘ n) :=
      funext fun i => map_mul e.symm (r : F') (n i)
    rw [mem_transferSubmodule, this]
    refine Submodule.smul_mem_smul ((valuationRingEquiv_mem_maximalIdeal h _).1 ?_) hn
    rwa [RingEquiv.apply_symm_apply]

include h in
/-- A transferred lattice is a lattice. -/
theorem isLattice_transferSubmodule {L : Submodule O (Fin 2 → F)} (hL : L.IsLattice F) :
    (transferSubmodule h L).IsLattice F' where
  fg := by
    obtain ⟨s, hs⟩ := hL.fg
    classical
    refine ⟨s.image fun w => e ∘ w, le_antisymm ?_ fun v hv => ?_⟩
    · rw [Submodule.span_le]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact (comp_mem_transferSubmodule h).2 (hs ▸ Submodule.subset_span hw)
    · rw [mem_transferSubmodule, ← hs] at hv
      have key : ∀ x ∈ Submodule.span O (s : Set (Fin 2 → F)), e ∘ x ∈
          Submodule.span O' (s.image fun w => e ∘ w : Finset (Fin 2 → F')) := by
        intro x hx
        refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_)
          (fun r y _ hy => ?_) hx
        · exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
        · convert Submodule.zero_mem _
          ext i
          simp
        · convert add_mem hy hz
          ext i
          simp
        · convert Submodule.smul_mem _ (valuationRingEquiv h r) hy
          exact funext fun i => map_mul e (r : F) (y i)
      have := key _ hv
      rwa [comp_symm_comp e] at this
  span_eq_top := by
    rw [eq_top_iff]
    intro v _
    have key : ∀ x ∈ Submodule.span F (L : Set (Fin 2 → F)),
        e ∘ x ∈ Submodule.span F' (transferSubmodule h L : Set (Fin 2 → F')) := by
      intro x hx
      refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_)
        (fun r y _ hy => ?_) hx
      · exact Submodule.subset_span ((comp_mem_transferSubmodule h).2 hy)
      · convert Submodule.zero_mem _
        ext i
        simp
      · convert add_mem hy hz
        ext i
        simp
      · convert Submodule.smul_mem _ (e r) hy
        exact funext fun i => map_mul e r (y i)
    have := key (e.symm ∘ v) (hL.span_eq_top ▸ Submodule.mem_top)
    rwa [comp_symm_comp e] at this

variable [IsDiscreteValuationRing O']

/-- The lattice over `O'` given by a lattice over `O`. -/
def transferLattice (L : PlaneLattice O) : Lattice O' F' :=
  ⟨transferSubmodule h L.1, isLattice_transferSubmodule h L.2⟩

/-- The vertices of `Canon.BassSerreTree.graph O` correspond to those of `BruhatTitsB.tree O' F'`
along a field isomorphism carrying `O` to `O'`. -/
def vertexEquiv : Canon.BassSerreTree.Vertex O ≃ Vertex O' F' where
  toFun := Quotient.lift (fun L => Vertex.mk (transferLattice h L)) (by
    rintro L L' ⟨a, ha⟩
    refine (Vertex.mk_eq_mk_iff.2 ⟨e a, (map_ne_zero_iff _ e.injective).2 a.ne_zero, ?_⟩).symm
    change transferSubmodule h L'.1 = e a • transferSubmodule h L.1
    rw [← transferSubmodule_smul h a.ne_zero, ← ha]
    rfl)
  invFun := Quotient.lift
    (fun L : Lattice O' F' => Canon.BassSerreTree.Vertex.of
      ⟨transferSubmodule (e := e.symm) (mem_iff_symm_mem e h) L.1,
        isLattice_transferSubmodule _ L.2⟩)
    (by
      rintro L L' ⟨a, ha⟩
      refine (Canon.BassSerreTree.Vertex.of_eq_of.2
        ⟨Units.map e.symm.toRingHom.toMonoidHom a, ?_⟩).symm
      refine ((transferSubmodule_smul (mem_iff_symm_mem e h) a.ne_zero L'.1).symm).trans ?_
      rw [← ha]
      rfl)
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h L => exact congrArg _ (Subtype.ext (transferSubmodule_symm h L.1))
  right_inv v := by
    induction v using Quotient.inductionOn' with
    | h L =>
      refine congrArg Vertex.mk (Subtype.ext ?_)
      exact transferSubmodule_symm (mem_iff_symm_mem e h) L.1

/-- The correspondence of vertices on the class of a lattice. -/
theorem vertexEquiv_of (L : PlaneLattice O) :
    vertexEquiv h (Canon.BassSerreTree.Vertex.of L) = Vertex.mk (transferLattice h L) :=
  rfl

/-- Every lattice over `O'` is transferred from one over `O`. -/
theorem exists_transferLattice_eq (L : Lattice O' F') :
    ∃ M : PlaneLattice O, transferLattice h M = L :=
  ⟨⟨transferSubmodule (e := e.symm) (mem_iff_symm_mem e h) L.1,
    isLattice_transferSubmodule _ L.2⟩,
    Subtype.ext (transferSubmodule_symm (mem_iff_symm_mem e h) L.1)⟩

/-- The correspondence of vertices preserves and reflects adjacency. -/
theorem vertexEquiv_adj_iff {v w : Canon.BassSerreTree.Vertex O} :
    (tree O' F').Adj (vertexEquiv h v) (vertexEquiv h w) ↔
      (Canon.BassSerreTree.graph O).Adj v w := by
  rw [tree, Canon.BassSerreTree.graph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
  have key : ∀ v w : Canon.BassSerreTree.Vertex O,
      (∃ L L' : Lattice O' F', Vertex.mk L = vertexEquiv h v ∧ Vertex.mk L' = vertexEquiv h w ∧
        IsLocalRing.maximalIdeal O' • L'.1 < L.1 ∧ L.1 < L'.1) ↔
      ∃ L L' : PlaneLattice O, Canon.BassSerreTree.Vertex.of L = v ∧
        Canon.BassSerreTree.Vertex.of L' = w ∧
        IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1 := by
    intro v w
    constructor
    · rintro ⟨L, L', hL, hL', h1, h2⟩
      obtain ⟨M, rfl⟩ := exists_transferLattice_eq h L
      obtain ⟨M', rfl⟩ := exists_transferLattice_eq h L'
      refine ⟨M, M', (vertexEquiv h).injective hL, (vertexEquiv h).injective hL', ?_,
        (transferSubmodule_lt_iff h).1 h2⟩
      exact (transferSubmodule_lt_iff h).1 (by
        rw [transferSubmodule_maximalIdeal_smul h]; exact h1)
    · rintro ⟨L, L', rfl, rfl, h1, h2⟩
      refine ⟨transferLattice h L, transferLattice h L', rfl, rfl, ?_,
        (transferSubmodule_lt_iff h).2 h2⟩
      have := (transferSubmodule_lt_iff h).2 h1
      rwa [transferSubmodule_maximalIdeal_smul h] at this
  rw [key, key, (vertexEquiv h).injective.ne_iff]

/-- The correspondence of vertices is equivariant for `SL₂`. -/
theorem vertexEquiv_smul (g : SL(2, F)) (v : Canon.BassSerreTree.Vertex O) :
    vertexEquiv h (g • v) = Matrix.SpecialLinearGroup.map e.toRingHom g • vertexEquiv h v := by
  obtain ⟨L, rfl⟩ := v.exists_of
  rw [Canon.BassSerreTree.smul_of, vertexEquiv_of, vertexEquiv_of, Vertex.smul_mk]
  exact congrArg Vertex.mk (Subtype.ext (transferSubmodule_map h g L.1))

variable {Γ : Type*} [Group Γ] {ρ : Γ →* SL(2, F)} {ρ' : Γ →* SL(2, F')}
  (hρ : ∀ γ, Matrix.SpecialLinearGroup.map e.toRingHom (ρ γ) = ρ' γ)

include hρ in
/-- A group element fixes a vertex through one representation exactly when it fixes the
corresponding vertex through the other. -/
theorem smul_vertexEquiv_eq_iff (γ : Γ) (v : Canon.BassSerreTree.Vertex O) :
    ρ' γ • vertexEquiv h v = vertexEquiv h v ↔ ρ γ • v = v := by
  rw [← hρ, ← vertexEquiv_smul, (vertexEquiv h).apply_eq_iff_eq]

include h hρ in
/-- The two notions of a subgroup fixing a vertex agree. -/
theorem fixesVertex_iff (H : Subgroup Γ) :
    Canon.BassSerreTree.FixesVertex O ρ H ↔ ∃ s : Vertex O' F', ∀ γ ∈ H, ρ' γ • s = s := by
  rw [(vertexEquiv h).surjective.exists]
  simp only [smul_vertexEquiv_eq_iff h hρ]
  rfl

include h hρ in
/-- The two notions of a subgroup fixing an edge agree. -/
theorem fixesEdge_iff (H : Subgroup Γ) :
    Canon.BassSerreTree.FixesEdge O ρ H ↔
      ∃ s t : Vertex O' F', (tree O' F').Adj s t ∧ ∀ γ ∈ H, ρ' γ • s = s ∧ ρ' γ • t = t := by
  rw [(vertexEquiv h).surjective.exists]
  refine exists_congr fun v => ?_
  rw [(vertexEquiv h).surjective.exists]
  simp only [smul_vertexEquiv_eq_iff h hρ, vertexEquiv_adj_iff]

include h hρ in
/-- An element fixes some vertex in one tree exactly when it does in the other. -/
theorem exists_smul_vertex_eq_iff (γ : Γ) :
    (∃ v : Canon.BassSerreTree.Vertex O, ρ γ • v = v) ↔ ∃ s : Vertex O' F', ρ' γ • s = s := by
  rw [(vertexEquiv h).surjective.exists]
  simp only [smul_vertexEquiv_eq_iff h hρ]

include h hρ in
/-- The two notions of a nontrivial action agree. -/
theorem isNontrivialAction_iff :
    Canon.BassSerreTree.IsNontrivialAction O ρ ↔
      ¬ ∃ s : Vertex O' F', ∀ γ, ρ' γ • s = s := by
  rw [(vertexEquiv h).surjective.exists]
  simp only [smul_vertexEquiv_eq_iff h hρ, not_exists, not_forall]
  rfl

include hρ in
/-- Corresponding edges have the same stabiliser in the group. -/
theorem comap_edgeStabilizer_eq (v w : Canon.BassSerreTree.Vertex O) :
    (MulAction.stabilizer SL(2, F') (vertexEquiv h v) ⊓
        MulAction.stabilizer SL(2, F') (vertexEquiv h w)).comap ρ' =
      (MulAction.stabilizer SL(2, F) v ⊓ MulAction.stabilizer SL(2, F) w).comap ρ := by
  ext γ
  simp only [Subgroup.mem_comap, Subgroup.mem_inf, MulAction.mem_stabilizer_iff,
    smul_vertexEquiv_eq_iff h hρ]

end BruhatTitsB

namespace Manifold3

open Canon.CharacterVariety (pi1Image PiecesFixVerticesAndEdges)

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The image of the fundamental group of a subset `W` moved along a path `γ` consists of the
classes `γ · ℓ · γ⁻¹` of the loops `ℓ` in `W`. -/
theorem mem_pi1Image_iff {W : Set M} (w : W) (γ : Path x₀ (w : M)) (g : FundamentalGroup M x₀) :
    g ∈ pi1Image W w γ ↔ ∃ ℓ : Path (w : M) (w : M), (∀ t, ℓ t ∈ W) ∧ conjLoop γ ℓ = g := by
  have conj_eq : ∀ a : Path.Homotopic.Quotient (w : M) (w : M),
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.fromPath a) =
        FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk γ).trans
          (a.trans (Path.Homotopic.Quotient.mk γ).symm)) :=
    fun a => rfl
  have conjLoop_eq : ∀ ℓ : Path (w : M) (w : M), conjLoop γ ℓ =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := fun ℓ => by
    rw [conj_eq, ← Path.Homotopic.Quotient.trans_assoc, conjLoop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Path.Homotopic.Quotient.ind with
    | mk l =>
      refine ⟨l.map continuous_subtype_val, fun t => (l t).2, ?_⟩
      rw [conjLoop_eq]
      rfl
  · rintro ⟨ℓ, hℓ, rfl⟩
    let l : Path w w :=
      { toFun := fun t => ⟨ℓ t, hℓ t⟩
        continuous_toFun := ℓ.continuous.subtype_mk _
        source' := Subtype.ext ℓ.source
        target' := Subtype.ext ℓ.target }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l), ?_⟩
    rw [conjLoop_eq]
    rfl

/-- A loop in a set stays in the component of its base point. -/
theorem forall_mem_iff_forall_mem_connectedComponentIn {A : Set M} {a : M}
    (ℓ : Path a a) : (∀ t, ℓ t ∈ A) ↔ ∀ t, ℓ t ∈ connectedComponentIn A a :=
  ⟨fun hℓ t => (isPreconnected_range ℓ.continuous).subset_connectedComponentIn
    ⟨0, ℓ.source⟩ (Set.range_subset_iff.2 hℓ) ⟨t, rfl⟩,
    fun hℓ t => connectedComponentIn_subset _ _ (hℓ t)⟩

variable {F F' : Type*} [Field F] [Field F'] {O : ValuationSubring F} {O' : ValuationSubring F'}
  [IsDiscreteValuationRing O'] {e : F ≃+* F'} (h : ∀ x, x ∈ O ↔ e x ∈ O')
  {ρ : FundamentalGroup M x₀ →* SL(2, F)} {ρ' : FundamentalGroup M x₀ →* SL(2, F')}
  (hρ : ∀ γ, Matrix.SpecialLinearGroup.map e.toRingHom (ρ γ) = ρ' γ)

include h hρ in
/-- For a properly embedded surface in a 3-manifold, having fixed vertices and edges on the
Bruhat–Tits tree is the condition `Canon.CharacterVariety.PiecesFixVerticesAndEdges`. -/
theorem hasFixedVerticesAndEdges_iff_piecesFixVerticesAndEdges {S : Set M}
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    HasFixedVerticesAndEdges (BruhatTitsB.tree O' F') x₀ ρ' S ↔
      PiecesFixVerticesAndEdges O ρ S := by
  constructor
  · rintro ⟨-, -, -, -, -, hv, he⟩
    refine ⟨fun w hw γ => (BruhatTitsB.fixesVertex_iff h hρ _).2 ?_,
      fun w hw γ => (BruhatTitsB.fixesEdge_iff h hρ _).2 ?_⟩
    · obtain ⟨s, hs⟩ := hv w γ hw
      refine ⟨s, fun g hg => ?_⟩
      obtain ⟨ℓ, hℓ, rfl⟩ := (mem_pi1Image_iff (W := connectedComponentIn Sᶜ w)
        ⟨w, mem_connectedComponentIn hw⟩ γ g).1 hg
      exact hs ℓ ((forall_mem_iff_forall_mem_connectedComponentIn (A := Sᶜ) ℓ).2 hℓ)
    · obtain ⟨s, t, hst, hs⟩ := he w γ hw
      refine ⟨s, t, hst, fun g hg => ?_⟩
      obtain ⟨ℓ, hℓ, rfl⟩ := (mem_pi1Image_iff (W := connectedComponentIn S w)
        ⟨w, mem_connectedComponentIn hw⟩ γ g).1 hg
      exact hs ℓ ((forall_mem_iff_forall_mem_connectedComponentIn ℓ).2 hℓ)
  · intro hp
    refine ⟨hM, hS, BruhatTitsB.tree_isTree,
      fun γ v w hvw => (BruhatTitsB.smul_adj_iff _).2 hvw,
      fun γ v w hvw hswap => BruhatTitsB.not_adj_smul (ρ' γ) v
        (by rw [hswap.1]; exact hvw.symm),
      fun a p ha => ?_, fun a p ha => ?_⟩
    · obtain ⟨s, hs⟩ := (BruhatTitsB.fixesVertex_iff h hρ _).1 (hp.complement_fixesVertex a ha p)
      exact ⟨s, fun ℓ hℓ => hs _ ((mem_pi1Image_iff (W := connectedComponentIn Sᶜ a)
        ⟨a, mem_connectedComponentIn (F := Sᶜ) ha⟩ p _).2
        ⟨ℓ, (forall_mem_iff_forall_mem_connectedComponentIn (A := Sᶜ) ℓ).1 hℓ, rfl⟩)⟩
    · obtain ⟨s, t, hst, hs⟩ :=
        (BruhatTitsB.fixesEdge_iff h hρ _).1 (hp.surface_fixesEdge a ha p)
      exact ⟨s, t, hst, fun ℓ hℓ => hs _ ((mem_pi1Image_iff (W := connectedComponentIn S a)
        ⟨a, mem_connectedComponentIn ha⟩ p _).2
        ⟨ℓ, (forall_mem_iff_forall_mem_connectedComponentIn ℓ).1 hℓ, rfl⟩)⟩

end Manifold3
