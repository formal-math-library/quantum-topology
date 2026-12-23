import Canon.CombinatorialMap.Chain
import Canon.Lemmas.CombinatorialMap.Cycles
import Mathlib.FieldTheory.Finiteness

/-!
# Chains modulo 2 and the first homology of a combinatorial map

For a combinatorial map with edges `E`, the chains modulo 2 are the functions `E → ZMod 2`, and
the dot product of two chains counts their common edges modulo 2. The star of a vertex is a chain,
and so is the boundary of a face, which is the star of the face in the dual map.

The first part of the file proves that the boundary of a face meets the star of every vertex
evenly (it is a cycle), and that the chain of an edge path meets the star of a vertex oddly
exactly when the vertex is one, and only one, of the two ends of the path.

The second part counts dimensions. The cycles are the chains that meet the star of every vertex
evenly, and the boundaries are the sums of boundaries of faces. The main result
`CombinatorialMapB.card_homology` says that on a map of genus `g` the cycles modulo the boundaries
form a group with `4 ^ g` elements, the first homology of the surface with coefficients in `ℤ/2`:
in a connected map the only relation between the stars of the vertices is that they add up to
zero, the same holds for the boundaries of the faces by duality, and the cycles are the orthogonal
complement of the stars.
-/

open Module

namespace CombinatorialMapB


variable {D V E F : Type*} [Fintype D]

/-- Turning a dart around its vertex does not change the vertex. -/
theorem vert_rot (M : CombinatorialMapB D V E F) (d : D) : M.vert (M.rot d) = M.vert d := by
  rw [eq_comm, M.vert_eq_iff, Equiv.Perm.sameCycle_apply_right]

/-- The two ends of an edge lie on the same edge. -/
theorem edge_flip (M : CombinatorialMapB D V E F) (d : D) : M.edge (M.flip d) = M.edge d := by
  rw [eq_comm, M.edge_eq_iff]
  exact Or.inr rfl

/-- The face to the left of the other end of the next dart around a vertex is the face to the left
of the dart. -/
theorem face_flip_rot (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.flip (M.rot d)) = M.face d := by
  rw [M.face_eq_iff]
  refine ⟨1, ?_⟩
  rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip]
  exact M.rot.symm_apply_apply d

/-- The darts on the edge of a dart `d` are `d` and the other end of its edge. -/
theorem filter_edge_eq [DecidableEq D] [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) :
    (Finset.univ.filter fun d' => M.edge d' = M.edge d) = {d, M.flip d} := by
  ext d'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [eq_comm, M.edge_eq_iff]

/-- The value of the star of a vertex `v` at the edge of a dart `d` counts the ends of the edge
at `v`. -/
theorem star_edge [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) (v : V)
    (d : D) : M.star v (M.edge d) =
      (if M.vert d = v then 1 else 0) + (if M.vert (M.flip d) = v then 1 else 0) := by
  classical
  have h : (Finset.univ.filter fun d' => M.vert d' = v ∧ M.edge d' = M.edge d) =
      ({d, M.flip d} : Finset D).filter fun d' => M.vert d' = v := by
    rw [← filter_edge_eq, Finset.filter_filter]
    exact Finset.filter_congr fun d' _ => and_comm
  rw [star, h, Finset.filter_insert, Finset.filter_singleton]
  have hne : d ≠ M.flip d := fun h => M.flip_ne d h.symm
  by_cases h1 : M.vert d = v <;> by_cases h2 : M.vert (M.flip d) = v <;>
    simp [h1, h2, hne, one_add_one_eq_two]

/-- The value of the boundary of a face `p`, its star in the dual map, at the edge of a dart `d`
counts the sides of the edge on `p`. -/
theorem dual_star_edge [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (d : D) : M.dual.star p (M.edge d) =
      (if M.face d = p then 1 else 0) + (if M.face (M.flip d) = p then 1 else 0) :=
  M.dual.star_edge p d

/-- The dual of the dual map is the map with each dart renamed to the other end of its edge, so
the star of a vertex in it is the star of the vertex in the map. -/
theorem dual_dual_star [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) (v : V) :
    M.dual.dual.star v = M.star v := by
  funext e
  refine congrArg (Nat.cast : ℕ → ZMod 2) (Finset.card_equiv M.flip fun d => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.edge_flip]
  exact Iff.rfl

/-- The dot product of the star of a vertex with a chain is the sum of the values of the chain
over the ends of edges at the vertex. -/
theorem star_dotProduct [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (v : V) (x : E → ZMod 2) :
    M.star v ⬝ᵥ x = ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), x (M.edge d) := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun d => M.vert d = v) M.edge]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.filter_filter, star, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_filter] at hd
  rw [Nat.cast_one, one_mul, hd.2.2]

/-- The boundary of a face is a cycle: its dot product with the star of every vertex vanishes. -/
theorem star_dotProduct_dual_star [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (v : V) (p : F) : M.star v ⬝ᵥ M.dual.star p = 0 := by
  rw [star_dotProduct]
  simp only [dual_star_edge]
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp M.rot (fun d => if M.vert d = v then
      (if M.face (M.flip d) = p then (1 : ZMod 2) else 0) else 0)]
  simp only [vert_rot, face_flip_rot]
  exact CharTwo.add_self_eq_zero _

/-- The chain of a list of darts with one more dart in front. -/
theorem pathChain_cons [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) (γ : List D) :
    M.pathChain (d :: γ) = Pi.single (M.edge d) 1 + M.pathChain γ := by
  funext e
  simp only [pathChain, List.map_cons, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : M.edge d = e
  · simp [h, add_comm]
  · simp [h, Ne.symm h]

/-- The chain of the empty list of darts is zero. -/
theorem pathChain_nil [DecidableEq E] (M : CombinatorialMapB D V E F) : M.pathChain [] = 0 := by
  funext e
  simp [pathChain]

/-- The boundary of an edge path: the dot product of the star of a vertex `v` with the chain of a
path from `u` to `w` counts how many of the two ends of the path are at `v`. -/
theorem star_dotProduct_pathChain [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (v : V) :
    ∀ (γ : List D) (u w : V), M.IsPath γ u w →
      M.star v ⬝ᵥ M.pathChain γ = (if v = u then 1 else 0) + (if v = w then 1 else 0)
  | [], u, w, h => by
    have h' : u = w := h
    subst h'
    rw [pathChain_nil, dotProduct_zero]
    exact (CharTwo.add_self_eq_zero _).symm
  | d :: γ, u, w, h => by
    obtain ⟨h1, h2⟩ : M.vert d = u ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    rw [pathChain_cons, dotProduct_add, dotProduct_single_one, star_edge,
      star_dotProduct_pathChain M v γ _ w h2, h1]
    have e1 : (if u = v then (1 : ZMod 2) else 0) = if v = u then 1 else 0 := by
      simp only [eq_comm]
    have e2 : (if M.vert (M.flip d) = v then (1 : ZMod 2) else 0) =
        if v = M.vert (M.flip d) then 1 else 0 := by
      simp only [eq_comm]
    rw [e1, e2, add_assoc, ← add_assoc (if v = M.vert (M.flip d) then (1 : ZMod 2) else 0),
      CharTwo.add_self_eq_zero, zero_add]


/-- If the group generated by `rot` and `flip` is transitive on the darts, then so is the group
generated by the rotation and the flip of the dual map. -/
theorem dual_transitive (M : CombinatorialMapB D V E F)
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') (d d' : D) :
    ∃ s ∈ Subgroup.closure {M.dual.rot, M.dual.flip}, s d = d' := by
  obtain ⟨s, hs, hsd⟩ := h d d'
  refine ⟨s, ?_, hsd⟩
  have hle : Subgroup.closure {M.rot, M.flip} ≤ Subgroup.closure {M.dual.rot, M.dual.flip} := by
    rw [Subgroup.closure_le]
    rintro x (rfl | hx)
    · have h1 : M.rot⁻¹ * M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have h2 : M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have h3 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
      rw [mul_inv_cancel_right] at h3
      exact (Subgroup.inv_mem_iff _).mp h3
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact hle hs

/-- A function on the vertices that takes equal values at the two ends of every edge is constant,
when the group generated by `rot` and `flip` is transitive on the darts. -/
theorem eq_of_forall_vert_flip (M : CombinatorialMapB D V E F)
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') {α : Type*} (f : V → α)
    (hf : ∀ d, f (M.vert (M.flip d)) = f (M.vert d)) (u w : V) : f u = f w := by
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨d', rfl⟩ := M.vert_surjective w
  obtain ⟨s, hs, rfl⟩ := h d d'
  have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d, f (M.vert (s d)) = f (M.vert d) := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      intro d
      rcases hx with rfl | hx
      · rw [vert_rot]
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hf d
    | one => intro d; rfl
    | mul x y _ _ hx hy => intro d; rw [Equiv.Perm.mul_apply, hx, hy]
    | inv x _ hx =>
      intro d
      have := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
      exact this.symm
  exact (key s hs d).symm

section Spaces

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The subspace of chains modulo 2 spanned by the stars of the vertices. -/
def starSpan (M : CombinatorialMapB D V E F) : Submodule (ZMod 2) (E → ZMod 2) :=
  LinearMap.range (Fintype.linearCombination (ZMod 2) M.star)

/-- The cycles modulo 2 of a combinatorial map: the chains whose dot product with the star of
every vertex vanishes. -/
noncomputable def cycleSpace (M : CombinatorialMapB D V E F) : Submodule (ZMod 2) (E → ZMod 2) :=
  (dotFormOver (ZMod 2) E).orthogonal M.starSpan

/-- A chain is a cycle when it meets the star of every vertex evenly. -/
theorem mem_cycleSpace (M : CombinatorialMapB D V E F) (x : E → ZMod 2) :
    x ∈ M.cycleSpace ↔ ∀ v, M.star v ⬝ᵥ x = 0 := by
  constructor
  · intro hx v
    refine hx (M.star v) ⟨Pi.single v 1, ?_⟩
    rw [Fintype.linearCombination_apply_single, one_smul]
  · rintro hx _ ⟨f, rfl⟩
    change dotFormOver (ZMod 2) E _ x = 0
    rw [dotFormOver_apply, Fintype.linearCombination_apply]
    have : ∀ e, (∑ v, f v • M.star v) e * x e = ∑ v, f v * (M.star v e * x e) := by
      intro e
      rw [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← Finset.mul_sum]
    have := hx v
    rw [dotProduct] at this
    rw [this, mul_zero]

/-- The dimension of the space of cycles and the dimension of the span of the stars add up to
the number of edges. -/
theorem finrank_cycleSpace_add (M : CombinatorialMapB D V E F) :
    finrank (ZMod 2) M.cycleSpace + finrank (ZMod 2) M.starSpan = Fintype.card E := by
  have h := LinearMap.BilinForm.finrank_orthogonal
    (dotFormOver_nondegenerate (K := ZMod 2) (D := E)) M.starSpan
  have hle := Submodule.finrank_le M.starSpan
  rw [Module.finrank_fintype_fun_eq_card] at h hle
  rw [cycleSpace, h]
  omega

omit [Fintype E] in
/-- In a connected combinatorial map the span of the stars of the vertices has dimension one less
than the number of vertices: the only relation is that all the stars add up to zero. -/
theorem finrank_starSpan_add_one (M : CombinatorialMapB D V E F) [Nonempty D]
    (h : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    finrank (ZMod 2) M.starSpan + 1 = Fintype.card V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Fintype.linearCombination (ZMod 2) M.star)
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hv : Nonempty V := ⟨M.vert (Classical.arbitrary D)⟩
  have hval : ∀ (f : V → ZMod 2) (d : D),
      Fintype.linearCombination (ZMod 2) M.star f (M.edge d) =
        f (M.vert d) + f (M.vert (M.flip d)) := by
    intro f d
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, star_edge, mul_add, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hker : finrank (ZMod 2) (LinearMap.ker (Fintype.linearCombination (ZMod 2) M.star)) = 1 := by
    have h1 : (1 : V → ZMod 2) ∈ LinearMap.ker (Fintype.linearCombination (ZMod 2) M.star) := by
      rw [LinearMap.mem_ker]
      funext e
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      rw [hval]
      exact CharTwo.add_self_eq_zero _
    rw [finrank_eq_one_iff']
    refine ⟨⟨1, h1⟩, ?_, ?_⟩
    · intro h0
      have := congrFun (congrArg Subtype.val h0) (Classical.arbitrary V)
      exact one_ne_zero this
    · rintro ⟨f, hf⟩
      refine ⟨f (Classical.arbitrary V), ?_⟩
      apply Subtype.ext
      funext v
      rw [LinearMap.mem_ker] at hf
      have hd : ∀ d, f (M.vert (M.flip d)) = f (M.vert d) := by
        intro d
        have := congrFun hf (M.edge d)
        rw [hval, Pi.zero_apply] at this
        exact (CharTwo.add_eq_zero.mp this).symm
      change f (Classical.arbitrary V) • (1 : ZMod 2) = f v
      rw [smul_eq_mul, mul_one]
      exact eq_of_forall_vert_flip M h f hd _ _
  rw [starSpan]
  omega

end Spaces

section Homology

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- The subspace of chains modulo 2 spanned by the boundaries of the faces. -/
def boundarySpan (M : CombinatorialMapB D V E F) : Submodule (ZMod 2) (E → ZMod 2) :=
  M.dual.starSpan

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The boundary of a face, its star in the dual map, lies in the span of the boundaries. -/
theorem dual_star_mem_boundarySpan (M : CombinatorialMapB D V E F) (p : F) :
    M.dual.star p ∈ M.boundarySpan := by
  refine ⟨Pi.single p 1, ?_⟩
  rw [Fintype.linearCombination_apply_single, one_smul]

/-- A sum of boundaries of faces is a cycle. -/
theorem boundarySpan_le_cycleSpace (M : CombinatorialMapB D V E F) :
    M.boundarySpan ≤ M.cycleSpace := by
  rintro _ ⟨f, rfl⟩
  rw [mem_cycleSpace]
  intro v
  rw [Fintype.linearCombination_apply, dotProduct_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [dotProduct_smul]
  rw [M.star_dotProduct_dual_star v p, smul_zero]

/-- The boundaries inside the cycles, as a subspace of the space of cycles. -/
noncomputable def boundariesInCycles (M : CombinatorialMapB D V E F) :
    Submodule (ZMod 2) M.cycleSpace :=
  M.boundarySpan.comap M.cycleSpace.subtype

/-- The first homology modulo 2 of a combinatorial map of genus `g`, the cycles modulo the
boundaries, has `4 ^ g` elements. -/
theorem card_homology (M : CombinatorialMapB D V E F) (g : ℕ) (hg : M.HasGenus g) :
    Nat.card (M.cycleSpace ⧸ M.boundariesInCycles) = 4 ^ g := by
  obtain ⟨hne, hconn, heuler⟩ := hg
  have h1 := M.finrank_cycleSpace_add
  have h2 := M.finrank_starSpan_add_one hconn
  have h3 : finrank (ZMod 2) M.boundarySpan + 1 = Fintype.card F :=
    M.dual.finrank_starSpan_add_one (M.dual_transitive hconn)
  have h4 : finrank (ZMod 2) M.boundariesInCycles = finrank (ZMod 2) M.boundarySpan :=
    (Submodule.comapSubtypeEquivOfLe M.boundarySpan_le_cycleSpace).finrank_eq
  have h5 := Submodule.finrank_quotient_add_finrank M.boundariesInCycles
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heuler
  have h6 : finrank (ZMod 2) (M.cycleSpace ⧸ M.boundariesInCycles) = 2 * g := by
    omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), h6, Nat.card_eq_fintype_card, ZMod.card,
    pow_mul]
  norm_num

end Homology

end CombinatorialMapB
