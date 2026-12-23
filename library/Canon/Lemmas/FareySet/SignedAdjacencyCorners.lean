import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Lemmas.FareySet.SurfaceLiftCorners

/-!
# The signed count read on the corners of a Farey set

Let an ideal triangulation `T` on a Farey set lie over the labelling `side` of the sides of
triangles. The matrix `Surface.signedCount side` of Fomin, Shapiro and Thurston is then the
adjacency matrix of `T` read at the edges that stand for the two given ones: the outer edge of a
self-folded triangle for its inner edge, and the edge itself otherwise. This gives its values in
the configurations of the relations between diagonal exchanges.

## Main results

* `FareySet.IdealTriangulation.LiesOver.skewAdjacency_eq`: the signed count of corners.
* `FareySet.IdealTriangulation.LiesOver.signedCount_apply_eq_adjacency`: the matrix.
* `FareySet.IdealTriangulation.LiesOver.signedCount_eq_zero_of_distant`: it vanishes at two
  distant edges that are no inner edges of self-folded triangles.
* `FareySet.IdealTriangulation.LiesOver.signedCount_of_pentagon`: it is `1` or `-1` at the two
  diagonals of a pentagon.
* `FareySet.IdealTriangulation.LiesOver.reindex`,
  `FareySet.IdealTriangulation.LiesOver.signedCount_reindex`: re-indexing.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {F : Type*} {side : F → Fin 3 → ι}

/-- Re-indexing renames the labels of the sides. -/
theorem LiesOver.reindex (h : LiesOver G T.label side) (α : Equiv.Perm ι) :
    LiesOver G (T.reindex α).label fun f k => α.symm (side f k) := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  have hcor : ∀ v x y : C, IsCorner (T.reindex α).label v x y ↔ IsCorner T.label v x y :=
    fun v x y => by simp only [IsCorner, IdealTriangulation.reindex, Option.isSome_map]
  simp only [LiesOver, hcor]
  refine ⟨π, fun v x y hc => ?_, h2, h3, h4⟩
  show (T.label s(v, x)).map α.symm = _
  rw [h1 v x y hc]
  rfl

variable [Fintype F] [DecidableEq ι]

/-- The signed count of a re-indexed triangulation is the re-indexed signed count. -/
theorem LiesOver.signedCount_reindex {F' : Type*} [Fintype F'] {side' : F' → Fin 3 → ι}
    (h : LiesOver G T.label side) (α : Equiv.Perm ι)
    (h' : LiesOver G (T.reindex α).label side') :
    Surface.signedCount side' = (Surface.signedCount side).submatrix α α := by
  rw [(h.reindex α).signedCount_eq h']
  ext i j
  have := Surface.signedCount_comp (side := side) α.symm (α i) (α j)
  simpa using this

/-- The signed count of corners under a lift is the opposite of the adjacency matrix. -/
theorem LiesOver.skewAdjacency_eq (h : LiesOver G T.label side) (i j : ι) :
    Surface.skewAdjacency side i j = -T.adjacency i j := by
  classical
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨ε, hrot, hside⟩ := h.exists_sideEquiv (side' := T₀.side) ⟨π, h1, h2, h3, h4⟩
  rw [← Surface.skewAdjacency_eq_of_sideEquiv ε hrot hside]
  have count : ∀ a b : ι, (T.cornerCount b a : ℤ) =
      ∑ f, ∑ k : Fin 3, if T₀.side f k = a ∧ T₀.side f (k + 1) = b then 1 else 0 := by
    intro a b
    rw [T.cornerCount_eq_ncard_of_corner_map T₀ π h1 h2 h3 h4, ← Fintype.sum_prod_type',
      Set.ncard_eq_toFinset_card', Finset.sum_boole]
    refine congrArg Nat.cast (Finset.card_bij (fun c _ => (c.1, c.2 + 2)) ?_ ?_ ?_)
    · rintro ⟨f, k⟩ hc
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc.2, ?_⟩
      rw [add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero]
      exact hc.1
    · rintro ⟨f, k⟩ - ⟨f', k'⟩ - e
      simp only [Prod.mk.injEq, add_left_inj] at e
      exact Prod.ext e.1 e.2
    · rintro ⟨f, k⟩ hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨(f, k + 1), ?_, ?_⟩
      · simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨hc.2, ?_⟩
        rw [add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero]
        exact hc.1
      · rw [add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero]
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.sum_sub_distrib, ← count, adjacency]
  ring

/-- An edge that is not the inner edge of a self-folded triangle stands for itself. -/
theorem LiesOver.enclosingEdges_eq (h : LiesOver G T.label side) {i : ι}
    (hi : T.cornerCount i i = 0) : Surface.enclosingEdges side i = {i} :=
  Surface.enclosingEdges_eq_singleton ((h.cornerCount_self_eq_zero_iff i).1 hi)

/-- The inner edge of a self-folded triangle stands for the outer edge. -/
theorem LiesOver.enclosingEdges_eq_of_mem_cornerSet_self (h : LiesOver G T.label side)
    {v x y : C} {i l : ι} (hp : (v, x, y) ∈ T.cornerSet i i) (hl : T.label s(x, y) = some l) :
    Surface.enclosingEdges side i = {l} := by
  obtain ⟨n, T₀, π₀, g1, g2, g3, g4, -⟩ := T.exists_surface
  obtain ⟨ε, hrot, hside⟩ := LiesOver.exists_sideEquiv (label := T.label) (side := T₀.side)
    ⟨π₀, g1, g2, g3, g4⟩ h
  obtain ⟨q1, q2, q3, q4⟩ := hp
  have hc : IsCorner T.label y v x :=
    ⟨sbtw_cyclic_right q1, by rw [Sym2.eq_swap, q3]; rfl, by rw [q2]; rfl, q4⟩
  have a := g1 _ _ _ hc
  have b := g1 _ _ _ hc.rotate
  have c := g1 _ _ _ hc.rotate.rotate
  rw [g2 _ _ _ hc.rotate, g2 _ _ _ hc] at c
  rw [g2 _ _ _ hc, q2] at b
  rw [Sym2.eq_swap, q3] at a
  rw [hl, add_assoc] at c
  rw [Surface.enclosingEdges_eq_of_sideEquiv ε hrot hside]
  have e := T₀.enclosingEdges_of_side_eq (f := (π₀ (y, v, x)).1) (k := (π₀ (y, v, x)).2)
    ((Option.some_injective _ a).symm.trans (Option.some_injective _ b))
  rw [← Option.some_injective _ a] at e
  rw [e, Option.some_injective _ c]
  rfl

/-- The matrix of Fomin, Shapiro and Thurston is the adjacency matrix read at the edges that stand
for the two given ones. -/
theorem LiesOver.signedCount_apply_eq_adjacency (h : LiesOver G T.label side) {i j l m : ι}
    (hl : Surface.enclosingEdges side i = {l}) (hm : Surface.enclosingEdges side j = {m}) :
    Surface.signedCount side i j = T.adjacency l m := by
  rw [Surface.signedCount, Matrix.of_apply, hl, hm, Finset.sum_singleton, Finset.sum_singleton,
    h.skewAdjacency_eq, neg_neg]

/-- The matrix vanishes at two distant edges that can be exchanged. -/
theorem LiesOver.signedCount_eq_zero_of_distant (h : LiesOver G T.label side) {i j : ι}
    (hi : T.cornerCount i i = 0) (hj : T.cornerCount j j = 0) (hd : T.Distant i j) :
    Surface.signedCount side i j = 0 := by
  rw [h.signedCount_apply_eq_adjacency (h.enclosingEdges_eq hi) (h.enclosingEdges_eq hj),
    adjacency, hd.cornerCount_eq_zero.1, hd.cornerCount_eq_zero.2, sub_self]

/-- At the two diagonals of a pentagon the matrix is `1` or `-1`, according to their order. -/
theorem LiesOver.signedCount_of_pentagon [IsFareyAction G C] (h : LiesOver G T.label side)
    {i j : ι} {T₁ T₂ : IdealTriangulation G p cusp ι} (hi : T.IsFlip T₁ i) (hj : T.IsFlip T₂ j)
    {p₁ p₂ p₃ p₄ p₅ : C} (hp : T.IsPentagonOf i j p₁ p₂ p₃ p₄ p₅)
    (h13 : T.label s(p₁, p₃) = some i) :
    Surface.signedCount side i j = 1 ∧ Surface.signedCount side j i = -1 := by
  obtain ⟨⟨s1, s2, s3, e12, e23, e34, -, -, e13, e14⟩, hor, hne⟩ := hp
  have h14 : T.label s(p₁, p₄) = some j := by
    rcases hor with ⟨-, e⟩ | ⟨e, e'⟩
    · exact e
    · rw [h13] at e
      rw [e', e]
  have hq : T.IsLiftedSquare p₂ p₃ p₄ p₁ := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p₁
    have := hbot p₂
    have := hbot p₃
    have := hbot p₄
    refine ⟨?_, ?_, e23, e34, T.isEdge_comm.mp e14, e12, T.isEdge_comm.mp e13⟩ <;>
      simp only [hL] at * <;> grind
  obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp e23
  obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp e34
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp e12
  have hdiag : T.label s(p₃, p₁) = some i := by rw [Sym2.eq_swap]; exact h13
  have hc : T.label s(p₄, p₁) = some j := by rw [Sym2.eq_swap]; exact h14
  obtain ⟨n1, n2, n3, -, -⟩ := hne j (Or.inr rfl)
  have hja : j ≠ a := fun e => n2 (e ▸ ha)
  have hjb : j ≠ b := fun e => n3 (e ▸ hb)
  have hjd : j ≠ d := fun e => n1 (e ▸ hd)
  have e₁ : T.cornerCount i j = 1 := by
    rw [hq.cornerCount_left hdiag ha hc, if_neg hja, if_pos rfl]
  have e₂ : T.cornerCount j i = 0 := by
    rw [hq.cornerCount_right hdiag hb hd, if_neg hjb, if_neg hjd]
  have hi' := h.enclosingEdges_eq (cornerCount_self_of_isFlip hi)
  have hj' := h.enclosingEdges_eq (cornerCount_self_of_isFlip hj)
  rw [h.signedCount_apply_eq_adjacency hi' hj', h.signedCount_apply_eq_adjacency hj' hi']
  simp [adjacency, e₁, e₂]

end IdealTriangulation

end FareySet
