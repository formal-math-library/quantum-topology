import Canon.Cluster.SaturatedModularGroup
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SignedAdjacencyCorners

/-!
# Feeds of ideal triangulations under diagonal exchanges and re-indexing

The signed adjacency matrix of an ideal triangulation on a Farey set is the signed count of any
labelling of sides it lies over. So a diagonal exchange mutates the feed of the triangulation and
a re-indexing is an isomorphism of feeds, and the matrix is known at distant edges and at the
diagonals of pentagons.

## Main results

* `FareySet.IdealTriangulation.signedAdjacency_eq_signedCount`: the comparison.
* `FareySet.IdealTriangulation.IsFlip.signedAdjacency_eq`,
  `FareySet.IdealTriangulation.signedAdjacency_reindex`: exchanges and re-indexing.
* `FareySet.IdealTriangulation.IsFlip.isMutation_surfaceFeed`,
  `FareySet.IdealTriangulation.isIsomorphism_surfaceFeed`: the same for the feeds.
* `FareySet.IdealTriangulation.signedAdjacency_of_distant`,
  `FareySet.IdealTriangulation.signedAdjacency_of_pentagon`: the values in the relations.
* `FareySet.IdealTriangulation.isNondegenerate_iff`,
  `FareySet.IdealTriangulation.IsNondegenerate.signedAdjacency_apply`: without self-folded
  triangle the matrix is the adjacency matrix.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T T' : IdealTriangulation G p cusp ι}

/-- An edge is folded exactly when there is a corner between it and itself. -/
theorem isFoldedEdge_iff {i : ι} : T.IsFoldedEdge i ↔ T.cornerCount i i ≠ 0 := by
  have := T.isFareyAction
  refine ⟨fun ⟨⟨v, x, y⟩, h⟩ => (cornerCount_self_pos h).ne', fun h => ?_⟩
  refine Set.nonempty_iff_ne_empty.mpr fun e => h ?_
  simp [cornerCount, e]

/-- There is no self-folded triangle exactly when no corner lies between an edge and itself. -/
theorem isNondegenerate_iff : T.IsNondegenerate ↔ ∀ i, T.cornerCount i i = 0 := by
  simp only [IsNondegenerate, isFoldedEdge_iff, not_not]

/-- Without self-folded triangle the signed adjacency matrix is the adjacency matrix. -/
theorem IsNondegenerate.signedAdjacency_apply (h : T.IsNondegenerate) (i j : ι) :
    T.signedAdjacency i j = T.adjacency i j := by
  rw [signedAdjacency, Matrix.of_apply, T.enclosingEdge_of_not_isFoldedEdge (h i),
    T.enclosingEdge_of_not_isFoldedEdge (h j)]

/-- The signed adjacency matrix is the signed count of any labelling of sides under the
triangulation. -/
theorem signedAdjacency_eq_signedCount {F : Type*} [Fintype F] [DecidableEq ι]
    {side : F → Fin 3 → ι} (h : LiesOver G T.label side) :
    T.signedAdjacency = Surface.signedCount side := by
  have key : ∀ i, Surface.enclosingEdges side i = {T.enclosingEdge i} := by
    intro i
    by_cases hi : T.IsFoldedEdge i
    · obtain ⟨⟨v, x, y⟩, hp⟩ := hi
      obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
      rw [T.enclosingEdge_eq hp hl, h.enclosingEdges_eq_of_mem_cornerSet_self hp hl]
    · rw [T.enclosingEdge_of_not_isFoldedEdge hi, h.enclosingEdges_eq]
      simpa [isFoldedEdge_iff] using hi
  ext i j
  rw [h.signedCount_apply_eq_adjacency (key i) (key j)]
  rfl

/-- A diagonal exchange mutates the signed adjacency matrix. -/
theorem IsFlip.signedAdjacency_eq [DecidableEq ι] {i : ι} (hf : T.IsFlip T' i) :
    T'.signedAdjacency = Cluster.matrixMutation id T.signedAdjacency i := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  obtain ⟨m, T₀', h'⟩ := T'.exists_liesOver
  rw [signedAdjacency_eq_signedCount h, signedAdjacency_eq_signedCount h',
    h.signedCount_isFlip hf h']

/-- Re-indexing permutes the signed adjacency matrix. -/
theorem signedAdjacency_reindex (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    (T.reindex α).signedAdjacency = T.signedAdjacency.submatrix α α := by
  classical
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  obtain ⟨m, T₀', h'⟩ := (T.reindex α).exists_liesOver
  rw [signedAdjacency_eq_signedCount h, signedAdjacency_eq_signedCount h',
    h.signedCount_reindex α h']

/-- The signed adjacency matrix is skew-symmetric. -/
theorem signedAdjacency_apply_eq_neg (T : IdealTriangulation G p cusp ι) (i j : ι) :
    T.signedAdjacency i j = -T.signedAdjacency j i := by
  simp [signedAdjacency, adjacency]

/-- At two distant edges that can be exchanged the signed adjacency matrix vanishes. -/
theorem signedAdjacency_of_distant {T₁ T₂ : IdealTriangulation G p cusp ι} {i j : ι}
    (hi : T.IsFlip T₁ i) (hj : T.IsFlip T₂ j) (hd : T.Distant i j) :
    T.signedAdjacency i j = 0 ∧ T.signedAdjacency j i = 0 := by
  classical
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  have h0 := h.signedCount_eq_zero_of_distant (cornerCount_self_of_isFlip hi)
    (cornerCount_self_of_isFlip hj) hd
  rw [← signedAdjacency_eq_signedCount h] at h0
  exact ⟨h0, by rw [T.signedAdjacency_apply_eq_neg, h0, neg_zero]⟩

/-- At the two diagonals of a pentagon the signed adjacency matrix is `1` and `-1`, in one
order or the other. -/
theorem signedAdjacency_of_pentagon {T₁ T₂ : IdealTriangulation G p cusp ι}
    {i j : ι} (hi : T.IsFlip T₁ i) (hj : T.IsFlip T₂ j) {p₁ p₂ p₃ p₄ p₅ : C}
    (hp : T.IsPentagonOf i j p₁ p₂ p₃ p₄ p₅) :
    (T.signedAdjacency i j = 1 ∧ T.signedAdjacency j i = -1) ∨
      (T.signedAdjacency i j = -1 ∧ T.signedAdjacency j i = 1) := by
  classical
  have := T.isFareyAction
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  rw [signedAdjacency_eq_signedCount h]
  obtain ⟨hp', hor, hne⟩ := hp
  rcases hor with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact Or.inl (h.signedCount_of_pentagon hi hj ⟨hp', Or.inl ⟨e, e'⟩, hne⟩ e)
  · exact Or.inr (h.signedCount_of_pentagon hj hi
      ⟨hp', Or.inl ⟨e, e'⟩, fun l hl => hne l hl.symm⟩ e).symm

variable [Finite ι]

/-- A diagonal exchange is a mutation of the feeds, with the identity bijection of the edges. -/
theorem IsFlip.isMutation_surfaceFeed {i : ι} (hf : T.IsFlip T' i) :
    T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed i (Equiv.refl ι) := by
  classical
  have hM : ∀ a b, T'.signedAdjacency a b =
      Cluster.matrixMutation id T.signedAdjacency i a b := by
    intro a b
    rw [hf.signedAdjacency_eq]
  refine ⟨fun _ => rfl, fun a b hab => ?_, fun a b ha hb hle => ?_, fun a b ha hb hlt => ?_⟩ <;>
    simp only [surfaceFeed, Equiv.refl_apply, hM, Cluster.matrixMutation, Matrix.of_apply, id_eq]
      at *
  · rw [if_pos hab]
  · rw [if_neg (by simp [ha, hb])]
    generalize T.signedAdjacency a i = u at hle ⊢
    generalize T.signedAdjacency i b = v at hle ⊢
    have : |u| * v + u * |v| = 0 := by
      rcases abs_choice u with e | e <;> rcases abs_choice v with e' | e' <;> rw [e, e'] <;>
        nlinarith [abs_nonneg u, abs_nonneg v]
    rw [this]
    simp
  · rw [if_neg (by simp [ha, hb])]
    generalize T.signedAdjacency a i = u at hlt ⊢
    generalize T.signedAdjacency i b = v at hlt ⊢
    have : |u| * v + u * |v| = 2 * (|u| * v) := by
      rcases mul_pos_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos h2]
        ring
      · rw [abs_of_neg h1, abs_of_neg h2]
        ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- A re-indexing is an isomorphism of the feeds, by the inverse permutation. -/
theorem isIsomorphism_surfaceFeed {α : Equiv.Perm ι} (h : T' = T.reindex α) :
    T.surfaceFeed.IsIsomorphism T'.surfaceFeed.toRationalFeed α.symm := by
  subst h
  refine ⟨fun a b => ?_, fun _ => rfl⟩
  simp [surfaceFeed, signedAdjacency_reindex]

end IdealTriangulation

end FareySet
