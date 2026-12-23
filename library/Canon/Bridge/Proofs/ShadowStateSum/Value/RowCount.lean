import Canon.Bridge.Proofs.ShadowStateSum.Rows.Finite
import Canon.Bridge.Proofs.ShadowStateSum.Rows.LinkWalk
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar

/-!
# The row of a triangulated shadow counts its Euler characteristic

The blocks of the steps and of the sectors correspond to their pairs, a vertex off the singular
graph has one block more than pairs, so has a singular vertex of either valence, and the other
pairs are the edges. So the pairs less the triangles and the blocks are the edges less the
triangles and the vertices.

## Main results

* `Canon.ShadowRow.card_rowJoint_sub_card`: the count.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) (hK : IsSpineComplex T)

/-- The blocks, sorted by their kind. -/
def rowBlockEquiv : RowBlock ε F ≃ PairVertex T ⊕ TrueVertex T × Fin 3 ⊕
    (Σ g : Germ T, Fin (germSteps ε F g.1.1 g.1.2).length) ⊕
    (Σ s : Sector ε F, Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) ⊕
    (Σ v : DiscVertex T, Fin (discLength ε v.1 - 2)) where
  toFun
    | .pairCore v => .inl v
    | .trueCore v p => .inr (.inl (v, p))
    | .step g j => .inr (.inr (.inl ⟨g, j⟩))
    | .sector s i => .inr (.inr (.inr (.inl ⟨s, i⟩)))
    | .disc v i => .inr (.inr (.inr (.inr ⟨v, i⟩)))
  invFun := Sum.elim .pairCore (Sum.elim (fun p ↦ .trueCore p.1 p.2)
    (Sum.elim (fun p ↦ .step p.1 p.2) (Sum.elim (fun p ↦ .sector p.1 p.2) fun p ↦ .disc p.1 p.2)))
  left_inv x := by cases x <;> rfl
  right_inv x := by obtain _ | _ | _ | _ | _ := x <;> rfl

/-- The pairs of three strands or four, sorted by their kind. -/
def threeJointEquiv : ThreeJoint ε F ≃ FirstEnds F ⊕
    (Σ g : Germ T, Fin (germSteps ε F g.1.1 g.1.2).length) ⊕ TrueVertex T × Bool where
  toFun
    | .edge e => .inl e
    | .step g j => .inr (.inl ⟨g, j⟩)
    | .core v b => .inr (.inr (v, b))
  invFun := Sum.elim .edge (Sum.elim (fun p ↦ .step p.1 p.2) fun p ↦ .core p.1 p.2)
  left_inv x := by cases x <;> rfl
  right_inv x := by obtain _ | _ | _ := x <;> rfl

/-- The pairs of two strands, sorted by their kind. -/
def twoJointEquiv : TwoJoint ε F ≃ RegularEdge T ⊕
    (Σ s : Sector ε F, Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) ⊕
    (Σ v : DiscVertex T, Fin (discLength ε v.1 - 3)) where
  toFun
    | .edge e => .inl e
    | .sector s i => .inr (.inl ⟨s, i⟩)
    | .disc v i => .inr (.inr ⟨v, i⟩)
  invFun := Sum.elim .edge (Sum.elim (fun p ↦ .sector p.1 p.2) fun p ↦ .disc p.1 p.2)
  left_inv x := by cases x <;> rfl
  right_inv x := by obtain _ | _ | _ := x <;> rfl

include hK in
/-- A vertex is off the singular graph on an edge, or has two branches or four. -/
theorem vertex_cases {v : E} (hv : {v} ∈ T.faces) :
    (T.branches v = ∅ ∧ ∃ x, IsRegularEdge T v x) ∨
      (T.branches v).ncard = 2 ∨ (T.branches v).ncard = 4 := by
  rcases (T.branches v).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · obtain ⟨t, ht, hvt, h3⟩ := hK.exists_triangle _ hv
    obtain ⟨x, hxt, hxv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
    refine .inl ⟨h, x, hxv.symm, T.down_closed ht ?_ ⟨v, by simp⟩,
      fun hs ↦ Set.notMem_empty x (h ▸ hs)⟩
    exact Finset.insert_subset (hvt (by simp)) (Finset.singleton_subset_iff.2 hxt)
  · exact .inr (ncard_branches hK ⟨(v, x), hx⟩)

include hK in
/-- The vertices are those of the three kinds. -/
theorem card_vertices :
    Nat.card {s // s ∈ T.faces ∧ s.card = 1} =
      Nat.card (DiscVertex T) + (Nat.card (PairVertex T) + Nat.card (TrueVertex T)) := by
  have := finite_discVertex hK
  have : Finite (PairVertex T) := finite_vertexOfValence hK 2 (by decide)
  have : Finite (TrueVertex T) := finite_vertexOfValence hK 4 (by decide)
  have hbr : ∀ {v x : E}, x ∈ T.branches v → {v} ∈ T.faces := fun hx ↦ by
    obtain ⟨s, hs, hv, -⟩ := exists_face_of_isSingularEdge hx
    exact T.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
  have hmem : ∀ p : DiscVertex T ⊕ PairVertex T ⊕ TrueVertex T,
      {Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) p} ∈ T.faces := by
    rintro (⟨v, -, x, hx⟩ | ⟨v, hv⟩ | ⟨v, hv⟩)
    · exact T.down_closed hx.2.1 (by simp) (Finset.singleton_nonempty _)
    all_goals
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches v) (by omega)
      exact hbr hx
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine (Nat.card_eq_of_bijective
    (fun p ↦ ⟨{Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) p}, hmem p,
      Finset.card_singleton _⟩) ⟨fun p q h ↦ ?_, fun s ↦ ?_⟩).symm
  · have h' := Finset.singleton_inj.1 (congrArg Subtype.val h)
    obtain ⟨v, hv, hv'⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ := p <;>
      obtain ⟨w, hw, hw'⟩ | ⟨w, hw⟩ | ⟨w, hw⟩ := q <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h' <;> subst h' <;>
      first
      | rfl
      | omega
      | exact absurd (congrArg Set.ncard hv) (by rw [Set.ncard_empty]; omega)
      | exact absurd (congrArg Set.ncard hw) (by rw [Set.ncard_empty]; omega)
  · obtain ⟨s, hs, h1⟩ := s
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    obtain h | h | h := vertex_cases hK hs
    exacts [⟨.inl ⟨v, h⟩, rfl⟩, ⟨.inr (.inl ⟨v, h⟩), rfl⟩, ⟨.inr (.inr ⟨v, h⟩), rfl⟩]

include hK in
/-- The edges are the first ends of the singular ones and the others. -/
theorem card_edges :
    Nat.card {s // s ∈ T.faces ∧ s.card = 2} =
      Nat.card (FirstEnds F) + Nat.card (RegularEdge T) := by
  have := finite_firstEnds F hK
  have := finite_regularEdge hK
  have hmem : ∀ p : FirstEnds F ⊕ RegularEdge T,
      ({(Sum.elim Subtype.val Subtype.val p).1, (Sum.elim Subtype.val Subtype.val p).2} : Finset E)
          ∈ T.faces ∧
        (Sum.elim Subtype.val Subtype.val p).1 ≠ (Sum.elim Subtype.val Subtype.val p).2 := by
    rintro (⟨⟨v, x⟩, h, -⟩ | ⟨⟨v, x⟩, h, -⟩)
    · obtain ⟨s, hs, hv, hx⟩ := exists_face_of_isSingularEdge h
      exact ⟨T.down_closed hs (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hx))
        ⟨v, by simp⟩, h.1⟩
    · exact ⟨h.2.1, h.1⟩
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective
    (fun p ↦ ⟨_, (hmem p).1, Finset.card_pair (hmem p).2⟩) ⟨fun p q h ↦ ?_, fun s ↦ ?_⟩).symm
  · have h' := congrArg (fun s : {s // s ∈ T.faces ∧ s.card = 2} ↦ (s.1 : Set E)) h
    simp only [Finset.coe_pair, Set.pair_eq_pair_iff] at h'
    obtain ⟨⟨v, x⟩, hp, hp'⟩ | ⟨⟨v, x⟩, hp, hp'⟩ := p <;>
      obtain ⟨⟨w, y⟩, hq, hq'⟩ | ⟨⟨w, y⟩, hq, hq'⟩ := q <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h' <;>
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h'
    · rfl
    · exact absurd hq' ((F.isFirst_spec _ _ hp).1 hp')
    · exact absurd hp hq.2.2
    · exact absurd hp hq.swap.2.2
    · exact absurd hq hp.2.2
    · exact absurd hq hp.swap.2.2
    · rfl
    · exact absurd hp' (asymm_of WellOrderingRel hq')
  · obtain ⟨s, hs, h2⟩ := s
    obtain ⟨v, x, hvx, rfl⟩ := Finset.card_eq_two.1 h2
    by_cases hsing : T.IsSingularEdge v x
    · by_cases hf : F.isFirst v x
      · exact ⟨.inl ⟨(v, x), hsing, hf⟩, rfl⟩
      · refine ⟨.inl ⟨(x, v), isSingularEdge_swap hsing,
          (F.isFirst_spec _ _ (isSingularEdge_swap hsing)).2 hf⟩, Subtype.ext ?_⟩
        exact Finset.pair_comm x v
    · obtain h | h | h := trichotomous_of WellOrderingRel v x
      · exact ⟨.inr ⟨(v, x), ⟨hvx, hs, hsing⟩, h⟩, rfl⟩
      · exact absurd h hvx
      · refine ⟨.inr ⟨(x, v), IsRegularEdge.swap ⟨hvx, hs, hsing⟩, h⟩, Subtype.ext ?_⟩
        exact Finset.pair_comm x v

include hK in
/-- The Euler characteristic counts vertices, edges and triangles. -/
theorem eulerChar_eq_card :
    T.eulerChar = (Nat.card {s // s ∈ T.faces ∧ s.card = 1} : ℤ) -
      Nat.card {s // s ∈ T.faces ∧ s.card = 2} + Nat.card (Triangle T) := by
  classical
  rw [eulerChar_eq_sum T hK.finite]
  have key : ∀ m : ℕ, Nat.card {s // s ∈ T.faces ∧ s.card = m} =
      (hK.finite.toFinset.filter fun s ↦ s.card = m).card := fun m ↦ by
    refine Nat.subtype_card _ fun s ↦ ?_
    simp
  have hb : ∀ s ∈ hK.finite.toFinset, s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := fun s hs ↦ by
    have h1 := (T.nonempty_of_mem_faces (hK.finite.mem_toFinset.1 hs)).card_pos
    have h2 := hK.card_le s (hK.finite.mem_toFinset.1 hs)
    omega
  rw [key 1, key 2, show Nat.card (Triangle T) = _ from key 3]
  simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain h | h | h := hb s hs <;> simp [h]

include hK in
/-- **The count of the row.** The pairs of sides less the triangles and the blocks are minus the
Euler characteristic. -/
theorem card_rowJoint_sub_card [Fintype (RowJoint ε F)] [Fintype (Triangle T)]
    [Fintype (RowBlock ε F)] :
    (Fintype.card (RowJoint ε F) : ℤ) - Fintype.card (Triangle T) - Fintype.card (RowBlock ε F) =
      -T.eulerChar := by
  have := finite_discVertex hK
  have : Finite (PairVertex T) := finite_vertexOfValence hK 2 (by decide)
  have : Finite (TrueVertex T) := finite_vertexOfValence hK 4 (by decide)
  have := finite_firstEnds F hK
  have := finite_regularEdge hK
  have := finite_germ hK
  have := finite_threeJoint ε F hK
  have := finite_twoJoint ε F hK
  let := Fintype.ofFinite (DiscVertex T)
  have hdisc : Nat.card (Σ v : DiscVertex T, Fin (discLength ε v.1 - 2)) =
      Nat.card (Σ v : DiscVertex T, Fin (discLength ε v.1 - 3)) + Nat.card (DiscVertex T) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := three_le_discLength ε hK v.2.1 v.2.2
    omega
  have hbool : Nat.card Bool = 2 := by simp
  simp only [Fintype.card_eq_nat_card, Nat.card_sum, eulerChar_eq_card hK, card_vertices hK,
    card_edges F hK, Nat.card_congr (rowBlockEquiv ε F), Nat.card_congr (threeJointEquiv ε F),
    Nat.card_congr (twoJointEquiv ε F), Nat.card_prod, Nat.card_fin, hbool, hdisc]
  push_cast
  ring

end Canon.ShadowRow

end
