/-
The faces and pairs of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Linking

/-!
# Faces of the join and pairs of the exterior

A face of the join of the two cycles has one or two neighbouring columns or none, and likewise for
rows.  So a face with four vertices is a gap with a slab, one with three vertices in a page is a gap
with a row, and there are at most two ways to add a vertex.  With at least three columns the gaps
and slabs are told apart by their vertices.

## Main definitions

* `LowDimensionalTopology.GridJoin.IsPair`: the pairs of the vertices of the exterior.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {σ τ : Finset (Vertex n)} {s k c : Fin n}

/-- Two steps round a cycle of three or more do not come back. -/
theorem add_one_add_one_ne (hn : 3 ≤ n) (c : Fin n) : c + 1 + 1 ≠ c := fun e => by
  have h : ((1 : Fin n) + 1).val = 0 := by
    rw [show (1 : Fin n) + 1 = 0 from add_left_cancel (a := c) (by rw [← add_assoc, e, add_zero])]
    rfl
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 1 + 1 < n by omega)] at h
  omega

/-- One step back round a cycle of three or more moves. -/
theorem sub_one_ne (hn : 3 ≤ n) (c : Fin n) : c - 1 ≠ c :=
  fun e => add_one_ne hn (c - 1) (by rw [sub_add_cancel, e])

/-- The members of the face of a gap. -/
@[simp]
theorem mem_gapFace {v : Vertex n} : v ∈ gapFace s ↔ v = .inl s ∨ v = .inl (s + 1) := by
  simp [gapFace]

/-- The members of the face of a slab. -/
@[simp]
theorem mem_slabFace {v : Vertex n} : v ∈ slabFace k ↔ v = .inr k ∨ v = .inr (k + 1) := by
  simp [slabFace]

/-- The columns and rows of a face are those of a gap and of a slab. -/
theorem exists_subset_of_mem_joinFaces (h : σ ∈ joinFaces n) :
    ∃ s k : Fin n, σ.toLeft ⊆ {s, s + 1} ∧ σ.toRight ⊆ {k, k + 1} := by
  obtain ⟨-, s, k, hσ⟩ := mem_joinFaces.1 h
  refine ⟨s, k, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using hσ (mem_toLeft.1 hx)
  · simpa using hσ (mem_toRight.1 hx)

/-- A face has at most four vertices. -/
theorem card_le_four_of_mem_joinFaces (h : σ ∈ joinFaces n) : σ.card ≤ 4 := by
  obtain ⟨s, k, hL, hR⟩ := exists_subset_of_mem_joinFaces h
  have := card_toLeft_add_card_toRight (u := σ)
  have := (card_le_card hL).trans card_le_two
  have := (card_le_card hR).trans card_le_two
  omega

/-- A face in a page has at most three vertices. -/
theorem card_le_three_of_page (h : σ ∈ joinFaces n) (hk : σ.toRight ⊆ {k}) : σ.card ≤ 3 := by
  obtain ⟨s, -, hL, -⟩ := exists_subset_of_mem_joinFaces h
  have := card_toLeft_add_card_toRight (u := σ)
  have := (card_le_card hL).trans card_le_two
  have := (card_le_card hk).trans_eq (card_singleton k)
  omega

/-- A face with three vertices in a page is a gap with the row. -/
theorem eq_gap_insert_of_card_three (h : σ ∈ joinFaces n) (hc : σ.card = 3)
    (hk : σ.toRight ⊆ {k}) : ∃ s, σ = insert (.inr k) (gapFace s) := by
  obtain ⟨s, -, hL, -⟩ := exists_subset_of_mem_joinFaces h
  refine ⟨s, eq_of_subset_of_card_le (fun v hv => ?_) ?_⟩
  · cases v with
    | inl x => simpa using hL (mem_toLeft.2 hv)
    | inr x => simpa using hk (mem_toRight.2 hv)
  · rw [hc]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_image_le.trans card_le_two) : (gapFace s).card ≤ 2) 1)

/-- A face with three vertices in a page meets the row. -/
theorem toRight_eq_of_card_three (h : σ ∈ joinFaces n) (hc : σ.card = 3) (hk : σ.toRight ⊆ {k}) :
    σ.toRight = {k} := by
  obtain ⟨s, -, hL, -⟩ := exists_subset_of_mem_joinFaces h
  have h₁ := card_toLeft_add_card_toRight (u := σ)
  have h₂ := (card_le_card hL).trans card_le_two
  refine eq_of_subset_of_card_le hk ?_
  rw [card_singleton]
  omega

/-- A face with four vertices is a gap with a slab. -/
theorem eq_union_of_card_four (h : σ ∈ joinFaces n) (hc : σ.card = 4) :
    ∃ s k, σ = gapFace s ∪ slabFace k := by
  obtain ⟨-, s, k, hσ⟩ := mem_joinFaces.1 h
  refine ⟨s, k, eq_of_subset_of_card_le hσ ?_⟩
  rw [hc]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans card_le_two)
    (card_image_le.trans card_le_two) : _ ≤ 2 + 2)

/-- A face with four vertices has both rows of its slab. -/
theorem toRight_eq_of_card_four (h : σ ∈ joinFaces n) (hc : σ.card = 4)
    (hk : σ.toRight ⊆ {k, k + 1}) : σ.toRight = {k, k + 1} := by
  obtain ⟨s, -, hL, -⟩ := exists_subset_of_mem_joinFaces h
  have h₁ := card_toLeft_add_card_toRight (u := σ)
  have h₂ := (card_le_card hL).trans card_le_two
  refine eq_of_subset_of_card_le hk ?_
  have : ({k, k + 1} : Finset (Fin n)).card ≤ 2 := card_le_two
  omega

/-- A column lies in two gaps. -/
theorem eq_or_eq_of_mem_gap (h : c ∈ ({s, s + 1} : Finset (Fin n))) : s = c ∨ s = c - 1 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr (add_sub_cancel_right s 1).symm

/-- Over a face with three vertices in a page there is one face with four in each slab at it. -/
theorem eq_union_slabFace (hn : 3 ≤ n) (hσ : σ ∈ joinFaces n) (hc : σ.card = 3) (hsub : σ ⊆ τ)
    (hτ : τ ∈ joinFaces n) (hc' : τ.card = 4) {r : Fin n} (hr : σ.toRight ⊆ {r})
    (hk : τ.toRight ⊆ {k, k + 1}) : τ = σ ∪ slabFace k := by
  obtain ⟨s, rfl⟩ := eq_gap_insert_of_card_three hσ hc hr
  have hR := toRight_eq_of_card_four hτ hc' hk
  symm
  refine eq_of_subset_of_card_le (union_subset hsub fun v hv => ?_) ?_
  · rcases mem_slabFace.1 hv with rfl | rfl <;> exact mem_toRight.1 (by rw [hR]; simp)
  · rw [hc']
    have : (gapFace s ∪ slabFace k).card = 4 := by
      rw [card_union_of_disjoint (disjoint_left.2 fun v h₁ h₂ => by
        rcases mem_gapFace.1 h₁ with rfl | rfl <;> simp at h₂)]
      simp [gapFace, slabFace, (add_one_ne hn s).symm, (add_one_ne hn k).symm]
    exact this.ge.trans (card_le_card (union_subset_union_left (subset_insert _ _)))

/-- A face with one column and two rows grows into two faces with four vertices. -/
theorem eq_insert_neighbour (hn : 3 ≤ n) (hsub : σ ⊆ τ) (hτ : τ ∈ joinFaces n)
    (hc : τ.card = 4) (hσ : σ.card = 3) (hl : σ.toLeft = {c}) :
    τ = insert (.inl (c + 1)) σ ∨ τ = insert (.inl (c - 1)) σ := by
  obtain ⟨s, k, rfl⟩ := eq_union_of_card_four hτ hc
  have hcs : c ∈ ({s, s + 1} : Finset (Fin n)) := by
    have h := hsub (mem_toLeft.1 (hl ▸ mem_singleton_self c))
    simpa using h
  have key : ∀ d : Fin n, (d = s ∨ d = s + 1) → d ≠ c →
      gapFace s ∪ slabFace k = insert (.inl d) σ := fun d hd hne => by
    symm
    refine eq_of_subset_of_card_le (insert_subset (by simpa using hd) hsub) ?_
    rw [hc, card_insert_of_notMem (fun h => hne ?_), hσ]
    simpa [hl] using mem_toLeft.2 h
  rcases eq_or_eq_of_mem_gap hcs with rfl | rfl
  · exact .inl (key _ (.inr rfl) (add_one_ne hn _))
  · exact .inr (key _ (.inl rfl) (sub_one_ne hn _))

/-- A pair of a vertex of the exterior. -/
def IsPair (G : Grid.Diagram n) (p : Finset (Vertex n) × Finset (Vertex n)) : Prop :=
  (p.1 = ∅ ∨ p.1 ∈ arcFaces G) ∧ p.2 ∈ joinFaces n ∧ p.2 ∉ arcFaces G ∧ p.1 ⊆ p.2

variable {G : Grid.Diagram n} {p : Finset (Vertex n) × Finset (Vertex n)}

omit [NeZero n] in
/-- An arc face has at most two vertices. -/
theorem card_le_two_of_mem_arcFaces (h : σ ∈ arcFaces G) : σ.card ≤ 2 := by
  obtain ⟨-, s, r, -, hσ⟩ := mem_arcFaces.1 h
  exact (card_le_card hσ).trans card_le_two

/-- The first member of a pair has at most two vertices. -/
theorem IsPair.card_fst_le (h : IsPair G p) : p.1.card ≤ 2 := by
  rcases h.1 with h | h
  · simp [h]
  · exact card_le_two_of_mem_arcFaces h

/-- The second member of a pair has two to four vertices. -/
theorem IsPair.card_snd (h : IsPair G p) : 2 ≤ p.2.card ∧ p.2.card ≤ 4 := by
  refine ⟨?_, card_le_four_of_mem_joinFaces h.2.1⟩
  by_contra hc
  obtain ⟨v, hv⟩ := card_eq_one.1 (show p.2.card = 1 by
    have := (mem_joinFaces.1 h.2.1).1.card_pos
    omega)
  exact h.2.2.1 (hv ▸ singleton_mem_arcFaces G v)

/-- A pair with two vertices on the arcs has three or more in its face. -/
theorem IsPair.three_le_of_card_fst (h : IsPair G p) {q : Finset (Vertex n) × Finset (Vertex n)}
    (hq : IsPair G q) (hsub : q.1 ⊆ p.2) (hc : q.1.card = 2) : 3 ≤ p.2.card := by
  by_contra hlt
  refine h.2.2.1 ?_
  rw [← eq_of_subset_of_card_le hsub (by omega)]
  exact hq.1.resolve_left fun e => by simp [e] at hc

/-- The vertices of the exterior have pairs. -/
theorem isPair_vertexPair (G : Grid.Diagram n) (v : Fin (exterior G).numVertices) :
    IsPair G (vertexPair G v) :=
  halvedPair_spec v

/-- Different vertices have different pairs. -/
theorem vertexPair_injective (G : Grid.Diagram n) : Function.Injective (vertexPair G) :=
  halvedPair_injective

end LowDimensionalTopology.GridJoin
