import Canon.AlgebraicTopology.CochainCupI

/-!
# The pairs of faces in Steenrod's cup-`i` products

The cup-`i` product evaluates two cochains on the pairs of faces
`(cupIFront s J, cupIBack s J)` of a simplex with vertex set `s`, `J` running over the sets of
`i + 1` vertices.  This file describes these pairs for a finite subset `s` of a linear order:

* `cupIFront_insert_of_notMem`, `cupIFront_insert_insert` and their companions: what a new
  least vertex does to a pair;
* `card_cupIFront_add_card_cupIBack`: the two faces overlap in the cut vertices;
* `cupIFront_map`, `cupIBack_map`: naturality under strictly increasing maps;
* `diagSum k F s`: the unsigned sum of a function `F` of two faces over the pairs with `k` cut
  vertices, which gives the cup-`(k - 1)` products modulo 2.
-/

namespace AlgebraicTopology

namespace CupI

open Finset

variable {α : Type*} [LinearOrder α] {M : Type*} [AddCommMonoid M]

/-- The sum of `F (cupIFront s J) (cupIBack s J)` over the sets `J` of `k` cut vertices in
`s`: the value of `F` on the `(k - 1)`-st Steenrod diagonal of the simplex with vertex set
`s`. -/
def diagSum (k : ℕ) (F : Finset α → Finset α → M) (s : Finset α) : M :=
  ∑ J ∈ s.powersetCard k, F (cupIFront s J) (cupIBack s J)

/-- The front vertices are vertices of the simplex. -/
theorem cupIFront_subset (s J : Finset α) : cupIFront s J ⊆ s := filter_subset _ _

/-- The back vertices are vertices of the simplex. -/
theorem cupIBack_subset (s J : Finset α) : cupIBack s J ⊆ s := filter_subset _ _

/-- With no cuts the front is the whole simplex. -/
theorem cupIFront_empty (s : Finset α) : cupIFront s ∅ = s := by
  simp [cupIFront]

/-- With no cuts the back is empty. -/
theorem cupIBack_empty (s : Finset α) : cupIBack s ∅ = ∅ := by
  simp [cupIBack]

/-- A least vertex `a` that is not a cut vertex lies in the first face only. -/
theorem cupIFront_insert_of_notMem {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) : cupIFront (insert a s) J = insert a (cupIFront s J) := by
  have haJ : a ∉ J := fun h => lt_irrefl a (ha a (hJ h))
  have h0 : J.filter (· < a) = ∅ :=
    filter_eq_empty_iff.2 fun x hx => not_lt.2 (ha x (hJ hx)).le
  ext x
  simp only [cupIFront, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨Or.inl rfl, Or.inr (by simp [h0])⟩
    · exact ⟨Or.inr hx, h⟩

/-- A least vertex `a` that is not a cut vertex does not lie in the second face. -/
theorem cupIBack_insert_of_notMem {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) : cupIBack (insert a s) J = cupIBack s J := by
  have haJ : a ∉ J := fun h => lt_irrefl a (ha a (hJ h))
  have h0 : J.filter (· < a) = ∅ :=
    filter_eq_empty_iff.2 fun x hx => not_lt.2 (ha x (hJ hx)).le
  ext x
  simp only [cupIBack, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h⟩
    · rcases h with h | h
      · exact absurd h haJ
      · simp [h0] at h
    · exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨Or.inr hx, h⟩

/-- The number of cut vertices before `x` goes up by one when a cut vertex `a < x` is added. -/
theorem card_filter_lt_insert {a x : α} {J : Finset α} (haJ : a ∉ J) (hax : a < x) :
    ((insert a J).filter (· < x)).card = (J.filter (· < x)).card + 1 := by
  rw [filter_insert, if_pos hax, card_insert_of_notMem]
  exact fun h => haJ (mem_filter.1 h).1

/-- If the least vertex `a` is a cut vertex, the first face is `a` with the old second face. -/
theorem cupIFront_insert_insert {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) : cupIFront (insert a s) (insert a J) = insert a (cupIBack s J) := by
  have haJ : a ∉ J := fun h => lt_irrefl a (ha a (hJ h))
  ext x
  simp only [cupIFront, cupIBack, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h⟩
    · exact Or.inl rfl
    · rcases h with (rfl | h) | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, Or.inl h⟩
      · rw [card_filter_lt_insert haJ (ha x hx), Nat.even_add_one, Nat.not_even_iff_odd] at h
        exact Or.inr ⟨hx, Or.inr h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨Or.inl rfl, Or.inl (Or.inl rfl)⟩
    · refine ⟨Or.inr hx, ?_⟩
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · refine Or.inr ?_
        rw [card_filter_lt_insert haJ (ha x hx), Nat.even_add_one, Nat.not_even_iff_odd]
        exact h

/-- If the least vertex `a` is a cut vertex, the second face is `a` with the old first face. -/
theorem cupIBack_insert_insert {a : α} {s J : Finset α} (ha : ∀ x ∈ s, a < x)
    (hJ : J ⊆ s) : cupIBack (insert a s) (insert a J) = insert a (cupIFront s J) := by
  have haJ : a ∉ J := fun h => lt_irrefl a (ha a (hJ h))
  ext x
  simp only [cupIFront, cupIBack, mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h⟩
    · exact Or.inl rfl
    · rcases h with (rfl | h) | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, Or.inl h⟩
      · rw [card_filter_lt_insert haJ (ha x hx), Nat.odd_add_one, Nat.not_odd_iff_even] at h
        exact Or.inr ⟨hx, Or.inr h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨Or.inl rfl, Or.inl (Or.inl rfl)⟩
    · refine ⟨Or.inr hx, ?_⟩
      rcases h with h | h
      · exact Or.inl (Or.inr h)
      · refine Or.inr ?_
        rw [card_filter_lt_insert haJ (ha x hx), Nat.odd_add_one, Nat.not_odd_iff_even]
        exact h

/-- With more cut vertices than vertices there is no pair. -/
theorem diagSum_of_card_lt {k : ℕ} {s : Finset α} (h : s.card < k)
    (F : Finset α → Finset α → M) : diagSum k F s = 0 := by
  unfold diagSum
  rw [powersetCard_eq_empty.2 h, sum_empty]

/-- With as many cut vertices as vertices the only pair of faces is `(s, s)`. -/
theorem diagSum_card (s : Finset α) (F : Finset α → Finset α → M) :
    diagSum s.card F s = F s s := by
  unfold diagSum
  rw [powersetCard_self, sum_singleton]
  congr 1
  · ext x
    simp only [cupIFront, mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩
  · ext x
    simp only [cupIBack, mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩

/-- The two faces of a pair cover the vertex set and overlap in the cut vertices: together they
have as many elements as there are vertices and cut vertices. -/
theorem card_cupIFront_add_card_cupIBack {s J : Finset α} (hJ : J ⊆ s) :
    (cupIFront s J).card + (cupIBack s J).card = s.card + J.card := by
  rw [← card_union_add_card_inter]
  congr 1
  · congr 1
    ext x
    simp only [cupIFront, cupIBack, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      rcases Nat.even_or_odd (J.filter (· < x)).card with h | h
      · exact Or.inl ⟨hx, Or.inr h⟩
      · exact Or.inr ⟨hx, Or.inr h⟩
  · congr 1
    ext x
    simp only [cupIFront, cupIBack, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨-, h1⟩, -, h2⟩
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact h2
        · exact absurd h1 (Nat.not_even_iff_odd.2 h2)
    · intro hx
      exact ⟨⟨hJ hx, Or.inl hx⟩, hJ hx, Or.inl hx⟩

/-- A strictly increasing map keeps the number of cut vertices before a vertex. -/
theorem card_filter_lt_map {β : Type*} [LinearOrder β] (e : α ↪o β) (J : Finset α) (x : α) :
    ((J.map e.toEmbedding).filter (· < e x)).card = (J.filter (· < x)).card := by
  rw [filter_map, card_map]
  congr 1
  ext y
  simp

/-- A strictly increasing map carries the first face to the first face. -/
theorem cupIFront_map {β : Type*} [LinearOrder β] (e : α ↪o β) (s J : Finset α) :
    cupIFront (s.map e.toEmbedding) (J.map e.toEmbedding) =
      (cupIFront s J).map e.toEmbedding := by
  rw [cupIFront, cupIFront, filter_map]
  congr 1
  refine filter_congr fun x _ => ?_
  simp [card_filter_lt_map]

/-- A strictly increasing map carries the second face to the second face. -/
theorem cupIBack_map {β : Type*} [LinearOrder β] (e : α ↪o β) (s J : Finset α) :
    cupIBack (s.map e.toEmbedding) (J.map e.toEmbedding) =
      (cupIBack s J).map e.toEmbedding := by
  rw [cupIBack, cupIBack, filter_map]
  congr 1
  refine filter_congr fun x _ => ?_
  simp [card_filter_lt_map]

end CupI

end AlgebraicTopology
