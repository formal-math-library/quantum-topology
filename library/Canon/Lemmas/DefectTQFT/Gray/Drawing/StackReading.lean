import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence

/-!
# Reading a stack at a point

Along a line crossing parallel surfaces at strictly decreasing heights the mark at a point is
read off the number of surfaces above it, and a stack only depends on how the point compares
with the heights. A stack turned upside down is the stack of the reversed word with the signs of
its surfaces reversed.

## Main results

* `DefectTQFT.stackMark_placed_level`, `DefectTQFT.stackMark_placed_between`.
* `DefectTQFT.stackMark_congr_compare`.
* `DefectTQFT.stackMark_flip`.
-/

noncomputable section

namespace DefectTQFT

universe u

section Chain

variable {D : DefectData₃.{u}}

/-- A chain splits at each of its places. -/
theorem IsChainFrom.exists_mid : ∀ {a b : D.D3} (l m : List (D.D2 × ℤˣ)),
    IsChainFrom D a (l ++ m) b → ∃ c, IsChainFrom D a l c ∧ IsChainFrom D c m b
  | a, _, [], _, h => ⟨a, rfl, h⟩
  | _, _, _ :: l, m, h => by
    obtain ⟨c, hl, hm⟩ := IsChainFrom.exists_mid l m h.2
    exact ⟨c, ⟨h.1, hl⟩, hm⟩

/-- A chain with a given end has one beginning. -/
theorem IsChainFrom.start_unique : ∀ {a a' b : D.D3} {l : List (D.D2 × ℤˣ)},
    IsChainFrom D a l b → IsChainFrom D a' l b → a = a'
  | _, _, _, [], h, h' => Eq.trans h (Eq.symm h')
  | _, _, _, _ :: _, h, h' => h.1.symm.trans h'.1

end Chain

section Marks

variable {L : Fin 4 → Type u} {s t : L 2 → L 3} {l : List (L 2 × ℤˣ)} {h : ℕ → ℝ} {x : ℝ}

/-- A placed surface is a letter at the height of its index. -/
theorem exists_getElem_of_mem_placed {α : Type u} {l : List α} {h : ℕ → ℝ} {p : α × ℝ}
    (hp : p ∈ placed l h) : ∃ (i : ℕ) (hi : i < l.length), p = (l[i], h i) := by
  simp only [placed, List.mem_map] at hp
  obtain ⟨⟨y, i⟩, hyi, rfl⟩ := hp
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hyi)
  exact ⟨i, hi, by rw [e]⟩

/-- At the height of a surface that no other shares its mark is this surface. -/
theorem stackMark_placed_level (a : L 3) (hh : StrictAntiOn h (Set.Iio l.length)) {i : ℕ}
    (hi : i < l.length) : stackMark s t a (placed l h) (h i) = .surface l[i] := by
  have hmem : (l[i], h i) ∈ placed l h :=
    List.mem_map.2 ⟨(l[i], i), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi), rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, (placed l h).find? (fun p => decide (p.2 = h i)) = some q := by
    refine Option.isSome_iff_exists.1 ?_
    rw [List.find?_isSome]
    exact ⟨_, hmem, by simp⟩
  obtain ⟨j, hj, rfl⟩ := exists_getElem_of_mem_placed (List.mem_of_find?_eq_some hq)
  have he := List.find?_some hq
  simp only [decide_eq_true_eq] at he
  obtain rfl := hh.injOn hj hi he
  simp [stackMark, hq]

/-- Between the surfaces the mark is the bulk reached after those above. -/
theorem stackMark_placed_between (a : L 3) {k : ℕ} (hk : k ≤ l.length)
    (habove : ∀ i < k, x < h i) (hbelow : ∀ i, k ≤ i → i < l.length → h i < x) :
    stackMark s t a (placed l h) x = .bulk (bulkAfter s t a l k) := by
  have hne : (placed l h).find? (fun p => decide (p.2 = x)) = none := by
    refine List.find?_eq_none.2 fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_placed hp
    simp only [decide_eq_true_eq]
    rcases lt_or_ge i k with hik | hik
    · exact (habove i hik).ne'
    · exact (hbelow i hik hi).ne
  have hc : (placed l h).countP (fun p => decide (x < p.2)) = k := by
    have hlen : (l.take k).length = k := List.length_take_of_le hk
    conv_lhs => rw [← List.take_append_drop k l, placed_append, List.countP_append]
    rw [List.countP_eq_length.2 fun p hp => ?_, List.countP_eq_zero.2 fun p hp => ?_,
      length_placed, hlen, Nat.add_zero]
    · obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_placed hp
      simp only [List.length_drop] at hi
      simpa [hlen] using (hbelow (k + i) (Nat.le_add_right k i) (by omega)).le
    · obtain ⟨i, hi, rfl⟩ := exists_getElem_of_mem_placed hp
      simpa using habove i (hlen ▸ hi)
  simp only [stackMark, hne, hc, map_fst_placed]

/-- A point off the surfaces lies between two of them. -/
theorem exists_between (hh : StrictAntiOn h (Set.Iio l.length))
    (hx : ∀ i < l.length, h i ≠ x) : ∃ k ≤ l.length, (∀ i < k, x < h i) ∧
      ∀ i, k ≤ i → i < l.length → h i < x := by
  classical
  have hex : ∃ k, l.length ≤ k ∨ h k < x := ⟨l.length, .inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_le (.inl le_rfl), fun i hi => ?_, fun i hki hi => ?_⟩
  · have h' := Nat.find_min hex hi
    push Not at h'
    exact lt_of_le_of_ne h'.2 (hx i h'.1).symm
  · rcases Nat.find_spec hex with h' | h'
    · omega
    · exact (hh.antitoneOn (lt_of_le_of_lt hki hi) hi hki).trans_lt h'

/-- Only the comparisons with the heights matter. -/
theorem stackMark_congr_compare (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) {x x' : ℝ}
    (hl : ∀ p ∈ l, (x < p.2 ↔ x' < p.2) ∧ (p.2 < x ↔ p.2 < x')) :
    stackMark s t a l x = stackMark s t a l x' := by
  have he : ∀ p ∈ l, decide (p.2 = x) = decide (p.2 = x') := fun p hp => by
    have h' := hl p hp
    rw [decide_eq_decide, eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, h'.1, h'.2]
  have h₁ : l.find? (fun p => decide (p.2 = x)) = l.find? (fun p => decide (p.2 = x')) :=
    List.find?_congr he
  have h₂ : l.countP (fun p => decide (x < p.2)) = l.countP fun p => decide (x' < p.2) :=
    List.countP_congr fun p hp => by simpa using (hl p hp).1
  simp only [stackMark, h₁, h₂]

end Marks

/-- The mark with the sign of a surface reversed; other marks are kept. -/
def Mark.reverseSurface {L : Fin 4 → Type u} : Mark L → Mark L
  | .surface x => .surface (x.1, -x.2)
  | m => m

@[simp]
theorem Mark.reverseSurface_surface {L : Fin 4 → Type u} (x : L 2 × ℤˣ) :
    (Mark.surface x).reverseSurface = .surface (x.1, -x.2) := rfl

@[simp]
theorem Mark.reverseSurface_bulk {L : Fin 4 → Type u} (u : L 3) :
    (Mark.bulk u).reverseSurface = .bulk u := rfl

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}

/-- The bulk reached after the first part of a chain is where the second part begins. -/
theorem IsChainFrom.bulkAfter_eq {l m : List (D.Label 2 × ℤˣ)}
    (h : IsChainFrom A.data a (l ++ m) b) (hm : IsChainFrom A.data c m b) :
    bulkAfter A.source A.target a l l.length = c := by
  obtain ⟨e, hl, he⟩ := IsChainFrom.exists_mid (D := A.data) l m h
  rw [IsChainFrom.bulkAfter_length hl]
  exact IsChainFrom.start_unique he hm

/-- A chain up to one of its bulks and from there on. -/
theorem IsChainFrom.take_drop {l : List (D.Label 2 × ℤˣ)} (h : IsChainFrom A.data a l b) {k : ℕ}
    (hk : k ≤ l.length) :
    IsChainFrom A.data a (l.take k) (bulkAfter A.source A.target a l k) ∧
      IsChainFrom A.data (bulkAfter A.source A.target a l k) (l.drop k) b := by
  obtain ⟨e, hl, he⟩ := IsChainFrom.exists_mid (D := A.data) (l.take k) (l.drop k)
    ((List.take_append_drop k l).symm ▸ h)
  have hke : bulkAfter A.source A.target a l k = e := by
    have hlen : (l.take k).length = k := List.length_take_of_le hk
    have h' := IsChainFrom.bulkAfter_length hl
    erw [hlen] at h'
    conv_lhs => rw [← List.take_append_drop k l, bulkAfter_append_left _ _ _ hlen.ge]
    exact h'
  exact hke ▸ ⟨hl, he⟩

/-- A stack turned upside down is that of the reversed word: the bulks are the same and each
surface has the opposite sign. -/
theorem stackMark_flip {l : List (D.Label 2 × ℤˣ)} (hl : IsChainFrom A.data a l b)
    {h : ℕ → ℝ} (hh : StrictAntiOn h (Set.Iio l.length)) {ψ : ℝ → ℝ} (hψ : StrictAnti ψ)
    (x : ℝ) :
    stackMark A.source A.target b (placed (l.map fun p => (p.1, -p.2)).reverse
      fun j => ψ (h (l.length - 1 - j))) (ψ x) =
      (stackMark A.source A.target a (placed l h) x).reverseSurface := by
  set r := (l.map fun p : D.Label 2 × ℤˣ => (p.1, -p.2)).reverse with hr
  have hlen : r.length = l.length := by simp [hr]
  have hanti : StrictAntiOn (fun j => ψ (h (l.length - 1 - j))) (Set.Iio r.length) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio, hlen] at hi hj
    exact hψ (hh (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (by omega))
  by_cases hx : ∃ i < l.length, h i = x
  · obtain ⟨i, hi, rfl⟩ := hx
    have hj : l.length - 1 - i < r.length := by omega
    have e := stackMark_placed_level (s := A.source) (t := A.target) b hanti hj
    simp only [show l.length - 1 - (l.length - 1 - i) = i by omega] at e
    rw [e, stackMark_placed_level _ hh hi]
    simp [hr, show l.length - 1 - (l.length - 1 - i) = i by omega]
  · push Not at hx
    obtain ⟨k, hk, habove, hbelow⟩ := exists_between hh hx
    rw [stackMark_placed_between a hk habove hbelow,
      stackMark_placed_between b (k := l.length - k) (by omega)
        (fun j hj => hψ (hbelow _ (by omega) (by omega)))
        fun j hj hj' => hψ (habove _ (by omega))]
    obtain ⟨h₁, h₂⟩ := IsChainFrom.take_drop hl hk
    have hsplit : r = ((l.drop k).map fun p => (p.1, -p.2)).reverse ++
        ((l.take k).map fun p => (p.1, -p.2)).reverse := by
      rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
    have e := bulkAfter_append_left (s := A.source) (t := A.target) b
      ((l.drop k).map fun p => (p.1, -p.2)).reverse
      ((l.take k).map fun p => (p.1, -p.2)).reverse (k := l.length - k) (by simp)
    rw [hsplit, e, show l.length - k = ((l.drop k).map fun p => (p.1, -p.2)).reverse.length by simp]
    exact congrArg (fun u => (Mark.bulk u : Mark D.Label))
      (IsChainFrom.bulkAfter_length (IsChainFrom.reverse h₂))

end DefectTQFT

end
