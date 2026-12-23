import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading
import Canon.Lemmas.DefectTQFT.Gray.ZigzagHeight

/-!
# The strata met along a line through a zigzag

A word of parallel surfaces at decreasing levels, pulled back along the height of a zigzag, meets
a line at constant last coordinate in the word bent twice: the surfaces that reach the right leg,
then those that reach the middle leg upside down, then those that reach the left leg, each at its
place on its leg. This holds at every point except at the corner where a surface turns.

## Main definitions and results

* `DefectTQFT.bentWord l lo hi`, `DefectTQFT.bentSpot`: the bent word and its places.
* `DefectTQFT.stackMark_bent`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {α : Type u}

/-- The word `l` bent twice: the first `hi` letters, those from `lo` to `hi` read backwards with
the other signs, and all from `lo` on. -/
def bentWord (l : List (α × ℤˣ)) (lo hi : ℕ) : List (α × ℤˣ) :=
  l.take hi ++ ((((l.take hi).drop lo).map fun x => (x.1, -x.2)).reverse ++ l.drop lo)

/-- Where the `k`-th letter of the bent word sits on the line at the height `z` when the levels
of the surfaces are `ρ`. -/
def bentSpot (ρ : ℕ → ℝ) (z : ℝ) (lo hi k : ℕ) : ℝ :=
  if k < hi then max 2 (min (2 + ρ k) (3 + ρ k - z))
  else if k < hi + (hi - lo) then max 1 (min 2 (1 + z - ρ (hi - 1 - (k - hi))))
  else max (ρ (lo + (k - (hi + (hi - lo)))))
    (min 1 (1 - z + ρ (lo + (k - (hi + (hi - lo))))))

/-- The bulks inside an initial part of a stack. -/
theorem bulkAfter_take {L : Fin 4 → Type u} {s t : L 2 → L 3} (a : L 3) (l : List (L 2 × ℤˣ))
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ l.length) :
    bulkAfter s t a (l.take m) k = bulkAfter s t a l k := by
  conv_rhs => rw [← List.take_append_drop m l]
  exact (bulkAfter_append_left _ _ _ (by simp; omega)).symm

/-- The number of letters of a bent word. -/
theorem length_bentWord (l : List (α × ℤˣ)) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ l.length) :
    (bentWord l lo hi).length = hi + (hi - lo) + (l.length - lo) := by
  simp [bentWord]
  omega

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a c : D.Label 3}
  {l : List (D.Label 2 × ℤˣ)} {lo hi : ℕ}

/-- A bent chain is a chain. -/
theorem IsChainFrom.bent (hl : IsChainFrom A.data a l c) (hlo : lo ≤ hi)
    (hhi : hi ≤ l.length) : IsChainFrom A.data a (bentWord l lo hi) c := by
  have h₁ := (IsChainFrom.take_drop hl hhi).1
  have h₂ := (IsChainFrom.take_drop hl (hlo.trans hhi)).2
  have h₃ := (IsChainFrom.take_drop h₁ (hlo.trans (List.length_take_of_le hhi).ge)).2
  erw [bulkAfter_take a l hlo hhi] at h₃
  exact IsChainFrom.append (D := A.data) h₁
    (IsChainFrom.append (D := A.data) (IsChainFrom.reverse (D := A.data) h₃) h₂)

section Strata

variable {ρ : ℕ → ℝ} {z : ℝ} (hl : IsChainFrom A.data a l c) (hρ : StrictAntiOn ρ (Iio l.length))
  (hρ' : ∀ i < l.length, ρ i ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 2) (hlo : lo ≤ hi)
  (hhi : hi ≤ l.length) (h₁ : ∀ i < lo, z ≤ ρ i) (h₂ : ∀ i, lo ≤ i → i < l.length → ρ i < z)
  (h₃ : ∀ i < hi, z < 1 + ρ i) (h₄ : ∀ i, hi ≤ i → i < l.length → 1 + ρ i ≤ z)
include hl hρ hρ' hz hlo hhi h₁ h₂ h₃ h₄

/-- Along a line the zigzag meets the bent word, its middle leg with the signs reversed. -/
theorem stackMark_bent {y : ℝ} (hy₁ : y = 1 → ∀ i < lo, z ≠ ρ i)
    (hy₂ : y = 2 → ∀ i, hi ≤ i → i < l.length → z ≠ 1 + ρ i) :
    stackMark A.source A.target a (placed (bentWord l lo hi) (bentSpot ρ z lo hi)) y =
      if 1 < y ∧ y < 2 then
        (stackMark A.source A.target a (placed l ρ) (zigzagHeight 0 y z)).reverseSurface
      else stackMark A.source A.target a (placed l ρ) (zigzagHeight 0 y z) := by
  obtain ⟨hz₀, hz₂⟩ := hz
  set mid := (((l.take hi).drop lo).map fun x : D.Label 2 × ℤˣ => (x.1, -x.2)).reverse with hmid
  have lmid : mid.length = hi - lo := by simp [hmid]; omega
  have lpre : (l.take hi).length = hi := List.length_take_of_le hhi
  -- the places on the three legs
  have top : ∀ i < hi, bentSpot ρ z lo hi i = ρ i + (2 - max 0 (z - 1)) := fun i hi' => by
    have := h₃ i hi'
    have := hρ' i (hi'.trans_le hhi)
    simp only [bentSpot, if_pos hi', mem_Ioo] at *
    grind
  have middle : ∀ j < hi - lo, bentSpot ρ z lo hi (hi + j) = 1 + z - ρ (hi - 1 - j) :=
      fun j hj => by
    have := h₃ (hi - 1 - j) (by omega)
    have := h₂ (hi - 1 - j) (by omega) (by omega)
    simp only [bentSpot, if_neg (show ¬hi + j < hi by omega),
      if_pos (show hi + j < hi + (hi - lo) by omega), Nat.add_sub_cancel_left]
    grind
  have bottom : ∀ j < l.length - lo, bentSpot ρ z lo hi (hi + ((hi - lo) + j)) =
      ρ (lo + j) + max 0 (1 - z) := fun j hj => by
    have := h₂ (lo + j) (Nat.le_add_right _ _) (by omega)
    have := hρ' (lo + j) (by omega)
    simp only [bentSpot, if_neg (show ¬hi + (hi - lo + j) < hi by omega),
      if_neg (show ¬hi + (hi - lo + j) < hi + (hi - lo) by omega),
      show hi + (hi - lo + j) - (hi + (hi - lo)) = j by omega, mem_Ioo] at *
    grind
  have hW : placed (bentWord l lo hi) (bentSpot ρ z lo hi) =
      placed (l.take hi) (bentSpot ρ z lo hi) ++
        (placed mid (fun j => bentSpot ρ z lo hi (hi + j)) ++
          placed (l.drop lo) fun j => bentSpot ρ z lo hi (hi + ((hi - lo) + j))) := by
    rw [bentWord, placed_append, placed_append, lpre, ← hmid, lmid]
  rcases le_or_gt 2 y with hy | hy
  · -- the right leg
    rw [if_neg fun h => by linarith [h.2]]
    have hH : zigzagHeight 0 y z = y - (2 - max 0 (z - 1)) := by
      simp only [zigzagHeight, zigzagLevel]
      grind
    rw [hW, stackMark_append_left a _ _ fun p hp => ?_]
    · conv_rhs => rw [← List.take_append_drop hi l, placed_append,
        stackMark_append_left a _ _ (fun p hp => by
          obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
          simp only [List.length_drop] at hj
          rw [e, lpre, hH]
          have h4 := h₄ (hi + j) (Nat.le_add_right _ _) (by omega)
          have h0 := (hρ' (hi + j) (by omega)).1
          rcases lt_or_eq_of_le hy with h | h
          · grind
          · have := hy₂ h.symm (hi + j) (Nat.le_add_right _ _) (by omega)
            grind)]
      rw [placed_congr (l := l.take hi) fun i hi' => top i (lpre ▸ hi'),
        ← map_placed (l.take hi) ρ fun r => r + (2 - max 0 (z - 1)), hH]
      conv_lhs => rw [← sub_add_cancel y (2 - max 0 (z - 1)),
        stackMark_map (ψ := fun r => r + (2 - max 0 (z - 1))) fun _ _ h => by simpa using h]
    · rcases List.mem_append.1 hp with hp | hp <;>
        obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp <;> rw [e]
      · rw [lmid] at hj
        rw [middle j hj]
        have := h₃ (hi - 1 - j) (by omega)
        linarith
      · simp only [List.length_drop] at hj
        rw [bottom j hj]
        have := h₂ (lo + j) (Nat.le_add_right _ _) (by omega)
        have := (hρ' (lo + j) (by omega)).2
        grind
  rcases le_or_gt y 1 with hy' | hy'
  · -- the left leg
    rw [if_neg fun h => by linarith [h.1]]
    have hH : zigzagHeight 0 y z = y - max 0 (1 - z) := by
      simp only [zigzagHeight, zigzagLevel]
      grind
    have hstart : bulkAfter A.source A.target a (l.take hi ++ mid) (l.take hi ++ mid).length =
        bulkAfter A.source A.target a l lo := by
      refine IsChainFrom.bulkAfter_eq (m := l.drop lo) (b := c) ?_
        (IsChainFrom.take_drop hl (hlo.trans hhi)).2
      erw [List.append_assoc]
      exact IsChainFrom.bent hl hlo hhi
    rw [hW, ← List.append_assoc, stackMark_append_right a _ _ fun p hp => ?_]
    · conv_rhs => rw [← List.take_append_drop lo l, placed_append,
        stackMark_append_right a _ _ (fun p hp => by
          obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
          rw [List.length_take_of_le (hlo.trans hhi)] at hj
          rw [e, hH]
          have h1 := h₁ j hj
          have h0 := (hρ' j (by omega)).2
          rcases lt_or_eq_of_le hy' with h | h
          · grind
          · have := hy₁ h j hj
            grind)]
      rw [List.map_append, map_fst_placed, map_fst_placed, map_fst_placed, length_placed,
        List.length_append, length_placed, length_placed, ← List.length_append, hstart,
        List.length_take_of_le (hlo.trans hhi),
        bulkAfter_take a l le_rfl (hlo.trans hhi),
        placed_congr (l := l.drop lo) fun j hj => bottom j (by simpa using hj),
        ← map_placed (l.drop lo) (fun j => ρ (lo + j)) fun r => r + max 0 (1 - z), hH]
      conv_lhs => rw [← sub_add_cancel y (max 0 (1 - z)),
        stackMark_map (ψ := fun r => r + max 0 (1 - z)) fun _ _ h => by simpa using h]
    · rcases List.mem_append.1 hp with hp | hp <;>
        obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp <;> rw [e]
      · rw [lpre] at hj
        rw [top j hj]
        have := h₃ j hj
        have := (hρ' j (by omega)).1
        grind
      · rw [lmid] at hj
        rw [middle j hj]
        have := h₂ (hi - 1 - j) (by omega) (by omega)
        linarith
  -- the middle leg
  rw [if_pos ⟨hy', hy⟩]
  have hslice : IsChainFrom A.data (bulkAfter A.source A.target a l lo) ((l.take hi).drop lo)
      (bulkAfter A.source A.target a l hi) := by
    have h := (IsChainFrom.take_drop (IsChainFrom.take_drop hl hhi).1
      (hlo.trans (List.length_take_of_le hhi).ge)).2
    erw [bulkAfter_take a l hlo hhi] at h
    exact h
  have hlen : ((l.take hi).drop lo).length = hi - lo := by simp; omega
  have hcmp : stackMark A.source A.target a (placed l ρ) (zigzagHeight 0 y z) =
      stackMark A.source A.target a (placed l ρ) (z - y + 1) := by
    refine stackMark_congr_compare a _ fun p hp => ?_
    obtain ⟨i, hi', e⟩ := exists_index_of_mem_placed hp
    obtain ⟨hp₀, hp₁⟩ := hρ' i hi'
    rw [e]
    simp only [zigzagHeight, zigzagLevel, abs_of_pos (sub_pos.2 hy'),
      max_eq_left (min_le_left (0 : ℝ) (z - 1)), sub_zero]
    grind
  rw [hW, stackMark_append_right a _ _ fun p hp => ?_, stackMark_append_left _ _ _ fun p hp => ?_,
    map_fst_placed, length_placed, lpre,
    bulkAfter_take a l le_rfl hhi, hcmp]
  · have hflip : stackMark A.source A.target (bulkAfter A.source A.target a l hi)
        (placed mid fun j => z + 1 - ρ (lo + (hi - lo - 1 - j))) y =
        (stackMark A.source A.target (bulkAfter A.source A.target a l lo)
          (placed ((l.take hi).drop lo) fun j => ρ (lo + j)) (z - y + 1)).reverseSurface := by
      have h := stackMark_flip hslice (h := fun j => ρ (lo + j))
        (ψ := fun r => z + 1 - r) (fun i hi' j hj hij => by
          have hi₁ : i < hi - lo := lt_of_lt_of_eq hi' hlen
          have hj₁ : j < hi - lo := lt_of_lt_of_eq hj hlen
          exact hρ (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (by omega))
        (fun _ _ h => by linarith) (z - y + 1)
      have hy'' : z + 1 - (z - y + 1) = y := by ring
      rw [← hlen, hmid]
      conv_lhs => rw [← hy'']
      exact h
    rw [placed_congr (l := mid) (h' := fun j => z + 1 - ρ (lo + (hi - lo - 1 - j))) fun j hj => by
      rw [lmid] at hj
      rw [middle j hj, show lo + (hi - lo - 1 - j) = hi - 1 - j by omega]
      ring, hflip]
    congr 1
    conv_rhs => rw [← List.take_append_drop hi l, placed_append,
      stackMark_append_left a _ _ (fun p hp => by
        obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
        simp only [List.length_drop] at hj
        rw [e, lpre]
        have := h₄ (hi + j) (Nat.le_add_right _ _) (by omega)
        linarith)]
    conv_rhs => rw [← List.take_append_drop lo (l.take hi), placed_append,
      stackMark_append_right a _ _ (fun p hp => by
        obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
        rw [List.take_take, List.length_take_of_le (show min lo hi ≤ l.length by omega)] at hj
        rw [e]
        have := h₁ j (by omega)
        linarith)]
    rw [map_fst_placed, length_placed, List.take_take,
      List.length_take_of_le (show min lo hi ≤ l.length by omega), min_eq_left hlo,
      bulkAfter_take a l le_rfl (hlo.trans hhi)]
  · obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
    simp only [List.length_drop] at hj
    rw [e, bottom j hj]
    have := h₂ (lo + j) (Nat.le_add_right _ _) (by omega)
    have := (hρ' (lo + j) (by omega)).2
    grind
  · obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
    rw [lpre] at hj
    rw [e, top j hj]
    have := h₃ j hj
    have := (hρ' j (by omega)).1
    grind

end Strata

end DefectTQFT

end
