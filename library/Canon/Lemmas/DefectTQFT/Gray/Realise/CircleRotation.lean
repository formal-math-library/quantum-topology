/-
Shifting the first vertex of a decorated circle.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Mathlib.Data.List.Rotate

/-!
# Rotations of the word of a circle

The cyclic order of a circle may start at any vertex. Its word changes by a rotation, and every
rotation of the word arises so.

## Main results

* `DefectTQFT.StratifiedComplex.CyclicOrder.isColoured_shift`
* `DefectTQFT.StratifiedComplex.CyclicOrder.exists_word_shift_eq`
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.CyclicOrder

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 2} (C : CyclicOrder S)

/-- The same order starting at the vertex `k`. -/
def shift (k : ℕ) : CyclicOrder S where
  size := C.size
  vertex i := C.vertex (i + k)
  three_le := C.three_le
  periodic i := by
    change C.vertex (i + C.size + k) = C.vertex (i + k)
    rw [Nat.add_right_comm, C.periodic]
  injOn i hi j hj h := by
    have hij : i ≡ j [MOD C.size] := Nat.ModEq.add_right_cancel' k (C.vertex_eq_iff.1 h)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hij
  isSome_label s := by
    rw [C.isSome_label]
    constructor <;> rintro ⟨i, hi, h⟩
    · refine ⟨(i + (C.size * k - k)) % C.size, Nat.mod_lt _ C.size_pos, ?_⟩
      have he : ((i + (C.size * k - k)) % C.size + k) % C.size = i % C.size := by
        rw [Nat.mod_add_mod, Nat.add_assoc,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left k C.size_pos), Nat.add_mul_mod_self_left]
      have he' : ((i + (C.size * k - k)) % C.size + 1 + k) % C.size = (i + 1) % C.size := by
        rw [Nat.add_right_comm, ← Nat.mod_add_mod, he, Nat.mod_add_mod]
      rw [C.vertex_eq_iff.2 he, C.vertex_eq_iff.2 he']
      exact h
    · refine ⟨(i + k) % C.size, Nat.mod_lt _ C.size_pos, ?_⟩
      rwa [C.periodic.map_mod_nat, C.vertex_eq_iff.2 (show ((i + k) % C.size + 1) % C.size =
        (i + 1 + k) % C.size by rw [Nat.mod_add_mod, Nat.add_right_comm])]
  orient_edge i := by
    rw [Nat.add_right_comm i 1 k]
    exact C.orient_edge (i + k)

theorem isColoured_shift {src tgt : L 2 → L 3} (h : C.IsColoured src tgt) (k : ℕ) :
    (C.shift k).IsColoured src tgt := fun i => by
  have := h (i + k)
  simpa only [shift, show i + 1 + k = i + k + 1 by omega, show i + 2 + k = i + k + 2 by omega]
    using this

/-- The surfaces met from the vertex `k` on are a rotation of those met from the first one. -/
theorem wallsBefore_shift {k : ℕ} (hk : k ≤ C.size) :
    (C.shift k).wallsBefore C.size =
      (C.wallsBefore C.size).rotate (C.wallsBefore k).length := by
  have hsplit : List.range' 0 C.size = List.range' 0 k ++ List.range' k (C.size - k) := by
    obtain ⟨d, hd⟩ := Nat.le.dest hk
    rw [show C.size - k = d by omega, ← hd, ← List.range'_append_1]
    simp
  have hwrap : List.range' k C.size =
      List.range' k (C.size - k) ++ (List.range' 0 k).map (C.size + ·) := by
    rw [List.map_add_range']
    obtain ⟨d, hd⟩ := Nat.le.dest hk
    rw [show C.size - k = d by omega, show C.size + 0 = k + d by omega, List.range'_append_1,
      show d + k = C.size by omega]
  have hper : C.wall ∘ (C.size + ·) = C.wall := funext fun i => by
    rw [Function.comp_apply, Nat.add_comm, C.wall_periodic]
  have hshift : (C.shift k).wall = C.wall ∘ (k + ·) := funext fun i => by
    simp [wall, shift, Nat.add_comm]
  simp only [wallsBefore, List.range_eq_range', hshift]
  rw [← List.filterMap_map, List.map_add_range', Nat.add_zero, hwrap, hsplit,
    List.filterMap_append, List.filterMap_append, List.filterMap_map, hper,
    List.rotate_append_length_eq]

/-- Every rotation of the word of a circle is the word of a shifted order. -/
theorem exists_word_shift_eq {l : List (L 2 × ℤˣ)} (hl : l ~r C.word) :
    ∃ k, (C.shift k).word = l := by
  have hrot : l.reverse ~r C.wallsBefore C.size := by simpa [word] using hl.reverse
  obtain ⟨j, hj, hje⟩ := List.isRotated_iff_mod.1 hrot.symm
  obtain ⟨k, hk, hkj⟩ : ∃ k ≤ C.size, (C.wallsBefore k).length = j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have hlen : C.word.length = (C.wallsBefore C.size).length := by simp [word]
      obtain ⟨w, hw⟩ : ∃ w, C.word[C.word.length - j]? = some w :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨i, hi, -, hi'⟩ := C.exists_of_getElem?_word hw
      exact ⟨i + 1, hi, hi'.trans (by omega)⟩
  refine ⟨k, ?_⟩
  rw [word, show (C.shift k).size = C.size from rfl, C.wallsBefore_shift hk, hkj, hje,
    List.reverse_reverse]

end DefectTQFT.StratifiedComplex.CyclicOrder

end
