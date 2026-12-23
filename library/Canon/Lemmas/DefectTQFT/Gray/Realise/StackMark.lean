/-
The marks on a line crossing equally spaced surfaces.
-/
import Canon.DefectTQFT.Gray.Reading

/-!
# Marks on a stack of equally spaced surfaces

With `N` surfaces the positions are the fractions `m / (N + 1)`, the first surface at `m = N`.

## Main results

* `DefectTQFT.stackMark_evenlySpaced_slot`: at a position there is its surface.
* `DefectTQFT.stackMark_evenlySpaced_between`, `DefectTQFT.stackMark_evenlySpaced_of_bounds`:
  elsewhere the bulk reached from the top.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u} {s t : L 2 → L 3} {a : L 3} {l : List (L 2 × ℤˣ)} {x : ℝ}

theorem slot_eq_div {N k : ℕ} (hk : k ≤ N) : slot N k = ((N - k : ℕ) : ℝ) / ((N : ℝ) + 1) := by
  rw [slot, Nat.cast_sub hk]
  field_simp
  ring

theorem slot_injective (N : ℕ) : Function.Injective (slot N) := fun i j h => by
  simp only [slot, sub_right_inj] at h
  rw [div_left_inj' (by positivity : (N : ℝ) + 1 ≠ 0), add_left_inj] at h
  exact_mod_cast h

theorem map_fst_evenlySpaced {α : Type u} (l : List α) :
    (evenlySpaced l).map Prod.fst = l := by
  simp only [evenlySpaced, List.map_map]
  exact List.zipIdx_map_fst 0 l

theorem mem_evenlySpaced {α : Type u} {l : List α} {p : α × ℝ} (hp : p ∈ evenlySpaced l) :
    ∃ k, ∃ h : k < l.length, p = (l[k], slot l.length k) := by
  obtain ⟨⟨w, k⟩, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨-, hk, hw⟩ := List.mem_zipIdx hq
  exact ⟨k, by simpa using hk, by simp [hw]⟩

/-- At a position of the stack there is the surface at it. -/
theorem stackMark_evenlySpaced_slot {k : ℕ} (hk : k < l.length) :
    stackMark s t a (evenlySpaced l) (slot l.length k) = .surface l[k] := by
  have hmem : (l[k], slot l.length k) ∈ evenlySpaced l :=
    List.mem_map.2 ⟨(l[k], k), List.mk_mem_zipIdx_iff_getElem?.2 (by simp [hk]), rfl⟩
  rw [stackMark]
  cases hf : (evenlySpaced l).find? (fun p => decide (p.2 = slot l.length k)) with
  | none => simpa using List.find?_eq_none.1 hf _ hmem
  | some p =>
    have hp := List.find?_some hf
    obtain ⟨j, hj, rfl⟩ := mem_evenlySpaced (List.mem_of_find?_eq_some hf)
    obtain rfl := slot_injective _ (by simpa using hp)
    rfl

/-- Above the lowest `c` positions and below the others there is the bulk reached from the top
across the others. -/
theorem stackMark_evenlySpaced_between {c : ℕ}
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ l.length →
      (m ≤ c → (m : ℝ) < x * ((l.length : ℝ) + 1)) ∧ (c < m → x * ((l.length : ℝ) + 1) < m)) :
    stackMark s t a (evenlySpaced l) x = .bulk (bulkAfter s t a l (l.length - c)) := by
  have hN : (0 : ℝ) < (l.length : ℝ) + 1 := by positivity
  have hlt : ∀ k < l.length, (x < slot l.length k ↔ k < l.length - c) ∧ slot l.length k ≠ x := by
    intro k hk
    obtain ⟨h1, h2⟩ := h (l.length - k) (by omega) (Nat.sub_le _ _)
    rw [slot_eq_div hk.le, lt_div_iff₀ hN, Ne, div_eq_iff hN.ne']
    rcases le_or_gt (l.length - k) c with hc | hc
    · have := h1 hc
      exact ⟨⟨fun h' => absurd h' (not_lt.2 this.le), fun h' => by omega⟩, this.ne⟩
    · have := h2 hc
      exact ⟨⟨fun _ => by omega, fun _ => this⟩, this.ne'⟩
  rw [stackMark]
  cases hf : (evenlySpaced l).find? (fun p => decide (p.2 = x)) with
  | some p =>
    have hp := List.find?_some hf
    obtain ⟨j, hj, rfl⟩ := mem_evenlySpaced (List.mem_of_find?_eq_some hf)
    exact absurd (by simpa using hp) (hlt j hj).2
  | none =>
    have hc : (evenlySpaced l).countP (fun p => decide (x < p.2)) = l.length - c := by
      have hidx : (evenlySpaced l).map Prod.snd = (List.range l.length).map (slot l.length) := by
        rw [evenlySpaced, List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 l,
          List.map_map]
        rfl
      rw [show (evenlySpaced l).countP (fun p => decide (x < p.2)) =
          ((evenlySpaced l).map Prod.snd).countP (fun y => decide (x < y)) by
          rw [List.countP_map]; rfl, hidx, List.countP_map,
        List.countP_congr (q := fun k => decide (k < l.length - c)) fun k hk => by
          simpa using (hlt k (List.mem_range.1 hk)).1,
        List.countP_eq_length_filter, List.range_eq_range']
      generalize hN' : l.length - c = M
      have hM : M ≤ l.length := by omega
      obtain ⟨d, hd⟩ := Nat.le.dest hM
      rw [← hd, ← List.range'_append_1, List.filter_append,
        List.filter_eq_self.2 (fun k hk => by simpa using (List.mem_range'_1.1 hk).2),
        List.filter_eq_nil_iff.2 (fun k hk => by simpa using (List.mem_range'_1.1 hk).1)]
      simp
    rw [hc, map_fst_evenlySpaced]

/-- The bulk at a height between the positions `c` and `c + 1`, below all positions for `c = 0`
and above them for the length of the list. -/
theorem stackMark_evenlySpaced_of_bounds {c : ℕ} (h1 : (c : ℝ) ≤ x * ((l.length : ℝ) + 1))
    (h2 : (c : ℝ) = x * ((l.length : ℝ) + 1) → c = 0)
    (h3 : x * ((l.length : ℝ) + 1) < c + 1 ∨ c = l.length) :
    stackMark s t a (evenlySpaced l) x = .bulk (bulkAfter s t a l (l.length - c)) := by
  refine stackMark_evenlySpaced_between fun m hm hm' => ⟨fun hmc => ?_, fun hcm => ?_⟩
  · have hmc' : (m : ℝ) ≤ c := by exact_mod_cast hmc
    refine lt_of_le_of_ne (hmc'.trans h1) fun e => ?_
    have := h2 (le_antisymm h1 (e ▸ hmc'))
    omega
  · have hcm' : (c : ℝ) + 1 ≤ m := by exact_mod_cast hcm
    rcases h3 with h3 | h3
    · linarith
    · omega

end DefectTQFT

end
