import Canon.DefectTQFT.Gray.Drawing
import Canon.Lemmas.DefectTQFT.Gray.Grid.Profile

/-!
# Marks along a line crossing parallel surfaces

What is drawn along a line crossing a stack of surfaces depends only on the order of the surfaces
and of the point: increasing maps of the line carry it along, and a stack split at a height is the
stack above it followed by the stack below.

## Main results

* `DefectTQFT.stackMark_map`, `DefectTQFT.stackMark_append_left`,
  `DefectTQFT.stackMark_append_right`.
* `DefectTQFT.stackMark_bands`: a stack carried into two bands.
* `DefectTQFT.converging_eq`, `DefectTQFT.evenlySpaced_eq`: the positions used in drawings.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u} {s t : L 2 → L 3}

/-- The bulks after the first surfaces of a longer stack. -/
theorem bulkAfter_append_left (a : L 3) (l₁ l₂ : List (L 2 × ℤˣ)) {k : ℕ} (hk : k ≤ l₁.length) :
    bulkAfter s t a (l₁ ++ l₂) k = bulkAfter s t a l₁ k := by
  cases k with
  | zero => rfl
  | succ k => simp only [bulkAfter, List.getElem?_append_left (Nat.lt_of_succ_le hk)]

/-- The bulks inside the second part of a stack. -/
theorem bulkAfter_append_right (a : L 3) (l₁ l₂ : List (L 2 × ℤˣ)) {k : ℕ} (hk : k ≤ l₂.length) :
    bulkAfter s t a (l₁ ++ l₂) (l₁.length + k) =
      bulkAfter s t (bulkAfter s t a l₁ l₁.length) l₂ k := by
  cases k with
  | zero => exact bulkAfter_append_left a l₁ l₂ le_rfl
  | succ k =>
    have h : k < l₂.length := hk
    rw [← Nat.add_assoc]
    simp only [bulkAfter, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem h, Option.elim]

/-- An increasing map of the line carries marks along. -/
theorem stackMark_map {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ))
    (x : ℝ) : stackMark s t a (l.map fun p => (p.1, ψ p.2)) (ψ x) = stackMark s t a l x := by
  have h₁ : (l.map fun p => (p.1, ψ p.2)).find? (fun p => decide (p.2 = ψ x)) =
      (l.find? fun p => decide (p.2 = x)).map fun p => (p.1, ψ p.2) := by
    rw [List.find?_map]
    simp [hψ.injective.eq_iff]
  have h₂ : (l.map fun p => (p.1, ψ p.2)).countP (fun p => decide (ψ x < p.2)) =
      l.countP fun p => decide (x < p.2) := by
    rw [List.countP_map]
    simp [Function.comp_def, hψ.lt_iff_lt]
  simp only [stackMark, h₁, h₂, List.map_map, Function.comp_def]
  cases l.find? fun p => decide (p.2 = x) <;> rfl

/-- Above all surfaces of the second part only the first part matters. -/
theorem stackMark_append_left (a : L 3) (l₁ l₂ : List ((L 2 × ℤˣ) × ℝ)) {x : ℝ}
    (h : ∀ p ∈ l₂, p.2 < x) : stackMark s t a (l₁ ++ l₂) x = stackMark s t a l₁ x := by
  have h₁ : l₂.find? (fun p => decide (p.2 = x)) = none := by
    simpa [List.find?_eq_none] using fun p y hp => (h (p, y) hp).ne
  have h₂ : l₂.countP (fun p => decide (x < p.2)) = 0 := by
    simpa [List.countP_eq_zero] using fun p y hp => (h (p, y) hp).le
  simp only [stackMark, List.find?_append, h₁, List.countP_append, h₂, Nat.add_zero,
    List.map_append, Option.or_none]
  rw [bulkAfter_append_left a _ _ ((List.countP_le_length).trans_eq (List.length_map _).symm)]

/-- Below all surfaces of the first part only the second part matters. -/
theorem stackMark_append_right (a : L 3) (l₁ l₂ : List ((L 2 × ℤˣ) × ℝ)) {x : ℝ}
    (h : ∀ p ∈ l₁, x < p.2) :
    stackMark s t a (l₁ ++ l₂) x =
      stackMark s t (bulkAfter s t a (l₁.map Prod.fst) l₁.length) l₂ x := by
  have h₁ : l₁.find? (fun p => decide (p.2 = x)) = none := by
    simpa [List.find?_eq_none] using fun p y hp => (h (p, y) hp).ne'
  have h₂ : l₁.countP (fun p => decide (x < p.2)) = l₁.length := by
    rw [List.countP_eq_length]
    simpa using fun p y hp => h (p, y) hp
  simp only [stackMark, List.find?_append, h₁, List.countP_append, h₂, List.map_append,
    Option.none_or]
  have h₃ := bulkAfter_append_right (s := s) (t := t) a (l₁.map Prod.fst) (l₂.map Prod.fst)
    (k := l₂.countP fun p => decide (x < p.2)) (List.countP_le_length.trans_eq
      (List.length_map _).symm)
  rw [List.length_map] at h₃
  rw [h₃]

/-- Surfaces at the heights given by `h` at their indices. -/
def placed {α : Type u} (l : List α) (h : ℕ → ℝ) : List (α × ℝ) :=
  l.zipIdx.map fun q => (q.1, h q.2)

/-- The labels of placed surfaces. -/
theorem map_fst_placed {α : Type u} (l : List α) (h : ℕ → ℝ) :
    (placed l h).map Prod.fst = l := by
  simp [placed, Function.comp_def]

/-- The number of placed surfaces. -/
theorem length_placed {α : Type u} (l : List α) (h : ℕ → ℝ) : (placed l h).length = l.length := by
  simp [placed]

/-- The height of a placed surface is a value at an index. -/
theorem exists_index_of_mem_placed {α : Type u} {l : List α} {h : ℕ → ℝ} {p : α × ℝ}
    (hp : p ∈ placed l h) : ∃ i < l.length, p.2 = h i := by
  simp only [placed, List.mem_map] at hp
  obtain ⟨⟨x, i⟩, hxi, rfl⟩ := hp
  exact ⟨i, (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hxi)).1, rfl⟩

/-- Placing surfaces depends only on the values at their indices. -/
theorem placed_congr {α : Type u} {l : List α} {h h' : ℕ → ℝ} (e : ∀ i < l.length, h i = h' i) :
    placed l h = placed l h' := by
  refine List.map_congr_left fun q hq => ?_
  rw [e q.2 (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hq)).1]

/-- Placing a concatenation. -/
theorem placed_append {α : Type u} (l₁ l₂ : List α) (h : ℕ → ℝ) :
    placed (l₁ ++ l₂) h = placed l₁ h ++ placed l₂ fun i => h (l₁.length + i) := by
  simp only [placed, List.zipIdx_append, List.map_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp [Nat.add_comm]

/-- Placing surfaces at moved heights. -/
theorem map_placed {α : Type u} (l : List α) (h : ℕ → ℝ) (ψ : ℝ → ℝ) :
    (placed l h).map (fun p => (p.1, ψ p.2)) = placed l fun i => ψ (h i) := by
  simp [placed, Function.comp_def]

/-- A stack whose surfaces an increasing map carries into two bands is read off in the bands. -/
theorem stackMark_bands {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {c₁ w₁ c₂ w₂ θ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁) (a : L 3) (l₁ l₂ : List (L 2 × ℤˣ))
    {h h₁ h₂ : ℕ → ℝ}
    (hh : ∀ i < l₁.length + l₂.length, ψ (h i) = bands c₁ w₁ c₂ w₂ l₁.length h₁ h₂ i)
    (hm₁ : ∀ i < l₁.length, h₁ i ∈ Set.Ioo (0 : ℝ) 1)
    (hm₂ : ∀ i < l₂.length, h₂ i ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    stackMark s t a (placed (l₁ ++ l₂) h) x =
      if θ ≤ ψ x then stackMark s t a (placed l₁ h₁) ((ψ x - c₁) / w₁)
      else stackMark s t (bulkAfter s t a l₁ l₁.length) (placed l₂ h₂) ((ψ x - c₂) / w₂) := by
  rw [← stackMark_map hψ, map_placed, placed_append,
    placed_congr (h' := fun i => c₁ + w₁ * h₁ i) fun i hi => by
      rw [hh i (Nat.lt_add_right _ hi), bands, if_pos hi],
    placed_congr (l := l₂) (h' := fun i => c₂ + w₂ * h₂ i) fun i hi => by
      rw [hh _ (Nat.add_lt_add_left hi _), bands, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left]]
  split_ifs with hx
  · rw [stackMark_append_left a _ _ fun p hp => ?_]
    · conv_lhs => rw [show ψ x = c₁ + w₁ * ((ψ x - c₁) / w₁) by field_simp; ring]
      rw [← map_placed l₁ h₁ fun y => c₁ + w₁ * y,
        stackMark_map (ψ := fun y => c₁ + w₁ * y) fun y z hyz => by nlinarith]
    · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      rw [e]
      obtain ⟨h0, h1⟩ := hm₂ i hi
      nlinarith
  · rw [stackMark_append_right a _ _ fun p hp => ?_, map_fst_placed, length_placed]
    · conv_lhs => rw [show ψ x = c₂ + w₂ * ((ψ x - c₂) / w₂) by field_simp; ring]
      rw [← map_placed l₂ h₂ fun y => c₂ + w₂ * y,
        stackMark_map (ψ := fun y => c₂ + w₂ * y) fun y z hyz => by nlinarith]
    · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      rw [e]
      obtain ⟨h0, h1⟩ := hm₁ i hi
      nlinarith

/-- The slots of a drawing are the even positions. -/
theorem slot_eq_spot (N i : ℕ) : slot N i = spot N i := rfl

/-- Evenly spaced surfaces are placed at the even positions. -/
theorem evenlySpaced_eq {α : Type u} (l : List α) :
    evenlySpaced l = placed l fun i => spot l.length i := rfl

/-- Converging surfaces are placed at the converging positions. -/
theorem converging_eq {α : Type u} (p : ℝ) (K m : ℕ) (l : List α) :
    converging p K m l = placed l (convergeSpot p K m l.length) := by
  refine List.map_congr_left fun q _ => ?_
  simp only [convergeSpot, converge, convergeIndex, slot_eq_spot]
  rw [Prod.mk.injEq]
  exact ⟨rfl, by ring⟩

/-- Nothing has moved before the surfaces converge. -/
theorem converging_zero {α : Type u} (K m : ℕ) (l : List α) :
    converging 0 K m l = evenlySpaced l := by
  rw [converging_eq, evenlySpaced_eq]
  exact placed_congr fun i _ => by simp [convergeSpot, converge]

end DefectTQFT

end
