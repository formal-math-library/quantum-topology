/-
The weights below a piece as a sum over the states above it.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Climb

/-!
# Local states of a piece

A local state of a piece of a row diagram is a pair of a state `y` on the line above it and a
state `x` on the line below it that one of the four quadrants of a crossing, or the turn, joins;
the quadrant is determined by the pair.  The weights below a piece are the sums of the weights
above it times those of the local states.

## Main results

* `BorderedKnot.StateSum.crossingOp_eq_sum`, `BorderedKnot.StateSum.maxOp_eq_sum`,
  `BorderedKnot.StateSum.minOp_eq_sum`: the pieces.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced

variable {R : Type*} [CommRing R]

/-- The weight of the quadrant of a crossing over the interval `i` that joins the state `y` above
it to the state `x` below it, or zero. -/
def crossingStep (u : Rˣ) (i : ℕ) (a b cp : Bool) (y x : Finset ℕ) : R :=
  if y = x then (if i ∈ x then (wN u a b cp : R) else wS u a b cp)
  else if i ∈ x ∧ i - 1 ∉ x ∧ y = insert (i - 1) (x.erase i) then (wW u a b cp : R)
  else if i ∈ x ∧ i + 1 ∉ x ∧ y = insert (i + 1) (x.erase i) then (wE u a b cp : R)
  else 0

/-- Whether a maximum between the strands `p` and `p + 1` joins the state `y` above it to the
state `x` below it. -/
def maxStep (p : ℕ) (y x : Finset ℕ) : R :=
  if (p + 1 ∈ x ∧ ¬(p ∈ x ∧ p + 2 ∈ x)) ∧ y = (x.erase (p + 1)).image (drop p) then 1 else 0

/-- Whether a minimum between the strands `p` and `p + 1` joins the state `y` above it to the
state `x` below it. -/
def minStep (p : ℕ) (y x : Finset ℕ) : R :=
  if (p ∈ x ∧ y = insert p (insert (p + 2) ((x.erase p).image (skip p)))) ∨
      (p ∉ x ∧ (y = insert p (x.image (skip p)) ∨ y = insert (p + 2) (x.image (skip p))))
  then 1 else 0

/-- The weights below a crossing, as a sum over the states above it. -/
theorem crossingOp_eq_sum {m i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (u : Rˣ) (a b cp : Bool)
    (G : Finset ℕ → R) {x : Finset ℕ} (hx : x ⊆ range (m + 1)) :
    crossingOp u i a b cp G x =
      ∑ y ∈ (range (m + 1)).powerset, crossingStep u i a b cp y x * G y := by
  have hmem : x ∈ (range (m + 1)).powerset := mem_powerset.2 hx
  have hmove : ∀ j, j ≤ m → insert j (x.erase i) ∈ (range (m + 1)).powerset := fun j hj =>
    mem_powerset.2 (insert_subset (mem_range.2 (by omega)) ((erase_subset _ _).trans hx))
  by_cases hix : i ∈ x
  · set W := insert (i - 1) (x.erase i) with hW
    set E := insert (i + 1) (x.erase i) with hE
    have hWx : W ≠ x := fun h => by
      have : i ∈ W := h ▸ hix
      simp [hW] at this
      omega
    have hEx : E ≠ x := fun h => by
      have : i ∈ E := h ▸ hix
      simp [hE] at this
    have hstep : ∀ y, crossingStep u i a b cp y x * G y =
        (if y = x then wN u a b cp * G x else 0) +
          (if i - 1 ∈ x then 0 else if y = W then wW u a b cp * G W else 0) +
          (if i + 1 ∈ x then 0 else if y = E then wE u a b cp * G E else 0) := by
      intro y
      rcases eq_or_ne y x with rfl | hy
      · simp [crossingStep, hix, hWx.symm, hEx.symm]
      · rcases eq_or_ne y W with rfl | hyW
        · have hWE : i - 1 ∉ x → W ≠ E := fun h₁ h => by
            have h₂ : i - 1 ∈ E := h ▸ mem_insert_self _ _
            rcases mem_insert.1 h₂ with h₂ | h₂
            · omega
            · exact h₁ (mem_of_mem_erase h₂)
          by_cases h₁ : i - 1 ∈ x
          · simp [crossingStep, hix, hy, h₁, ← hE]
            by_cases h₂ : i + 1 ∈ x <;> simp [h₂]
            split_ifs with h₃ <;> simp [h₃]
          · simp [crossingStep, hix, hy, h₁, ← hW, hWE h₁]
        · by_cases h₂ : i + 1 ∈ x <;> simp [crossingStep, hix, hy, hyW, h₂, ← hW, ← hE]
          split_ifs with h₃ <;> simp [h₃]
    rw [crossingOp, if_pos hix, sum_congr rfl fun y _ => hstep y, sum_add_distrib, sum_add_distrib,
      sum_ite_eq', if_pos hmem]
    congr 1
    · congr 1
      split_ifs
      · simp
      · rw [sum_ite_eq', if_pos (hmove _ (by omega))]
    · split_ifs
      · simp
      · rw [sum_ite_eq', if_pos (hmove _ (by omega))]
  · rw [crossingOp, if_neg hix, sum_eq_single x]
    · simp [crossingStep, hix]
    · intro y _ hy
      simp [crossingStep, hix, hy]
    · exact fun h => absurd hmem h

/-- The weights below a maximum, as a sum over the states above it. -/
theorem maxOp_eq_sum {m p : ℕ} (hp : p ≤ m) (G : Finset ℕ → R) {x : Finset ℕ}
    (hx : x ⊆ range (m + 2 + 1)) :
    maxOp p G x = ∑ y ∈ (range (m + 1)).powerset, maxStep p y x * G y := by
  rw [maxOp]
  split_ifs with h
  · rw [sum_eq_single ((x.erase (p + 1)).image (drop p))]
    · simp [maxStep, h]
    · intro y _ hy
      simp [maxStep, hy]
    · intro hne
      refine absurd (mem_powerset.2 fun z hz => ?_) hne
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      have := mem_range.1 (hx (mem_of_mem_erase hi))
      have := (mem_erase.1 hi).1
      rw [mem_range, drop]
      split_ifs <;> omega
  · exact (sum_eq_zero fun y _ => by rw [maxStep, if_neg fun h' => h h'.1, zero_mul]).symm

/-- The weights below a minimum, as a sum over the states above it. -/
theorem minOp_eq_sum {m p : ℕ} (hp : p ≤ m) (G : Finset ℕ → R) {x : Finset ℕ}
    (hx : x ⊆ range (m + 1)) :
    minOp p G x = ∑ y ∈ (range (m + 2 + 1)).powerset, minStep p y x * G y := by
  have hY : ∀ z ⊆ x, ∀ j ∈ ({p, p + 2} : Finset ℕ),
      insert j (z.image (skip p)) ⊆ range (m + 2 + 1) := by
    intro z hz j hj
    refine insert_subset (mem_range.2 ?_) fun t ht => ?_
    · simp at hj
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      have := mem_range.1 (hx (hz hi))
      rw [mem_range, skip]
      split_ifs <;> omega
  rw [minOp]
  split_ifs with h
  · rw [sum_eq_single (insert p (insert (p + 2) ((x.erase p).image (skip p))))]
    · simp [minStep, h]
    · intro y _ hy
      simp [minStep, h, hy]
    · exact fun hne => absurd (mem_powerset.2 (insert_subset (mem_range.2 (by omega))
        (hY _ (erase_subset _ _) _ (by simp)))) hne
  · set A := insert p (x.image (skip p)) with hA
    set B := insert (p + 2) (x.image (skip p)) with hB
    have hp2 : p + 2 ∉ x.image (skip p) := fun hm => by
      obtain ⟨i, hi, hie⟩ := mem_image.1 hm
      rw [skip] at hie
      split_ifs at hie
      · omega
      · exact h (show i = p by omega ▸ hi)
    have hAB : A ≠ B := fun e => by
      have : p + 2 ∈ A := e ▸ mem_insert_self _ _
      exact (mem_insert.1 this).elim (by omega) hp2
    rw [sum_eq_add A B hAB]
    · simp [minStep, h, ← hA, ← hB]
    · intro y _ hy
      simp [minStep, h, ← hA, ← hB, hy.1, hy.2]
    · exact fun hne => absurd (mem_powerset.2 (hY _ subset_rfl _ (by simp))) hne
    · exact fun hne => absurd (mem_powerset.2 (hY _ subset_rfl _ (by simp))) hne

variable {w : List (List Elementary)} {o : List (List Bool)} {p q : ℕ} {e : Elementary}

/-- The weight of a local state of the piece of the row `j`. -/
def rowStep (u : Rˣ) (w : List (List Elementary)) (o : List (List Bool)) (c : ℕ → Bool) (j : ℕ)
    (y x : Finset ℕ) : R :=
  match turnPiece (layer w j) with
  | .id => if y = x then 1 else 0
  | .max => maxStep (turnAt (layer w j)) y x
  | .min => minStep (turnAt (layer w j)) y x
  | .crossPos | .crossNeg =>
    crossingStep u (turnAt (layer w j) + 1) (dir o j (turnAt (layer w j)))
      (dir o j (turnAt (layer w j) + 1)) (c j) y x

end BorderedKnot.StateSum
