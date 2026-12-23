/-
The number of gates near a bond.
-/
import Canon.Lemmas.FerromagneticPoint.RoomRing

/-!
# The number of gates near a bond

In a ring of rooms there are many gates, but only few of them are near a given bond: their number
grows like the area of a disc.

## Main definitions

* `AdditionalLemmas.RandomBond.gateBall`: the bonds near a gate.
* `AdditionalLemmas.RandomBond.gateScale`: the scale of the distance between a bond and a gate.

## Main result

* `AdditionalLemmas.RandomBond.IsRoomRing.card_gateScale_eq_le`: the number of gates near a bond.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The bonds of the plane near the gap above the face `g`, to its right. -/
def leftBall (g : ℤ × ℤ) (s : ℕ) : Set (ℤ × ℤ × Fin 2) :=
  {e | (g.1 ≤ e.1 ∧ e.1 ≤ g.1 + s) ∧ g.2 + 1 - s ≤ e.2.1 ∧ e.2.1 ≤ g.2 + s}

/-- The bonds of the plane near the gap to the right of the face `g`, below it. -/
def topBall (g : ℤ × ℤ) (s : ℕ) : Set (ℤ × ℤ × Fin 2) :=
  {e | (g.1 + 1 - s ≤ e.1 ∧ e.1 ≤ g.1 + s) ∧ g.2 - s ≤ e.2.1 ∧ e.2.1 ≤ g.2}

variable {V E X : Type*} {ends : E → V × V} {K₀ : Set V} {u : E → ZMod 2} {φ : Fin 4 → ℤ × ℤ → V}
  {χ : Fin 4 → ℤ × ℤ × Fin 2 → E} {left top : X → ℤ × ℤ} {K k m N : ℕ}

/-- The bonds at a distance of at most `s` from the gate `x`, which is the left gate of the room `i`
and the upper gate of the room before. -/
def gateBall (χ : Fin 4 → ℤ × ℤ × Fin 2 → E) (left top : X → ℤ × ℤ) (i : Fin 4) (x : X) (s : ℕ) :
    Set E :=
  χ i '' leftBall (left x) s ∪ χ (i - 1) '' topBall (top x) s

/-- The scale of the distance between the bond `e` and the gate `x`. -/
noncomputable def gateScale (χ : Fin 4 → ℤ × ℤ × Fin 2 → E) (left top : X → ℤ × ℤ) (K k : ℕ)
    (i : Fin 4) (x : X) (e : E) : ℕ :=
  #{l ∈ range k | e ∉ gateBall χ left top i x (K ^ (l + 1))}

/-- Larger balls. -/
theorem gateBall_mono (i : Fin 4) (x : X) : Monotone (gateBall χ left top i x) := fun s t hst =>
  Set.union_subset_union
    (Set.image_mono fun e he => by simp only [leftBall, Set.mem_ofPred_eq] at *; omega)
    (Set.image_mono fun e he => by simp only [topBall, Set.mem_ofPred_eq] at *; omega)

/-- A bond at a small scale is near the gate. -/
theorem mem_gateBall_of_gateScale_lt (hK : 0 < K) {i : Fin 4} {x : X} {e : E} {j : ℕ}
    (hj : j < k) (h : gateScale χ left top K k i x e ≤ j) :
    e ∈ gateBall χ left top i x (K ^ (j + 1)) := by
  by_contra he
  refine (Nat.lt_succ_self j).not_ge ((card_range (j + 1)).symm.trans_le ?_ |>.trans h)
  refine card_le_card fun l hl => mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hl; omega),
    fun hl' => he (gateBall_mono i x (Nat.pow_le_pow_right hK ?_) hl')⟩
  have := mem_range.1 hl
  omega

/-- **The number of gates near a bond.** -/
theorem IsRoomRing.card_gateScale_eq_le [Fintype X]
    (h : IsRoomRing ends K₀ u φ χ left top (K ^ k) m N) (hK : 2 ≤ K) (hm : m ≤ 16 * K ^ k)
    (i : Fin 4) (e : E) {j : ℕ} (hj : j ≤ k) :
    (#{x | gateScale χ left top K k i x e = j} : ℝ) ≤ 24 * K ^ 2 * ((K : ℝ) ^ 2) ^ j := by
  have hK' : ∀ l : ℕ, 1 ≤ K ^ l := fun l => Nat.one_le_pow _ _ (by omega)
  -- gates in a box
  have key : ∀ (f : X → ℤ × ℤ) (S : Finset X) (a b c d : ℤ), f.Injective →
      (∀ x ∈ S, (a ≤ (f x).1 ∧ (f x).1 < b) ∧ c ≤ (f x).2 ∧ (f x).2 < d) →
        S.card ≤ (b - a).toNat * (d - c).toNat := fun f S a b c d hf hS => by
    rw [← Int.card_Ico, ← Int.card_Ico, ← card_product]
    refine card_le_card_of_injOn f (fun x hx => ?_) hf.injOn
    have := hS x hx
    simpa using this
  rcases hj.lt_or_eq with hj | rfl
  · have hs := hK' (j + 1)
    have hsM : K ^ (j + 1) ≤ K ^ k := Nat.pow_le_pow_right (by omega) hj
    have hsK : ((K : ℝ) ^ 2) ^ j * K ^ 2 = (K ^ (j + 1) : ℕ) ^ 2 := by
      push_cast
      ring
    have h₀ : ∀ x ∈ ({x | gateScale χ left top K k i x e = j} : Finset X),
        e ∈ χ i '' leftBall (left x) (K ^ (j + 1)) ∨
          e ∈ χ (i - 1) '' topBall (top x) (K ^ (j + 1)) := fun x hx =>
      mem_gateBall_of_gateScale_lt (by omega) hj (mem_filter.1 hx).2.le
    generalize K ^ (j + 1) = s at *
    generalize K ^ k = M at *
    -- the gates that are near the bond in the room after them
    have h₁ : #{x | e ∈ χ i '' leftBall (left x) s} ≤ (s + 1) * (2 * s) := by
      rcases ({x | e ∈ χ i '' leftBall (left x) s} : Finset X).eq_empty_or_nonempty with
        h₂ | ⟨x, hx⟩
      · rw [h₂, card_empty]
        exact Nat.zero_le _
      · obtain ⟨e', he', rfl⟩ := (mem_filter.1 hx).2
        refine (key left _ (e'.1 - s) (e'.1 + 1) (e'.2.1 - s) (e'.2.1 + s) h.left_injective
          fun y hy => ?_).trans_eq (by congr 1 <;> omega)
        obtain ⟨e'', he'', h₃⟩ := (mem_filter.1 hy).2
        have h₄ := h.le_sub x x
        have h₅ := h.le_sub y y
        have h₆ := h.le_left x
        have h₇ := h.le_left y
        have h₈ := h.le_top x
        have h₉ := h.le_top y
        simp only [leftBall, Set.mem_ofPred_eq] at he' he''
        obtain rfl := h.injOn' i (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) h₃
        omega
    -- the gates that are near the bond in the room before them
    have h₂ : #{x | e ∈ χ (i - 1) '' topBall (top x) s} ≤ (2 * s) * (s + 1) := by
      rcases ({x | e ∈ χ (i - 1) '' topBall (top x) s} : Finset X).eq_empty_or_nonempty with
        h₂ | ⟨x, hx⟩
      · rw [h₂, card_empty]
        exact Nat.zero_le _
      · obtain ⟨e', he', rfl⟩ := (mem_filter.1 hx).2
        refine (key top _ (e'.1 - s) (e'.1 + s) e'.2.1 (e'.2.1 + s + 1) h.top_injective
          fun y hy => ?_).trans_eq (by congr 1 <;> omega)
        obtain ⟨e'', he'', h₃⟩ := (mem_filter.1 hy).2
        have h₄ := h.le_sub x x
        have h₅ := h.le_sub y y
        have h₆ := h.le_left x
        have h₇ := h.le_left y
        have h₈ := h.le_top x
        have h₉ := h.le_top y
        simp only [topBall, Set.mem_ofPred_eq] at he' he''
        obtain rfl := h.injOn' (i - 1) (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) h₃
        omega
    have h₃ : #{x | gateScale χ left top K k i x e = j} ≤ 8 * s ^ 2 := by
      refine (card_le_card fun x hx => ?_).trans ((card_union_le _ _).trans
        ((add_le_add h₁ h₂).trans (by nlinarith)))
      simpa using h₀ x hx
    calc (#{x | gateScale χ left top K k i x e = j} : ℝ) ≤ 8 * (s : ℝ) ^ 2 := by exact_mod_cast h₃
      _ ≤ 24 * (s : ℝ) ^ 2 := by nlinarith
      _ = _ := by rw [← hsK]; ring
  · -- all gates
    have hM := hK' j
    have h₁ : ((K : ℝ) ^ 2) ^ j = (K ^ j : ℕ) ^ 2 := by
      push_cast
      ring
    have h₂ : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hK 2
    rw [h₁]
    generalize K ^ j = M at *
    have h₃ : #{x | gateScale χ left top K j i x e = j} ≤ 3 * M * (10 * M) := by
      refine (key left _ (-M) (2 * M) (-13 * M) (-3 * M) h.left_injective fun x _ => ?_).trans_eq
        (by congr 1 <;> omega)
      have h₄ := h.le_sub x x
      have h₅ := h.le_left x
      have h₆ := h.le_top x
      omega
    calc (#{x | gateScale χ left top K j i x e = j} : ℝ) ≤ 3 * M * (10 * M) := by exact_mod_cast h₃
      _ ≤ _ := by nlinarith [sq_nonneg (M : ℝ)]

end AdditionalLemmas.RandomBond
