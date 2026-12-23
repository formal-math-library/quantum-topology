/-
The value of a climbed diagram: a power of `u` for one component, zero for several.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Climb

/-!
# The value of a climbed diagram

If no component closes above the last row of a climbed diagram, the value is a power of `u`.  If
the component that the time passes last closes in a row above it, the state weights vanish below
that row, and so does the value.

## Main results

* `BorderedKnot.StateSum.exists_value_eq_zpow`: the value of a climbed single component.
* `BorderedKnot.StateSum.value_eq_zero`: the value when the component passed last closes early.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}
variable {S : Finset ℕ} {c : ℕ → Bool} {j p q : ℕ} {e : Elementary}

/-- Vanishing weights stay so below a maximum. -/
theorem maxOp_eq_zero {m : ℕ} {G : Finset ℕ → R} (hp : p ≤ m)
    (hG : ∀ x ⊆ range (m + 1), G x = 0) {x : Finset ℕ} (hx : x ⊆ range (m + 2 + 1)) :
    maxOp p G x = 0 := by
  rw [maxOp]
  split_ifs
  · refine hG _ fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have := mem_range.1 (hx (mem_erase.1 hi).2)
    have := (mem_erase.1 hi).1
    rw [mem_range, drop]
    split_ifs <;> omega
  · rfl

/-- Vanishing weights stay so below a minimum. -/
theorem minOp_eq_zero {m : ℕ} {G : Finset ℕ → R} (hp : p ≤ m)
    (hG : ∀ x ⊆ range (m + 2 + 1), G x = 0) {x : Finset ℕ} (hx : x ⊆ range (m + 1)) :
    minOp p G x = 0 := by
  have hY : ∀ y ⊆ x, y.image (skip p) ⊆ range (m + 2 + 1) := fun y hy z hz => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have := mem_range.1 (hx (hy hi))
    rw [mem_range, skip]
    split_ifs <;> omega
  have h₀ : p ∈ range (m + 2 + 1) := mem_range.2 (by omega)
  have h₂ : p + 2 ∈ range (m + 2 + 1) := mem_range.2 (by omega)
  rw [minOp]
  split_ifs
  · exact hG _ (insert_subset h₀ (insert_subset h₂ (hY _ (erase_subset _ _))))
  · rw [hG _ (insert_subset h₀ (hY _ subset_rfl)), hG _ (insert_subset h₂ (hY _ subset_rfl)),
      add_zero]

/-- Vanishing weights stay so below a row. -/
theorem RowShape.pieceOp_eq_zero (h : RowShape w o j p e q) (u : Rˣ) (a b sm cp : Bool)
    {G : Finset ℕ → R}
    (hG : ∀ x ⊆ range (simpleEnds (layer w j) true + 1), G x = 0) {x : Finset ℕ}
    (hx : x ⊆ range (simpleEnds (layer w (j + 1)) true + 1)) :
    pieceOp u p a b e sm cp G x = 0 := by
  rw [h.top] at hG
  rw [h.bottom] at hx
  have hcross : e.isCross = true → (∀ x ⊆ range (p + q + 2 + 1),
      (if sm then smoothOp p (a == b) G else crossingOp u (p + 1) a b cp G) x = 0) := by
    intro hc x hx
    obtain ⟨het, -⟩ : e.ends true = 2 ∧ e.ends false = 2 := by
      cases e <;> simp_all [Elementary.isCross, Elementary.ends]
    rw [het, show p + 2 + q = p + q + 2 by omega] at hG
    split_ifs
    · unfold smoothOp
      split_ifs
      · exact hG x hx
      · exact maxOp_eq_zero (by omega) (fun y hy => minOp_eq_zero (by omega) hG hy) hx
    · unfold crossingOp
      have hins : ∀ i, i ≤ p + 2 → insert i (x.erase (p + 1)) ⊆ range (p + q + 2 + 1) :=
        fun i hi => insert_subset (mem_range.2 (by omega)) ((erase_subset _ _).trans hx)
      split_ifs <;>
        simp [hG x hx, hG _ (hins p (by omega)), hG _ (hins (p + 1 + 1) (by omega))]
  cases e with
  | id => exact absurd rfl h.ne_id
  | crossPos => exact hcross rfl x (by simpa [Elementary.ends, add_right_comm] using hx)
  | crossNeg => exact hcross rfl x (by simpa [Elementary.ends, add_right_comm] using hx)
  | max =>
    exact maxOp_eq_zero (m := p + q) (by omega) (by simpa [Elementary.ends] using hG)
      (by simpa [Elementary.ends, add_right_comm] using hx)
  | min =>
    exact minOp_eq_zero (m := p + q) (by omega)
      (by simpa [Elementary.ends, add_right_comm] using hG)
      (by simpa [Elementary.ends] using hx)

/-- A component of the smoothed diagram closes in the row `j`, between two upper strands. -/
def Closes (w : List (List Elementary)) (o : List (List Bool)) (S : Finset ℕ) (j : ℕ) : Prop :=
  turnPiece (layer w j) = Elementary.min ∨ (turnPiece (layer w j)).isCross = true ∧ j ∈ S ∧
    dir o j (turnAt (layer w j)) ≠ dir o j (turnAt (layer w j) + 1)

/-- The upward strand above a turn. -/
def turnUp (w : List (List Elementary)) (o : List (List Bool)) (j : ℕ) : ℕ :=
  if dir o j (turnAt (layer w j)) then turnAt (layer w j) else turnAt (layer w j) + 1

/-- The last row is one minimum. -/
theorem RowShape.of_last (h : RowShape w o j p e q) (hj : j + 1 = w.length) :
    p = 0 ∧ q = 0 ∧ e = Elementary.min := by
  have h₀ := h.bottom
  rw [show simpleEnds (layer w (j + 1)) true = 0 by
    simp [layer, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show w.length ≤ j + 1 by omega), simpleEnds]] at h₀
  have hne := h.ne_id
  cases e <;> simp [Elementary.ends] at h₀ hne ⊢ <;> omega

/-- **The value of a climbed diagram in which no component closes above the last row.** -/
theorem exists_value_eq_zpow (hw : IsSliced w 0 0)
    (hrow : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) (ho : IsOrientation w o)
    (hne : w ≠ []) (u : Rˣ) {T : ℕ × Bool × ℕ → ℕ}
    (hT : ∀ g, IsEntering w o g → g.1 < w.length - 1 → T g < T (stepEnd w o S g))
    (hclimb : ∀ i < w.length - 1, (turnPiece (layer w i)).isCross = true → i ∉ S →
      if c i then T (inLeft o i (turnAt (layer w i))) < T (inRight o i (turnAt (layer w i)))
      else T (inRight o i (turnAt (layer w i))) < T (inLeft o i (turnAt (layer w i)))) :
    ∃ k : ℤ, value u w o S c = ((u ^ k : Rˣ) : R) := by
  have hlen : 0 < w.length := List.length_pos_iff.2 hne
  obtain ⟨q, hshape⟩ := RowShape.exists hw hrow ho (show w.length - 1 < w.length by omega)
  obtain ⟨hp, hq, he⟩ := hshape.of_last (by omega)
  refine (climbed_weights hw hrow ho u (K := w.length - 1) (by omega) hT hclimb le_rfl).final ?_ ?_
  · show simpleEnds (layer w (w.length - 1)) true = 2
    rw [hshape.top, hp, hq, he]
    rfl
  · have := hshape.min_turn he
    rwa [hp] at this

/-- **The value when the component that is passed last closes above the last row.** -/
theorem value_eq_zero (hw : IsSliced w 0 0)
    (hrow : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) (ho : IsOrientation w o) (u : Rˣ)
    {T : ℕ × Bool × ℕ → ℕ} {K : ℕ} (hK : K + 1 < w.length)
    (hT : ∀ g, IsEntering w o g → g.1 < K → T g < T (stepEnd w o S g))
    (hclimb : ∀ i < K, (turnPiece (layer w i)).isCross = true → i ∉ S →
      if c i then T (inLeft o i (turnAt (layer w i))) < T (inRight o i (turnAt (layer w i)))
      else T (inRight o i (turnAt (layer w i))) < T (inLeft o i (turnAt (layer w i))))
    (hcl : Closes w o S K)
    (hlast : ∀ r < simpleEnds (layer w K) true, r ≠ turnAt (layer w K) →
      r ≠ turnAt (layer w K) + 1 → dir o K r = false →
      T (entry o K r) < T (entry o K (turnUp w o K))) :
    value u w o S c = 0 := by
  have hclimbed := climbed_weights hw hrow ho u (K := K) (S := S) (c := c) (by omega) hT hclimb
    le_rfl
  obtain ⟨q, hshape⟩ := RowShape.exists hw hrow ho (show K < w.length by omega)
  set p := turnAt (layer w K) with hp
  set e := turnPiece (layer w K) with he
  set M : Line := ⟨p + q, fun r => dir o K (skip p r), fun _ => 0⟩
  have htop := hshape.top
  have hends : ∀ e : Elementary, e.isCross = true → e.ends true = 2 ∧ e.ends false = 2 ∧
      ∀ (a b cp : Bool) (G : Finset ℕ → R), (a == b) = false →
        pieceOp u p a b e true cp G = maxOp p (minOp p G) := by
    intro e h
    cases e <;> simp [Elementary.isCross, Elementary.ends, pieceOp, smoothOp] at h ⊢
  have het : e.ends true = 2 := by
    rcases hcl with h | ⟨h, -⟩
    · rw [he, h]; rfl
    · exact (hends e h).1
  have hnot : dir o K (p + 1) = !dir o K p := by
    rcases hcl with h | ⟨-, -, h⟩
    · exact hshape.min_turn h
    · rw [← hp] at h
      cases h₁ : dir o K p <;> cases h₂ : dir o K (p + 1) <;> simp_all
  have hcap : CapRel M (lineAt w o T K) p := by
    refine ⟨Nat.le_add_right p q, ?_, hnot, fun r _ => rfl⟩
    show simpleEnds (layer w K) true = p + q + 2
    omega
  have hmin : ∀ x ⊆ range (p + q + 1), minOp p (weights u w o S c K) x = 0 := by
    intro x hx
    refine hclimbed.min_eq_zero hcap (fun r hr hdown => ?_) hx
    have hr : r < p + q := hr
    exact hlast _ (by unfold skip; split_ifs <;> omega) (by unfold skip; split_ifs <;> omega)
      (by unfold skip; split_ifs <;> omega) hdown
  have hzero : ∀ j, K < j → j < w.length →
      ∀ x ⊆ range (simpleEnds (layer w j) true + 1), weights u w o S c j x = 0 := by
    intro j hKj
    induction j, hKj using Nat.le_induction with
    | base =>
      intro _ x hx
      have hbot := hshape.bottom
      rw [hbot] at hx
      rcases hcl with h | ⟨h, hS, hab⟩
      · rw [weights, ← hp, h]
        exact hmin x (by simpa [he, h, Elementary.ends] using hx)
      · rw [← he] at h
        obtain ⟨-, hef, hop⟩ := hends e h
        rw [weights, ← hp, ← he, decide_eq_true hS, hop _ _ _ _ (by simpa using hab)]
        exact maxOp_eq_zero (by omega) hmin
          (by rwa [show p + q + 2 + 1 = p + e.ends false + q + 1 by omega])
    | succ j _ ih =>
      intro hj x hx
      obtain ⟨q', hs⟩ := RowShape.exists hw hrow ho (show j < w.length by omega)
      exact hs.pieceOp_eq_zero u _ _ _ _ (ih (by omega)) hx
  obtain ⟨q', hs⟩ := RowShape.exists hw hrow ho (show w.length - 1 < w.length by omega)
  obtain ⟨hp', hq', he'⟩ := hs.of_last (by omega)
  refine hzero _ (by omega) (by omega) _ (singleton_subset_iff.2 (mem_range.2 ?_))
  rw [hs.top, hp', hq', he']
  simp [Elementary.ends]

end BorderedKnot.StateSum
