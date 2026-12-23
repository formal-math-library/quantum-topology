/-
The skein relation and the mirror image of the value of a row diagram.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Climb

/-!
# The skein relation of the state sum of a row diagram

The weights of the rows are linear, so the local skein relation at one crossing passes to the
value of the diagram.  A ring map that exchanges `u` and `u⁻¹` carries the value to that of the
diagram with every crossing changed.

## Main results

* `BorderedKnot.StateSum.value_skein`: the skein relation.
* `BorderedKnot.StateSum.map_value`: the mirror image.
-/

namespace BorderedKnot.StateSum

open Finset Diagram Diagram.Sliced

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}
variable {S : Finset ℕ} {c : ℕ → Bool}

/-- The weights below a piece are linear in those above it. -/
theorem pieceOp_sub (u : Rˣ) (p : ℕ) (a b : Bool) (e : Elementary) (sm cp : Bool)
    {G G₁ G₂ : Finset ℕ → R} {z : R} (h : ∀ x, G x - G₁ x = z * G₂ x) (x : Finset ℕ) :
    pieceOp u p a b e sm cp G x - pieceOp u p a b e sm cp G₁ x =
      z * pieceOp u p a b e sm cp G₂ x := by
  have hmax : ∀ {G G₁ G₂ : Finset ℕ → R}, (∀ x, G x - G₁ x = z * G₂ x) →
      ∀ x, maxOp p G x - maxOp p G₁ x = z * maxOp p G₂ x := by
    intro G G₁ G₂ h x
    unfold maxOp
    split_ifs
    · exact h _
    · simp
  have hmin : ∀ x, minOp p G x - minOp p G₁ x = z * minOp p G₂ x := by
    intro x
    unfold minOp
    split_ifs
    · exact h _
    · linear_combination h (insert p (x.image (skip p))) + h (insert (p + 2) (x.image (skip p)))
  have hcross : (if sm then smoothOp p (a == b) G else crossingOp u (p + 1) a b cp G) x -
      (if sm then smoothOp p (a == b) G₁ else crossingOp u (p + 1) a b cp G₁) x =
        z * (if sm then smoothOp p (a == b) G₂ else crossingOp u (p + 1) a b cp G₂) x := by
    split_ifs
    · unfold smoothOp
      split_ifs
      exacts [h x, hmax hmin x]
    · simp only [crossingOp]
      set y := x.erase (p + 1)
      have h₁ := h x
      have h₂ := h (insert (p + 1 - 1) y)
      have h₃ := h (insert (p + 1 + 1) y)
      split_ifs <;>
        first
        | linear_combination (wS u a b cp : R) * h₁
        | linear_combination (wN u a b cp : R) * h₁
        | linear_combination (wN u a b cp : R) * h₁ + (wE u a b cp : R) * h₃
        | linear_combination (wN u a b cp : R) * h₁ + (wW u a b cp : R) * h₂
        | linear_combination (wN u a b cp : R) * h₁ + (wW u a b cp : R) * h₂ +
            (wE u a b cp : R) * h₃
  cases e
  exacts [h x, hcross, hcross, hmax h x, hmin x]

/-- Diagrams that agree on the first rows have the same weights there. -/
theorem weights_congr (u : Rˣ) {S' : Finset ℕ} {c' : ℕ → Bool} (j : ℕ)
    (hS : ∀ i < j, (i ∈ S' ↔ i ∈ S)) (hc : ∀ i < j, i ∉ S → c' i = c i) :
    weights u w o S' c' j = weights u w o S c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [weights, weights, ih (fun i hi => hS i (by omega)) (fun i hi => hc i (by omega)),
      show decide (j ∈ S') = decide (j ∈ S) by simp [hS j (by omega)]]
    by_cases hj : j ∈ S
    · cases turnPiece (layer w j) <;> simp [pieceOp, hj]
    · rw [hc j (by omega) hj]

/-- **The skein relation of the value.** -/
theorem value_skein (u : Rˣ) {j : ℕ} (hj : j + 1 < w.length)
    (hcr : (turnPiece (layer w j)).isCross = true) (hS : j ∉ S) {z : R}
    (hz : z = (if (dir o j (turnAt (layer w j)) == dir o j (turnAt (layer w j) + 1)) == c j
      then 1 else -1) * ((u : R) - ((u⁻¹ : Rˣ) : R))) :
    value u w o S c - value u w o S (Function.update c j (!c j)) =
      z * value u w o (insert j S) c := by
  have hmain : ∀ k, j < k → ∀ x, weights u w o S c k x -
      weights u w o S (Function.update c j (!c j)) k x = z * weights u w o (insert j S) c k x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro x
      rw [weights, weights, weights,
        weights_congr (c := c) (c' := Function.update c j (!c j)) (S := S) u j (fun _ _ => Iff.rfl)
          (fun i hi _ => Function.update_of_ne (show i ≠ j by omega) _ _),
        weights_congr (c := c) (c' := c) (S := S) (S' := insert j S) u j
          (fun i hi => by simp [show i ≠ j by omega]) (fun _ _ _ => rfl),
        Function.update_self, hz]
      have hskein := crossingOp_sub_crossingOp u (turnAt (layer w j)) (dir o j (turnAt (layer w j)))
        (dir o j (turnAt (layer w j) + 1)) (c j) (weights u w o S c j) x
      revert hcr hskein
      cases turnPiece (layer w j) <;> simp [Elementary.isCross, pieceOp, hS]
    | succ k hk ih =>
      intro x
      rw [weights, weights, weights, Function.update_of_ne (show k ≠ j by omega),
        show decide (k ∈ insert j S) = decide (k ∈ S) by simp [show k ≠ j by omega]]
      exact pieceOp_sub u _ _ _ _ _ _ ih x
  exact hmain (w.length - 1) (by omega) {1}

/-- **The mirror image of the value.** -/
theorem map_value {R' : Type*} [CommRing R'] (φ : R →+* R') (u : Rˣ) {u' : R'ˣ}
    (hu : φ (u : R) = ((u'⁻¹ : R'ˣ) : R')) :
    φ (value u w o S c) = value u' w o S fun i => !c i := by
  have key : ∀ j x, φ (weights u w o S c j x) = weights u' w o S (fun i => !c i) j x := by
    intro j
    induction j with
    | zero => intro x; simp [weights, apply_ite φ]
    | succ j ih =>
      intro x
      have ih' : φ ∘ weights u w o S c j = weights u' w o S (fun i => !c i) j := funext ih
      rw [weights, weights]
      cases turnPiece (layer w j) <;> simp only [pieceOp]
      · exact ih x
      iterate 2
        split_ifs
        · unfold smoothOp
          split_ifs
          · exact ih x
          · rw [map_maxOp, ← ih']
            congr 1
            funext y
            exact map_minOp φ _ _ y
        · rw [map_crossingOp φ u hu, ih']
      · rw [map_maxOp, ih']
      · rw [map_minOp, ih']
  exact key _ _

end BorderedKnot.StateSum
