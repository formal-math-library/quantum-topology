/-
The slab regions of a row diagram and the jumps of a function across the strands.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Reach

/-!
# Slab regions

The piece of a row cuts its slab into regions, which are numbered from the left, the region
between the strands of a turn, or below a crossing, being inserted beside the one it belongs to.
`topNode` and `botNode` give the region under an interval of the upper line and over one of the
lower line.  For a function on the regions that agrees across the intervals of every line, the
jumps across the strands leave every piece as they enter it.

## Main results

* `BorderedKnot.Regions.jump_exit`: a strand of a turn or a vertical strand keeps its jump.
* `BorderedKnot.Regions.jump_crossing`: the jumps at a crossing add up to zero.
-/

namespace BorderedKnot.Regions

open Diagram Diagram.Sliced StateSum

variable {R : Type*} [CommRing R] {w : List (List Elementary)} {o : List (List Bool)}

/-- The region between the strands of a turn at `p` and the regions beside it, seen from the line
with the two strands. -/
def turnNode (p a : ℕ) : ℕ := if a ≤ p + 1 then a else if a = p + 2 then p else a - 1

/-- The regions seen from the line without the two strands of a turn at `p`. -/
def plainNode (p a : ℕ) : ℕ := if a ≤ p then a else a + 1

/-- The region of a slab under the interval `a` of the line above it. -/
def topNode : Elementary → ℕ → ℕ → ℕ
  | .id, _, a => a
  | .max, p, a => plainNode p a
  | .min, p, a => turnNode p a
  | .crossPos, p, a => if a ≤ p + 1 then a else a + 1
  | .crossNeg, p, a => if a ≤ p + 1 then a else a + 1

/-- The region of a slab over the interval `a` of the line below it. -/
def botNode : Elementary → ℕ → ℕ → ℕ
  | .id, _, a => a
  | .max, p, a => turnNode p a
  | .min, p, a => plainNode p a
  | .crossPos, p, a => if a ≤ p then a else a + 1
  | .crossNeg, p, a => if a ≤ p then a else a + 1

/-- The number of regions of a slab with `p` strands left and `q` right of its piece. -/
def nodeCount : Elementary → ℕ → ℕ → ℕ
  | .id, p, q => p + q + 2
  | .crossPos, p, q => p + q + 4
  | .crossNeg, p, q => p + q + 4
  | _, p, q => p + q + 2

/-- The regions of the intervals are regions of the slab. -/
theorem node_lt {e : Elementary} (he : e ≠ Elementary.id) (p q a : ℕ) :
    (a ≤ p + e.ends true + q → topNode e p a < nodeCount e p q) ∧
      (a ≤ p + e.ends false + q → botNode e p a < nodeCount e p q) := by
  cases e <;> simp [topNode, botNode, nodeCount, turnNode, plainNode, Elementary.ends] at he ⊢ <;>
    constructor <;> intro <;> split_ifs <;> omega

/-- Right of the piece the regions at the two lines are the same. -/
theorem node_right {e : Elementary} (hne : e ≠ Elementary.id) (p n : ℕ) :
    topNode e p (p + e.ends true + n) = botNode e p (p + e.ends false + n) := by
  cases e <;> simp [topNode, botNode, turnNode, plainNode, Elementary.ends] at hne ⊢ <;>
    first
    | ((repeat' split) <;> omega)
    | simp [show ¬p + 2 + n ≤ p + 1 by omega, show ¬p + 2 + n ≤ p by omega]

/-- Every region of a slab lies at one of the two lines. -/
theorem exists_node_eq {e : Elementary} (he : e ≠ Elementary.id) {p q n : ℕ}
    (hn : n < nodeCount e p q) :
    (∃ a ≤ p + e.ends true + q, topNode e p a = n) ∨
      ∃ a ≤ p + e.ends false + q, botNode e p a = n := by
  cases e <;> simp [topNode, botNode, nodeCount, turnNode, plainNode, Elementary.ends] at he hn ⊢
  · rcases lt_trichotomy n (p + 2) with h | rfl | h
    · exact Or.inl ⟨n, by omega, by split_ifs <;> omega⟩
    · exact Or.inr ⟨p + 1, by omega, by split_ifs <;> omega⟩
    · exact Or.inl ⟨n - 1, by omega, by split_ifs <;> omega⟩
  · rcases lt_trichotomy n (p + 2) with h | rfl | h
    · exact Or.inl ⟨n, by omega, by split_ifs <;> omega⟩
    · exact Or.inr ⟨p + 1, by omega, by split_ifs <;> omega⟩
    · exact Or.inl ⟨n - 1, by omega, by split_ifs <;> omega⟩
  · rcases lt_trichotomy n (p + 1) with h | rfl | h
    · exact Or.inl ⟨n, by omega, by split_ifs <;> omega⟩
    · exact Or.inr ⟨p + 1, by omega, by split_ifs <;> omega⟩
    · exact Or.inl ⟨n - 1, by omega, by split_ifs <;> omega⟩
  · rcases lt_trichotomy n (p + 1) with h | rfl | h
    · exact Or.inr ⟨n, by omega, by split_ifs <;> omega⟩
    · exact Or.inl ⟨p + 1, by omega, by split_ifs <;> omega⟩
    · exact Or.inr ⟨n - 1, by omega, by split_ifs <;> omega⟩

/-- The region of the slab of the row `g.1` beside the end `g`, on the right of a strand that
enters there (on the right of the picture for an end above). -/
def jump (w : List (List Elementary)) (f : ℕ → ℕ → R) (g : ℕ × Bool × ℕ) : R :=
  if g.2.1 then
    f g.1 (topNode (turnPiece (layer w g.1)) (turnAt (layer w g.1)) (g.2.2 + 1)) -
      f g.1 (topNode (turnPiece (layer w g.1)) (turnAt (layer w g.1)) g.2.2)
  else
    f g.1 (botNode (turnPiece (layer w g.1)) (turnAt (layer w g.1)) g.2.2) -
      f g.1 (botNode (turnPiece (layer w g.1)) (turnAt (layer w g.1)) (g.2.2 + 1))

/-- **A strand without crossing keeps its jump.** -/
theorem jump_exit (hd : IsRowDiagram w o) (f : ℕ → ℕ → R) {g : ℕ × Bool × ℕ} (hg : IsEnd w g)
    (hc : isCrossEnd w g = false) : jump w f (exit w g) = -jump w f g := by
  obtain ⟨j, side, a⟩ := g
  obtain ⟨q, h⟩ := hd.shape (lt_length_of_lt_simpleEnds hg)
  set p := turnAt (layer w j)
  set e := turnPiece (layer w j)
  have ha : a < p + e.ends side + q := by
    have h₀ : a < simpleEnds (layer w j) side := hg
    cases side
    · rwa [h.bottom_eq, h.bottom] at h₀
    · rwa [h.top] at h₀
  have hcross : p ≤ a → a < p + e.ends side → e.isCross = false := fun h₁ h₂ => by
    have h₀ := isCrossEnd_of_piece h.row side (loc := a - p) (by omega)
    rwa [StateSum.simpleEnds_replicate, Nat.add_sub_cancel' h₁, hc, eq_comm] at h₀
  have hne := h.ne_id
  have hjump : ∀ side a, jump w f (j, side, a) = if side then
      f j (topNode e p (a + 1)) - f j (topNode e p a)
      else f j (botNode e p a) - f j (botNode e p (a + 1)) := fun _ _ => rfl
  have hleft : ∀ n, n ≤ p → topNode e p n = botNode e p n := fun n hn => by
    clear_value e
    cases e <;> simp [topNode, botNode, turnNode, plainNode] at hne ⊢ <;>
      split_ifs <;> omega
  have hright := node_right hne p
  rcases lt_or_ge a p with hap | hap
  · have := (h.exit_side).1 a hap
    cases side <;>
      simp [this, hjump, hleft a hap.le, hleft (a + 1) hap]
  rcases lt_or_ge a (p + e.ends side) with hmid | hmid
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + i := ⟨a - p, by omega⟩
    have he := hcross hap hmid
    have hi : i < e.ends side := by omega
    rw [h.exit_turn hi]
    simp only [hjump]
    clear_value e
    cases e <;> cases side <;> simp [Elementary.ends, Elementary.isCross] at hi hne he <;>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [Elementary.through, topNode, botNode, turnNode]
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + e.ends side + i := ⟨a - (p + e.ends side), by omega⟩
    have := (h.exit_side).2 i (by omega)
    cases side <;> simp [this, hjump, Nat.add_assoc (p + _), hright]

/-- **The jumps at a crossing add up to zero.** -/
theorem jump_crossing (f : ℕ → ℕ → R) {j : ℕ}
    (hc : (turnPiece (layer w j)).isCross = true) :
    jump w f (j, false, turnAt (layer w j)) + jump w f (j, false, turnAt (layer w j) + 1) +
      jump w f (j, true, turnAt (layer w j)) + jump w f (j, true, turnAt (layer w j) + 1) = 0 := by
  simp only [jump, if_true, Bool.false_eq_true, if_false]
  generalize turnAt (layer w j) = p
  revert hc
  cases turnPiece (layer w j) <;> simp [Elementary.isCross, topNode, botNode]

end BorderedKnot.Regions
