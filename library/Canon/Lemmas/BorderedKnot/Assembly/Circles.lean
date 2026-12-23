/-
Strands of a one-component row diagram close up at the last row only.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Follow
import Canon.Lemmas.BorderedKnot.Regions.Outer

/-!
# No circle above the last row

A set of points of the lines that holds both ends of each strand in every row or neither is
invariant under following the strands.  So in a row diagram of one component such a set is empty
unless it meets the line above the last row.

## Main results

* `BorderedKnot.StateSum.RowShape.respectsRow`: the rows such a set has to respect.
* `BorderedKnot.StateSum.IsRowDiagram.not_of_respects`: it is empty.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced BorderedKnot.Regions

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The points `t ≥ 1` of the lines with `Z i t` hold both ends of each strand of the row `j`
or neither. -/
def RespectsRow (w : List (List Elementary)) (Z : ℕ → ℕ → Prop) (j : ℕ) : Prop :=
  ∀ side a, a < simpleEnds (layer w j) side →
    (Z (levelOf (j, side, a)) (a + 1) ↔
      Z (levelOf (exit w (j, side, a))) ((exit w (j, side, a)).2.2 + 1))

/-- The conditions of a row, beside its turn and at it. -/
theorem RowShape.respectsRow {j p q : ℕ} {e : Elementary} (h : RowShape w o j p e q)
    {Z : ℕ → ℕ → Prop} (hl : ∀ t, 1 ≤ t → t ≤ p → (Z j t ↔ Z (j + 1) t))
    (hr : ∀ i < q, Z j (p + e.ends true + i + 1) ↔ Z (j + 1) (p + e.ends false + i + 1))
    (ht : ∀ side a, a < e.ends side → (Z (levelOf (j, side, p + a)) (p + a + 1) ↔
      Z (levelOf (j, (e.through (side, a)).1, p + (e.through (side, a)).2))
        (p + (e.through (side, a)).2 + 1))) :
    RespectsRow w Z j := by
  intro side a ha
  have hb : a < p + e.ends side + q := by
    cases side
    · rwa [h.bottom_eq, h.bottom] at ha
    · rwa [h.top] at ha
  rcases lt_or_ge a p with hap | hap
  · cases side
    · rw [(h.exit_side.1 a hap).2]
      exact (hl (a + 1) (by omega) (by omega)).symm
    · rw [(h.exit_side.1 a hap).1]
      exact hl (a + 1) (by omega) (by omega)
  rcases le_or_gt (p + e.ends side) a with haq | haq
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + e.ends side + i := ⟨a - (p + e.ends side), by omega⟩
    cases side
    · rw [(h.exit_side.2 i (by omega)).2]
      exact (hr i (by omega)).symm
    · rw [(h.exit_side.2 i (by omega)).1]
      exact hr i (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, a = p + i := ⟨a - p, by omega⟩
    rw [h.exit_turn (by omega)]
    exact ht side i (by omega)

/-- Going to the neighbouring row keeps the point of an end inside the picture. -/
theorem levelOf_cross {g : ℕ × Bool × ℕ} (h : isOuter w g = false) :
    levelOf (Sliced.cross g) = levelOf g ∧ (Sliced.cross g).2.2 = g.2.2 := by
  obtain ⟨j, side, a⟩ := g
  cases side
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    simp only [isOuter, if_true, decide_eq_false_iff_not] at h
    simp [levelOf, Sliced.cross]
    omega

/-- Each point of a line is where a strand enters a piece. -/
theorem IsRowDiagram.exists_entering (hd : IsRowDiagram w o) {i t : ℕ} (ht : 1 ≤ t)
    (ht' : t ≤ lineCount w i) :
    ∃ g, IsEntering w o g ∧ levelOf g = i ∧ g.2.2 + 1 = t := by
  have hiL : i < w.length := lt_length_of_lt_simpleEnds (z := (i, true, t - 1))
    (show t - 1 < lineCount w i by omega)
  cases hdir : dir o i (t - 1)
  · exact ⟨(i, true, t - 1), ⟨show t - 1 < lineCount w i by omega,
      show (!dir o i (t - 1)) = true by simp [hdir]⟩, rfl, by dsimp only; omega⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := by
      rcases i with _ | k
      · rw [lineCount_zero hd] at ht'
        omega
      · exact ⟨k, rfl⟩
    obtain ⟨q, h⟩ := hd.shape (show i < w.length by omega)
    have hend : t - 1 < simpleEnds (layer w i) false := by
      rw [h.bottom_eq]
      change t - 1 < lineCount w (i + 1)
      omega
    exact ⟨(i, false, t - 1), ⟨hend, hdir⟩, rfl, by dsimp only; omega⟩

/-- **No strands close up above the last row of a diagram of one component.** -/
theorem IsRowDiagram.not_of_respects (hd : IsRowDiagram w o)
    (hone : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) {Z : ℕ → ℕ → Prop}
    (hZ : ∀ j < w.length, RespectsRow w Z j) (hlast : ¬ Z (w.length - 1) 1) {i t : ℕ}
    (ht : 1 ≤ t) (ht' : t ≤ lineCount w i) : ¬ Z i t := by
  let M : ℕ × Bool × ℕ → Prop := fun g => Z (levelOf g) (g.2.2 + 1)
  have hstep : ∀ g : Entering w o, M (stepPerm hd ∅ g).1 ↔ M g.1 := by
    intro g
    have hflip : flipEnd w o ∅ g.1 = g.1 := flipEnd_of_not _ (fun h => Finset.notMem_empty _ h.1)
    obtain ⟨h₁, h₂⟩ := levelOf_cross (g.2.1.exit.isOuter hd.sliced)
    rw [stepPerm_val, stepEnd, hflip]
    show Z (levelOf (Sliced.cross _)) ((Sliced.cross _).2.2 + 1) ↔ _
    rw [h₁, h₂]
    exact (hZ g.1.1 (lt_length_of_lt_simpleEnds g.2.1) g.1.2.1 g.1.2.2 g.2.1).symm
  have hall : ∀ g h : Entering w o, M g.1 → M h.1 := by
    intro g h hg
    obtain ⟨k, rfl⟩ := (hone g h).exists_nat_pow_eq
    induction k with
    | zero => exact hg
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hstep _).2 ih
  obtain ⟨g, hg, rfl, rfl⟩ := hd.exists_entering ht ht'
  obtain ⟨g₀, hg₀, hlev, hpos⟩ := hd.exists_entering (i := w.length - 1) (le_refl 1)
    (by rw [(last_row hd).2.2]; omega)
  intro hM
  have := hall ⟨g, hg⟩ ⟨g₀, hg₀⟩ hM
  simp only [M, hlev, hpos] at this
  exact hlast this

end BorderedKnot.StateSum
