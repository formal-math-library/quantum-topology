/-
The bracket of a virtual link diagram is determined by its rule at the classical crossings.
-/
import Canon.Lemmas.FurtherTheory.VirtualBracket

/-!
# The bracket of a virtual link diagram from the skein relation

Sawollek recalls the bracket of a virtual diagram by its skein relation: the two smoothings of a
classical crossing are taken until only virtual crossings are left, and then the curves count as
disjoint circles.  This file proves that these rules have one solution on the diagrams with a curve,
the state sum `Virtual.LinkDiagram.bracket`.

* `Checks.BracketRules.bracket_unique`: the two rules determine the bracket.
-/

open Diagram LaurentPolynomial Virtual FurtherTheory.VirtualBracket

namespace Checks.BracketRules

/-- The rules that define the bracket: at a classical crossing it is `A` times the value of one
smoothing plus `A⁻¹` times that of the other, and a diagram with virtual crossings only and `n + 1`
curves has the value `d ^ n` of `n + 1` disjoint circles, where `d = -A² - A⁻²`. -/
structure IsBracket (f : LinkDiagram → ℤ[T;T⁻¹]) : Prop where
  crossing : ∀ (D : LinkDiagram) (c : D.ClassicalCrossing),
    f D = T 1 * f (smoothed D c false) + T (-1) * f (smoothed D c true)
  curves : ∀ (D : LinkDiagram) [IsEmpty D.ClassicalCrossing] (n : ℕ),
    D.numCircles isEmptyElim = n + 1 → f D = (-T 2 - T (-2)) ^ n

/-- The state sum satisfies the rules. -/
theorem isBracket_bracket : IsBracket fun D => D.bracket where
  crossing _ c := bracket_expand c true
  curves _ _ n hn := bracket_of_isEmpty n hn

/-- Each state of a smoothed diagram comes from a state of the diagram, so it has a curve if these
have. -/
theorem one_le_numCircles_smoothed {D : LinkDiagram} (hD : ∀ s, 1 ≤ D.numCircles s)
    (c : D.ClassicalCrossing) (b : Bool) (t : (smoothed D c b).State) :
    1 ≤ (smoothed D c b).numCircles t := by
  let s : D.State := fun j => ((crossingEquiv c b).symm j).elim b t
  have hs : s c = b := by
    change ((crossingEquiv c b).symm (crossingEquiv c b none)).elim b t = b
    rw [Equiv.symm_apply_apply]
    rfl
  have ht : restrict c b s = t := funext fun i => by
    change ((crossingEquiv c b).symm (crossingEquiv c b (some i))).elim b t = t i
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← ht, numCircles_smoothed c hs]
  exact hD s

/-- The rules determine the value of every diagram with a curve: it is the state sum. -/
theorem bracket_unique {f : LinkDiagram → ℤ[T;T⁻¹]} (hf : IsBracket f) (D : LinkDiagram)
    (hD : 0 < D.code.numCrossings ∨ 0 < D.code.loops) : f D = D.bracket := by
  suffices h : ∀ (k : ℕ) (D : LinkDiagram), Fintype.card D.ClassicalCrossing = k →
      (∀ s, 1 ≤ D.numCircles s) → f D = D.bracket from h _ D rfl (one_le_numCircles hD)
  intro k
  induction k with
  | zero =>
    intro D hk hD
    have := Fintype.card_eq_zero_iff.1 hk
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hD isEmptyElim)
    rw [hf.curves D n hn, isBracket_bracket.curves D n hn]
  | succ k ih =>
    intro D hk hD
    have hc : 0 < Fintype.card D.ClassicalCrossing := hk ▸ k.succ_pos
    obtain ⟨c⟩ := Fintype.card_pos_iff.1 hc
    have hcard : ∀ b, Fintype.card (smoothed D c b).ClassicalCrossing = k := fun b => by
      have := Fintype.card_congr (crossingEquiv c b)
      rw [Fintype.card_option] at this
      omega
    rw [hf.crossing D c, isBracket_bracket.crossing D c,
      ih _ (hcard false) (one_le_numCircles_smoothed hD c false),
      ih _ (hcard true) (one_le_numCircles_smoothed hD c true)]

end Checks.BracketRules
