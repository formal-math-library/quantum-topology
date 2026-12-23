import Canon.Diagram.TuraevGenus.Bracket
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Lemmas.Checks.UnitCircleBracket
import Canon.Lemmas.Diagram.CircleCard
import Mathlib.Tactic

/-!
# Tests of the bracket with value one on a circle
-/

namespace LinkPoly.UnitCircleBracketSanity

open Diagram LaurentPolynomial Example

/-- On a non-empty diagram `δ` times this bracket is the Kauffman bracket in which every circle
counts. -/
theorem delta_mul_unitCircleBracket (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * unitCircleBracket D = kauffmanBracket D := by
  rw [KauffmanBracketSanity.kauffmanBracket_eq_sum, unitCircleBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : 1 ≤ D.numCircles s := by
    rcases h with h | h
    · exact D.one_le_numCircles_of_crossing s ⟨0, h⟩
    · show 1 ≤ Diagram.numCycles _ / 2 + D.loops
      omega
  rw [mul_left_comm, mul_comm _ ((-T 2 - T (-2)) ^ (D.numCircles s - 1)), ← pow_succ,
    Nat.sub_add_cancel hc]

/-- `k + 1` circles have the bracket `δ ^ k`, a circle `1`. -/
theorem unitCircleBracket_unlink (k : ℕ) :
    unitCircleBracket (unlink (k + 1)) = (-T 2 - T (-2)) ^ k ∧
      unitCircleBracket unknot = 1 := by
  have h0 : ∀ n s, (unlink n).numCircles s = n := by
    intro n s
    show Diagram.numCycles _ / 2 + n = n
    have : IsEmpty (unlink n).Dart := ⟨fun d => d.1.elim0⟩
    rw [KauffmanBracketSanity.numCycles_of_isEmpty]
    omega
  have key : ∀ n, unitCircleBracket (unlink n) = (-T 2 - T (-2)) ^ (n - 1) := by
    intro n
    have : IsEmpty (unlink n).Crossing := ⟨fun c => c.elim0⟩
    rw [unitCircleBracket, Fintype.sum_unique, h0]
    simp [T_zero]
  exact ⟨by simpa using key (k + 1), (key 1).trans (pow_zero _)⟩

/-- The loop value is not zero. -/
theorem delta_ne_zero : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have := congrArg (eval₂ (Int.castRingHom ℤ) 1) h
  simp at this

/-- A curl multiplies the bracket of the circle by `-A ^ 3` or by `-A ^ (-3)`, and the standard
diagram of the Hopf link has the bracket `-A ^ 4 - A ^ (-4)`. -/
theorem unitCircleBracket_values :
    unitCircleBracket kink = -T 3 ∧ unitCircleBracket kinkNeg = -T (-3) ∧
      unitCircleBracket hopf = -T 4 - T (-4) := by
  refine ⟨mul_left_cancel₀ delta_ne_zero ?_, mul_left_cancel₀ delta_ne_zero ?_,
    mul_left_cancel₀ delta_ne_zero ?_⟩
  · rw [delta_mul_unitCircleBracket _ (Or.inl (by decide)),
      KauffmanBracketSanity.kauffmanBracket_kink, mul_comm]
  · rw [delta_mul_unitCircleBracket _ (Or.inl (by decide)),
      KauffmanBracketSanity.kauffmanBracket_kinkNeg, mul_comm]
  · rw [delta_mul_unitCircleBracket _ (Or.inl (by decide)),
      KauffmanBracketSanity.kauffmanBracket_hopf]

/-- A disjoint circle multiplies the bracket of a non-empty diagram by `δ`. -/
theorem unitCircleBracket_addLoop (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    unitCircleBracket D.addLoop = (-T 2 - T (-2)) * unitCircleBracket D := by
  refine mul_left_cancel₀ delta_ne_zero ?_
  rw [delta_mul_unitCircleBracket _ (Or.inr (show 0 < D.loops + 1 by omega)),
    KauffmanBracketSanity.kauffmanBracket_addLoop, delta_mul_unitCircleBracket D h]

/-- The rule at a crossing. -/
theorem unitCircleBracket_resolve (D : PD) (c : D.Crossing) :
    unitCircleBracket D = T 1 * unitCircleBracket (D.resolve c false) +
      T (-1) * unitCircleBracket (D.resolve c true) := by
  have hr : ∀ b, 0 < (D.resolve c b).numCrossings ∨ 0 < (D.resolve c b).loops := by
    intro b
    by_contra h
    push_neg at h
    have h1 := D.one_le_numCircles_of_crossing (fun _ => b) c
    rw [← PD.numCircles_resolve_of_eq D c b (fun _ => b) rfl] at h1
    have : IsEmpty (D.resolve c b).Dart := ⟨fun d => by have := d.1.isLt; omega⟩
    have h0 : ∀ s, (D.resolve c b).numCircles s = 0 := fun s => by
      show Diagram.numCycles _ / 2 + (D.resolve c b).loops = 0
      rw [KauffmanBracketSanity.numCycles_of_isEmpty]
      omega
    rw [h0] at h1
    omega
  refine mul_left_cancel₀ delta_ne_zero ?_
  rw [mul_add, mul_left_comm, delta_mul_unitCircleBracket _ (hr false), mul_left_comm _ (T (-1)),
    delta_mul_unitCircleBracket _ (hr true), delta_mul_unitCircleBracket D (Or.inl c.pos),
    ← KauffmanBracketSanity.kauffmanBracket_resolve]

/-- Trefoil and figure-eight. -/
theorem unitCircleBracket_trefoilLeft :
    unitCircleBracket trefoilLeft = T 7 - T 3 - T (-5) := by
  refine mul_left_cancel₀ delta_ne_zero ?_
  rw [delta_mul_unitCircleBracket _ (Or.inl (by decide)), KauffmanBracketSanity.kauffmanBracket_trefoilLeft]

/-- The bracket is an invariant of regular isotopy, and of framed Reidemeister equivalence. -/
theorem unitCircleBracket_of_framedReidemeisterEquivalent {D D' : PD}
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (hD' : 0 < D'.numCrossings ∨ 0 < D'.loops)
    (h : D.FramedReidemeisterEquivalent D') : unitCircleBracket D' = unitCircleBracket D := by
  refine mul_left_cancel₀ delta_ne_zero ?_
  rw [delta_mul_unitCircleBracket D hD, delta_mul_unitCircleBracket D' hD',
    KauffmanBracketSanity.kauffmanBracket_of_framedReidemeisterEquivalent h]

/-- The rules determine the bracket: a function on diagrams agrees with it on all non-empty ones
exactly when it is `1` on a circle without crossings, is multiplied by `δ` by a disjoint circle and
satisfies the rule at a crossing. -/
theorem forall_eq_unitCircleBracket_iff (B : PD → ℤ[T;T⁻¹]) :
    (∀ D : PD, 0 < D.numCrossings ∨ 0 < D.loops → B D = unitCircleBracket D) ↔
      (∀ D : PD, D.numCrossings = 0 → D.loops = 1 → B D = 1) ∧
      (∀ D : PD, 0 < D.numCrossings ∨ 0 < D.loops → B D.addLoop = (-T 2 - T (-2)) * B D) ∧
      ∀ (D : PD) (c : D.Crossing),
        B D = T 1 * B (D.resolve c false) + T (-1) * B (D.resolve c true) :=
  Checks.UnitCircleBracket.forall_eq_iff B

end LinkPoly.UnitCircleBracketSanity
