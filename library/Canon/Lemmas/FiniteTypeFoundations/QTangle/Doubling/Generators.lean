/-
The doubled crossings, maxima and minima.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Crossings
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Turns
import Canon.Lemmas.Kontsevich.Bracketed.StrandIntegral

/-!
# The doubled crossings, maxima and minima

A crossing with one of its strands doubled, a doubled maximum and a doubled minimum have diagrams
that are doubles of those of the crossing, the maximum and the minimum.

## Main definitions and results

* `FiniteTypeFoundations.HasDouble`: a generator has a diagram with a double.
* `FiniteTypeFoundations.hasDouble_box_left`, `hasDouble_box_right`: crossings.
* `FiniteTypeFoundations.hasDouble_cap`, `hasDouble_cup`: maxima and minima.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (fibreTwist_zero)
open Autonomous.WordCat (Gen)
open Relations
open FurtherNotions.BracketedIntegral (withNu_of_numMinima_eq_zero)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Some diagram of the generator `g` with the marked strands doubled is a double of one of `g`. -/
def HasDouble (h : IsAssociator R Φ) (g : Gen markedSig) : Prop :=
  ∃ (t b : NonAssocWord (Bool × Bool)) (m n : ℕ) (D : QTangleDecomposition (Fin m))
    (D' : QTangleDecomposition (Fin n)), markedSigns t = g.cod ∧ markedSigns b = g.dom ∧
      D.slabWord = [⟨[], plainGen g, []⟩] ∧ D'.slabWord = doubleGen g ∧
      D.IsDouble Φ (turnUnit h) t b D'

/-- A crossing whose strand from the bottom left is doubled. -/
theorem hasDouble_box_left (h : IsAssociator R Φ) (p s t : Bool) :
    HasDouble h (.box (p, (s, true), (t, false))) := by
  refine ⟨.of (!t, false) * .of (!s, true), .of (!s, true) * .of (!t, false), 2, 3,
    oneCrossing p (!t) (!s), crossPairRight p (!t) (!s), ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl, ![0, 1, 1], ?_, ?_, ?_⟩
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases p <;> cases s <;> cases t <;> decide
  · cases p <;> cases s <;> cases t <;> decide
  · have ht : (oneCrossing p (!t) (!s)).halfTurns = 0 := by
      funext x
      cases p <;> cases s <;> cases t <;> revert x <;> decide
    rw [ht, fibreTwist_zero, Units.val_one, one_mul, withNu_of_numMinima_eq_zero,
      withNu_of_numMinima_eq_zero, compositeValue_oneCrossing, compositeValue_crossPairRight h,
      CompletedChordAlgebra.pull_glue R (f := ![some 0, some 1, some 1]) (p' := fun i => (i, 0))
        (r' := ![!!t, !!s, !!s])]
    · rfl
    all_goals cases p <;> cases s <;> cases t <;> decide

/-- A crossing whose strand from the bottom right is doubled. -/
theorem hasDouble_box_right (h : IsAssociator R Φ) (p s t : Bool) :
    HasDouble h (.box (p, (s, false), (t, true))) := by
  refine ⟨.of (!t, true) * .of (!s, false), .of (!s, false) * .of (!t, true), 2, 3,
    oneCrossing p (!t) (!s), crossPairLeft p (!s) (!t), ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl, ![1, 0, 0], ?_, ?_, ?_⟩
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases s <;> cases t <;> rfl
  · cases p <;> cases s <;> cases t <;> decide
  · cases p <;> cases s <;> cases t <;> decide
  · have ht : (oneCrossing p (!t) (!s)).halfTurns = 0 := by
      funext x
      cases p <;> cases s <;> cases t <;> revert x <;> decide
    rw [ht, fibreTwist_zero, Units.val_one, one_mul, withNu_of_numMinima_eq_zero,
      withNu_of_numMinima_eq_zero, compositeValue_oneCrossing, compositeValue_crossPairLeft h,
      CompletedChordAlgebra.pull_glue R (f := ![some 1, some 0, some 0]) (p' := fun i => (i, 0))
        (r' := ![!!s, !!t, !!t]), pull_crossing_pair]
    all_goals cases p <;> cases s <;> cases t <;> decide

/-- **A doubled maximum.** -/
theorem hasDouble_cap (h : IsAssociator R Φ) (s : Bool) : HasDouble h (.cap (s, true)) := by
  refine ⟨1, .of (s, true) * .of (!s, true), 1, 2, oneCap s, capPair s, ?_, ?_, ?_, ?_, rfl, rfl,
    rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => 0, ?_, ?_, ?_⟩
  · rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> decide
  · cases s <;> decide
  · have ht : (oneCap s).halfTurns = fun _ => 1 := by
      funext x
      cases s <;> revert x <;> decide
    have h1 : (oneCap s).compositeValue Φ = 1 := compositeValue_eq_one Φ _ fun j => by
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rfl
    rw [ht, fibreTwist_two (pullU_turnUnit h), zpow_one, withNu_of_numMinima_eq_zero,
      withNu_of_numMinima_eq_zero, compositeValue_capPair h, h1, map_one, mul_one]
    · rfl
    all_goals cases s <;> decide

/-- **A doubled minimum.** -/
theorem hasDouble_cup (h : IsAssociator R Φ) (s : Bool) : HasDouble h (.cup (s, true)) := by
  refine ⟨.of (!s, true) * .of (s, true), 1, 1, 2, oneCup (!s), cupPair (!s), ?_, ?_, ?_, ?_, ?_,
    rfl, ?_, rfl, fun _ => rfl, fun _ => rfl, fun _ => 0, ?_, ?_, ?_⟩
  · cases s <;> rfl
  · rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> decide
  · cases s <;> decide
  · have ht : (oneCup (!s)).halfTurns = fun _ => -1 := by
      funext x
      cases s <;> revert x <;> decide
    have h1 : (oneCup (!s)).compositeValue Φ = 1 := compositeValue_eq_one Φ _ fun j => by
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rfl
    have h2 : (cupPair (!s)).numMinima = fun _ => 1 := by
      funext x
      cases s <;> revert x <;> decide
    have h3 : (oneCup (!s)).numMinima 0 = 1 := by cases s <;> decide
    rw [ht, fibreTwist_two (pullU_turnUnit h), zpow_neg_one, withNu_two, LMOExamples.withNu_one, h1,
      h2, h3, compositeValue_cupPair h, mul_one, pow_one, nu_mul_foldPhi h]

end FiniteTypeFoundations

end
