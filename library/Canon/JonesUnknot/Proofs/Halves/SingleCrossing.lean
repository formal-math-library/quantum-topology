/-
The symmetries of a single crossing, as relations between letters.
-/
import Canon.JonesUnknot.Proofs.Halves.Relabel
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# A single crossing

The disc round a single crossing looks the same after half a turn, after a quarter turn together
with a change of the crossing, and from the other side.  So the second crossing of a disc can be
added in few ways only.

## Main results

* `RefinedNotions.JonesUnknot.Disc.single_turn_equiv`: the pictures of a single crossing.
* `RefinedNotions.JonesUnknot.relates_single`: letters that make the same disc of a single crossing.
-/

namespace RefinedNotions.JonesUnknot

open Disc

namespace Disc

/-- After a quarter turn the other strand has the odd darts. -/
theorem single_rotate_one_equiv (b : Bool) : (single b).rotate 1 ≈ single (!b) := by
  have h : IsRenamed (Equiv.refl ℕ) (fun _ => 1) (single (!b)) ((single b).rotate 1) := by
    refine ⟨rfl, fun _ => Iff.rfl, fun c => ?_, fun x y => by simp [single, rotate], rfl⟩
    cases c <;> cases b <;> rfl
  exact Setoid.symm (h.equiv ((isWellFormed_single b).rotate 1) (isWellFormed_single _))

/-- After some quarter turns a single crossing is a single crossing. -/
theorem single_rotate_equiv (b : Bool) (p : ℕ) :
    (single b).rotate p ≈ single (b ^^ decide (p % 2 = 1)) := by
  induction p with
  | zero => simp [rotate]
  | succ p ih =>
    rw [← rotate_rotate]
    refine Setoid.trans (rotate_equiv ih 1) (Setoid.trans (single_rotate_one_equiv _) ?_)
    rw [show (!(b ^^ decide (p % 2 = 1))) = (b ^^ decide ((p + 1) % 2 = 1)) by
      rcases Nat.mod_two_eq_zero_or_one p with h | h <;> cases b <;> simp [h, Nat.add_mod]]

/-- A single crossing looks the same from the other side. -/
theorem single_turnOver_equiv (b : Bool) : (single b).turnOver ≈ single b := by
  have := single_rotate_equiv (!b) 1
  rwa [show ((!b) ^^ decide (1 % 2 = 1)) = b by cases b <;> rfl] at this

/-- Half of the pictures of a single crossing look like the crossing itself. -/
theorem single_turn_equiv {s : ℕ} (hs : (s / 4 + s) % 2 = 0) (b : Bool) :
    (single b).turn s ≈ single b := by
  have h1 : (single b).picture (s / 2 % 2 == 1) (s % 2 == 1) ≈ single (b ^^ (s % 2 == 1)) := by
    cases s / 2 % 2 == 1 <;> cases s % 2 == 1
    · simp [picture]
    · simp [picture, mirror, single]
    · simpa [picture] using single_turnOver_equiv b
    · simpa [picture, mirror, single] using single_turnOver_equiv !b
  refine Setoid.trans (rotate_equiv h1 _) (Setoid.trans (single_rotate_equiv _ _) ?_)
  rw [show (b ^^ (s % 2 == 1) ^^ decide (s / 4 % 2 = 1)) = b by
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (s / 4) with h' | h' <;> cases b <;>
        first
        | omega
        | simp [h, h']]

end Disc

/-- Letters on a single crossing that stand for the same place make the same disc. -/
theorem relates_single {s : ℕ} (hs : (s / 4 + s) % 2 = 0) (b : Bool) (g : ℕ) :
    Relates (single b) [] g [turnedLetter 4 s g] (turnAfter 4 s g) where
  fits_left := ⟨Nat.le_succ 3, trivial⟩
  fits_right := ⟨Nat.le_succ 3, trivial⟩
  equiv _ := Setoid.trans (act_equiv (isWellFormed_single b) ((isWellFormed_single b).turn s)
    (Setoid.symm (single_turn_equiv hs b)) (Nat.le_succ 3) g)
      (turn_act (isWellFormed_single b) (Nat.le_succ 3) s g)
  shrinks h := by
    have h1 : ∀ f : Bool, (bif f then 4 * (4 - (g % 6 / 2 + 1)) + s % 4 else s % 4) < 32 := by
      rintro (_ | _) <;> simp only [cond_true, cond_false] <;> omega
    exact absurd h (not_le.2 (h1 _))

end RefinedNotions.JonesUnknot
