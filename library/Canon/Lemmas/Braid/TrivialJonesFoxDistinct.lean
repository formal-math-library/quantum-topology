/-
The blocks of the trivial-Jones family are told apart by their numbers of Fox colourings.
-/
import Canon.Lemmas.Braid.TrivialJonesWords
import Canon.Lemmas.Burau.NumFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telling the blocks of the trivial-Jones family apart

The Burau matrix at `t = -1` of the word `Braid.TrivialJones.blockWord n` fixes
`N ^ 2 * gcd (N, τ n)` vectors over `ℤ/N`, where `τ n = 36 (n + 1) (n + 2) + 23`.  The numbers
`τ n` increase with `n`, so for `n < n'` the modulus `N = τ n'` tells the two words apart: the
count is `N ^ 3` for `n'` and less for `n`.

* `Braid.TrivialJones.colouringTorsion`: the number `τ n`.
* `Braid.TrivialJones.exists_numFixed_blockWord_ne`: the arithmetic step, from the formula for
  the number of fixed vectors to a modulus that tells `blockWord n` and `blockWord n'` apart.
-/

namespace Braid

namespace TrivialJones

/-- The number `τ n = 36 (n + 1) (n + 2) + 23`, the order of the torsion of the group of Fox
colourings of the closure of `blockWord n`. -/
def colouringTorsion (n : ℕ) : ℕ := 36 * (n + 1) * (n + 2) + 23

/-- The numbers `τ n` are positive. -/
theorem colouringTorsion_pos (n : ℕ) : 0 < colouringTorsion n := by
  unfold colouringTorsion
  omega

/-- The numbers `τ n` increase strictly with `n`. -/
theorem colouringTorsion_strictMono : StrictMono colouringTorsion := by
  intro a b h
  unfold colouringTorsion
  have h2 : 36 * (a + 1) * (a + 2) < 36 * (b + 1) * (b + 2) := by
    have := Nat.mul_lt_mul_of_lt_of_le (show a + 1 < b + 1 by omega) (show a + 2 ≤ b + 2 by omega)
      (by omega)
    nlinarith
  omega

/-- **A modulus that tells two blocks apart.**  Suppose that the Burau matrix at `t = -1` of
`blockWord n` fixes `N ^ 2 * gcd (N, 36 (n + 1) (n + 2) + 23)` vectors over `ℤ/N`, for every
`N ≥ 1` and every `n`.  Then for `n ≠ n'` there is a modulus `N ≥ 1` for which the Burau matrices
of `blockWord n` and `blockWord n'` fix different numbers of vectors. -/
theorem exists_numFixed_blockWord_ne
    (hFox : ∀ (N : ℕ) [NeZero N] (n : ℕ),
      Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord n))) =
        N ^ 2 * Int.gcd (N : ℤ) (36 * ((n : ℤ) + 1) * ((n : ℤ) + 2) + 23))
    {n n' : ℕ} (h : n ≠ n') :
    ∃ N : ℕ, N ≠ 0 ∧ Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord n))) ≠
      Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord n'))) := by
  have hcast : ∀ n : ℕ,
      (36 * ((n : ℤ) + 1) * ((n : ℤ) + 2) + 23) = (colouringTorsion n : ℤ) := by
    intro n
    unfold colouringTorsion
    push_cast
    ring
  -- the count at the modulus `τ b` tells `a < b` apart
  have key : ∀ a b : ℕ, a < b →
      Burau.numFixed (colouringTorsion b) (BraidGroup.mk 8 (FreeGroup.mk (blockWord a))) ≠
        Burau.numFixed (colouringTorsion b) (BraidGroup.mk 8 (FreeGroup.mk (blockWord b))) := by
    intro a b hab
    have : NeZero (colouringTorsion b) := ⟨(colouringTorsion_pos b).ne'⟩
    rw [hFox, hFox, hcast, hcast, Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, Nat.gcd_self]
    intro heq
    have h1 : Nat.gcd (colouringTorsion b) (colouringTorsion a) = colouringTorsion b :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (colouringTorsion_pos b) 2) heq
    have h2 : colouringTorsion b ≤ colouringTorsion a :=
      h1 ▸ Nat.gcd_le_right _ (colouringTorsion_pos a)
    exact absurd (colouringTorsion_strictMono hab) (not_lt.2 h2)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨colouringTorsion n', (colouringTorsion_pos n').ne', key n n' hlt⟩
  · exact ⟨colouringTorsion n, (colouringTorsion_pos n).ne', (key n' n hgt).symm⟩

end TrivialJones

end Braid
