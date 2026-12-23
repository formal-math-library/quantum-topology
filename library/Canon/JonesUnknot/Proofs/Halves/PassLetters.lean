/-
Strands along the rim of a disc as words of letters.
-/
import Canon.JonesUnknot.Proofs.Halves.PassAcross

/-!
# Strands along the rim of a disc, in letters

A strand that crosses neighbouring arcs on the rim of a disc, always above them or always below,
is a word of letters.  The first of them is any letter that meets one arc.

## Main results

* `RefinedNotions.JonesUnknot.isRelation_pass_two`: two of four arcs, or the two others.
* `RefinedNotions.JonesUnknot.isRelation_pass_three`: three of six arcs, or the three others.
* `RefinedNotions.JonesUnknot.isRelation_pass_shrinks`: three of four arcs.
-/

namespace RefinedNotions.JonesUnknot

open Disc

variable {A : Disc} {h : ℕ}

/-- A strand over two arcs, in letters. -/
theorem Disc.act_act_eq_passed (hh : h % 6 < 2) :
    (A.act h).act (14 + h % 2) = (A.rotate (h / 6)).passed (h % 2 == 1) 2 := by
  have h1 : h % 6 / 2 + 1 = 1 := by lia
  have h2 : (14 + h % 2) / 6 = 2 := by omega
  have h3 : (14 + h % 2) % 6 / 2 + 1 = 2 := by omega
  have h4 : (14 + h % 2) % 2 = h % 2 := by omega
  rw [act, act, h1, h2, h3, h4, passed, passed, rotate_rotate]

/-- A strand over one more arc, in letters. -/
theorem Disc.passed_act (X : Disc) (p : ℕ) {b : ℕ} (hb : b < 2) :
    (X.passed (b == 1) (p + 1)).act (8 + b) = X.passed (b == 1) (p + 2) := by
  have h2 : (8 + b) / 6 = 1 := by omega
  have h3 : (8 + b) % 6 / 2 + 1 = 2 := by lia
  have h4 : (8 + b) % 2 = b := by lia
  rw [act, h2, h3, h4, passed]

/-- **A strand that crosses two of the four arcs** on the rim of a disc may cross the other two. -/
theorem isRelation_pass_two (hh : h % 6 < 2) :
    IsRelation 4 [h] (14 + h % 2) [(h + 12) % 24, 14 + h % 2] 12 := by
  intro A k hA hm
  have h1 : (h + 12) % 24 % 6 < 2 := by omega
  have h2 : (h + 12) % 24 % 2 = h % 2 := by omega
  have h3 : (h + 12) % 24 / 6 = (h / 6 + 2) % A.rim.length := by
    rw [hm]
    omega
  refine ⟨⟨by lia, by lia, trivial⟩, ⟨by omega, by omega, trivial⟩, fun _ => ?_,
    fun h => absurd h (by norm_num)⟩
  change (A.act h).act _ ≈ ((A.act _).act _).turn (4 * 3)
  rw [turn_four_mul, act_act_eq_passed hh, ← h2, act_act_eq_passed h1, h2, h3, rotate_mod,
    ← rotate_rotate]
  exact (hA.rotate _).passed_equiv two_pos ((length_rim_rotate _ _).trans hm) _

/-- **A strand that crosses three of the six arcs** on the rim of a disc may cross the other
three. -/
theorem isRelation_pass_three (hh : h % 6 < 2) :
    IsRelation 6 [h, 14 + h % 2] (8 + h % 2) [(h + 18) % 36, 14 + h % 2, 8 + h % 2] 16 := by
  intro A k hA hm
  have h1 : (h + 18) % 36 % 6 < 2 := by omega
  have h2 : (h + 18) % 36 % 2 = h % 2 := by omega
  have h3 : (h + 18) % 36 / 6 = (h / 6 + 3) % A.rim.length := by
    rw [hm]
    omega
  refine ⟨⟨by lia, by omega, by lia, trivial⟩, ⟨by omega, by omega, by omega, trivial⟩,
    fun _ => ?_, fun h => absurd h (by norm_num)⟩
  change ((A.act h).act _).act _ ≈ (((A.act _).act _).act _).turn (4 * 4)
  rw [turn_four_mul, act_act_eq_passed hh, passed_act _ 1 (Nat.mod_lt _ two_pos), ← h2,
    act_act_eq_passed h1, passed_act _ 1 (Nat.mod_lt _ two_pos), h2, h3, rotate_mod,
    ← rotate_rotate]
  exact (hA.rotate _).passed_equiv three_pos ((length_rim_rotate _ _).trans hm) _

/-- **A strand that crosses three of the four arcs** on the rim of a disc is longer than
necessary. -/
theorem isRelation_pass_shrinks (hh : h % 6 < 2) :
    IsRelation 4 [h, 14 + h % 2] (8 + h % 2) [] 32 := by
  intro A k hA hm
  refine ⟨⟨by lia, by omega, by omega, trivial⟩, trivial, fun h => absurd h (lt_irrefl _),
    fun _ => ?_⟩
  change (((A.act h).act _).act _).Shrinks
  rw [act_act_eq_passed hh, passed_act _ 1 (Nat.mod_lt _ two_pos)]
  exact (hA.rotate _).shrinks_passed (by rw [length_rim_rotate, hm]; norm_num)
    (by rw [length_rim_rotate, hm]; norm_num) _

end RefinedNotions.JonesUnknot
