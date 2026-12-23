import Canon.Lemmas.Braid.DiscMotion.TripleTwist
import Canon.Lemmas.Braid.Homological.Rel.RigidTurn
import Canon.Lemmas.Braid.Homological.TwistEigenclass

/-!
# The lifts of the rigid half turns of the standard punctures

For the disc with its `n` standard punctures, the half twist `Braid.halfTwist n i` turns the disc
with diameter `[p_i, p_{i+1}]` rigidly by half a turn, and the half turn
`Braid.tripleHalfTwist n i hi` about `p_{i+1}` turns the disc with diameter `[p_i, p_{i+2}]`
rigidly by half a turn.  This file collects what the lift rules of
`Canon/Lemmas/Braid/Homological/Rel/RigidTurn.lean` need for these two homeomorphisms: the
positions of the standard punctures relative to the two rigid discs, and the fact that the lift
of a half twist is the identity above a pair of points outside the twist.

## Main results

* `Braid.standardPunctures_sub_standardCoord_succ`,
  `Braid.card_filter_standardPunctures_succ`: the standard punctures in the disc with diameter
  `[p_i, p_{i+2}]` are `p_i`, `p_{i+1}`, `p_{i+2}`, and the others are outside the twist.
* `Braid.LKCover.proj_lift_mk`: the configuration under the lift of a point.
* `Braid.LKCover.lift_halfTwist_of_le`: the lift of a half twist away from its disc.
-/

open Metric

open scoped Real

namespace Braid

/-- The distance between two standard punctures. -/
theorem norm_standardCoord_sub_standardCoord (n j k : ℕ) :
    ‖(standardCoord n j : ℂ) - (standardCoord n k : ℂ)‖ =
      2 * |(j : ℝ) - k| / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, standardCoord, standardCoord,
    ← sub_div, abs_div, abs_of_pos hn]
  congr 1
  rw [show 2 * (j : ℝ) + 1 - n - (2 * (k : ℝ) + 1 - n) = 2 * ((j : ℝ) - k) by ring, abs_mul,
    abs_two]

/-- Each standard puncture lies in the disc of radius `2 / (n + 1)` about `p_{i+1}`, which
happens exactly for `p_i`, `p_{i+1}` and `p_{i+2}`, or at distance at least `4 / (n + 1)` from
`p_{i+1}`. -/
theorem standardCoord_sub_standardCoord_succ_cases (n i j : ℕ) :
    ((j = i ∨ j = i + 1 ∨ j = i + 2) ∧
        ‖(standardCoord n j : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2) ∨
      ((j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 2) ∧
        4 / ((n : ℝ) + 1) ≤ ‖(standardCoord n j : ℂ) - (standardCoord n (i + 1) : ℂ)‖) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_standardCoord_sub_standardCoord, div_div, div_le_div_iff_of_pos_right hn,
    show 4 / (((n : ℝ) + 1) * 2) = 2 / ((n : ℝ) + 1) by field_simp; norm_num,
    div_le_div_iff_of_pos_right hn]
  push_cast
  by_cases h : j = i ∨ j = i + 1 ∨ j = i + 2
  · left
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl | rfl
    · rw [show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring]
      norm_num
    · push_cast
      rw [sub_self]
      norm_num
    · push_cast
      rw [show (i : ℝ) + 2 - ((i : ℝ) + 1) = 1 by ring]
      norm_num
  · right
    rw [not_or, not_or] at h
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_ge j i with hlt | hge
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h2 : i + 3 ≤ j := by omega
      have h' : (i : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Every standard puncture lies in the disc of radius `2 / (n + 1)` about `p_{i+1}` or at
distance at least `4 / (n + 1)` from `p_{i+1}`. -/
theorem standardPunctures_sub_standardCoord_succ (n i : ℕ) (p : ball (0 : ℂ) 1)
    (hp : p ∈ standardPunctures n) :
    ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2 ∨
      4 / ((n : ℝ) + 1) ≤ ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
  rw [← hj]
  rcases standardCoord_sub_standardCoord_succ_cases n i j with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- Exactly three standard punctures lie in the disc of radius `2 / (n + 1)` about
`p_{i+1}`. -/
theorem card_filter_standardPunctures_succ {n i : ℕ} (hi : i + 2 < n) :
    ((standardPunctures n).filter fun p : ball (0 : ℂ) 1 =>
      ‖(p : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤ 4 / ((n : ℝ) + 1) / 2).card = 3 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 4 / ((n : ℝ) + 1) := by positivity
  obtain ⟨a, ha, hac⟩ := standardCoord_mem_punctures (n := n) (j := i) (by omega)
  obtain ⟨b, hb, hbc⟩ := standardCoord_mem_punctures (n := n) (j := i + 1) (by omega)
  obtain ⟨d, hd, hdc⟩ := standardCoord_mem_punctures (n := n) (j := i + 2) hi
  have hne : ∀ j k : ℕ, j ≠ k → (standardCoord n j : ℂ) ≠ (standardCoord n k : ℂ) := by
    intro j k hjk h
    have h2 := Complex.ofReal_injective h
    rw [standardCoord, standardCoord, div_left_inj' hn.ne'] at h2
    have h3 : (j : ℝ) = k := by linarith
    exact hjk (by exact_mod_cast h3)
  have hab : a ≠ b := fun h => hne i (i + 1) (by omega) (by rw [← hac, ← hbc, h])
  have had : a ≠ d := fun h => hne i (i + 2) (by omega) (by rw [← hac, ← hdc, h])
  have hbd : b ≠ d := fun h => hne (i + 1) (i + 2) (by omega) (by rw [← hbc, ← hdc, h])
  rw [Finset.card_eq_three]
  refine ⟨a, b, d, hab, had, hbd, ?_⟩
  ext p
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle⟩
    obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
    rw [← hj] at hle
    rcases standardCoord_sub_standardCoord_succ_cases n i j with h | h
    · rcases h.1 with h' | h' | h'
      · exact Or.inl (Subtype.ext (by rw [← hj, h', hac]))
      · exact Or.inr (Or.inl (Subtype.ext (by rw [← hj, h', hbc])))
      · exact Or.inr (Or.inr (Subtype.ext (by rw [← hj, h', hdc])))
    · exact absurd (hle.trans_lt (half_lt_self hρ)) (not_lt.2 h.2)
  · rintro (rfl | rfl | rfl)
    · refine ⟨ha, ?_⟩
      rw [hac]
      rcases standardCoord_sub_standardCoord_succ_cases n i i with h | h
      · exact h.2
      · exact absurd rfl h.1.1
    · refine ⟨hb, ?_⟩
      rw [hbc]
      rcases standardCoord_sub_standardCoord_succ_cases n i (i + 1) with h | h
      · exact h.2
      · exact absurd rfl h.1.2.1
    · refine ⟨hd, ?_⟩
      rw [hdc]
      rcases standardCoord_sub_standardCoord_succ_cases n i (i + 2) with h | h
      · exact h.2
      · exact absurd rfl h.1.2.2

namespace LKCover

/-- The configuration under the lift of a point of the cover above `{x, y}` is `{g x, g y}`. -/
theorem proj_lift_mk {P : Finset (ball (0 : ℂ) 1)} (g : discHomeoGroup P)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    proj P (lift P g ξ) = PairConfig.mk P (g.1 x) (g.1 y) ((g.2.2 x).not.2 hxP)
      ((g.2.2 y).not.2 hyP) (fun h => hxy (g.1.injective h)) := by
  have h := (isLift_liftFun P g).2.1 ξ
  rw [hξ] at h
  exact h

variable {n : ℕ} {x y : closedBall (0 : ℂ) 1}

/-- **The lift of a half twist away from its disc.**  The lift of the half twist `σ_i` fixes the
points of the cover above the pairs of points at distance at least `2 / (n + 1)` from the
midpoint of `p_i` and `p_{i+1}`. -/
theorem lift_halfTwist_of_le (i : Fin (n - 1))
    (hxP : (x : ℂ) ∉ punctures (standardPunctures n))
    (hyP : (y : ℂ) ∉ punctures (standardPunctures n)) (hxy : x ≠ y)
    (hx : 2 / ((n : ℝ) + 1) ≤ ‖(x : ℂ) - (standardMid n i : ℂ)‖)
    (hy : 2 / ((n : ℝ) + 1) ≤ ‖(y : ℂ) - (standardMid n i : ℂ)‖)
    (ξ : LKCover (standardPunctures n))
    (hξ : proj (standardPunctures n) ξ = PairConfig.mk (standardPunctures n) x y hxP hyP hxy) :
    lift (standardPunctures n) (halfTwist n i) ξ = ξ :=
  lift_rotate_pi_of_le (c := (standardMid n i : ℂ)) (ρ := 2 / ((n : ℝ) + 1)) (by positivity)
    (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) (halfTwist n i) (fun z => rfl)
    (standardPunctures_sub_standardMid n i le_rfl (two_div_le_three_div n)) hxP hyP hxy hx hy ξ hξ

end LKCover

end Braid
