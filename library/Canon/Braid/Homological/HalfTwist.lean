import Canon.Braid.Homological.PuncturedDisc
import Canon.Lemmas.Topology.DiscTwist

/-!
# Standard punctures and half twists

The braid group of the disc with `n` punctures, as a mapping class group, has standard
generators once the punctures are placed on the real axis: the half twists that exchange two
neighbouring punctures by a counterclockwise half turn of a small disc around them.

## Main definitions

* `Braid.standardPunctures n`: the `n` equally spaced points `(2 j + 1 - n) / (n + 1)`,
  `j = 0, …, n - 1`, of the real axis, as a set of punctures of the unit disc.
* `Braid.halfTwist n i`: the half twist exchanging the punctures `i` and `i + 1`, a member of
  `Braid.discHomeoGroup (Braid.standardPunctures n)`.

## Main statements

* `Braid.mem_punctures_standardPunctures`: the standard punctures are exactly the numbers
  `(2 j + 1 - n) / (n + 1)` with `j < n`.
* `Braid.twist_mem_discHomeoGroup`: a half turn in either direction about the midpoint of two
  neighbouring standard punctures, by a twist that dies out before the next punctures, is a
  member of the group of homeomorphisms of the punctured disc.
-/

namespace Braid

open Metric

/-- The real coordinate `(2 j + 1 - n) / (n + 1)` of the `j`-th of `n` equally spaced points of
the interval `(-1, 1)`. -/
noncomputable def standardCoord (n j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1 - n) / (n + 1)

/-- The standard set of `n` punctures of the unit disc: the points of the open unit disc that
are among the `n` real numbers `p_j = (2 j + 1 - n) / (n + 1)`, `j = 0, …, n - 1`. These numbers
are equally spaced and `-1 < p_0 < ⋯ < p_{n-1} < 1`, so there are exactly `n` punctures.

See more: bigelow-braid-groups-linear p.9
Convention: the source asks only for real numbers `-1 < p_1 < ⋯ < p_n < 1`; the equally spaced ones, symmetric about the origin, are chosen here, and they are numbered from 0. -/
noncomputable def standardPunctures (n : ℕ) : Finset (Metric.ball (0 : ℂ) 1) :=
  ((Set.finite_range fun j : Fin n => (standardCoord n j : ℂ)).preimage
    Subtype.val_injective.injOn).toFinset

/-- The midpoint `(2 i + 2 - n) / (n + 1)` of the standard punctures `p_i` and `p_{i+1}`. -/
noncomputable def standardMid (n i : ℕ) : ℝ :=
  (2 * (i : ℝ) + 2 - n) / (n + 1)

/-! ### The standard punctures and the twists about their midpoints -/

/-- The coordinates of the standard punctures lie strictly between `-1` and `1`. -/
theorem abs_standardCoord_lt {n j : ℕ} (hj : j < n) : |standardCoord n j| < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [standardCoord, abs_lt, lt_div_iff₀ hn, div_lt_iff₀ hn]
  constructor <;> linarith

/-- The punctures of the standard set are exactly the numbers `p_j`, `j < n`. -/
theorem mem_punctures_standardPunctures {n : ℕ} {w : ℂ} :
    w ∈ punctures (standardPunctures n) ↔ ∃ j : Fin n, (standardCoord n j : ℂ) = w := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_coe, standardPunctures, Set.Finite.mem_toFinset] at hp
    exact hp
  · rintro ⟨j, rfl⟩
    have hmem : (standardCoord n j : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_standardCoord_lt j.isLt
    refine ⟨⟨(standardCoord n j : ℂ), hmem⟩, ?_, rfl⟩
    rw [Finset.mem_coe, standardPunctures, Set.Finite.mem_toFinset]
    exact ⟨j, rfl⟩

/-- The radius `2 / (n + 1)` of the half twists is at most `3 / (n + 1)`. -/
theorem two_div_le_three_div (n : ℕ) : 2 / ((n : ℝ) + 1) ≤ 3 / ((n : ℝ) + 1) :=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The disc about the midpoint of `p_i` and `p_{i+1}` with a radius of at most `3 / (n + 1)`
lies in the unit disc. -/
theorem norm_standardMid_add_le {n i : ℕ} (hi : i < n - 1) {ρ : ℝ}
    (hρ : ρ ≤ 3 / ((n : ℝ) + 1)) : ‖(standardMid n i : ℂ)‖ + ρ ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) + 2 ≤ n := by
    have : i + 2 ≤ n := by omega
    exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : ‖(standardMid n i : ℂ)‖ + 3 / ((n : ℝ) + 1) ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, standardMid, abs_div, abs_of_pos hn, ← add_div,
      div_le_one hn]
    have : |2 * (i : ℝ) + 2 - n| ≤ n - 2 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  linarith

/-- The distance of the standard puncture `p_j` to the midpoint of `p_i` and `p_{i+1}`. -/
theorem norm_standardCoord_sub_standardMid (n j i : ℕ) :
    ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖ =
      |2 * ((j : ℝ) - i) - 1| / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, standardCoord, standardMid,
    ← sub_div, abs_div, abs_of_pos hn]
  congr 2
  ring

/-- A half turn in either direction about the midpoint of `p_i` and `p_{i+1}`, by a twist of
radius at least `2 / (n + 1)`, maps `p_i` to `p_{i+1}`. -/
theorem rotate_standardCoord_left (n i : ℕ) {ρ : ℝ} (hρ : 2 / ((n : ℝ) + 1) ≤ ρ) {a : ℝ}
    (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) :
    DiscTwist.rotate (standardMid n i) ρ a (standardCoord n i) = standardCoord n (i + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by positivity) hρ
  have h1 : ‖(standardCoord n i : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2 := by
    have h2 : ‖(standardCoord n i : ℂ) - (standardMid n i : ℂ)‖ = 2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      norm_num
      rw [div_div, mul_comm, ← div_div]
      norm_num
    rw [h2]
    linarith
  rw [DiscTwist.rotate_of_le_half hρ0 a h1, ha]
  simp only [standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- A half turn in either direction about the midpoint of `p_i` and `p_{i+1}`, by a twist of
radius at least `2 / (n + 1)`, maps `p_{i+1}` to `p_i`. -/
theorem rotate_standardCoord_right (n i : ℕ) {ρ : ℝ} (hρ : 2 / ((n : ℝ) + 1) ≤ ρ) {a : ℝ}
    (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) :
    DiscTwist.rotate (standardMid n i) ρ a (standardCoord n (i + 1)) = standardCoord n i := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by positivity) hρ
  have h1 : ‖(standardCoord n (i + 1) : ℂ) - (standardMid n i : ℂ)‖ ≤ ρ / 2 := by
    have h2 : ‖(standardCoord n (i + 1) : ℂ) - (standardMid n i : ℂ)‖ =
        2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      push_cast
      norm_num
      rw [div_div, mul_comm, ← div_div]
      norm_num
    rw [h2]
    linarith
  rw [DiscTwist.rotate_of_le_half hρ0 a h1, ha]
  simp only [standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- A twist about the midpoint of `p_i` and `p_{i+1}` with a positive radius of at most
`3 / (n + 1)` fixes the other standard punctures. -/
theorem rotate_standardCoord_of_ne (n : ℕ) {i j : ℕ} (hj : j ≠ i) (hj' : j ≠ i + 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / ((n : ℝ) + 1)) (a : ℝ) :
    DiscTwist.rotate (standardMid n i) ρ a (standardCoord n j) = standardCoord n j := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply DiscTwist.rotate_of_le hρ0
  refine hρ.trans ?_
  rw [norm_standardCoord_sub_standardMid, div_le_div_iff_of_pos_right hn]
  rcases Nat.lt_or_ge j i with h | h
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h2 : i + 2 ≤ j := by omega
    have h' : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A half turn in either direction about the midpoint of `p_i` and `p_{i+1}`, by a twist
whose radius lies between `2 / (n + 1)` and `3 / (n + 1)`, maps every standard puncture to a
standard puncture. -/
theorem exists_rotate_standardCoord {n i : ℕ} (hi : i < n - 1) {ρ : ℝ}
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) {a : ℝ}
    (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) (j : Fin n) :
    ∃ k : Fin n, DiscTwist.rotate (standardMid n i) ρ a (standardCoord n j) =
      standardCoord n k := by
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by positivity) h₁
  by_cases hji : (j : ℕ) = i
  · exact ⟨⟨i + 1, by omega⟩, by rw [hji]; exact rotate_standardCoord_left n i h₁ ha⟩
  by_cases hji' : (j : ℕ) = i + 1
  · exact ⟨⟨i, by omega⟩, by rw [hji']; exact rotate_standardCoord_right n i h₁ ha⟩
  · exact ⟨j, rotate_standardCoord_of_ne n hji hji' hρ0 h₂ a⟩

/-- A half turn in either direction about the midpoint of `p_i` and `p_{i+1}`, by a twist
whose radius lies between `2 / (n + 1)` and `3 / (n + 1)`, is a member of the group of
homeomorphisms of the disc with the standard punctures: it fixes the boundary circle, exchanges
`p_i` and `p_{i+1}` and fixes the other punctures. -/
theorem twist_mem_discHomeoGroup (n : ℕ) (i : Fin (n - 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (h₁ : 2 / ((n : ℝ) + 1) ≤ ρ) (h₂ : ρ ≤ 3 / ((n : ℝ) + 1)) {a : ℝ}
    (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) :
    DiscTwist.homeo (standardMid n i) ρ hρ (norm_standardMid_add_le i.isLt h₂) a ∈
      discHomeoGroup (standardPunctures n) := by
  have hneg : Complex.exp (((-a : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, ha, inv_neg_one]
  refine ⟨fun z hz => Subtype.ext ?_, fun z => ?_⟩
  · exact DiscTwist.rotate_of_norm_eq_one hρ (norm_standardMid_add_le i.isLt h₂) a hz
  · show DiscTwist.rotate (standardMid n i) ρ a (z : ℂ) ∈ _ ↔ _
    rw [mem_punctures_standardPunctures, mem_punctures_standardPunctures]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := exists_rotate_standardCoord i.isLt h₁ h₂ hneg j
      refine ⟨k, ?_⟩
      rw [← hk, hj, DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero]
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := exists_rotate_standardCoord i.isLt h₁ h₂ ha j
      exact ⟨k, by rw [← hj, hk]⟩

/-! ### The half twists -/

/-- The half twist `σ_i` of the unit disc with its `n` standard punctures, for
`i = 0, …, n - 2`: the homeomorphism that rotates the closed disc with diameter `[p_i, p_{i+1}]`
counterclockwise by a half turn about its centre, so that `p_i` and `p_{i+1}` change places,
fixes every point at distance at least `p_{i+1} - p_i = 2 / (n + 1)` from that centre, and in
between rotates the circle of radius `r` about the centre by an angle that decreases affinely
from `π` to `0`. It fixes the boundary circle and the other punctures, so it is a member of
`discHomeoGroup (standardPunctures n)`; the proof of this is part of the definition. The
isotopy classes of these half twists are what the source calls the standard generators `σ_i` of
the braid group of the punctured disc.

See more: bigelow-braid-groups-linear p.9
Convention: generators are numbered from 0; the twist is counterclockwise, the direction for which the formula `σ_i v_{i,k} = v_{i+1,k}` of Theorem 4.1 holds for the standard forks in the lower half plane. -/
noncomputable def halfTwist (n : ℕ) (i : Fin (n - 1)) : discHomeoGroup (standardPunctures n) :=
  ⟨DiscTwist.homeo (standardMid n i) (2 / ((n : ℝ) + 1)) (by positivity)
      (norm_standardMid_add_le i.isLt (two_div_le_three_div n)) Real.pi,
    twist_mem_discHomeoGroup n i (by positivity) le_rfl (two_div_le_three_div n)
      Complex.exp_pi_mul_I⟩

end Braid
