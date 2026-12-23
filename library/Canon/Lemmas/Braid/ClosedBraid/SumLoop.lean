import Canon.Lemmas.Braid.ShiftedStrand
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Analysis.Staircase

/-!
# The model loop of the word `(w₁ ⊗ w₂) σ_k^{±1}`

For words `w₁` on `k + 1` strands and `w₂` on `l + 1` strands, `Braid.sumWord w₁ w₂ b` is the
word on `k + 1 + (l + 1)` strands which performs `w₁` on the first block of strands, `w₂` on the
second block, and then crosses the last strand of the first block with the first strand of the
second.  Its closure is the connected sum of the closures of `w₁` and of `w₂`.

`Braid.sumLoop w₁ w₂ b R` is a loop of configurations of points of the half-plane which closes
to that closure and is in position for the sum: it is the closed braid of the word, with the
angle reparametrised by a staircase (`Braid.sumDepth`), so that the letters of `w₁` are performed
for `θ ∈ [π/3, 2π/3]`, those of `w₂` for `θ ∈ [π, 4π/3]` and the last letter for
`θ ∈ [5π/3, 2π]`, and with the radius translated, so that the last letter is a half turn about
the point at distance `R` from the axis.  The first block rests at the radii `R + 1/2 + j`, the
second at the radii `R - 1/2 - j`.

This file has the definitions, the timing of the staircase and the three parts of the strands
of the word.
-/

open scoped ContDiff

namespace Real

/-- Adding a constant to a sequence adds it to its staircase function. -/
theorem stair_add_const (a : ℤ → ℝ) (c τ : ℝ) : stair (fun q => a q + c) τ = stair a τ + c := by
  simp only [stair]
  ring

end Real

namespace Braid

open ClosedBraid

variable {k l : ℕ}

/-- The word `(w₁ ⊗ w₂) σ_k^{±1}` on `k + 1 + (l + 1)` strands. -/
def sumWord (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool)) (b : Bool) :
    List (Fin (k + 1 + (l + 1) - 1) × Bool) :=
  w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
    [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)]

/-- The number of letters of `(w₁ ⊗ w₂) σ` performed when the step `q` begins: a turn has the
three steps `w₁`, `w₂`, `σ`. -/
noncomputable def sumSteps (n₁ n₂ : ℕ) (q : ℤ) : ℝ :=
  ((q / 3 : ℤ) : ℝ) * (n₁ + n₂ + 1) +
    if q % 3 = 0 then 0 else if q % 3 = 1 then (n₁ : ℝ) else n₁ + n₂

/-- The depth in the word reached at the angle `θ`. -/
noncomputable def sumDepth (n₁ n₂ : ℕ) (θ : ℝ) : ℝ :=
  Real.stair (sumSteps n₁ n₂) (3 * θ / Real.pi)

section Timing

variable (n₁ n₂ : ℕ)

/-- No letter is performed when a turn begins. -/
theorem sumSteps_zero : sumSteps n₁ n₂ 0 = 0 := by
  simp [sumSteps]

/-- The letters of the first word are performed when the second step begins. -/
theorem sumSteps_one : sumSteps n₁ n₂ 1 = n₁ := by
  simp [sumSteps]

/-- The letters of both words are performed when the third step begins. -/
theorem sumSteps_two : sumSteps n₁ n₂ 2 = n₁ + n₂ := by
  simp [sumSteps]

/-- The whole word is performed when the next turn begins. -/
theorem sumSteps_three : sumSteps n₁ n₂ 3 = n₁ + n₂ + 1 := by
  simp [sumSteps]

/-- Three steps later the whole word is performed once more. -/
theorem sumSteps_add_three (q : ℤ) :
    sumSteps n₁ n₂ (q + 3) = sumSteps n₁ n₂ q + (n₁ + n₂ + 1) := by
  have h1 : (q + 3) / 3 = q / 3 + 1 := by omega
  have h2 : (q + 3) % 3 = q % 3 := by omega
  simp only [sumSteps, h1, h2]
  push_cast
  ring

/-- The depth is a smooth function of the angle. -/
theorem contDiff_sumDepth : ContDiff ℝ ∞ (sumDepth n₁ n₂) :=
  (Real.contDiff_stair _).comp ((contDiff_const.mul contDiff_id).div_const _)

/-- A full turn performs the whole word once. -/
theorem sumDepth_add_two_pi (θ : ℝ) :
    sumDepth n₁ n₂ (θ + 2 * Real.pi) = sumDepth n₁ n₂ θ + (n₁ + n₂ + 1) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 3 * (θ + 2 * Real.pi) / Real.pi = 3 * θ / Real.pi + 2 * ((3 : ℤ) : ℝ) := by
    push_cast
    field_simp
  have h2 : (fun q => sumSteps n₁ n₂ (q + 3)) = fun q => sumSteps n₁ n₂ q + (n₁ + n₂ + 1) :=
    funext fun q => sumSteps_add_three n₁ n₂ q
  rw [sumDepth, sumDepth, h1, ← Real.stair_shift, h2, Real.stair_add_const]

/-- The depth up to the angle `π`: the letters of `w₁` are performed between `π/3` and
`2π/3`. -/
theorem sumDepth_of_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    sumDepth n₁ n₂ θ = n₁ * Real.smoothTransition (3 * θ / Real.pi - 1) := by
  have hpi := Real.pi_pos
  have h := Real.stair_eq (sumSteps n₁ n₂) (q := 0) (τ := 3 * θ / Real.pi)
    (by simp; positivity) (by simp; rw [div_le_iff₀ hpi]; linarith)
  rw [sumDepth, h, zero_add, sumSteps_zero, sumSteps_one]
  simp only [Int.cast_zero, mul_zero, sub_zero, zero_add]

/-- The depth between the angles `2π/3` and `5π/3`: the letters of `w₂` are performed between
`π` and `4π/3`. -/
theorem sumDepth_of_mem_Icc {θ : ℝ} (h0 : 2 * Real.pi / 3 ≤ θ) (h1 : θ ≤ 5 * Real.pi / 3) :
    sumDepth n₁ n₂ θ = n₁ + n₂ * Real.smoothTransition (3 * θ / Real.pi - 3) := by
  have hpi := Real.pi_pos
  have h := Real.stair_eq (sumSteps n₁ n₂) (q := 1) (τ := 3 * θ / Real.pi)
    (by simp; rw [le_div_iff₀ hpi]; linarith) (by simp; rw [div_le_iff₀ hpi]; linarith)
  rw [sumDepth, h, sumSteps_one, show (1 : ℤ) + 1 = 2 from rfl, sumSteps_two, add_sub_cancel_left,
    show 3 * θ / Real.pi - 2 * ((1 : ℤ) : ℝ) - 1 = 3 * θ / Real.pi - 3 by push_cast; ring]

/-- The depth from the angle `4π/3` to the end of the turn: the last letter is performed between
`5π/3` and `2π`. -/
theorem sumDepth_of_ge {θ : ℝ} (h0 : 4 * Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    sumDepth n₁ n₂ θ = n₁ + n₂ + Real.smoothTransition (3 * θ / Real.pi - 5) := by
  have hpi := Real.pi_pos
  have h := Real.stair_eq (sumSteps n₁ n₂) (q := 2) (τ := 3 * θ / Real.pi)
    (by simp; rw [le_div_iff₀ hpi]; linarith) (by simp; rw [div_le_iff₀ hpi]; linarith)
  rw [sumDepth, h, sumSteps_two, show (2 : ℤ) + 1 = 3 from rfl, sumSteps_three,
    add_sub_cancel_left, one_mul,
    show 3 * θ / Real.pi - 2 * ((2 : ℤ) : ℝ) - 1 = 3 * θ / Real.pi - 5 by push_cast; ring]

end Timing

/-- The model loop of the word `(w₁ ⊗ w₂) σ_k^{±1}`: the radius and the height, at the angle
`θ`, of the strand which is in the slot `a` at the angle `0`.  It is the closed braid of the
word with the angle reparametrised, so that the letters of `w₁`, those of `w₂` and the last
letter are performed in three fixed parts of every turn, and with the radius translated, so
that the last letter turns about the point at distance `R` from the axis. -/
noncomputable def sumLoop (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
    (b : Bool) (R : ℝ) (a : Fin (k + 1 + (l + 1))) (θ : ℝ) : ℝ × ℝ :=
  ((strandPos (sumWord w₁ w₂ b) a
      (2 * Real.pi * sumDepth w₁.length w₂.length θ / (w₁.length + w₂.length + 1))).1 +
        (R - (l + 3 / 2)),
    (strandPos (sumWord w₁ w₂ b) a
      (2 * Real.pi * sumDepth w₁.length w₂.length θ / (w₁.length + w₂.length + 1))).2)

/-- The angle of the half turn of the last letter at the angle `θ` of the model loop: `0` up to
`5π/3`, `π/2` at `11π/6`, `π` from `2π` on. -/
noncomputable def sumTurn (θ : ℝ) : ℝ :=
  Real.pi * Real.smoothTransition (Real.smoothTransition (3 * θ / Real.pi - 5))

/-- The place, in the half-plane of radius and height, of the point `p` of the picture plane of
the word `(w₁ ⊗ w₂) σ_k^{±1}` in the model loop: the last letter turns about the point at
distance `R` from the axis. -/
noncomputable def sumPage (k : ℕ) (R : ℝ) (p : ℂ) : ℝ × ℝ :=
  (R + k + 1 / 2 - p.re, -p.im)

variable (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool)) (b : Bool)
  {R : ℝ}

/-- The length of the word `(w₁ ⊗ w₂) σ_k^{±1}`. -/
theorem length_sumWord : (sumWord w₁ w₂ b).length = w₁.length + w₂.length + 1 := by
  simp [sumWord, add_assoc]

/-- In the first turn the depth runs through the word. -/
theorem sumDepth_mem_Icc (n₁ n₂ : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    0 ≤ sumDepth n₁ n₂ θ ∧ sumDepth n₁ n₂ θ ≤ n₁ + n₂ + 1 := by
  have hpi := Real.pi_pos
  have hn₁ : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
  rcases le_total θ Real.pi with h | h
  · rw [sumDepth_of_le n₁ n₂ h0 h]
    have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 1)
    have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 1)
    constructor <;> nlinarith
  · rcases le_total θ (5 * Real.pi / 3) with h' | h'
    · rw [sumDepth_of_mem_Icc n₁ n₂ (by linarith) h']
      have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 3)
      have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 3)
      constructor <;> nlinarith
    · rw [sumDepth_of_ge n₁ n₂ (by linarith) h1]
      have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 5)
      have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 5)
      constructor <;> linarith

/-- In the first turn the model loop follows the geometric braid of the word down to the depth
of the angle. -/
theorem sumLoop_eq_sumPage (a : Fin (k + 1 + (l + 1))) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 2 * Real.pi) :
    sumLoop w₁ w₂ b R a θ =
      sumPage k R (strand (sumWord w₁ w₂ b) a (sumDepth w₁.length w₂.length θ)) := by
  have hpi := Real.pi_pos
  obtain ⟨hd0, hd1⟩ := sumDepth_mem_Icc w₁.length w₂.length h0 h1
  have hL : (0 : ℝ) < (w₁.length : ℝ) + w₂.length + 1 := by positivity
  have hΨ0 : 0 ≤ 2 * Real.pi * sumDepth w₁.length w₂.length θ /
      ((w₁.length : ℝ) + w₂.length + 1) := by positivity
  have hΨ1 : 2 * Real.pi * sumDepth w₁.length w₂.length θ /
      ((w₁.length : ℝ) + w₂.length + 1) ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hL]
    nlinarith
  have hdepth : ((sumWord w₁ w₂ b).length : ℝ) *
      (2 * Real.pi * sumDepth w₁.length w₂.length θ / ((w₁.length : ℝ) + w₂.length + 1) /
        (2 * Real.pi)) = sumDepth w₁.length w₂.length θ := by
    rw [length_sumWord]
    push_cast
    field_simp
  rw [sumLoop, strandPos_of_mem_Icc _ a hΨ0 hΨ1, hdepth]
  simp only [pagePos, sumPage]
  refine Prod.ext ?_ rfl
  simp only
  push_cast
  ring

/-! ### The three parts of the word -/

/-- Down to the depth of `w₁` a strand of `(w₁ ⊗ w₂) σ` is a strand of `w₁`, moved to the first
block. -/
theorem strand_sumWord_of_le (a : Fin (k + 1 + (l + 1))) {t : ℝ} (ht : t ≤ w₁.length) :
    strand (sumWord w₁ w₂ b) a t = strand (w₁.map (shiftLetter 0 (by omega))) a t := by
  rw [sumWord, strand_append_of_le _ _ a (by
    rw [List.length_append, List.length_map, List.length_map]
    push_cast
    have : (0 : ℝ) ≤ w₂.length := Nat.cast_nonneg _
    linarith), strand_append_of_le _ _ a (by rwa [List.length_map])]

/-- Between the depths of `w₁` and of `w₁ ⊗ w₂` a strand of `(w₁ ⊗ w₂) σ` is a strand of `w₂`,
moved to the second block. -/
theorem strand_sumWord_of_mem_Icc (a : Fin (k + 1 + (l + 1))) {t : ℝ} (h0 : (w₁.length : ℝ) ≤ t)
    (h1 : t ≤ w₁.length + w₂.length) :
    strand (sumWord w₁ w₂ b) a t = strand (w₂.map (shiftLetter (k + 1) (by omega)))
      (strandPerm (w₁.map (shiftLetter 0 (by omega))) a) (t - w₁.length) := by
  rw [sumWord, strand_append_of_le _ _ a (by
    rw [List.length_append, List.length_map, List.length_map]
    push_cast
    exact h1), strand_append_of_ge _ _ a (by rwa [List.length_map]), List.length_map]

/-- From the depth of `w₁ ⊗ w₂` on a strand of `(w₁ ⊗ w₂) σ` makes the half turn of the last
letter. -/
theorem strand_sumWord_of_ge (a : Fin (k + 1 + (l + 1))) {t : ℝ}
    (h0 : (w₁.length : ℝ) + w₂.length ≤ t) :
    strand (sumWord w₁ w₂ b) a t =
      halfTurn ((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)
        (strandPerm (w₂.map (shiftLetter (k + 1) (by omega)))
          (strandPerm (w₁.map (shiftLetter 0 (by omega))) a)) (t - (w₁.length + w₂.length)) := by
  rw [sumWord, strand_append_of_ge _ _ a (by
    rw [List.length_append, List.length_map, List.length_map]
    push_cast
    exact h0), strand_singleton, strandPerm_append, Equiv.Perm.mul_apply, List.length_append,
    List.length_map, List.length_map]
  push_cast
  rfl

/-- The permutation of the strands of `(w₁ ⊗ w₂) σ`: that of `w₁` on the first block, that of
`w₂` on the second, then the transposition of the last letter. -/
theorem strandPerm_sumWord (a : Fin (k + 1 + (l + 1))) :
    strandPerm (sumWord w₁ w₂ b) a =
      BraidGroup.adjSwap (k + 1 + (l + 1)) (⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1))
        (strandPerm (w₂.map (shiftLetter (k + 1) (by omega)))
          (strandPerm (w₁.map (shiftLetter 0 (by omega))) a)) := by
  rw [sumWord, strandPerm_append, strandPerm_append, strandPerm_cons, strandPerm_nil, one_mul,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

end Braid
