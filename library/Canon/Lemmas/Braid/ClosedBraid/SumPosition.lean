import Canon.Lemmas.Braid.ClosedBraid.SumLoop

/-!
# The model loop of `(w₁ ⊗ w₂) σ_k^{±1}` is in position for the sum

One turn of the model loop `Braid.sumLoop w₁ w₂ b R` (see `Canon.Lemmas.Braid.ClosedBraid.SumLoop`)
against the sphere of radius `√(R² + 1/4)` about the origin, for `l + 1 < R`:

* the strands of the first block which the last letter does not move stay outside the sphere,
  those of the second block stay inside (`Braid.sq_lt_sumLoop_of_le`,
  `Braid.sumLoop_sq_lt_of_lt`);
* the two strands which the last letter exchanges are on their side up to the angle `4π/3`
  (`Braid.sq_lt_sumLoop_of_le_of_le`, `Braid.sumLoop_sq_lt_of_lt_of_le`) and then make the half
  turn about the point at distance `R` from the axis, in the opposite directions
  (`Braid.sumLoop_of_le_of_lt`, `Braid.sumLoop_of_lt_of_le`);
* the strands of a block, and the slots in which they arrive, do not depend on the word of the
  other block (`Braid.sumLoop_eq_of_le`, `Braid.sumLoop_eq_of_lt`).
-/

namespace Braid

open ClosedBraid

variable {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
  (b : Bool) {R : ℝ}

/-! ### The strands of the first block -/

/-- The slot in which a strand of the first block arrives after a turn: the slot given by `w₁`,
unless that is the last slot of the block, from which the last letter moves it to the second
block. -/
theorem strandPerm_sumWord_val_of_eq {a : Fin (k + 1 + (l + 1))} {j : Fin (k + 1)}
    (hj : a.val = j.val) :
    (strandPerm (sumWord w₁ w₂ b) a).val =
      if (strandPerm w₁ j).val = k then k + 1 else (strandPerm w₁ j).val := by
  have hρ := (strandPerm_map_shiftLetter_val 0 (N := k + 1 + (l + 1)) (by omega) w₁
    (a := a) (j := j) (by rw [hj, zero_add])).trans (zero_add _)
  have hlt := (strandPerm w₁ j).isLt
  rw [strandPerm_sumWord, strandPerm_map_shiftLetter_of_notMem (k + 1) (by omega) w₂
    (Or.inl (by omega))]
  split_ifs with h
  · rw [adjSwap_val_left _ (by rw [hρ, h])]
  · rw [adjSwap_val_other _ (by rw [hρ]; exact h) (by rw [hρ]; show _ ≠ k + 1; omega), hρ]

/-- A strand of the first block during a turn, as long as the last letter does not move it:
it follows its strand of the geometric braid of `w₁` between the angles `π/3` and `2π/3`, and
rests before and after. -/
theorem sumLoop_of_eq {a : Fin (k + 1 + (l + 1))} {j : Fin (k + 1)} (hj : a.val = j.val)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi)
    (h : θ ≤ 4 * Real.pi / 3 ∨ (strandPerm w₁ j).val ≠ k) :
    sumLoop w₁ w₂ b R a θ = sumPage k R
      (strand w₁ j (w₁.length * Real.smoothTransition (3 * θ / Real.pi - 1))) := by
  have hpi := Real.pi_pos
  have hn₁ : (0 : ℝ) ≤ w₁.length := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ w₂.length := Nat.cast_nonneg _
  have ha0 : a.val = 0 + j.val := by rw [hj, zero_add]
  have hρ := (strandPerm_map_shiftLetter_val 0 (N := k + 1 + (l + 1)) (by omega) w₁ ha0).trans
    (zero_add _)
  have hlt := (strandPerm w₁ j).isLt
  rw [sumLoop_eq_sumPage w₁ w₂ b a h0 h1]
  congr 1
  rcases le_total θ (2 * Real.pi / 3) with hA | hA
  · have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 1)
    rw [sumDepth_of_le _ _ h0 (by linarith),
      strand_sumWord_of_le w₁ w₂ b a (by nlinarith),
      strand_map_shiftLetter 0 (by omega) w₁ ha0, Nat.cast_zero, zero_add]
  · have hone : Real.smoothTransition (3 * θ / Real.pi - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ hpi]
        linarith)
    rw [hone, mul_one, strand_length]
    by_cases hB : θ ≤ 4 * Real.pi / 3
    · have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 3)
      have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 3)
      rw [sumDepth_of_mem_Icc _ _ hA (by linarith),
        strand_sumWord_of_mem_Icc w₁ w₂ b a (by nlinarith) (by nlinarith),
        strand_map_shiftLetter_of_notMem (k + 1) (by omega) w₂ (Or.inl (by omega)), hρ]
    · have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 5)
      have hne := h.resolve_left hB
      rw [sumDepth_of_ge _ _ (le_of_lt (not_le.1 hB)) h1,
        strand_sumWord_of_ge w₁ w₂ b a (by linarith),
        strandPerm_map_shiftLetter_of_notMem (k + 1) (by omega) w₂ (Or.inl (by omega)),
        halfTurn_other _ (by rw [hρ]; exact hne) (by rw [hρ]; show _ ≠ k + 1; omega), hρ]

/-- The strand of the first block which the last letter moves to the second block, from the
angle `4π/3` on: it rests in the last slot of the first block and then makes the half turn of
the letter about the point at distance `R` from the axis. -/
theorem sumLoop_of_eq_of_eq {a : Fin (k + 1 + (l + 1))} {j : Fin (k + 1)} (hj : a.val = j.val)
    (hk : (strandPerm w₁ j).val = k) {θ : ℝ} (h0 : 4 * Real.pi / 3 ≤ θ)
    (h1 : θ ≤ 2 * Real.pi) :
    sumLoop w₁ w₂ b R a θ = (R + Real.cos (sumTurn θ) / 2,
      bif b then -(Real.sin (sumTurn θ) / 2) else Real.sin (sumTurn θ) / 2) := by
  have hpi := Real.pi_pos
  have hρ := ((strandPerm_map_shiftLetter_val 0 (N := k + 1 + (l + 1)) (by omega) w₁
    (a := a) (j := j) (by rw [hj, zero_add])).trans (zero_add _)).trans hk
  have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 5)
  rw [sumLoop_eq_sumPage w₁ w₂ b a (by linarith) h1, sumDepth_of_ge _ _ h0 h1,
    strand_sumWord_of_ge w₁ w₂ b a (by linarith),
    strandPerm_map_shiftLetter_of_notMem (k + 1) (by omega) w₂ (Or.inl (by omega)),
    add_sub_cancel_left, sumPage,
    halfTurn_left_re_eq _ (show _ = k from hρ), halfTurn_left_im _ (show _ = k from hρ)]
  refine Prod.ext ?_ ?_
  · simp only [sumTurn]
    ring
  · simp only [sumTurn, crossBump]
    cases b <;> simp

/-! ### The strands of the second block -/

/-- The slot in which a strand of the second block arrives after a turn: the slot given by `w₂`,
unless that is the first slot of the block, from which the last letter moves it to the first
block. -/
theorem strandPerm_sumWord_val_of_eq_add {a : Fin (k + 1 + (l + 1))} {j : Fin (l + 1)}
    (hj : a.val = k + 1 + j.val) :
    (strandPerm (sumWord w₁ w₂ b) a).val =
      if (strandPerm w₂ j).val = 0 then k else k + 1 + (strandPerm w₂ j).val := by
  have ha : strandPerm (w₁.map (shiftLetter 0 (by omega))) a = a :=
    strandPerm_map_shiftLetter_of_notMem 0 (by omega) w₁ (Or.inr (by omega))
  have hρ := strandPerm_map_shiftLetter_val (k + 1) (N := k + 1 + (l + 1)) le_rfl w₂ hj
  rw [strandPerm_sumWord, ha]
  split_ifs with h
  · rw [adjSwap_val_right _ (by rw [hρ, h])]
  · rw [adjSwap_val_other _ (by rw [hρ]; show _ ≠ k; omega) (by rw [hρ]; show _ ≠ k + 1; omega),
      hρ]

/-- A strand of the second block during a turn, as long as the last letter does not move it:
it rests, follows its strand of the geometric braid of `w₂` between the angles `π` and `4π/3`,
and rests again. -/
theorem sumLoop_of_eq_add {a : Fin (k + 1 + (l + 1))} {j : Fin (l + 1)}
    (hj : a.val = k + 1 + j.val) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi)
    (h : θ ≤ 4 * Real.pi / 3 ∨ (strandPerm w₂ j).val ≠ 0) :
    sumLoop w₁ w₂ b R a θ = sumPage k R (((k + 1 : ℕ) : ℂ) +
      strand w₂ j (w₂.length * Real.smoothTransition (3 * θ / Real.pi - 3))) := by
  have hpi := Real.pi_pos
  have hn₁ : (0 : ℝ) ≤ w₁.length := Nat.cast_nonneg _
  have hn₂ : (0 : ℝ) ≤ w₂.length := Nat.cast_nonneg _
  have ha : strandPerm (w₁.map (shiftLetter 0 (by omega))) a = a :=
    strandPerm_map_shiftLetter_of_notMem 0 (by omega) w₁ (Or.inr (by omega))
  have hρ := strandPerm_map_shiftLetter_val (k + 1) (N := k + 1 + (l + 1)) le_rfl w₂ hj
  have hlt := (strandPerm w₂ j).isLt
  rw [sumLoop_eq_sumPage w₁ w₂ b a h0 h1]
  congr 1
  rcases le_total θ (2 * Real.pi / 3) with hA | hA
  · have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 1)
    have hzero : Real.smoothTransition (3 * θ / Real.pi - 3) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_iff₀ hpi]
        linarith)
    rw [sumDepth_of_le _ _ h0 (by linarith),
      strand_sumWord_of_le w₁ w₂ b a (by nlinarith),
      strand_map_shiftLetter_of_notMem 0 (by omega) w₁ (Or.inr (by omega)), hzero, mul_zero,
      strand_zero, hj]
    push_cast
    ring
  · by_cases hB : θ ≤ 4 * Real.pi / 3
    · have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 3)
      have hS1 := Real.smoothTransition.le_one (3 * θ / Real.pi - 3)
      rw [sumDepth_of_mem_Icc _ _ hA (by linarith),
        strand_sumWord_of_mem_Icc w₁ w₂ b a (by nlinarith) (by nlinarith), ha,
        strand_map_shiftLetter (k + 1) le_rfl w₂ hj, add_sub_cancel_left]
    · have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 5)
      have hne := h.resolve_left hB
      have hone : Real.smoothTransition (3 * θ / Real.pi - 3) = 1 :=
        Real.smoothTransition.one_of_one_le (by
          rw [le_sub_iff_add_le, le_div_iff₀ hpi]
          linarith)
      rw [hone, mul_one, strand_length, sumDepth_of_ge _ _ (le_of_lt (not_le.1 hB)) h1,
        strand_sumWord_of_ge w₁ w₂ b a (by linarith), ha,
        halfTurn_other _ (by rw [hρ]; show _ ≠ k; omega) (by rw [hρ]; show _ ≠ k + 1; omega), hρ]
      push_cast
      ring

/-- The strand of the second block which the last letter moves to the first block, from the
angle `4π/3` on: it rests in the first slot of the second block and then makes the half turn of
the letter about the point at distance `R` from the axis. -/
theorem sumLoop_of_eq_add_of_eq {a : Fin (k + 1 + (l + 1))} {j : Fin (l + 1)}
    (hj : a.val = k + 1 + j.val) (hk : (strandPerm w₂ j).val = 0) {θ : ℝ}
    (h0 : 4 * Real.pi / 3 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    sumLoop w₁ w₂ b R a θ = (R - Real.cos (sumTurn θ) / 2,
      bif b then Real.sin (sumTurn θ) / 2 else -(Real.sin (sumTurn θ) / 2)) := by
  have hpi := Real.pi_pos
  have ha : strandPerm (w₁.map (shiftLetter 0 (by omega))) a = a :=
    strandPerm_map_shiftLetter_of_notMem 0 (by omega) w₁ (Or.inr (by omega))
  have hρ := strandPerm_map_shiftLetter_val (k + 1) (N := k + 1 + (l + 1)) le_rfl w₂ hj
  rw [hk, add_zero] at hρ
  have hS0 := Real.smoothTransition.nonneg (3 * θ / Real.pi - 5)
  rw [sumLoop_eq_sumPage w₁ w₂ b a (by linarith) h1, sumDepth_of_ge _ _ h0 h1,
    strand_sumWord_of_ge w₁ w₂ b a (by linarith), ha, add_sub_cancel_left, sumPage,
    halfTurn_right_re_eq _ (show _ = k + 1 from hρ), halfTurn_right_im _ (show _ = k + 1 from hρ)]
  refine Prod.ext ?_ ?_
  · simp only [sumTurn]
    ring
  · simp only [sumTurn, crossBump]
    cases b <;> simp

/-! ### Inside and outside the sphere -/

/-- A point of the picture plane in the first block is placed outside the sphere. -/
theorem sq_lt_sumPage (hR : 0 < R) {p : ℂ} (hp : p.re ≤ k) :
    R ^ 2 + 1 / 4 < (sumPage k R p).1 ^ 2 + (sumPage k R p).2 ^ 2 := by
  simp only [sumPage]
  nlinarith [sq_nonneg p.im, sq_nonneg ((k : ℝ) - p.re)]

/-- A point of the picture plane in the second block is placed inside the sphere. -/
theorem sumPage_sq_lt (hR : (l : ℝ) + 1 < R) {p : ℂ} (h0 : 0 ≤ p.re) (h1 : p.re ≤ l)
    (him : |p.im| ≤ 1 / 2) :
    (sumPage k R (((k + 1 : ℕ) : ℂ) + p)).1 ^ 2 + (sumPage k R (((k + 1 : ℕ) : ℂ) + p)).2 ^ 2 <
      R ^ 2 + 1 / 4 := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  obtain ⟨him0, him1⟩ := abs_le.1 him
  simp only [sumPage, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im]
  push_cast
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-! ### One turn, in position for the sum -/

/-- A strand of the first block arrives in the first block, or in the first slot of the second
block. -/
theorem strandPerm_sumWord_val_of_le {a : Fin (k + 1 + (l + 1))} (ha : a.val ≤ k)
    (h : k < (strandPerm (sumWord w₁ w₂ b) a).val) :
    (strandPerm (sumWord w₁ w₂ b) a).val = k + 1 := by
  have hj := strandPerm_sumWord_val_of_eq w₁ w₂ b (a := a)
    (j := (⟨a.val, by omega⟩ : Fin (k + 1))) rfl
  have hlt := (strandPerm w₁ (⟨a.val, by omega⟩ : Fin (k + 1))).isLt
  split_ifs at hj with hk <;> omega

/-- A strand of the second block arrives in the second block, or in the last slot of the first
block. -/
theorem strandPerm_sumWord_val_of_lt {a : Fin (k + 1 + (l + 1))} (ha : k < a.val)
    (h : (strandPerm (sumWord w₁ w₂ b) a).val ≤ k) :
    (strandPerm (sumWord w₁ w₂ b) a).val = k := by
  have hj := strandPerm_sumWord_val_of_eq_add w₁ w₂ b (a := a)
    (j := (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))) (by simp only; omega)
  split_ifs at hj with hk <;> omega

/-- A strand which stays in the first block stays outside the sphere of radius `√(R² + 1/4)`
about the origin. -/
theorem sq_lt_sumLoop_of_le (hR : (l : ℝ) + 1 < R) {a : Fin (k + 1 + (l + 1))} (ha : a.val ≤ k)
    (h : (strandPerm (sumWord w₁ w₂ b) a).val ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    R ^ 2 + 1 / 4 < (sumLoop w₁ w₂ b R a θ).1 ^ 2 + (sumLoop w₁ w₂ b R a θ).2 ^ 2 := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hj := strandPerm_sumWord_val_of_eq w₁ w₂ b (a := a)
    (j := (⟨a.val, by omega⟩ : Fin (k + 1))) rfl
  have hne : (strandPerm w₁ (⟨a.val, by omega⟩ : Fin (k + 1))).val ≠ k := by
    intro hk
    rw [if_pos hk] at hj
    omega
  rw [sumLoop_of_eq w₁ w₂ b (j := (⟨a.val, by omega⟩ : Fin (k + 1))) rfl hθ.1 hθ.2 (Or.inr hne)]
  refine sq_lt_sumPage (by linarith) ?_
  have := (strand_re_mem w₁ (⟨a.val, by omega⟩ : Fin (k + 1))
    (w₁.length * Real.smoothTransition (3 * θ / Real.pi - 1))).2
  push_cast at this
  linarith

/-- A strand which stays in the second block stays inside the sphere of radius `√(R² + 1/4)`
about the origin. -/
theorem sumLoop_sq_lt_of_lt (hR : (l : ℝ) + 1 < R) {a : Fin (k + 1 + (l + 1))} (ha : k < a.val)
    (h : k < (strandPerm (sumWord w₁ w₂ b) a).val) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    (sumLoop w₁ w₂ b R a θ).1 ^ 2 + (sumLoop w₁ w₂ b R a θ).2 ^ 2 < R ^ 2 + 1 / 4 := by
  have hj := strandPerm_sumWord_val_of_eq_add w₁ w₂ b (a := a)
    (j := (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))) (by simp only; omega)
  have hne : (strandPerm w₂ (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))).val ≠ 0 := by
    intro hk
    rw [if_pos hk] at hj
    omega
  rw [sumLoop_of_eq_add w₁ w₂ b (j := (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1)))
    (by simp only; omega) hθ.1 hθ.2 (Or.inr hne)]
  have hre := strand_re_mem w₂ (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))
    (w₂.length * Real.smoothTransition (3 * θ / Real.pi - 3))
  refine sumPage_sq_lt hR hre.1 ?_ (strand_abs_im_le w₂ _ _)
  have := hre.2
  push_cast at this
  linarith

/-- Up to the angle `4π/3` every strand of the first block is outside the sphere. -/
theorem sq_lt_sumLoop_of_le_of_le (hR : (l : ℝ) + 1 < R) {a : Fin (k + 1 + (l + 1))}
    (ha : a.val ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (4 * Real.pi / 3)) :
    R ^ 2 + 1 / 4 < (sumLoop w₁ w₂ b R a θ).1 ^ 2 + (sumLoop w₁ w₂ b R a θ).2 ^ 2 := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [sumLoop_of_eq w₁ w₂ b (j := (⟨a.val, by omega⟩ : Fin (k + 1))) rfl hθ.1
    (by linarith [hθ.2]) (Or.inl hθ.2)]
  refine sq_lt_sumPage (by linarith) ?_
  have := (strand_re_mem w₁ (⟨a.val, by omega⟩ : Fin (k + 1))
    (w₁.length * Real.smoothTransition (3 * θ / Real.pi - 1))).2
  push_cast at this
  linarith

/-- Up to the angle `4π/3` every strand of the second block is inside the sphere. -/
theorem sumLoop_sq_lt_of_lt_of_le (hR : (l : ℝ) + 1 < R) {a : Fin (k + 1 + (l + 1))}
    (ha : k < a.val) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (4 * Real.pi / 3)) :
    (sumLoop w₁ w₂ b R a θ).1 ^ 2 + (sumLoop w₁ w₂ b R a θ).2 ^ 2 < R ^ 2 + 1 / 4 := by
  have hpi := Real.pi_pos
  rw [sumLoop_of_eq_add w₁ w₂ b (j := (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1)))
    (by simp only; omega) hθ.1 (by linarith [hθ.2]) (Or.inl hθ.2)]
  have hre := strand_re_mem w₂ (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))
    (w₂.length * Real.smoothTransition (3 * θ / Real.pi - 3))
  refine sumPage_sq_lt hR hre.1 ?_ (strand_abs_im_le w₂ _ _)
  have := hre.2
  push_cast at this
  linarith

/-- The strand which leaves the first block, from the angle `4π/3` on: the half turn about the
point at distance `R` from the axis, from the radius `R + 1/2` to the radius `R - 1/2`. -/
theorem sumLoop_of_le_of_lt {a : Fin (k + 1 + (l + 1))} (ha : a.val ≤ k)
    (h : k < (strandPerm (sumWord w₁ w₂ b) a).val) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi)) :
    sumLoop w₁ w₂ b R a θ = (R + Real.cos (sumTurn θ) / 2,
      bif b then -(Real.sin (sumTurn θ) / 2) else Real.sin (sumTurn θ) / 2) := by
  have hj := strandPerm_sumWord_val_of_eq w₁ w₂ b (a := a)
    (j := (⟨a.val, by omega⟩ : Fin (k + 1))) rfl
  have hk : (strandPerm w₁ (⟨a.val, by omega⟩ : Fin (k + 1))).val = k := by
    by_contra hk
    rw [if_neg hk] at hj
    have hlt := (strandPerm w₁ (⟨a.val, by omega⟩ : Fin (k + 1))).isLt
    omega
  exact sumLoop_of_eq_of_eq w₁ w₂ b rfl hk hθ.1 hθ.2

/-- The strand which leaves the second block, from the angle `4π/3` on: the half turn about the
point at distance `R` from the axis, from the radius `R - 1/2` to the radius `R + 1/2`. -/
theorem sumLoop_of_lt_of_le {a : Fin (k + 1 + (l + 1))} (ha : k < a.val)
    (h : (strandPerm (sumWord w₁ w₂ b) a).val ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi)) :
    sumLoop w₁ w₂ b R a θ = (R - Real.cos (sumTurn θ) / 2,
      bif b then Real.sin (sumTurn θ) / 2 else -(Real.sin (sumTurn θ) / 2)) := by
  have hj := strandPerm_sumWord_val_of_eq_add w₁ w₂ b (a := a)
    (j := (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))) (by simp only; omega)
  have hk : (strandPerm w₂ (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))).val = 0 := by
    by_contra hk
    rw [if_neg hk] at hj
    omega
  exact sumLoop_of_eq_add_of_eq w₁ w₂ b (by simp only; omega) hk hθ.1 hθ.2

/-! ### Independence of the other block -/

/-- The strands of the first block do not depend on the second block: neither the slots in
which they arrive, nor their turn of the model loop. -/
theorem sumLoop_eq_of_le {l' : ℕ} (w₂' : List (Fin (l' + 1 - 1) × Bool))
    {a : Fin (k + 1 + (l + 1))} {a' : Fin (k + 1 + (l' + 1))} (haa' : a.val = a'.val)
    (ha : a.val ≤ k) :
    (strandPerm (sumWord w₁ w₂ b) a).val = (strandPerm (sumWord w₁ w₂' b) a').val ∧
      ∀ θ ∈ Set.Icc 0 (2 * Real.pi), sumLoop w₁ w₂ b R a θ = sumLoop w₁ w₂' b R a' θ := by
  have hj : a.val = (⟨a.val, by omega⟩ : Fin (k + 1)).val := rfl
  have hj' : a'.val = (⟨a.val, by omega⟩ : Fin (k + 1)).val := haa'.symm
  refine ⟨by rw [strandPerm_sumWord_val_of_eq w₁ w₂ b hj,
    strandPerm_sumWord_val_of_eq w₁ w₂' b hj'], fun θ hθ => ?_⟩
  by_cases h : θ ≤ 4 * Real.pi / 3 ∨ (strandPerm w₁ (⟨a.val, by omega⟩ : Fin (k + 1))).val ≠ k
  · rw [sumLoop_of_eq w₁ w₂ b hj hθ.1 hθ.2 h, sumLoop_of_eq w₁ w₂' b hj' hθ.1 hθ.2 h]
  · rw [not_or, not_le, not_not] at h
    rw [sumLoop_of_eq_of_eq w₁ w₂ b hj h.2 h.1.le hθ.2,
      sumLoop_of_eq_of_eq w₁ w₂' b hj' h.2 h.1.le hθ.2]

/-- The place in the model loop of a point of the second block does not depend on the first
block. -/
theorem sumPage_natCast_add (k : ℕ) (R : ℝ) (p : ℂ) :
    sumPage k R (((k + 1 : ℕ) : ℂ) + p) = (R - 1 / 2 - p.re, -p.im) := by
  simp only [sumPage, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    zero_add]
  refine Prod.ext ?_ rfl
  push_cast
  ring

/-- The strands of the second block do not depend on the first block: neither the slots in
which they arrive, counted in their block, nor their turn of the model loop. -/
theorem sumLoop_eq_of_lt {k' : ℕ} (w₁' : List (Fin (k' + 1 - 1) × Bool))
    {a : Fin (k + 1 + (l + 1))} {a' : Fin (k' + 1 + (l + 1))} (haa' : a.val + k' = a'.val + k)
    (ha : k < a.val) :
    ((strandPerm (sumWord w₁ w₂ b) a).val + k' = (strandPerm (sumWord w₁' w₂ b) a').val + k) ∧
      ∀ θ ∈ Set.Icc 0 (2 * Real.pi), sumLoop w₁ w₂ b R a θ = sumLoop w₁' w₂ b R a' θ := by
  have hj : a.val = k + 1 + (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1)).val := by
    simp only
    omega
  have hj' : a'.val = k' + 1 + (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1)).val := by
    simp only
    omega
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [strandPerm_sumWord_val_of_eq_add w₁ w₂ b hj,
      strandPerm_sumWord_val_of_eq_add w₁' w₂ b hj']
    split_ifs <;> omega
  · by_cases h : θ ≤ 4 * Real.pi / 3 ∨
        (strandPerm w₂ (⟨a.val - (k + 1), by omega⟩ : Fin (l + 1))).val ≠ 0
    · rw [sumLoop_of_eq_add w₁ w₂ b hj hθ.1 hθ.2 h, sumLoop_of_eq_add w₁' w₂ b hj' hθ.1 hθ.2 h,
        sumPage_natCast_add, sumPage_natCast_add]
    · rw [not_or, not_le, not_not] at h
      rw [sumLoop_of_eq_add_of_eq w₁ w₂ b hj h.2 h.1.le hθ.2,
        sumLoop_of_eq_add_of_eq w₁' w₂ b hj' h.2 h.1.le hθ.2]

end Braid
