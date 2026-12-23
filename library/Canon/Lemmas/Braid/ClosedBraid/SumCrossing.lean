import Canon.Lemmas.Braid.ClosedBraid.SumCut
import Canon.Lemmas.Braid.ClosedBraid.SumPosition
import Canon.Lemmas.Braid.ClosedBraid.SumLoopConf
import Canon.Lemmas.Braid.ClosedBraid.SumTurn

/-!
# The model loop of `(w₁ ⊗ w₂) σ_k^{±1}` is in sum position

The permutation of the strands of the word `Braid.sumWord w₁ w₂ b` moves exactly one strand of
the first block to the second block and exactly one strand of the second block to the first
(`Braid.IsSumCrossing`, `Braid.exists_isSumCrossing`).  For `l + 1 < R` the model loop
`Braid.sumLoop w₁ w₂ b R` is in sum position (`Braid.IsSumLoop`) at the sphere of radius
`√(R² + 1/4)` about the origin, with these two strands as the crossing strands and `11π/6` as
the crossing angle (`Braid.IsSumCrossing.isSumLoop`).
-/

namespace Braid

open ClosedBraid

variable {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
  (b : Bool) {R : ℝ}

/-- The crossing strands of the word `(w₁ ⊗ w₂) σ_k^{±1}`: `a₁` is the strand of the first block
that arrives in the second block, and `a₂` the strand of the second block that arrives in the
first. -/
structure IsSumCrossing (a₁ a₂ : Fin (k + 1 + (l + 1))) : Prop where
  /-- The first crossing strand starts in the first block. -/
  val_left_le : a₁.val ≤ k
  /-- The first crossing strand arrives in the first slot of the second block. -/
  apply_left : (strandPerm (sumWord w₁ w₂ b) a₁).val = k + 1
  /-- The second crossing strand starts in the second block. -/
  lt_val_right : k < a₂.val
  /-- The second crossing strand arrives in the last slot of the first block. -/
  apply_right : (strandPerm (sumWord w₁ w₂ b) a₂).val = k

/-- The word `(w₁ ⊗ w₂) σ_k^{±1}` has crossing strands: the strand which `w₁` brings to the last
slot of the first block, and the strand which `w₂` brings to the first slot of the second. -/
theorem exists_isSumCrossing : ∃ a₁ a₂ : Fin (k + 1 + (l + 1)), IsSumCrossing w₁ w₂ b a₁ a₂ := by
  have h1 : (strandPerm w₁ ((strandPerm w₁)⁻¹ ⟨k, by omega⟩)).val = k := by
    simp
  have h2 : (strandPerm w₂ ((strandPerm w₂)⁻¹ ⟨0, by omega⟩)).val = 0 := by
    simp
  have hlt₁ := ((strandPerm w₁)⁻¹ ⟨k, by omega⟩).isLt
  have hlt₂ := ((strandPerm w₂)⁻¹ ⟨0, by omega⟩).isLt
  refine ⟨⟨((strandPerm w₁)⁻¹ ⟨k, by omega⟩).val, by omega⟩,
    ⟨k + 1 + ((strandPerm w₂)⁻¹ ⟨0, by omega⟩).val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only
    omega
  · rw [strandPerm_sumWord_val_of_eq w₁ w₂ b (j := (strandPerm w₁)⁻¹ ⟨k, by omega⟩) rfl,
      if_pos h1]
  · simp only
    omega
  · rw [strandPerm_sumWord_val_of_eq_add w₁ w₂ b (j := (strandPerm w₂)⁻¹ ⟨0, by omega⟩) rfl,
      if_pos h2]

variable {w₁ w₂ b}

/-- **The model loop is in sum position.**  For `l + 1 < R` the model loop of the word
`(w₁ ⊗ w₂) σ_k^{±1}` is in sum position at the sphere of radius `√(R² + 1/4)` about the origin:
the two crossing strands of the word are on the sphere exactly in the middle of the half turn of
the last letter, at the angle `11π/6`, and cross it there; the other strands of the first block
stay outside the sphere and those of the second block inside. -/
theorem IsSumCrossing.isSumLoop {a₁ a₂ : Fin (k + 1 + (l + 1))}
    (h : IsSumCrossing w₁ w₂ b a₁ a₂) (hR : (l : ℝ) + 1 < R) :
    IsSumLoop (strandPerm (sumWord w₁ w₂ b)) (fun a θ => (sumLoop w₁ w₂ b R a θ).1)
      (fun a θ => (sumLoop w₁ w₂ b R a θ).2) (Real.sqrt (R ^ 2 + 1 / 4))
      (11 * Real.pi / 6) a₁ a₂ := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hR0 : 0 < R := by linarith
  have hρ : Real.sqrt (R ^ 2 + 1 / 4) ^ 2 = R ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have hk1 : k < (strandPerm (sumWord w₁ w₂ b) a₁).val := by
    rw [h.apply_left]
    omega
  have hk2 : (strandPerm (sumWord w₁ w₂ b) a₂).val ≤ k := h.apply_right.le
  -- the distance from the origin of the two crossing strands during the half turn
  have hq1 : ∀ θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi),
      (sumLoop w₁ w₂ b R a₁ θ).1 ^ 2 + (sumLoop w₁ w₂ b R a₁ θ).2 ^ 2 =
        R ^ 2 + 1 / 4 + R * Real.cos (sumTurn θ) := by
    intro θ hθ
    rw [sumLoop_of_le_of_lt w₁ w₂ b h.val_left_le hk1 hθ]
    have hsc := Real.sin_sq_add_cos_sq (sumTurn θ)
    cases b <;> simp only [cond_true, cond_false] <;> nlinarith
  have hq2 : ∀ θ ∈ Set.Icc (4 * Real.pi / 3) (2 * Real.pi),
      (sumLoop w₁ w₂ b R a₂ θ).1 ^ 2 + (sumLoop w₁ w₂ b R a₂ θ).2 ^ 2 =
        R ^ 2 + 1 / 4 - R * Real.cos (sumTurn θ) := by
    intro θ hθ
    rw [sumLoop_of_lt_of_le w₁ w₂ b h.lt_val_right hk2 hθ]
    have hsc := Real.sin_sq_add_cos_sq (sumTurn θ)
    cases b <;> simp only [cond_true, cond_false] <;> nlinarith
  have hcos : ∀ θ, Real.cos (sumTurn θ) = 0 ↔ θ = 11 * Real.pi / 6 := by
    intro θ
    constructor
    · intro h0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (cos_sumTurn_pos hlt).ne' h0
      · exact (cos_sumTurn_neg hgt).ne h0
    · rintro rfl
      rw [sumTurn_crossing, Real.cos_pi_div_two]
  have hnhds : Set.Ioo (4 * Real.pi / 3) (2 * Real.pi) ∈ nhds (11 * Real.pi / 6) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hd : HasDerivAt (fun θ => Real.cos (sumTurn θ)) (-12) (11 * Real.pi / 6) := by
    have := hasDerivAt_sumTurn.cos
    rwa [sumTurn_crossing, Real.sin_pi_div_two, neg_one_mul] at this
  refine ⟨isConfLoop_sumLoop w₁ w₂ b hR, ⟨by positivity, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h12
    have h1 := h.val_left_le
    have h2 := h.lt_val_right
    rw [h12] at h1
    omega
  · intro a ha1 ha2 θ hθ
    rw [hρ]
    rcases Nat.lt_or_ge k a.val with hak | hak
    · have hst : k < (strandPerm (sumWord w₁ w₂ b) a).val := by
        by_contra hcon
        have hval := strandPerm_sumWord_val_of_lt w₁ w₂ b hak (not_lt.1 hcon)
        exact ha2 ((strandPerm (sumWord w₁ w₂ b)).injective
          (Fin.ext (hval.trans h.apply_right.symm)))
      exact (sumLoop_sq_lt_of_lt w₁ w₂ b hR hak hst hθ).ne
    · have hst : (strandPerm (sumWord w₁ w₂ b) a).val ≤ k := by
        by_contra hcon
        have hval := strandPerm_sumWord_val_of_le w₁ w₂ b hak (not_le.1 hcon)
        exact ha1 ((strandPerm (sumWord w₁ w₂ b)).injective
          (Fin.ext (hval.trans h.apply_left.symm)))
      exact (sq_lt_sumLoop_of_le w₁ w₂ b hR hak hst hθ).ne'
  · intro θ hθ
    rw [hρ]
    rcases le_total θ (4 * Real.pi / 3) with hA | hA
    · constructor
      · intro heq
        exact absurd heq (sq_lt_sumLoop_of_le_of_le w₁ w₂ b hR h.val_left_le ⟨hθ.1, hA⟩).ne'
      · intro heq
        rw [heq] at hA
        linarith
    · rw [hq1 θ ⟨hA, hθ.2⟩, ← hcos θ]
      constructor
      · intro heq
        have h0 : R * Real.cos (sumTurn θ) = 0 := by linarith
        exact (mul_eq_zero.1 h0).resolve_left hR0.ne'
      · intro h0
        rw [h0]
        ring
  · intro θ hθ
    rw [hρ]
    rcases le_total θ (4 * Real.pi / 3) with hA | hA
    · constructor
      · intro heq
        exact absurd heq (sumLoop_sq_lt_of_lt_of_le w₁ w₂ b hR h.lt_val_right ⟨hθ.1, hA⟩).ne
      · intro heq
        rw [heq] at hA
        linarith
    · rw [hq2 θ ⟨hA, hθ.2⟩, ← hcos θ]
      constructor
      · intro heq
        have h0 : R * Real.cos (sumTurn θ) = 0 := by linarith
        exact (mul_eq_zero.1 h0).resolve_left hR0.ne'
      · intro h0
        rw [h0]
        ring
  · have hev : (fun θ => (sumLoop w₁ w₂ b R a₁ θ).1 ^ 2 + (sumLoop w₁ w₂ b R a₁ θ).2 ^ 2)
        =ᶠ[nhds (11 * Real.pi / 6)] fun θ => R ^ 2 + 1 / 4 + R * Real.cos (sumTurn θ) := by
      filter_upwards [hnhds] with θ hθ
      exact hq1 θ ⟨hθ.1.le, hθ.2.le⟩
    rw [hev.deriv_eq, ((hd.const_mul R).const_add (R ^ 2 + 1 / 4)).deriv]
    intro h0
    linarith
  · have hev : (fun θ => (sumLoop w₁ w₂ b R a₂ θ).1 ^ 2 + (sumLoop w₁ w₂ b R a₂ θ).2 ^ 2)
        =ᶠ[nhds (11 * Real.pi / 6)] fun θ => R ^ 2 + 1 / 4 - R * Real.cos (sumTurn θ) := by
      filter_upwards [hnhds] with θ hθ
      exact hq2 θ ⟨hθ.1.le, hθ.2.le⟩
    rw [hev.deriv_eq, ((hd.const_mul R).const_sub (R ^ 2 + 1 / 4)).deriv]
    intro h0
    linarith

end Braid
