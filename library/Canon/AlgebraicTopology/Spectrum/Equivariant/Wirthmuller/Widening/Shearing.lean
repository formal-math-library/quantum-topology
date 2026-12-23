import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.Shearing

/-- The unit `2 ∈ ℝˣ`. -/
def two : ℝˣ := Units.mk0 2 two_ne_zero

/-- `ℝˣ` fixes `0 ∈ ℝ`. -/
theorem unitsSmulZero : ∀ g : ℝˣ, g • (0 : ℝ) = 0 := fun g => smul_zero g

/-- Every subgroup of `ℝˣ` fixes `0 ∈ ℝ`. -/
theorem subgroupSmulZero (H : Subgroup ℝˣ) : ∀ h : H, h • (0 : ℝ) = 0 :=
  fun h => smul_zero (h : ℝˣ)

/-- The source's assumption fails at this `G`: `ℝˣ` is not compact (its values are unbounded). -/
theorem units_not_compactSpace : ¬ CompactSpace ℝˣ := by
  intro h
  have hc : IsCompact (Set.range (Units.val : ℝˣ → ℝ)) := isCompact_range Units.continuous_val
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hpos : (0 : ℝ) < |r| + 1 := by positivity
  have hm := hr ⟨Units.mk0 (|r| + 1) hpos.ne', rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Units.val_mk0, Real.norm_eq_abs,
    abs_of_pos hpos] at hm
  linarith [le_abs_self r]

/-- The value of the diagonal action: `2 · (1 ∧ 1) = 2 ∧ 2` for `H = ⊤ ≤ ℝˣ` on `ℝ ∧ ℝ`. -/
theorem smashAction_two :
    (letI := Subgroup.smashAction (⊤ : Subgroup ℝˣ) (0 : ℝ) (0 : ℝ) unitsSmulZero
        (subgroupSmulZero ⊤);
      (⟨two, Subgroup.mem_top _⟩ : (⊤ : Subgroup ℝˣ)) •
        (Quotient.mk _ ((1 : ℝ), (1 : ℝ)) : Quotient (TopCat.kSmashSetoid (X := TopCat.of ℝ)
          (Y := TopCat.of ℝ) (0 : ℝ) (0 : ℝ))) = Quotient.mk _ ((2 : ℝ), (2 : ℝ))) := by
  show Quotient.mk _ (_, _) = _
  have h : (⟨two, Subgroup.mem_top _⟩ : (⊤ : Subgroup ℝˣ)) • (1 : ℝ) = 2 := by
    simp [two, Subgroup.smul_def, Units.smul_def]
  rw [h]

/-- The value of the shearing map: `1 ∧ [2, 1] ↦ [2, 2⁻¹ ∧ 1]` for `H = ⊥ ≤ ℝˣ`, `A = B = ℝ`. -/
theorem shear_two :
    Subgroup.shear (⊥ : Subgroup ℝˣ) (0 : ℝ) (0 : ℝ) unitsSmulZero (subgroupSmulZero ⊥)
      (Quotient.mk _ ((1 : ℝ),
        (Quot.mk _ (two, (1 : ℝ)) : (⊥ : Subgroup ℝˣ).BalancedProduct ℝ 0))) =
      Quot.mk _ (two, Quotient.mk _ ((2⁻¹ : ℝ), (1 : ℝ))) := by
  show Quot.mk _ (two, Quotient.mk _ (two⁻¹ • (1 : ℝ), (1 : ℝ))) = _
  have h : two⁻¹ • (1 : ℝ) = 2⁻¹ := by simp [two, Units.smul_def]
  rw [h]

end WirthmullerWidening.Shearing
