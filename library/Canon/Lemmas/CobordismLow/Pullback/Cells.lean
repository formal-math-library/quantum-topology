import Canon.Lemmas.CobordismLow.Pullback.Fall

/-!
# Unit and counit for the dual of a framed 1-bordism

The 1-bordism followed by its dual grows out of the sheet of the source, and the dual followed by
the 1-bordism is filled up to the sheet of the target. Both zigzags of this unit and this counit
are invertible from one side.

## Main results

* `CobordismLow.FramedBordism.exists_unit`, `CobordismLow.FramedBordism.exists_counit`: the two
  2-bordisms.
* `CobordismLow.FramedBordism.exists_rise`: the first zigzag has a right inverse.
* `CobordismLow.FramedBordism.exists_zigzags`: unit and counit up to lengths, with one-sided
  inverses of both zigzags.
-/

open CategoryTheory Set Filter Topology
open scoped ContDiff Bicategory
open SmoothReparam (step step_of_le step_of_ge step_nonneg step_le_one)

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ ℓ : ℝ}

/-- The movie of the first triangle at the parameter `0`. -/
theorem riseStages_zero (δ ℓ s t : ℝ) : riseStages δ ℓ 0 (s, t) =
    (1 - step 4 5 s) * (clamp δ ℓ (t - 2 * ℓ) +
      (step 0 1 s * (clamp δ ℓ t - clamp δ ℓ (t - ℓ)) +
        step 2 3 s * (clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)))) + step 4 5 s * (t - 2 * ℓ) := by
  simp [riseStages, stages, tilt]

/-- The movie of the first triangle below the height `2`. -/
theorem riseStages_of_lt {s : ℝ} (hs : s < 2) (t : ℝ) : riseStages δ ℓ 0 (s, t) =
    clamp δ ℓ (t - 2 * ℓ) + step 0 1 s * (clamp δ ℓ t - clamp δ ℓ (t - ℓ)) := by
  rw [riseStages_zero, step_of_le (a := 2) (by norm_num) hs.le,
    step_of_le (a := 4) (by norm_num) (by linarith)]
  ring

/-- The movie of the first triangle between the heights `1` and `4`. -/
theorem riseStages_of_mem {s : ℝ} (hs : s ∈ Ioo 1 4) (t : ℝ) : riseStages δ ℓ 0 (s, t) =
    clamp δ ℓ t - clamp δ ℓ (t - ℓ) + clamp δ ℓ (t - 2 * ℓ) +
      step 2 3 s * (clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) := by
  rw [riseStages_zero, step_of_ge (a := 0) (by norm_num) hs.1.le,
    step_of_le (a := 4) (by norm_num) hs.2.le]
  ring

namespace FramedBordism

/-- A part, given by a step, of the hill between the times `0` and `2 * ℓ`. -/
theorem IsCollared.step_mul_mem (hM : M.IsCollared δ) (a b s t : ℝ) :
    0 ≤ step a b s * (clamp δ M.length t - clamp δ M.length (t - M.length)) ∧
      step a b s * (clamp δ M.length t - clamp δ M.length (t - M.length)) ≤
        clamp δ M.length t - clamp δ M.length (t - M.length) :=
  have hu := sub_nonneg.2 (monotone_clamp hM.pos hM.le_length (sub_le_self t M.length_nonneg))
  ⟨mul_nonneg (step_nonneg _ _ _) hu, mul_le_of_le_one_left hu (step_le_one _ _ _)⟩

variable (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length)

/-- The unit: the 1-bordism followed by its dual grows out of the sheet of the source. -/
theorem exists_unit : ∃ U : FramedTwoBordism (cylinder X (2 * M.length) h)
    (M.comp (M.rightDual hM)),
      U.toSurface = M.along hM (isRegular_unitStage hM.pos hM.le_length) := by
  refine exists_twoBordism (a := 0) (b := 1) (R := 2 * M.length - δ / 2) _ (isAlong_source hM)
    (isAlong_comp_rightDual hM) (isAlong_source hM) (isAlong_source hM)
    (fun s hs t ↦ .inl (by simp [unitStage, step_of_le zero_lt_one hs.le]))
    (fun s hs t ↦ .inl (by simp [unitStage, step_of_ge zero_lt_one hs.le]))
    (fun s t ht ↦ ?_) fun s t ht ↦ ?_ <;>
  · have h1 := hM.clamps t
    have h2 := hM.step_mul_mem 0 1 s t
    unfold SameValue unitStage
    grind

/-- The counit: the dual followed by the 1-bordism is filled up to the sheet of the target. -/
theorem exists_counit : ∃ V : FramedTwoBordism ((M.rightDual hM).comp M)
    (cylinder Y (2 * M.length) h),
      V.toSurface = M.along hM (isRegular_counitStage hM.pos hM.le_length) := by
  refine exists_twoBordism (a := 2) (b := 3) (R := 2 * M.length - δ / 2) _
    (isAlong_rightDual_comp hM) (isAlong_target hM) (isAlong_target hM) (isAlong_target hM)
    (fun s hs t ↦ .inl (by simp [counitStage, step_of_le (show (2 : ℝ) < 3 by norm_num) hs.le]))
    (fun s hs t ↦ .inl (by simp [counitStage, step_of_ge (show (2 : ℝ) < 3 by norm_num) hs.le]))
    (fun s t ht ↦ ?_) fun s t ht ↦ ?_ <;>
  · have h1 := hM.clamps t
    have h2 := hM.step_mul_mem 2 3 s t
    unfold SameValue counitStage
    grind

/-- The movie of the first triangle is a 2-bordism, and equivalent to the constant one. -/
theorem exists_riseMovie :
    ∃ B : FramedTwoBordism ((cylinder X (2 * M.length) h).comp M)
        ((cylinder X (2 * M.length) h).comp M),
      B.toSurface = M.along hM (isRegular_riseStages hM.pos hM.le_length (r := 0) (by simp)) ∧
        FramedTwoCell.mk B = FramedTwoCell.mk (.id _) := by
  have hc {s v w z : ℝ} (h : SameValue δ M.length v z) (h' : SameValue δ M.length w z) :=
    h.convex h' hM.pos hM.le_length (step_nonneg 4 5 s) (step_le_one 4 5 s)
  have hclamp (t : ℝ) : SameValue δ M.length (t - 2 * M.length)
      (clamp δ M.length (t - 2 * M.length)) := by
    have := hM.clamps t
    unfold SameValue
    grind
  refine (exists_twoBordism (a := 0) (b := 5) (R := 3 * M.length)
    (isRegular_riseStages hM.pos hM.le_length (r := 0) (by simp)) (isAlong_cylinder_comp hM h)
    (isAlong_cylinder_comp hM h) (isAlong_source hM) (isAlong_target hM) (fun s hs t ↦ ?_)
    (fun s hs t ↦ ?_) (fun s t ht ↦ ?_) fun s t ht ↦ ?_).imp
      fun B hB ↦ ⟨hB, FramedTwoCell.mk_eq_mk_iff.2 ?_⟩
  · rw [riseStages_of_lt (by linarith), step_of_le zero_lt_one hs.le]
    exact .inl (by ring)
  · rw [riseStages_zero, step_of_ge (a := 4) (by norm_num) hs.le, sub_self, zero_mul, zero_add,
      one_mul]
    exact hclamp t
  · rw [riseStages_zero]
    refine hc ?_ (.inr (.inl ⟨by linarith [hM.pos, hM.le_length], by linarith [hM.pos]⟩))
    have h1 := hM.clamps t
    have h2 := hM.step_mul_mem 0 1 s t
    have e : clamp δ M.length (t - M.length) = 0 ∧ clamp δ M.length (t - 2 * M.length) = 0 := by
      grind
    rw [e.1] at h2
    rw [e.2, e.1]
    unfold SameValue
    grind
  · rw [riseStages_zero]
    have h1 := hM.clamps t
    refine hc ?_ (.inr (.inr ⟨by linarith [hM.pos], by linarith [hM.pos]⟩))
    unfold SameValue
    grind
  · have e : M.along hM (isRegular_riseStages hM.pos hM.le_length (r := 1) (by simp)) =
        ((cylinder X (2 * M.length) h).comp M).toSurface := by
      refine eq_of_agreeOn_univ ((isAlong_cylinder_comp hM h _ isOpen_univ isOpen_univ
        fun s _ t _ ↦ ?_).mono fun _ _ ↦ ⟨trivial, trivial⟩)
      simpa [riseStages, stages, tilt] using hc (.inl rfl) (hclamp t)
    obtain ⟨K, hK, hK'⟩ := exists_isCompact_riseStages hM.pos hM.le_length
    have key := isEquivalent_along hM contDiff_riseStages
      (fun r hr ↦ isRegular_riseStages hM.pos hM.le_length hr) hK hK'
    rwa [e, ← hB] at key

/-- The first zigzag of the unit and the counit of a framed 1-bordism and its dual has a right
inverse. -/
theorem exists_rise
    {U : FramedTwoBordism (cylinder X (2 * M.length) h) (M.comp (M.rightDual hM))}
    (hU : U.toSurface = M.along hM (isRegular_unitStage hM.pos hM.le_length))
    {V : FramedTwoBordism ((M.rightDual hM).comp M) (cylinder Y (2 * M.length) h)}
    (hV : V.toSurface = M.along hM (isRegular_counitStage hM.pos hM.le_length)) :
    let f : X ⟶ Y := M
    let r : Y ⟶ X := M.rightDual hM
    let c : X ⟶ X := cylinder X (2 * M.length) h
    let d : Y ⟶ Y := cylinder Y (2 * M.length) h
    let η : c ⟶ f ≫ r := FramedTwoCell.mk U
    let ε : r ≫ f ⟶ d := FramedTwoCell.mk V
    ∃ s : f ≫ d ⟶ c ≫ f, (η ▷ f) ≫ (α_ f r f).hom ≫ (f ◁ ε) ≫ s = 𝟙 (c ≫ f) := by
  intro f r c d η ε
  let R := M.rightDual hM
  have hg := isRegular_riseStages hM.pos hM.le_length (r := 0) (by simp)
  obtain ⟨B, hB, hB'⟩ := exists_riseMovie hM h
  have h12 : AgreeOn (betweenHeights 1 2) B.toSurface ((M.comp R).comp M).toSurface := by
    rw [hB]
    refine (isAlong_comp_rightDual_comp hM hg isOpen_Ioo isOpen_univ fun s hs t _ ↦ .inl ?_).mono
      fun q hq ↦ ⟨hq, trivial⟩
    rw [riseStages_of_lt hs.2, step_of_ge (by norm_num) hs.1.le]
    ring
  have h34 : AgreeOn (betweenHeights 3 4) B.toSurface
      (M.comp (cylinder Y (2 * M.length) h)).toSurface := by
    rw [hB]
    refine (isAlong_comp_cylinder hM h hg isOpen_Ioo isOpen_univ fun s hs t _ ↦ .inl ?_).mono
      fun q hq ↦ ⟨hq, trivial⟩
    rw [riseStages_of_mem ⟨by linarith [hs.1], hs.2⟩, step_of_ge (by norm_num) hs.1.le]
    ring
  obtain ⟨A₁, A₂, A₃, hA, hA₁, hA₁', hA₂, hA₂', hA₂''⟩ := B.exists_pieces h12 h34
  have w₁ : FramedTwoBordism.IsWhiskerRight U M A₁ := by
    refine FramedTwoBordism.isWhiskerRight_along (J := Iio 2) (ρ := fun s ↦ min s (3 / 2))
      isOpen_Iio (fun s ↦ (min_le_right s (3 / 2)).trans_lt (by norm_num))
      (((M.comp R).comp M).isHeightInvariant.sameAt_min hA₁' (by norm_num)) ?_ _ hg hU (hB ▸ hA₁)
      (two_mul _).symm (isAlong_self hM) (isAlong_source hM) (fun s t ht ↦ ?_)
      (fun s hs t ht ↦ ?_) fun s hs t ht ↦ ?_
    · rw [hU]
      refine (isAlong_comp_rightDual hM).sameAt_min _ (a := 1) (by norm_num) fun s hs t ↦ .inl ?_
      rw [unitStage, step_of_ge zero_lt_one hs.le, one_mul]
    all_goals
      have e := hM.clamps t
      have e' := hM.step_mul_mem 0 1 s t
      rw [show (cylinder X (2 * M.length) h).length = 2 * M.length from rfl] at *
    · unfold SameValue unitStage
      grind
    · rw [riseStages_of_lt hs]
      unfold SameValue unitStage
      grind
    · rw [riseStages_of_lt hs]
      unfold SameValue
      grind
  let A : FramedTwoBordism (M.comp (R.comp M)) (M.comp (cylinder Y (2 * M.length) h)) :=
    A₂.copy (comp_assoc M R M) rfl
  have hAA : A.toSurface = A₂.toSurface := A₂.copy_toSurface _ _
  have w₂ : FramedTwoBordism.IsWhiskerLeft M V A := by
    refine FramedTwoBordism.isWhiskerLeft_along (J := Ioo 1 4)
      (ρ := fun s ↦ max (min s (7 / 2)) (3 / 2)) isOpen_Ioo (fun s ↦ ?_)
      (hAA ▸ IsHeightInvariant.sameAt_max_min ((M.comp R).comp M).isHeightInvariant
        (M.comp (cylinder Y (2 * M.length) h)).isHeightInvariant hA₂ hA₂'') (fun s ↦ ?_)
      (isRegular_counitStage hM.pos hM.le_length) hg hV (hAA ▸ hB ▸ hA₂') (isAlong_self hM)
      (fun s hs t ht ↦ ?_) fun s hs t ht ↦ ?_
    · exact ⟨lt_max_of_lt_right (by norm_num),
        max_lt ((min_le_right s (7 / 2)).trans_lt (by norm_num)) (by norm_num)⟩
    · rw [hV]
      refine (IsAlong.sameAt_min (N := cylinder Y (2 * M.length) h) (isAlong_target hM) _
        (a := 3) (by norm_num) (fun s hs t ↦ .inl ?_) s).trans
          ((isAlong_rightDual_comp hM).sameAt_max _ (a := 2) (by norm_num)
            (fun s hs t ↦ .inl ?_) _)
      · rw [counitStage, step_of_ge (by norm_num) hs.le]
        ring
      · rw [counitStage, step_of_le (by norm_num) hs.le]
        ring
    all_goals
      have e := hM.clamps t
      have e' := hM.step_mul_mem 2 3 s (t - M.length)
      rw [sub_sub t, ← two_mul] at e'
      rw [riseStages_of_mem hs]
    · unfold SameValue
      grind
    · rw [counitStage, sub_sub t, ← two_mul]
      unfold SameValue
      grind
  refine ⟨FramedTwoCell.mk A₃, ?_⟩
  have e₁ : η ▷ f = FramedTwoCell.mk A₁ := FramedTwoCell.whiskerRight_mk w₁
  have e₂ : f ◁ ε = FramedTwoCell.mk A := FramedTwoCell.whiskerLeft_mk w₂
  have e₃ : (α_ f r f).hom ≫ f ◁ ε = FramedTwoCell.mk A₂ := by
    rw [e₂]
    have := FramedTwoCell.mk_eq_eqToHom_comp (U := A₂) (V := A) (comp_assoc M R M) rfl
      (hAA ▸ .refl _)
    rw [eqToHom_refl, Category.comp_id] at this
    exact this.symm
  rw [e₁, reassoc_of% e₃]
  exact hA.trans hB'

/-- A unit from the sheet of the source and a counit to the sheet of the target, of twice the
length, such that both zigzags have right inverses. -/
theorem exists_zigzags :
    let f : X ⟶ Y := M
    let r : Y ⟶ X := M.rightDual hM
    let c : X ⟶ X := cylinder X (2 * M.length) h
    let d : Y ⟶ Y := cylinder Y (2 * M.length) h
    ∃ (η : c ⟶ f ≫ r) (ε : r ≫ f ⟶ d) (s : f ≫ d ⟶ c ≫ f) (s' : d ≫ r ⟶ r ≫ c),
      (η ▷ f) ≫ (α_ f r f).hom ≫ (f ◁ ε) ≫ s = 𝟙 (c ≫ f) ∧
        (r ◁ η) ≫ (α_ r f r).inv ≫ (ε ▷ r) ≫ s' = 𝟙 (r ≫ c) := by
  obtain ⟨U, hU⟩ := exists_unit hM h
  obtain ⟨V, hV⟩ := exists_counit hM h
  obtain ⟨s, hs⟩ := exists_rise hM h hU hV
  obtain ⟨s', hs'⟩ := exists_fall hM h hU hV
  exact ⟨FramedTwoCell.mk U, FramedTwoCell.mk V, s, s', hs, hs'⟩

end FramedBordism

end CobordismLow
