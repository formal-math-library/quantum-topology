import Canon.CobordismLow.Framed.Bicategory
import Canon.Lemmas.CobordismLow.Pullback.Composites
import Canon.Lemmas.CobordismLow.Pullback.Isotopy

/-!
# The second triangle for the dual of a framed 1-bordism

The dual of a framed 1-bordism, followed by the unit of the duality, and then the counit, followed
by the dual, compose to a movie that moves the dual in time, up to isotopy.

## Main result

* `CobordismLow.FramedBordism.exists_fall`: the second zigzag of the unit and the counit has a
  right inverse.
-/

open CategoryTheory Set Filter Topology
open scoped ContDiff Bicategory
open SmoothReparam (step step_of_le step_of_ge step_nonneg step_le_one)

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ ℓ : ℝ}

/-- The movie of the second triangle at the parameter `0`. -/
theorem fallStages_zero (δ ℓ s t : ℝ) : fallStages δ ℓ 0 (s, t) =
    (1 - step 4 5 s) * (ℓ - clamp δ ℓ t +
      (step 0 1 s * (clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) +
        step 2 3 s * (clamp δ ℓ t - clamp δ ℓ (t - ℓ)))) + step 4 5 s * (ℓ - t) := by
  simp [fallStages, stages, tilt]

/-- The movie of the second triangle below the height `2`. -/
theorem fallStages_of_lt {s : ℝ} (hs : s < 2) (t : ℝ) : fallStages δ ℓ 0 (s, t) = ℓ - clamp δ ℓ t +
    step 0 1 s * (clamp δ ℓ (t - ℓ) - clamp δ ℓ (t - 2 * ℓ)) := by
  rw [fallStages_zero, step_of_le (by norm_num : (2 : ℝ) < 3) hs.le,
    step_of_le (by norm_num : (4 : ℝ) < 5) (by linarith)]
  ring

/-- The movie of the second triangle between the heights `1` and `4`. -/
theorem fallStages_of_mem {s : ℝ} (hs : s ∈ Ioo 1 4) (t : ℝ) : fallStages δ ℓ 0 (s, t) =
    ℓ - (1 - step 2 3 s) * (clamp δ ℓ t - clamp δ ℓ (t - ℓ)) - clamp δ ℓ (t - 2 * ℓ) := by
  rw [fallStages_zero, step_of_ge (by norm_num) hs.1.le,
    step_of_le (by norm_num : (4 : ℝ) < 5) hs.2.le]
  ring

/-- The movie of the second triangle at the parameter `1`. -/
theorem fallStages_one (δ ℓ s t : ℝ) : fallStages δ ℓ 1 (s, t) =
    (1 - step 4 5 s) * (ℓ - clamp δ ℓ t) + step 4 5 s * (ℓ - t) := by
  simp [fallStages, stages, tilt]

/-- Convex combinations of values that are the same as a third one are the same as it. -/
theorem SameValue.convex {a b c σ : ℝ} (h : SameValue δ ℓ a c) (h' : SameValue δ ℓ b c)
    (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    SameValue δ ℓ ((1 - σ) * a + σ * b) c := by
  have h₁ : 0 ≤ 1 - σ := sub_nonneg.2 hσ'
  by_cases hl : c ≤ δ / 2
  · have hA : ∀ {a}, SameValue δ ℓ a c → a ≤ δ / 2 := fun h ↦ by
      rcases h with h | h | h <;> linarith
    exact .inr (.inl ⟨by nlinarith [hA h, hA h'], hl⟩)
  by_cases hr : ℓ - δ / 2 ≤ c
  · have hA : ∀ {a}, SameValue δ ℓ a c → ℓ - δ / 2 ≤ a := fun h ↦ by
      rcases h with h | h | h <;> linarith
    exact .inr (.inr ⟨by nlinarith [hA h, hA h'], hr⟩)
  · have hA : ∀ {a}, SameValue δ ℓ a c → a = c := fun h ↦ by
      rcases h with h | h | h
      exacts [h, absurd h.2 hl, absurd h.2 hr]
    exact .inl (by rw [hA h, hA h']; ring)

/-- A framed surface that is invariant in height below the height `2` and above the height `3` is
the same at each height as at one between. -/
theorem FramedSurface.IsHeightInvariant.sameAt_max_min {S P Q : FramedSurface}
    (hP : P.IsHeightInvariant) (hQ : Q.IsHeightInvariant) (h : AgreeOn (belowHeight 2) S P)
    (h' : AgreeOn (aboveHeight 3) S Q) (s : ℝ) : S.SameAt s (max (min s (7 / 2)) (3 / 2)) := fun u ↦
  have a := hQ.sameAt_min h' (by norm_num : (3 : ℝ) < 7 / 2) s u
  have b := hP.sameAt_max h (by norm_num : (3 / 2 : ℝ) < 2) (min s (7 / 2)) u
  ⟨a.1.trans b.1, a.2.trans b.2⟩

section Values

variable {s t : ℝ} (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ)

include hδ hℓ

/-- Clamped values lie in the interval, and near its ends stay there. -/
theorem clamp_bounds (t : ℝ) : 0 ≤ clamp δ ℓ t ∧ clamp δ ℓ t ≤ ℓ ∧
    (t ≤ δ / 2 → clamp δ ℓ t ≤ δ / 2) ∧ (ℓ - δ / 2 ≤ t → ℓ - δ / 2 ≤ clamp δ ℓ t) := by
  have hm := monotone_clamp hδ hℓ
  exact ⟨(clamp_of_nonpos hδ hℓ (min_le_right t 0)).symm.trans_le (hm (min_le_left t 0)),
    (hm (le_max_left t ℓ)).trans_eq (clamp_of_le hδ hℓ (le_max_right t ℓ)),
    fun h ↦ (hm h).trans_eq (clamp_eq_self hδ ⟨le_rfl, by linarith⟩),
    fun h ↦ (clamp_eq_self hδ ⟨by linarith, le_rfl⟩).ge.trans (hm h)⟩

/-- The time run backwards has the same values as the clamped time run backwards. -/
theorem sameValue_sub_clamp (t : ℝ) : SameValue δ ℓ (ℓ - clamp δ ℓ t) (ℓ - t) := by
  have h := clamp_bounds hδ hℓ t
  by_cases h₁ : t ≤ δ / 2
  · exact .inr (.inr ⟨by linarith [h.2.2.1 h₁], by linarith⟩)
  by_cases h₂ : ℓ - δ / 2 ≤ t
  · exact .inr (.inl ⟨by linarith [h.2.2.2 h₂], by linarith⟩)
  · exact .inl (by rw [clamp_eq_self hδ ⟨by linarith, by linarith⟩])

/-- Low and early, the movie is the dual. -/
theorem sameValue_fallStages_sub (hs : s < 2) (ht : t < ℓ + δ / 2) :
    SameValue δ ℓ (fallStages δ ℓ 0 (s, t)) (ℓ - t) := by
  rw [fallStages_of_lt hs, clamp_of_nonpos hδ hℓ (by linarith : t - 2 * ℓ ≤ 0), sub_zero]
  rcases le_or_gt t ℓ with h | h
  · rw [clamp_of_nonpos hδ hℓ (by linarith : t - ℓ ≤ 0), mul_zero, add_zero]
    exact sameValue_sub_clamp hδ hℓ t
  · have hc := clamp_bounds hδ hℓ (t - ℓ)
    have h₁ := mul_le_of_le_one_left hc.1 (step_le_one 0 1 s)
    have h₂ := hc.2.2.1 (by linarith)
    rw [clamp_of_le hδ hℓ h.le]
    exact .inr (.inl ⟨by linarith, by linarith⟩)

/-- Low and late, the movie is the unit after the dual. -/
theorem sameValue_fallStages_unitStage (hs : s < 2) (ht : ℓ - δ / 2 < t) :
    SameValue δ ℓ (fallStages δ ℓ 0 (s, t)) (unitStage δ ℓ (s, t - ℓ)) := by
  rw [fallStages_of_lt hs, unitStage, sub_sub t, ← two_mul]
  rcases le_or_gt ℓ t with h | h
  · exact .inl (by rw [clamp_of_le hδ hℓ h, sub_self, zero_add])
  · have hc := clamp_bounds hδ hℓ t
    rw [clamp_of_nonpos hδ hℓ (by linarith : t - ℓ ≤ 0),
      clamp_of_nonpos hδ hℓ (by linarith : t - 2 * ℓ ≤ 0), sub_self, mul_zero, add_zero]
    exact .inr (.inl ⟨by linarith [hc.2.2.2 ht.le], by linarith⟩)

/-- In the middle and early, the movie is the counit. -/
theorem sameValue_fallStages_counitStage (hs : s ∈ Ioo 1 4) (ht : t < 2 * ℓ + δ / 2) :
    SameValue δ ℓ (fallStages δ ℓ 0 (s, t)) (counitStage δ ℓ (s, t)) := by
  rw [fallStages_of_mem hs, counitStage]
  rcases le_or_gt t (2 * ℓ) with h | h
  · exact .inl (by rw [clamp_of_nonpos hδ hℓ (by linarith : t - 2 * ℓ ≤ 0), sub_zero])
  · have hc := clamp_bounds hδ hℓ (t - 2 * ℓ)
    rw [clamp_of_le hδ hℓ (by linarith : ℓ ≤ t), clamp_of_le hδ hℓ (by linarith : ℓ ≤ t - ℓ),
      sub_self, mul_zero, sub_zero]
    exact .inr (.inr ⟨by linarith [hc.2.2.1 (by linarith)], by linarith⟩)

/-- In the end the counit is the sheet of the target. -/
theorem sameValue_counitStage (ht : 2 * ℓ - δ / 2 < t) :
    SameValue δ ℓ (counitStage δ ℓ (s, t)) ℓ := by
  have hc := clamp_bounds hδ hℓ (t - ℓ)
  have h₁ := mul_le_of_le_one_left (sub_nonneg.2 hc.2.1) (sub_le_self 1 (step_nonneg 2 3 s))
  have h₂ := hc.2.2.2 (by linarith)
  rw [counitStage, clamp_of_le hδ hℓ (by linarith : ℓ ≤ t)]
  exact .inr (.inr ⟨by linarith, by linarith⟩)

/-- In the middle and late, the movie is the dual after two lengths. -/
theorem sameValue_fallStages_sub_sub (hs : s ∈ Ioo 1 4) (ht : 2 * ℓ - δ / 2 < t) :
    SameValue δ ℓ (fallStages δ ℓ 0 (s, t)) (ℓ - (t - 2 * ℓ)) := by
  rcases le_or_gt (2 * ℓ) t with h | h
  · rw [fallStages_of_mem hs, clamp_of_le hδ hℓ (by linarith : ℓ ≤ t),
      clamp_of_le hδ hℓ (by linarith : ℓ ≤ t - ℓ), sub_self, mul_zero, sub_zero]
    exact sameValue_sub_clamp hδ hℓ _
  · exact (sameValue_fallStages_counitStage hδ hℓ hs (by linarith)).trans hδ hℓ
      ((sameValue_counitStage hδ hℓ ht).trans hδ hℓ (.inr (.inr ⟨by linarith, by linarith⟩)))

end Values

namespace FramedBordism

variable (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length)

/-- The movie of the second triangle is a 2-bordism, and equivalent to the constant one. -/
theorem exists_fallMovie : ∃ B : FramedTwoBordism
      ((M.rightDual hM).comp (cylinder X (2 * M.length) h))
      ((M.rightDual hM).comp (cylinder X (2 * M.length) h)),
    B.toSurface = M.along hM (isRegular_fallStages hM.pos hM.le_length (r := 0) (by simp)) ∧
      FramedTwoCell.mk B = FramedTwoCell.mk (.id _) := by
  have hδ := hM.pos
  have hℓ := hM.le_length
  have hR := isAlong_rightDual_comp_cylinder hM h
  have hc {s t a c : ℝ} (h : SameValue δ M.length a c)
      (h' : SameValue δ M.length (M.length - t) c) :=
    h.convex h' hδ hℓ (step_nonneg 4 5 s) (step_le_one 4 5 s)
  have hclamp (t) : SameValue δ M.length (M.length - t) (M.length - clamp δ M.length t) := by
    have := hM.clamps t
    unfold SameValue
    grind
  have h₁ : ∀ s < 0, ∀ t, SameValue δ M.length (fallStages δ M.length 0 (s, t))
      (M.length - clamp δ M.length t) := by
    intro s hs t
    rw [fallStages_zero, step_of_le (by norm_num : (0 : ℝ) < 1) hs.le,
      step_of_le (by norm_num : (2 : ℝ) < 3) (by linarith), zero_mul, zero_mul, add_zero, add_zero]
    exact hc (.inl rfl) (hclamp t)
  have h₂ : ∀ s, 5 < s → ∀ t, SameValue δ M.length (fallStages δ M.length 0 (s, t))
      (M.length - clamp δ M.length t) := by
    intro s hs t
    rw [fallStages_zero, step_of_ge (by norm_num) hs.le, sub_self, zero_mul, zero_add, one_mul]
    exact hclamp t
  have h₃ : ∀ s, ∀ t < δ / 2,
      SameValue δ M.length (fallStages δ M.length 0 (s, t)) M.length := by
    intro s t ht
    rw [fallStages_zero]
    refine hc (.inr (.inr ⟨?_, by linarith⟩)) (.inr (.inr ⟨by linarith, by linarith⟩))
    have := hM.clamps t
    have h₅ := step_nonneg 2 3 s
    rw [clamp_of_nonpos hδ hℓ (by linarith : t - M.length ≤ 0),
      clamp_of_nonpos hδ hℓ (by linarith : t - 2 * M.length ≤ 0)]
    nlinarith [this.2.2.1.1, this.2.2.1.2.2.2.2.1 ht.le]
  have h₄ : ∀ s t, 3 * M.length < t →
      SameValue δ M.length (fallStages δ M.length 0 (s, t)) 0 := by
    intro s t ht
    rw [fallStages_zero, clamp_of_le hδ hℓ (by linarith : M.length ≤ t),
      clamp_of_le hδ hℓ (by linarith : M.length ≤ t - M.length),
      clamp_of_le hδ hℓ (by linarith : M.length ≤ t - 2 * M.length)]
    exact hc (.inl (by ring)) (.inr (.inl ⟨by linarith, by linarith⟩))
  obtain ⟨B, hB⟩ := exists_twoBordism (isRegular_fallStages hδ hℓ (r := 0) (by simp)) hR hR
    (isAlong_target hM) (isAlong_source hM) h₁ h₂ h₃ h₄
  refine ⟨B, hB, FramedTwoCell.mk_eq_mk_iff.2 ?_⟩
  obtain ⟨K, hK, hout⟩ := exists_isCompact_fallStages hδ hℓ
  have key := isEquivalent_along hM contDiff_fallStages (fun r hr ↦ isRegular_fallStages hδ hℓ hr)
    hK hout
  rw [← hB, eq_of_agreeOn_univ ((hR (isRegular_fallStages hδ hℓ (r := 1) (by simp)) isOpen_univ
    isOpen_univ fun s _ t _ ↦ ?_).mono fun _ _ ↦ ⟨trivial, trivial⟩)] at key
  · exact key
  · rw [fallStages_one]
    exact hc (.inl rfl) (hclamp t)

/-- The second zigzag of the unit and the counit of a framed 1-bordism and its dual has a right
inverse. -/
theorem exists_fall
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
    ∃ s' : d ≫ r ⟶ r ≫ c, (r ◁ η) ≫ (α_ r f r).inv ≫ (ε ▷ r) ≫ s' = 𝟙 (r ≫ c) := by
  intro f r c d η ε
  have hδ := hM.pos
  have hℓ := hM.le_length
  let R := M.rightDual hM
  have hg := isRegular_fallStages hδ hℓ (r := 0) (by simp)
  have hu := isRegular_unitStage hδ hℓ
  have hv := isRegular_counitStage hδ hℓ
  obtain ⟨B, hB, hB'⟩ := exists_fallMovie hM h
  have hE : IsAlong hM _ (R.comp (M.comp R)).toSurface :=
    comp_assoc R M R ▸ isAlong_rightDual_comp_rightDual hM
  have h12 : AgreeOn (betweenHeights 1 2) B.toSurface (R.comp (M.comp R)).toSurface := by
    rw [hB]
    refine (hE hg isOpen_Ioo isOpen_univ fun s hs t _ ↦ .inl ?_).mono fun q hq ↦ ⟨hq, trivial⟩
    rw [fallStages_zero, step_of_ge (by norm_num) hs.1.le,
      step_of_le (by norm_num : (2 : ℝ) < 3) hs.2.le,
      step_of_le (by norm_num : (4 : ℝ) < 5) (by linarith [hs.2])]
    ring
  have h34 : AgreeOn (betweenHeights 3 4) B.toSurface
      ((cylinder Y (2 * M.length) h).comp R).toSurface := by
    rw [hB]
    refine (isAlong_cylinder_comp_rightDual hM h hg isOpen_Ioo isOpen_univ
      fun s hs t _ ↦ .inl ?_).mono fun q hq ↦ ⟨hq, trivial⟩
    rw [fallStages_zero, step_of_ge (by norm_num : (0 : ℝ) < 1) (by linarith [hs.1]),
      step_of_ge (by norm_num) hs.1.le, step_of_le (by norm_num : (4 : ℝ) < 5) hs.2.le]
    ring
  obtain ⟨A₁, A₂, A₃, hA, hA₁, hA₁', hA₂, hA₂', hA₂''⟩ := B.exists_pieces h12 h34
  have hUt : AgreeOn (aboveHeight 1) U.toSurface (M.comp R).toSurface := by
    rw [hU]
    refine (isAlong_comp_rightDual hM hu isOpen_Ioi isOpen_univ fun s hs t _ ↦ .inl ?_).mono
      fun q hq ↦ ⟨hq, trivial⟩
    rw [unitStage, step_of_ge (by norm_num) (le_of_lt hs), one_mul]
  have w₁ : FramedTwoBordism.IsWhiskerLeft R U A₁ := by
    refine FramedTwoBordism.isWhiskerLeft_along (hM := hM) (J := Iio 2) (ρ := fun s ↦ min s (3 / 2))
      isOpen_Iio (fun s ↦ (min_le_right s (3 / 2)).trans_lt (by norm_num))
      ((R.comp (M.comp R)).isHeightInvariant.sameAt_min hA₁' (by norm_num))
      ((M.comp R).isHeightInvariant.sameAt_min hUt (by norm_num)) hu hg hU (hB ▸ hA₁)
      (isAlong_rightDual hM) (fun s hs t ht ↦ sameValue_fallStages_sub hδ hℓ hs ht)
      fun s hs t ht ↦ sameValue_fallStages_unitStage hδ hℓ hs ht
  let A : FramedTwoBordism ((R.comp M).comp R) ((cylinder Y (2 * M.length) h).comp R) :=
    A₂.copy (comp_assoc R M R).symm rfl
  have hAA : A.toSurface = A₂.toSurface := A₂.copy_toSurface _ _
  have hVb : AgreeOn (belowHeight 2) V.toSurface (R.comp M).toSurface := by
    rw [hV]
    refine (isAlong_rightDual_comp hM hv isOpen_Iio isOpen_univ fun s hs t _ ↦ .inl ?_).mono
      fun q hq ↦ ⟨hq, trivial⟩
    rw [counitStage, step_of_le (by norm_num) (le_of_lt hs), sub_zero, one_mul]
  have hVt : AgreeOn (aboveHeight 3) V.toSurface Y.sheet := by
    rw [hV]
    refine (isAlong_target hM hv isOpen_Ioi isOpen_univ fun s hs t _ ↦ .inl ?_).mono
      fun q hq ↦ ⟨hq, trivial⟩
    rw [counitStage, step_of_ge (by norm_num) (le_of_lt hs), sub_self, zero_mul, sub_zero]
  have hL : (R.comp M).length = 2 * M.length := (two_mul _).symm
  have w₂ : FramedTwoBordism.IsWhiskerRight V R A := by
    refine FramedTwoBordism.isWhiskerRight_along (hM := hM) (J := Ioo 1 4)
      (ρ := fun s ↦ max (min s (7 / 2)) (3 / 2)) isOpen_Ioo (fun s ↦ ?_)
      (hAA ▸ IsHeightInvariant.sameAt_max_min (R.comp (M.comp R)).isHeightInvariant
        ((cylinder Y (2 * M.length) h).comp R).isHeightInvariant hA₂ hA₂'')
      (IsHeightInvariant.sameAt_max_min (R.comp M).isHeightInvariant
        (cylinder Y (2 * M.length) h).isHeightInvariant hVb hVt)
      hv hg hV (hAA ▸ hB ▸ hA₂') hL.symm (isAlong_rightDual hM) (isAlong_target hM)
      (fun s t ht ↦ ?_) (fun s hs t ht ↦ ?_) fun s hs t ht ↦ ?_
    · exact ⟨lt_max_of_lt_right (by norm_num),
        max_lt ((min_le_right s (7 / 2)).trans_lt (by norm_num)) (by norm_num)⟩
    · rw [hL] at ht
      exact sameValue_counitStage hδ hℓ ht
    · rw [hL] at ht
      exact sameValue_fallStages_counitStage hδ hℓ hs ht
    · rw [hL] at ht ⊢
      exact sameValue_fallStages_sub_sub hδ hℓ hs ht
  refine ⟨FramedTwoCell.mk A₃, ?_⟩
  have e₁ : r ◁ η = FramedTwoCell.mk A₁ := FramedTwoCell.whiskerLeft_mk w₁
  have e₂ : ε ▷ r = FramedTwoCell.mk A := FramedTwoCell.whiskerRight_mk w₂
  have e₃ : (α_ r f r).inv ≫ ε ▷ r = FramedTwoCell.mk A₂ := by
    rw [e₂]
    have := FramedTwoCell.mk_eq_eqToHom_comp (U := A₂) (V := A) (comp_assoc R M R).symm rfl
      (hAA ▸ .refl _)
    rw [eqToHom_refl, Category.comp_id] at this
    exact this.symm
  rw [e₁, reassoc_of% e₃]
  exact hA.trans hB'

end FramedBordism

end CobordismLow
