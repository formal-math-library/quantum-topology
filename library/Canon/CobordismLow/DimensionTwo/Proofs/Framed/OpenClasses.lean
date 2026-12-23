import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen

/-!
# The classes of critical data are open

No critical point, minima, minima and saddles, then with births of indices zero and one, then with
maxima, and all critical points of framed functions: each of these conditions on critical data is
open on jets and reads the cubic term only on the kernel of the Hessian.  Near a birth a point is
a birth again, or one of the two nondegenerate points which cancel there.

## Main results

* `CobordismLow.DimensionTwo.Framed.isOpenCondition_false`, `isOpenCondition_isMinimum`,
  `isOpenCondition_minimum_saddle`, `isOpenCondition_birthZeroOne`,
  `isOpenCondition_maximum`, `isOpenCondition_isFramed`: the classes of the filtration.
-/

open Set
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismLow.DimensionTwo.Framed

open CriticalData

variable {Q R : CriticalData → Prop}

/-- A condition which reads no cubic term reads it only on the kernel. -/
theorem isKernelDetermined_of_forall
    (h : ∀ J J' : CriticalData, J'.hessian = J.hessian → J'.slope = J.slope → J'.label = J.label →
      Q J → Q J') : IsKernelDetermined Q := fun z z' _ h₁ h₂ _ ↦
  h _ _ (funext₂ fun v w ↦ by simp [ofJet, h₁]) (funext fun v ↦ by simp [ofJet, h₂])
    (by simp [ofJet, h₂])

/-- Open conditions are closed under disjunction. -/
theorem IsOpenCondition.or (hQ : IsOpenCondition Q) (hR : IsOpenCondition R) :
    IsOpenCondition fun J ↦ Q J ∨ R J :=
  ⟨hQ.isOpen.union hR.isOpen, hQ.isKernelDetermined.or hR.isKernelDetermined⟩

/-- Minima read only the Hessian. -/
theorem isKernelDetermined_isMinimum : IsKernelDetermined IsMinimum :=
  isKernelDetermined_of_forall fun J J' h₁ _ _ h ↦ by
    simpa [IsMinimum, hessVV, hessXV, hessXX, det, h₁] using h

/-- Saddles read only the Hessian and the label. -/
theorem isKernelDetermined_isSaddle : IsKernelDetermined IsSaddle :=
  isKernelDetermined_of_forall fun J J' h₁ _ h₃ h ↦ by
    simpa [IsSaddle, hessVV, hessXV, hessXX, det, normalLabel, h₁, h₃] using h

/-- Maxima read only the Hessian and the label. -/
theorem isKernelDetermined_isMaximum : IsKernelDetermined IsMaximum :=
  isKernelDetermined_of_forall fun J J' h₁ _ h₃ h ↦ by
    simpa [IsMaximum, hessVV, hessXV, hessXX, det, normalLabel, h₁, h₃] using h

/-- The vector of a degenerate symmetric Hessian along which births look at the cubic term lies
in the kernel, as does the second vector of the frame when the Hessian vanishes there. -/
theorem ofJet_kernel {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v) (hd : (ofJet z).det = 0) :
    z.1 (ofJet z).normalVector = 0 ∧ ((ofJet z).hessVV = 0 → z.1 (0, 1) = 0) := by
  simp only [CriticalData.det, hessVV, hessXV, hessXX, ofJet] at hd
  refine ⟨?_, fun hv ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    have hu : (ofJet z).normalVector =
        z.1 (0, 1) (0, 1) • (1, 0) + (-z.1 (1, 0) (0, 1)) • (0, 1) := by
      ext <;> simp [normalVector, hessVV, hessXV, ofJet]
    rw [hw, hu]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hz (0, 1) (1, 0), zero_apply]
    linear_combination w.1 * hd
  · simp only [hessVV, ofJet] at hv
    have hb : z.1 (1, 0) (0, 1) = 0 := by
      rw [hv] at hd
      nlinarith [sq_nonneg (z.1 (1, 0) (0, 1))]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    rw [hw]
    simp only [map_add, map_smul, hz (0, 1) (1, 0), hb, hv, smul_zero, add_zero,
      zero_apply]

/-- Births of indices zero and one read the cubic term only on the kernel. -/
theorem isKernelDetermined_isBirthZeroOne : IsKernelDetermined IsBirthZeroOne := by
  rintro z z' hz h₁ h₂ h₃ ⟨hd, h⟩
  obtain ⟨hu, hv⟩ := ofJet_kernel hz hd
  have hH : (ofJet z').hessian = (ofJet z).hessian := funext₂ fun v w ↦ by simp [ofJet, h₁]
  have hl : (ofJet z').label = (ofJet z).label := by simp [ofJet, h₂]
  refine ⟨?_, ?_⟩
  · simpa [CriticalData.det, hessVV, hessXV, hessXX, hH] using hd
  · rcases h with ⟨ha, hN⟩ | ⟨ha, hc, hN⟩
    · refine Or.inl ⟨by simpa [hessVV, hH] using ha, ?_⟩
      have e : (ofJet z').cubic (ofJet z').normalVector =
          (ofJet z).cubic (ofJet z).normalVector := by
        rw [show (ofJet z').normalVector = (ofJet z).normalVector by
          simp [normalVector, hessVV, hessXV, hH]]
        exact h₃ _ hu
      rw [e]
      simpa [normalLabel, hessVV, hessXV, hH, hl] using hN
    · refine Or.inr ⟨by simpa [hessVV, hH] using ha, by simpa [hessXX, hH] using hc, ?_⟩
      rw [show (ofJet z').cubic (0, 1) = (ofJet z).cubic (0, 1) from h₃ _ (hv ha), hl]
      exact hN

/-- Births of indices one and two read the cubic term only on the kernel. -/
theorem isKernelDetermined_isBirthOneTwo : IsKernelDetermined IsBirthOneTwo := by
  rintro z z' hz h₁ h₂ h₃ ⟨hd, ha, hl₂, hN⟩
  have hH : (ofJet z').hessian = (ofJet z).hessian := funext₂ fun v w ↦ by simp [ofJet, h₁]
  have hl : (ofJet z').label = (ofJet z).label := by simp [ofJet, h₂]
  refine ⟨?_, by simpa [hessVV, hH] using ha, by rwa [hl], ?_⟩
  · simpa [CriticalData.det, hessVV, hessXV, hessXX, hH] using hd
  · have e : (ofJet z').cubic (ofJet z').normalVector =
        (ofJet z).cubic (ofJet z).normalVector := by
      rw [show (ofJet z').normalVector = (ofJet z).normalVector by
        simp [normalVector, hessVV, hessXV, hH]]
      exact h₃ _ (ofJet_kernel hz hd).1
    rw [e]
    simpa [normalLabel, hessVV, hessXV, hH, hl] using hN

section Continuity

/-- The numbers which the classes read depend continuously on the jet. -/
theorem continuous_ofJet :
    Continuous (fun z : CriticalJet ↦ (ofJet z).hessVV) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).hessXX) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).hessXV) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).det) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).normalLabel) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).normalVector) := by
  simp only [CriticalData.det, normalLabel, normalVector, hessVV, hessXV, hessXX, ofJet]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- The cubic term at a continuously varying vector depends continuously on the jet. -/
theorem continuous_ofJet_cubic {w : CriticalJet → ℝ × ℝ} {s : Set CriticalJet}
    (hw : ContinuousOn w s) : ContinuousOn (fun z ↦ (ofJet z).cubic (w z)) s := by
  simp only [ofJet]
  fun_prop

end Continuity

/-- No condition is an open condition. -/
theorem isOpenCondition_false : IsOpenCondition fun _ ↦ False :=
  ⟨by simp, fun _ _ _ _ _ _ h ↦ h⟩

/-- Minima are an open condition. -/
theorem isOpenCondition_isMinimum : IsOpenCondition IsMinimum := by
  obtain ⟨ha, -, -, hd, -⟩ := continuous_ofJet
  exact ⟨(isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const hd),
    isKernelDetermined_isMinimum⟩

/-- Saddles are an open condition: where the Hessian vanishes on the second vector, the two ways
to orient the negative line agree. -/
theorem isOpenCondition_isSaddle : IsOpenCondition IsSaddle := by
  obtain ⟨ha, -, -, hd, hN, -⟩ := continuous_ofJet
  have hl : Continuous fun z : CriticalJet ↦ (ofJet z).label.2 := by
    simp only [ofJet]
    fun_prop
  have e : {z : CriticalJet | IsSaddle (ofJet z)} =
      {z | (ofJet z).det < 0} ∩ ({z | (ofJet z).hessVV < 0} ∩ {z | (ofJet z).label.2 ≠ 0} ∪
        {z | 0 < (ofJet z).hessVV} ∩ {z | (ofJet z).normalLabel ≠ 0} ∪
        {z | (ofJet z).label.2 ≠ 0} ∩ {z | (ofJet z).normalLabel ≠ 0}) := by
    ext z
    simp only [IsSaddle, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hd, ⟨h, h'⟩ | h⟩
      · refine ⟨hd, ?_⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · refine Or.inr ⟨h', ?_⟩
          simp only [CriticalData.det, h, zero_mul, zero_sub, neg_lt_zero] at hd
          simpa [normalLabel, h, h'] using fun hb : (ofJet z).hessXV = 0 ↦ by simp [hb] at hd
      · exact ⟨hd, Or.inl (Or.inr h)⟩
    · rintro ⟨hd, (⟨h, h'⟩ | h) | ⟨h, h'⟩⟩
      · exact ⟨hd, Or.inl ⟨h.le, h'⟩⟩
      · exact ⟨hd, Or.inr h⟩
      · exact ⟨hd, (le_or_gt _ 0).imp (⟨·, h⟩) (⟨·, h'⟩)⟩
  refine ⟨?_, isKernelDetermined_isSaddle⟩
  rw [e]
  exact (isOpen_lt hd continuous_const).inter (((((isOpen_lt ha continuous_const).inter
    (isOpen_ne_fun hl continuous_const)).union ((isOpen_lt continuous_const ha).inter
    (isOpen_ne_fun hN continuous_const))).union
    ((isOpen_ne_fun hl continuous_const).inter (isOpen_ne_fun hN continuous_const))))

/-- Minima and saddles are an open condition. -/
theorem isOpenCondition_minimum_saddle :
    IsOpenCondition fun J ↦ J.IsMinimum ∨ J.IsSaddle :=
  isOpenCondition_isMinimum.or isOpenCondition_isSaddle

/-- Maxima are an open condition. -/
theorem isOpenCondition_isMaximum : IsOpenCondition IsMaximum := by
  obtain ⟨ha, -, -, hd, hN, -⟩ := continuous_ofJet
  have hl : Continuous fun z : CriticalJet ↦ (ofJet z).label.2 := by
    simp only [ofJet]
    fun_prop
  exact ⟨(isOpen_lt ha continuous_const).inter ((isOpen_lt continuous_const hd).inter
    ((isOpen_ne_fun hl continuous_const).inter (isOpen_ne_fun hN continuous_const))),
    isKernelDetermined_isMaximum⟩

/-- On a jet near a birth of indices zero and one with the kernel the second vector, the cubic
term on the vector `(-b / c, 1)` of the kernel decides. -/
theorem mem_of_hessVV_small {z : CriticalJet} (hc : 0 < (ofJet z).hessXX)
    (hl : (ofJet z).label.2 ≠ 0)
    (hsmall : (ofJet z).hessVV * (ofJet z).label.1 ^ 2 < (ofJet z).hessXX * (ofJet z).label.2 ^ 2)
    (hC : 0 < ((ofJet z).label.2 - (ofJet z).hessXV / (ofJet z).hessXX * (ofJet z).label.1) *
      (ofJet z).cubic (-((ofJet z).hessXV / (ofJet z).hessXX), 1)) :
    IsMinimum (ofJet z) ∨ IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z) := by
  set a := (ofJet z).hessVV with ha_def
  set b := (ofJet z).hessXV with hb_def
  set c := (ofJet z).hessXX with hc_def
  rcases lt_trichotomy (ofJet z).det 0 with hd | hd | hd
  · refine Or.inr (Or.inl ⟨hd, ?_⟩)
    rcases le_or_gt a 0 with h | h
    · exact Or.inl ⟨h, hl⟩
    · refine Or.inr ⟨h, fun hN ↦ ?_⟩
      have hd' : a * c - b ^ 2 < 0 := hd
      have hN' : a * (ofJet z).label.1 = b * (ofJet z).label.2 := sub_eq_zero.1 hN
      have h₂ : 0 < (ofJet z).label.2 ^ 2 := by positivity
      nlinarith [congrArg (fun r ↦ r ^ 2) hN', mul_lt_mul_of_pos_left hsmall h]
  · have hd' : a * c - b ^ 2 = 0 := hd
    have ha : a = b ^ 2 / c := by field_simp; linarith
    refine Or.inr (Or.inr ⟨hd, ?_⟩)
    rcases eq_or_ne b 0 with hb | hb
    · have h0 : a = 0 := by simp [ha, hb]
      exact Or.inr ⟨h0, hc, by simpa [hb] using hC⟩
    · have hpos : 0 < a := by rw [ha]; positivity
      refine Or.inl ⟨hpos, ?_⟩
      have hu : (ofJet z).normalVector = (-b) • (-(b / c), (1 : ℝ)) := by
        show (a, -b) = _
        rw [ha]
        ext <;> simp [sq, mul_div_assoc]
      have hcub : (ofJet z).cubic ((-b) • (-(b / c), (1 : ℝ))) =
          (-b) ^ 3 * (ofJet z).cubic (-(b / c), 1) := by
        simp only [ofJet, map_smul, smul_apply, smul_eq_mul]
        ring
      have hlab : (ofJet z).normalLabel =
          (-b) * ((ofJet z).label.2 - b / c * (ofJet z).label.1) := by
        show a * (ofJet z).label.1 - b * (ofJet z).label.2 = _
        rw [ha]
        ring
      rw [hu, hcub, hlab]
      have hb4 : 0 < b ^ 4 := by positivity
      nlinarith [mul_pos hb4 hC]
  · refine Or.inl ⟨?_, hd⟩
    have hd' : 0 < a * c - b ^ 2 := hd
    nlinarith [sq_nonneg b]

/-- Minima, saddles and births of indices zero and one are an open condition. -/
theorem isOpenCondition_birthZeroOne :
    IsOpenCondition fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne := by
  refine ⟨?_, isKernelDetermined_isMinimum.or
    (isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne)⟩
  obtain ⟨ha, hc, hb, hd, hN, hu⟩ := continuous_ofJet
  have hl : Continuous fun z : CriticalJet ↦ (ofJet z).label := by
    simp only [ofJet]
    fun_prop
  let U : Set CriticalJet := {z | 0 < (ofJet z).hessVV} ∩
    {z | 0 < (ofJet z).normalLabel * (ofJet z).cubic (ofJet z).normalVector}
  let V : Set CriticalJet := {z | 0 < (ofJet z).hessXX}
  let W : Set CriticalJet := V ∩ (fun z ↦ ((ofJet z).label.2 - (ofJet z).hessXV /
    (ofJet z).hessXX * (ofJet z).label.1) *
      (ofJet z).cubic (-((ofJet z).hessXV / (ofJet z).hessXX), 1)) ⁻¹' Ioi 0 ∩
    {z | (ofJet z).label.2 ≠ 0} ∩
    {z | (ofJet z).hessVV * (ofJet z).label.1 ^ 2 < (ofJet z).hessXX * (ofJet z).label.2 ^ 2}
  have hU : IsOpen U := (isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const
    (hN.mul (continuousOn_univ.1 (continuous_ofJet_cubic hu.continuousOn))))
  have hq : ContinuousOn (fun z : CriticalJet ↦ (ofJet z).hessXV / (ofJet z).hessXX) V :=
    hb.continuousOn.div hc.continuousOn fun z hz ↦ ne_of_gt hz
  have hW : IsOpen W :=
    ((((hl.snd.continuousOn.sub (hq.mul hl.fst.continuousOn)).mul
      (continuous_ofJet_cubic (hq.neg.prodMk continuousOn_const))).isOpen_inter_preimage
        (isOpen_lt continuous_const hc) isOpen_Ioi).inter
      (isOpen_ne_fun hl.snd continuous_const)).inter
        (isOpen_lt (ha.mul (hl.fst.pow 2)) (hc.mul (hl.snd.pow 2)))
  have e : {z : CriticalJet | IsMinimum (ofJet z) ∨ IsSaddle (ofJet z) ∨
      IsBirthZeroOne (ofJet z)} =
      {z | IsMinimum (ofJet z) ∨ IsSaddle (ofJet z)} ∪ (U ∪ W) := by
    ext z
    constructor
    · rintro (h | h | ⟨hd₀, ⟨h, h'⟩ | ⟨h, hc', h'⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · have hb₀ : (ofJet z).hessXV = 0 := by
          simp only [CriticalData.det, h, zero_mul, zero_sub, neg_eq_zero] at hd₀
          exact pow_eq_zero_iff two_ne_zero |>.1 hd₀
        have hl₀ : (ofJet z).label.2 ≠ 0 := fun h₀ ↦ by simp [h₀] at h'
        refine Or.inr (Or.inr ⟨⟨⟨hc', ?_⟩, hl₀⟩, ?_⟩)
        · simpa [hb₀] using h'
        · show (ofJet z).hessVV * (ofJet z).label.1 ^ 2 <
            (ofJet z).hessXX * (ofJet z).label.2 ^ 2
          rw [h, zero_mul]
          have : 0 < (ofJet z).label.2 ^ 2 := by positivity
          exact mul_pos hc' this
    · rintro (h | ⟨h, h'⟩ | ⟨⟨⟨hc', hC⟩, hl₀⟩, hs⟩)
      · exact h.imp_right Or.inl
      · rcases lt_trichotomy (ofJet z).det 0 with hd₀ | hd₀ | hd₀
        · exact Or.inr (Or.inl ⟨hd₀, Or.inr ⟨h, fun h₀ ↦ by simp [h₀] at h'⟩⟩)
        · exact Or.inr (Or.inr ⟨hd₀, Or.inl ⟨h, h'⟩⟩)
        · exact Or.inl ⟨h, hd₀⟩
      · exact mem_of_hessVV_small hc' hl₀ hs hC
  rw [e]
  exact isOpenCondition_minimum_saddle.isOpen.union (hU.union hW)

/-- With maxima they still are an open condition. -/
theorem isOpenCondition_maximum :
    IsOpenCondition fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum := by
  have h := isOpenCondition_birthZeroOne.or isOpenCondition_isMaximum
  simpa only [or_assoc] using h

/-- **The critical data of framed functions are an open condition.** -/
theorem isOpenCondition_isFramed : IsOpenCondition IsFramed := by
  refine ⟨?_, isKernelDetermined_isMinimum.or (isKernelDetermined_isSaddle.or
    (isKernelDetermined_isMaximum.or (isKernelDetermined_isBirthZeroOne.or
      isKernelDetermined_isBirthOneTwo)))⟩
  obtain ⟨ha, -, -, -, hN, hu⟩ := continuous_ofJet
  have hl : Continuous fun z : CriticalJet ↦ (ofJet z).label.2 := by
    simp only [ofJet]
    fun_prop
  let U : Set CriticalJet := {z | (ofJet z).hessVV < 0} ∩ {z | (ofJet z).label.2 ≠ 0} ∩
    {z | 0 < (ofJet z).normalLabel * (ofJet z).cubic (ofJet z).normalVector}
  have hU : IsOpen U := ((isOpen_lt ha continuous_const).inter
    (isOpen_ne_fun hl continuous_const)).inter (isOpen_lt continuous_const
      (hN.mul (continuousOn_univ.1 (continuous_ofJet_cubic hu.continuousOn))))
  have e : {z : CriticalJet | IsFramed (ofJet z)} = {z | IsMinimum (ofJet z) ∨
      IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z) ∨ IsMaximum (ofJet z)} ∪ U := by
    ext z
    constructor
    · rintro (h | h | h | h | ⟨-, h, h', h''⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr ⟨⟨h, h'⟩, h''⟩
    · rintro ((h | h | h | h) | ⟨⟨h, h'⟩, h''⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases lt_trichotomy (ofJet z).det 0 with hd₀ | hd₀ | hd₀
        · exact Or.inr (Or.inl ⟨hd₀, Or.inl ⟨h.le, h'⟩⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hd₀, h, h', h''⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨h, hd₀, h', fun h₀ ↦ by simp [h₀] at h''⟩))
  rw [e]
  exact isOpenCondition_maximum.isOpen.union hU

end CobordismLow.DimensionTwo.Framed
