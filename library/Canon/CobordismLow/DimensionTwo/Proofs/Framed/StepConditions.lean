import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Mathlib.Analysis.Convex.Basic

/-!
# The slope conditions of the two steps

At a step of the filtration the differential of the first time is asked only at some of the new
kinds of points.  At saddles and births of indices zero and one it is to be positive on the closed
negative cone oriented by the label: the Hessian is positive on its kernel and it agrees with the
label on a vector of the cone.  At births of indices one and two it agrees with the label on the
normal vector; maxima ask nothing.  On the data allowed at the step these conditions are open, and
for given derivatives of the last time and label they are convex and non-empty in the differential
of the first time.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.CriticalData.IsConeSlope`, `IsFoldSlope`: the two conditions.
* `CobordismLow.DimensionTwo.Framed.CriticalData.IsSaddleStepSlope`: a cone slope at saddles;
  `IsBirthStepSlope`: at births of indices zero and one; `IsSecondStepSlope`: a fold slope at
  births of indices one and two.

## Main results

* `CobordismLow.DimensionTwo.Framed.isOpenCondition_saddleStep`, `isOpenCondition_birthStep`,
  `isOpenCondition_secondStep`.
* `CobordismLow.DimensionTwo.Framed.convex_saddleStepSlope`, `convex_birthStepSlope`,
  `convex_secondStepSlope`, with `exists_saddleStepSlope`, `exists_birthStepSlope`,
  `exists_secondStepSlope`.
-/

open Set
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismLow.DimensionTwo.Framed

namespace CriticalData

variable (J : CriticalData)

/-- The differential of the first time on the first vector of the frame. -/
def slopeX : ℝ := J.slope (1, 0)

/-- The differential of the first time on the second vector of the frame. -/
def slopeV : ℝ := J.slope (0, 1)

/-- The Hessian on the vector of the kernel of the differential of the first time. -/
def slopeForm : ℝ :=
  J.hessVV * J.slopeX ^ 2 - 2 * J.hessXV * J.slopeX * J.slopeV + J.hessXX * J.slopeV ^ 2

/-- The differential of the first time on `normalVector`. -/
def normalSlope : ℝ := J.hessVV * J.slopeX - J.hessXV * J.slopeV

/-- The differential of the first time is positive on the oriented closed negative cone. -/
def IsConeSlope : Prop :=
  0 < J.slopeForm ∧
    ((J.hessVV ≤ 0 ∧ 0 < J.label.2 * J.slopeV) ∨ (0 < J.hessVV ∧ 0 < J.normalLabel * J.normalSlope))

/-- The differential of the first time agrees with the label on `normalVector`. -/
def IsFoldSlope : Prop := 0 < J.normalLabel * J.normalSlope

/-- The condition of the step of saddles. -/
def IsSaddleStepSlope : Prop := J.IsSaddle → J.IsConeSlope

/-- The condition of the step of births of indices zero and one, asked at these births only. -/
def IsBirthStepSlope : Prop := J.IsBirthZeroOne → J.IsConeSlope

/-- The condition of the step of births of indices one and two, asked at these births only. -/
def IsSecondStepSlope : Prop := J.IsBirthOneTwo → J.IsFoldSlope

end CriticalData

open CriticalData

/-- The differential of the first time of a jet is linear. -/
theorem ofJet_slope_normalVector (z : CriticalJet) :
    (ofJet z).slope (ofJet z).normalVector = (ofJet z).normalSlope := by
  have hu : (ofJet z).normalVector =
      (ofJet z).hessVV • (1, 0) + (-(ofJet z).hessXV) • (0, 1) := by
    ext <;> simp [normalVector]
  rw [hu]
  simp only [normalSlope, slopeX, slopeV, ofJet, map_add, map_smul, smul_eq_mul]
  ring

section KernelDetermined

variable {Q R : CriticalData → Prop}

/-- The slope conditions read no cubic term. -/
theorem isKernelDetermined_isConeSlope : IsKernelDetermined IsConeSlope :=
  isKernelDetermined_of_forall fun J J' h₁ h₂ h₃ h ↦ by
    simpa [IsConeSlope, slopeForm, normalSlope, slopeX, slopeV, hessVV, hessXV, hessXX,
      normalLabel, h₁, h₂, h₃] using h

/-- The fold condition reads no cubic term. -/
theorem isKernelDetermined_isFoldSlope : IsKernelDetermined IsFoldSlope :=
  isKernelDetermined_of_forall fun J J' h₁ h₂ h₃ h ↦ by
    simpa [IsFoldSlope, normalSlope, slopeX, slopeV, hessVV, hessXV, normalLabel, h₁, h₂, h₃]
      using h

end KernelDetermined

section Open

/-- The numbers which the slope conditions read depend continuously on the jet. -/
theorem continuous_ofJet_slope :
    Continuous (fun z : CriticalJet ↦ (ofJet z).slopeX) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).slopeV) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).slopeForm) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).normalSlope) ∧
      Continuous (fun z : CriticalJet ↦ (ofJet z).label) := by
  simp only [slopeForm, normalSlope, slopeX, slopeV, hessVV, hessXV, hessXX, ofJet]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- Jets of saddles with a cone slope form an open set: where the Hessian vanishes on the second
vector the two readings agree. -/
theorem isOpen_saddle_coneSlope :
    IsOpen {z : CriticalJet | IsSaddle (ofJet z) ∧ IsConeSlope (ofJet z)} := by
  obtain ⟨ha, -, -, hd, hN, -⟩ := continuous_ofJet
  obtain ⟨-, hsV, hq, hsu, hl⟩ := continuous_ofJet_slope
  have e : {z : CriticalJet | IsSaddle (ofJet z) ∧ IsConeSlope (ofJet z)} =
      {z | (ofJet z).det < 0} ∩ {z | 0 < (ofJet z).slopeForm} ∩
        ({z | (ofJet z).hessVV < 0} ∩ {z | 0 < (ofJet z).label.2 * (ofJet z).slopeV} ∪
          {z | 0 < (ofJet z).hessVV} ∩
            {z | 0 < (ofJet z).normalLabel * (ofJet z).normalSlope} ∪
          {z | 0 < (ofJet z).label.2 * (ofJet z).slopeV} ∩
            {z | 0 < (ofJet z).normalLabel * (ofJet z).normalSlope}) := by
    ext z
    constructor
    · rintro ⟨⟨hd, -⟩, hq, ⟨h, h'⟩ | h⟩
      · refine ⟨⟨hd, hq⟩, ?_⟩
        rcases h.lt_or_eq with h | h
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · refine Or.inr ⟨h', ?_⟩
          simp only [mem_ofPred_eq]
          simp only [CriticalData.det, h, zero_mul, zero_sub, neg_lt_zero] at hd
          simp only [normalLabel, normalSlope, h, zero_mul, zero_sub, neg_mul_neg]
          nlinarith [mul_pos hd h']
      · exact ⟨⟨hd, hq⟩, Or.inl (Or.inr h)⟩
    · rintro ⟨⟨hd, hq⟩, (⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩⟩
      · exact ⟨⟨hd, Or.inl ⟨h.le, left_ne_zero_of_mul (ne_of_gt h')⟩⟩, hq, Or.inl ⟨h.le, h'⟩⟩
      · exact ⟨⟨hd, Or.inr ⟨h, left_ne_zero_of_mul (ne_of_gt h')⟩⟩, hq, Or.inr ⟨h, h'⟩⟩
      · exact ⟨⟨hd, (le_or_gt _ 0).imp (⟨·, left_ne_zero_of_mul (ne_of_gt h)⟩)
          (⟨·, left_ne_zero_of_mul (ne_of_gt h')⟩)⟩, hq,
          (le_or_gt _ 0).imp (⟨·, h⟩) (⟨·, h'⟩)⟩
  rw [e]
  exact ((isOpen_lt hd continuous_const).inter (isOpen_lt continuous_const hq)).inter
    ((((isOpen_lt ha continuous_const).inter (isOpen_lt continuous_const (hl.snd.mul hsV))).union
      ((isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const (hN.mul hsu)))).union
      ((isOpen_lt continuous_const (hl.snd.mul hsV)).inter
        (isOpen_lt continuous_const (hN.mul hsu))))

/-- Where a positive number is small against the squared mixed term, a combination of two numbers
with it has the sign of the second. -/
theorem normal_mul_pos_of_small {a b c l₁ l₂ s₁ s₂ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : a * c ≤ b ^ 2)
    (hl : |b| * |l₁| < c * |l₂|) (hs : |b| * |s₁| < c * |s₂|) (h : 0 < l₂ * s₂) :
    0 < (a * l₁ - b * l₂) * (a * s₁ - b * s₂) := by
  have hb : 0 < |b| := abs_pos.2 fun h₀ ↦ by nlinarith [mul_pos ha hc]
  have key : ∀ {x y : ℝ}, |b| * |x| < c * |y| → |a * x| < |b * y| := fun {x y} hxy ↦ by
    rw [abs_mul, abs_mul, abs_of_pos ha]
    nlinarith [mul_lt_mul_of_pos_left hxy hb, mul_le_mul_of_nonneg_right hd (abs_nonneg x),
      sq_abs b, abs_nonneg x, abs_nonneg y]
  have h₁ := key hl
  have h₂ := key hs
  have hb' : b ≠ 0 := abs_pos.1 hb
  have hmul : 0 < (b * l₂) * (b * s₂) := by
    have : 0 < b ^ 2 := by positivity
    nlinarith [mul_pos this h]
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hmul)) with hy | hy
  · have hy' : b * s₂ < 0 := by nlinarith
    rw [abs_of_neg hy] at h₁
    rw [abs_of_neg hy'] at h₂
    exact mul_pos (by linarith [neg_abs_le (a * l₁)]) (by linarith [neg_abs_le (a * s₁)])
  · have hy' : 0 < b * s₂ := by nlinarith
    rw [abs_of_pos hy] at h₁
    rw [abs_of_pos hy'] at h₂
    exact mul_pos_of_neg_of_neg (by linarith [le_abs_self (a * l₁)])
      (by linarith [le_abs_self (a * s₁)])

/-- Minima, and saddles and births of indices zero and one with a cone slope, are open. -/
theorem isOpen_minimum_coneSlope :
    IsOpen {z : CriticalJet | IsMinimum (ofJet z) ∨
      ((IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z)) ∧ IsConeSlope (ofJet z))} := by
  obtain ⟨ha, hc, hb, hd, hN, hu⟩ := continuous_ofJet
  obtain ⟨hsX, hsV, hq, hsu, hl⟩ := continuous_ofJet_slope
  let O : Set CriticalJet :=
    {z | IsMinimum (ofJet z) ∨ IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z)} ∩
      {z | 0 < (ofJet z).slopeForm}
  let U : Set CriticalJet := {z | 0 < (ofJet z).hessVV} ∩
    {z | 0 < (ofJet z).normalLabel * (ofJet z).normalSlope}
  let W : Set CriticalJet := {z | 0 < (ofJet z).hessXX} ∩
    {z | 0 < (ofJet z).label.2 * (ofJet z).slopeV} ∩
    ({z | |(ofJet z).hessXV| * |(ofJet z).label.1| < (ofJet z).hessXX * |(ofJet z).label.2|} ∩
      {z | |(ofJet z).hessXV| * |(ofJet z).slopeX| < (ofJet z).hessXX * |(ofJet z).slopeV|})
  have hUW : IsOpen (O ∩ (U ∪ W)) :=
    ((isOpenCondition_birthZeroOne.isOpen).inter (isOpen_lt continuous_const hq)).inter
      (((isOpen_lt continuous_const ha).inter (isOpen_lt continuous_const (hN.mul hsu))).union
        (((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const (hl.snd.mul hsV))).inter
          ((isOpen_lt (hb.abs.mul hl.fst.abs) (hc.mul hl.snd.abs)).inter
            (isOpen_lt (hb.abs.mul hsX.abs) (hc.mul hsV.abs)))))
  have e : {z : CriticalJet | IsMinimum (ofJet z) ∨
      ((IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z)) ∧ IsConeSlope (ofJet z))} =
      {z | IsMinimum (ofJet z)} ∪ {z | IsSaddle (ofJet z) ∧ IsConeSlope (ofJet z)} ∪
        O ∩ (U ∪ W) := by
    ext z
    constructor
    · rintro (h | ⟨h | ⟨hd₀, h⟩, hR⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h, hR⟩)
      · refine Or.inr ⟨⟨Or.inr (Or.inr ⟨hd₀, h⟩), hR.1⟩, ?_⟩
        rcases h with ⟨h₀, -⟩ | ⟨h₀, hc₀, -⟩
        · exact Or.inl ⟨h₀, (hR.2.resolve_left fun h' ↦ h'.1.not_gt h₀).2⟩
        · have hs : 0 < (ofJet z).label.2 * (ofJet z).slopeV :=
            (hR.2.resolve_right fun h' ↦ h'.1.ne' h₀).2
          have hb₀ : (ofJet z).hessXV = 0 := by
            simp only [CriticalData.det, h₀, zero_mul, zero_sub, neg_eq_zero] at hd₀
            exact pow_eq_zero_iff two_ne_zero |>.1 hd₀
          refine Or.inr ⟨⟨hc₀, hs⟩, ?_, ?_⟩
          · simp only [mem_ofPred_eq]
            rw [hb₀, abs_zero, zero_mul]
            exact mul_pos hc₀ (abs_pos.2 (left_ne_zero_of_mul (ne_of_gt hs)))
          · simp only [mem_ofPred_eq]
            rw [hb₀, abs_zero, zero_mul]
            exact mul_pos hc₀ (abs_pos.2 (right_ne_zero_of_mul (ne_of_gt hs)))
    · rintro ((h | ⟨h, hR⟩) | ⟨⟨hO, hq₀⟩, hUW⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h, hR⟩
      · rcases hO with h | hK
        · exact Or.inl h
        refine Or.inr ⟨hK, hq₀, ?_⟩
        rcases hUW with ⟨h, h'⟩ | ⟨⟨hc₀, hs⟩, hl₀, hs₀⟩
        · exact Or.inr ⟨h, h'⟩
        · refine (le_or_gt _ 0).imp (⟨·, hs⟩) fun h ↦ ⟨h, ?_⟩
          refine normal_mul_pos_of_small h hc₀ ?_ hl₀ hs₀ hs
          rcases hK with hK | hK
          · exact sub_nonpos.1 hK.1.le
          · exact (sub_eq_zero.1 hK.1).le
  rw [e]
  exact (isOpenCondition_isMinimum.isOpen.union isOpen_saddle_coneSlope).union hUW

/-- A minimum is no saddle and no birth. -/
theorem IsMinimum.not_saddle_or_birth {J : CriticalData} (h : J.IsMinimum) :
    ¬(J.IsSaddle ∨ J.IsBirthZeroOne) := by
  rintro (h' | h')
  · exact h.2.not_gt h'.1
  · exact h.2.ne' h'.1

/-- The critical points other than births of indices one and two are none of these. -/
theorem not_birthOneTwo {J : CriticalData}
    (h : J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) : ¬J.IsBirthOneTwo := by
  rintro ⟨hd, ha, -⟩
  rcases h with h | h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | h
  · exact h.1.not_gt ha
  · exact h.1.ne hd
  · exact h.not_gt ha
  · exact ha.ne h
  · exact h.2.1.ne' hd

/-- **The step of saddles is open.** -/
theorem isOpenCondition_saddleStep : IsOpenCondition fun J ↦
    (J.IsMinimum ∨ J.IsSaddle) ∧ J.IsSaddleStepSlope := by
  have e : (fun J : CriticalData ↦ (J.IsMinimum ∨ J.IsSaddle) ∧ J.IsSaddleStepSlope) = fun J ↦
      J.IsMinimum ∨ (J.IsSaddle ∧ J.IsConeSlope) := by
    funext J
    refine propext ⟨fun ⟨h, hR⟩ ↦ h.imp id fun h ↦ ⟨h, hR h⟩, ?_⟩
    rintro (h | ⟨h, hR⟩)
    · exact ⟨Or.inl h, fun h' ↦ absurd (Or.inl h') (IsMinimum.not_saddle_or_birth h)⟩
    · exact ⟨Or.inr h, fun _ ↦ hR⟩
  rw [e]
  exact ⟨isOpenCondition_isMinimum.isOpen.union isOpen_saddle_coneSlope,
    isKernelDetermined_isMinimum.or
      (isKernelDetermined_isSaddle.and isKernelDetermined_isConeSlope)⟩

/-- **The step of births of indices zero and one is open.** -/
theorem isOpenCondition_birthStep : IsOpenCondition fun J ↦
    (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope := by
  have e : (fun J : CriticalData ↦
      (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope) = fun J ↦
      (J.IsMinimum ∨ J.IsSaddle) ∨
        (J.IsMinimum ∨ ((J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsConeSlope)) := by
    funext J
    refine propext ⟨fun ⟨h, hR⟩ ↦ ?_, ?_⟩
    · rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr ⟨Or.inr h, hR h⟩)
    · rintro ((h | h) | h | ⟨h, hR⟩)
      · exact ⟨Or.inl h, fun h' ↦ absurd (Or.inr h') (IsMinimum.not_saddle_or_birth h)⟩
      · exact ⟨Or.inr (Or.inl h), fun h' ↦ absurd h'.1 h.1.ne⟩
      · exact ⟨Or.inl h, fun h' ↦ absurd (Or.inr h') (IsMinimum.not_saddle_or_birth h)⟩
      · exact ⟨Or.inr h, fun _ ↦ hR⟩
  rw [e]
  exact isOpenCondition_minimum_saddle.or ⟨isOpen_minimum_coneSlope, isKernelDetermined_isMinimum.or
    ((isKernelDetermined_isSaddle.or isKernelDetermined_isBirthZeroOne).and
      isKernelDetermined_isConeSlope)⟩

/-- **The second step is open.** -/
theorem isOpenCondition_secondStep :
    IsOpenCondition fun J ↦ J.IsFramed ∧ J.IsSecondStepSlope := by
  have e : (fun J : CriticalData ↦ J.IsFramed ∧ J.IsSecondStepSlope) = fun J ↦
      (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) ∨
        (J.IsFramed ∧ J.IsFoldSlope) := by
    funext J
    refine propext ⟨fun ⟨h, hR⟩ ↦ ?_, ?_⟩
    · rcases h with h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), hR h⟩
    · rintro (h | ⟨h, hR⟩)
      · refine ⟨?_, fun h' ↦ absurd h' (not_birthOneTwo h)⟩
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
      · exact ⟨h, fun _ ↦ hR⟩
  rw [e]
  obtain ⟨-, -, -, -, hN, -⟩ := continuous_ofJet
  exact isOpenCondition_maximum.or ⟨isOpenCondition_isFramed.isOpen.inter
    (isOpen_lt continuous_const (hN.mul continuous_ofJet_slope.2.2.2.1)),
    isOpenCondition_isFramed.isKernelDetermined.and isKernelDetermined_isFoldSlope⟩

end Open

section Slope

variable (z : CriticalJet)

/-- The jet with another differential of the first time. -/
def withSlope (s : ℝ × ℝ →L[ℝ] ℝ) : CriticalJet := (z.1, z.2.1, s, z.2.2.2)

/-- Any two values on the vectors of the frame are those of a differential. -/
theorem exists_slope (x y : ℝ) : ∃ s : ℝ × ℝ →L[ℝ] ℝ,
    (ofJet (withSlope z s)).slopeX = x ∧ (ofJet (withSlope z s)).slopeV = y :=
  ⟨x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ, by
    simp [withSlope, ofJet, slopeX, slopeV]⟩

/-- A cone slope exists at saddles and at births of indices zero and one. -/
theorem exists_coneSlope (h : IsSaddle (ofJet z) ∨ IsBirthZeroOne (ofJet z)) :
    ∃ s, IsConeSlope (ofJet (withSlope z s)) := by
  set a := (ofJet z).hessVV
  set b := (ofJet z).hessXV
  set c := (ofJet z).hessXX
  set l := (ofJet z).label.2
  suffices h' : ∃ x y : ℝ, 0 < a * x ^ 2 - 2 * b * x * y + c * y ^ 2 ∧
      ((a ≤ 0 ∧ 0 < l * y) ∨ (0 < a ∧ 0 < (ofJet z).normalLabel * (a * x - b * y))) by
    obtain ⟨x, y, hxy⟩ := h'
    obtain ⟨s, hx, hy⟩ := exists_slope z x y
    refine ⟨s, ?_⟩
    rw [IsConeSlope, slopeForm, normalSlope, hx, hy]
    exact hxy
  have hpos : 0 < a → (ofJet z).normalLabel ≠ 0 → ∃ x y : ℝ,
      0 < a * x ^ 2 - 2 * b * x * y + c * y ^ 2 ∧
      ((a ≤ 0 ∧ 0 < l * y) ∨ (0 < a ∧ 0 < (ofJet z).normalLabel * (a * x - b * y))) := by
    intro ha hL
    refine ⟨(ofJet z).normalLabel, 0, ?_, Or.inr ⟨ha, ?_⟩⟩
    · have : 0 < (ofJet z).normalLabel ^ 2 := by positivity
      nlinarith [mul_pos ha this]
    · have : 0 < (ofJet z).normalLabel ^ 2 := by positivity
      nlinarith [mul_pos ha this]
  rcases h with ⟨hd, ⟨ha, hl⟩ | ⟨ha, hL⟩⟩ | ⟨hd, ⟨ha, hL⟩ | ⟨ha, hc, hl⟩⟩
  · have hd' : a * c - b ^ 2 < 0 := hd
    have hl2 : 0 < l ^ 2 := by positivity
    rcases ha.lt_or_eq with ha | ha
    · refine ⟨b / a * l, l, ?_, Or.inl ⟨ha.le, by nlinarith⟩⟩
      have e : a * (b / a * l) ^ 2 - 2 * b * (b / a * l) * l + c * l ^ 2 =
          (a * c - b ^ 2) / a * l ^ 2 := by
        have : a ≠ 0 := ha.ne
        field_simp
        ring
      rw [e]
      exact mul_pos (div_pos_of_neg_of_neg hd' ha) hl2
    · have ha₀ : a = 0 := ha
      have hb : b ≠ 0 := fun hb ↦ by simp [ha₀, hb] at hd'
      refine ⟨(c - 1) * l / (2 * b), l, ?_, Or.inl ⟨ha.le, by nlinarith⟩⟩
      have e : a * ((c - 1) * l / (2 * b)) ^ 2 - 2 * b * ((c - 1) * l / (2 * b)) * l + c * l ^ 2 =
          l ^ 2 := by rw [ha₀]; field_simp; ring
      rwa [e]
  · exact hpos ha hL
  · exact hpos ha (left_ne_zero_of_mul (ne_of_gt hL))
  · have hl' : l ≠ 0 := left_ne_zero_of_mul (ne_of_gt hl)
    have hl2 : 0 < l ^ 2 := by positivity
    refine ⟨0, l, ?_, Or.inl ⟨ha.le, by nlinarith⟩⟩
    nlinarith [mul_pos (show 0 < c from hc) hl2]

/-- **The condition of the step of saddles can be met by a differential of the first time.** -/
theorem exists_saddleStepSlope :
    ∃ s, IsSaddleStepSlope (ofJet (withSlope z s)) := by
  by_cases h : IsSaddle (ofJet z)
  · obtain ⟨s, hs⟩ := exists_coneSlope z (Or.inl h)
    exact ⟨s, fun _ ↦ hs⟩
  · exact ⟨0, fun h' ↦ absurd h' h⟩

/-- **The condition of the step of births can be met by a differential of the first time.** -/
theorem exists_birthStepSlope :
    ∃ s, IsBirthStepSlope (ofJet (withSlope z s)) := by
  by_cases h : IsBirthZeroOne (ofJet z)
  · obtain ⟨s, hs⟩ := exists_coneSlope z (Or.inr h)
    exact ⟨s, fun _ ↦ hs⟩
  · exact ⟨0, fun h' ↦ absurd h' h⟩

/-- **The second step condition can be met by a differential of the first time.** -/
theorem exists_secondStepSlope :
    ∃ s, IsSecondStepSlope (ofJet (withSlope z s)) := by
  by_cases h : IsBirthOneTwo (ofJet z)
  · have hne : (ofJet z).hessVV ≠ 0 ∧ (ofJet z).normalLabel ≠ 0 :=
      ⟨h.2.1.ne, left_ne_zero_of_mul (ne_of_gt h.2.2.2)⟩
    obtain ⟨s, hx, hy⟩ := exists_slope z ((ofJet z).hessVV * (ofJet z).normalLabel) 0
    refine ⟨s, fun _ ↦ ?_⟩
    rw [IsFoldSlope, normalSlope, hx, hy]
    show 0 < (ofJet z).normalLabel * ((ofJet z).hessVV * _ - _ * 0)
    have : 0 < ((ofJet z).hessVV * (ofJet z).normalLabel) ^ 2 := by
      have := mul_ne_zero hne.1 hne.2
      positivity
    nlinarith
  · exact ⟨0, fun h' ↦ absurd h' h⟩

/-- Convexity of the binary condition which defines a cone slope. -/
theorem coneForm_pos_of_pos {a b c l L : ℝ} {x y x' y' t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (htt : t + t' = 1) (hq : 0 < a * x ^ 2 - 2 * b * x * y + c * y ^ 2)
    (hq' : 0 < a * x' ^ 2 - 2 * b * x' * y' + c * y' ^ 2)
    (h : (a ≤ 0 ∧ 0 < l * y) ∨ (0 < a ∧ 0 < L * (a * x - b * y)))
    (h' : (a ≤ 0 ∧ 0 < l * y') ∨ (0 < a ∧ 0 < L * (a * x' - b * y'))) :
    0 < a * (t * x + t' * x') ^ 2 - 2 * b * (t * x + t' * x') * (t * y + t' * y') +
          c * (t * y + t' * y') ^ 2 ∧
      ((a ≤ 0 ∧ 0 < l * (t * y + t' * y')) ∨
        (0 < a ∧ 0 < L * (a * (t * x + t' * x') - b * (t * y + t' * y')))) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · obtain rfl : t' = 1 := by linarith
    simpa using ⟨hq', h'⟩
  rcases eq_or_lt_of_le ht' with rfl | ht'
  · obtain rfl : t = 1 := by linarith
    simpa using ⟨hq, h⟩
  refine ⟨?_, ?_⟩
  swap
  · rcases h with ⟨ha, h⟩ | ⟨ha, h⟩ <;> rcases h' with ⟨ha', h'⟩ | ⟨ha', h'⟩
    · exact Or.inl ⟨ha, by linarith [mul_pos ht h, mul_pos ht' h']⟩
    · exact absurd ha' ha.not_gt
    · exact absurd ha ha'.not_gt
    · exact Or.inr ⟨ha, by linarith [mul_pos ht h, mul_pos ht' h']⟩
  -- where the polarised form is positive so is the form on the combination
  have of_polar : 0 < a * x * x' - b * (x * y' + x' * y) + c * y * y' →
      0 < a * (t * x + t' * x') ^ 2 - 2 * b * (t * x + t' * x') * (t * y + t' * y') +
        c * (t * y + t' * y') ^ 2 := fun hB ↦ by
    linarith [mul_pos (mul_pos ht ht) hq, mul_pos (mul_pos ht' ht') hq',
      mul_pos (mul_pos ht ht') hB]
  -- with `P = a x - b y` and `D = b² - a c` the form is `(P² - D y²) / a`
  have e : ∀ x y : ℝ, a * (a * x ^ 2 - 2 * b * x * y + c * y ^ 2) =
      (a * x - b * y) ^ 2 - (b ^ 2 - a * c) * y ^ 2 := fun x y ↦ by ring
  rcases h with ⟨ha, h⟩ | ⟨ha, h⟩ <;> rcases h' with ⟨ha', h'⟩ | ⟨ha', h'⟩
  · have hyy : 0 < y * y' := by
      have : 0 < l ^ 2 * (y * y') := by linarith [mul_pos h h']
      exact pos_of_mul_pos_right this (sq_nonneg l)
    refine of_polar ?_
    rcases ha.lt_or_eq with ha | rfl
    · have h₁ : (a * x - b * y) ^ 2 < (b ^ 2 - a * c) * y ^ 2 := by
        linarith [e x y, mul_neg_of_neg_of_pos ha hq]
      have h₂ : (a * x' - b * y') ^ 2 < (b ^ 2 - a * c) * y' ^ 2 := by
        linarith [e x' y', mul_neg_of_neg_of_pos ha hq']
      have hD : 0 < b ^ 2 - a * c :=
        pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg _) h₁) (sq_nonneg y)
      have h₃ : |(a * x - b * y) * (a * x' - b * y')| < (b ^ 2 - a * c) * (y * y') := by
        refine abs_lt_of_sq_lt_sq ?_ (mul_pos hD hyy).le
        calc ((a * x - b * y) * (a * x' - b * y')) ^ 2
            = (a * x - b * y) ^ 2 * (a * x' - b * y') ^ 2 := by ring
          _ < (b ^ 2 - a * c) * y ^ 2 * ((b ^ 2 - a * c) * y' ^ 2) :=
              mul_lt_mul'' h₁ h₂ (sq_nonneg _) (sq_nonneg _)
          _ = ((b ^ 2 - a * c) * (y * y')) ^ 2 := by ring
      have h₄ := (abs_lt.1 h₃).2
      nlinarith
    · have h₁ : 0 < 2 * (y * y') *
          (0 * x * x' - b * (x * y' + x' * y) + c * y * y') := by
        linarith [mul_pos hq (sq_pos_of_ne_zero (right_ne_zero_of_mul hyy.ne')),
          mul_pos hq' (sq_pos_of_ne_zero (left_ne_zero_of_mul hyy.ne'))]
      exact pos_of_mul_pos_right h₁ (by positivity)
  · exact absurd ha' ha.not_gt
  · exact absurd ha ha'.not_gt
  · have hPP : 0 < (a * x - b * y) * (a * x' - b * y') := by
      have : 0 < L ^ 2 * ((a * x - b * y) * (a * x' - b * y')) := by linarith [mul_pos h h']
      exact pos_of_mul_pos_right this (sq_nonneg L)
    rcases le_or_gt (b ^ 2 - a * c) 0 with hD | hD
    · refine pos_of_mul_pos_right (a := a) ?_ ha.le
      rw [e]
      have hlin : t * (L * (a * x - b * y)) + t' * (L * (a * x' - b * y')) > 0 :=
        add_pos (mul_pos ht h) (mul_pos ht' h')
      have hne : a * (t * x + t' * x') - b * (t * y + t' * y') ≠ 0 := fun h₀ ↦ by
        have : L * (a * (t * x + t' * x') - b * (t * y + t' * y')) = 0 := by rw [h₀, mul_zero]
        linarith
      have := sq_pos_of_ne_zero hne
      linarith [mul_nonpos_of_nonpos_of_nonneg hD (sq_nonneg (t * y + t' * y'))]
    · refine of_polar ?_
      have h₁ : (b ^ 2 - a * c) * y ^ 2 < (a * x - b * y) ^ 2 := by
        linarith [e x y, mul_pos ha hq]
      have h₂ : (b ^ 2 - a * c) * y' ^ 2 < (a * x' - b * y') ^ 2 := by
        linarith [e x' y', mul_pos ha hq']
      have h₃ : |(b ^ 2 - a * c) * (y * y')| < (a * x - b * y) * (a * x' - b * y') := by
        refine abs_lt_of_sq_lt_sq ?_ hPP.le
        calc ((b ^ 2 - a * c) * (y * y')) ^ 2
            = (b ^ 2 - a * c) * y ^ 2 * ((b ^ 2 - a * c) * y' ^ 2) := by ring
          _ < (a * x - b * y) ^ 2 * (a * x' - b * y') ^ 2 :=
              mul_lt_mul'' h₁ h₂ (mul_nonneg hD.le (sq_nonneg _)) (mul_nonneg hD.le (sq_nonneg _))
          _ = ((a * x - b * y) * (a * x' - b * y')) ^ 2 := by ring
      have h₄ := (abs_lt.1 h₃).2
      nlinarith

/-- **Cone slopes form a convex set.** -/
theorem convex_coneSlope : Convex ℝ {s | IsConeSlope (ofJet (withSlope z s))} := by
  intro s hs s' hs' t t' ht ht' htt
  have hx : (ofJet (withSlope z (t • s + t' • s'))).slopeX =
      t * (ofJet (withSlope z s)).slopeX + t' * (ofJet (withSlope z s')).slopeX := by
    simp [withSlope, ofJet, slopeX]
  have hy : (ofJet (withSlope z (t • s + t' • s'))).slopeV =
      t * (ofJet (withSlope z s)).slopeV + t' * (ofJet (withSlope z s')).slopeV := by
    simp [withSlope, ofJet, slopeV]
  show IsConeSlope _
  rw [IsConeSlope, slopeForm, normalSlope, hx, hy]
  exact coneForm_pos_of_pos ht ht' htt hs.1 hs'.1 hs.2 hs'.2

/-- **Fold slopes form a convex set.** -/
theorem convex_foldSlope : Convex ℝ {s | IsFoldSlope (ofJet (withSlope z s))} := by
  intro s hs s' hs' t t' ht ht' htt
  have hx : (ofJet (withSlope z (t • s + t' • s'))).slopeX =
      t * (ofJet (withSlope z s)).slopeX + t' * (ofJet (withSlope z s')).slopeX := by
    simp [withSlope, ofJet, slopeX]
  have hy : (ofJet (withSlope z (t • s + t' • s'))).slopeV =
      t * (ofJet (withSlope z s)).slopeV + t' * (ofJet (withSlope z s')).slopeV := by
    simp [withSlope, ofJet, slopeV]
  show IsFoldSlope _
  rw [IsFoldSlope, normalSlope, hx, hy]
  have h₁ : 0 < (ofJet z).normalLabel * ((ofJet z).hessVV * (ofJet (withSlope z s)).slopeX -
      (ofJet z).hessXV * (ofJet (withSlope z s)).slopeV) := hs
  have h₂ : 0 < (ofJet z).normalLabel * ((ofJet z).hessVV * (ofJet (withSlope z s')).slopeX -
      (ofJet z).hessXV * (ofJet (withSlope z s')).slopeV) := hs'
  show 0 < (ofJet z).normalLabel * ((ofJet z).hessVV * _ - (ofJet z).hessXV * _)
  rcases eq_or_lt_of_le ht with rfl | ht
  · obtain rfl : t' = 1 := by linarith
    simpa using h₂
  · nlinarith [mul_pos ht h₁, mul_nonneg ht' h₂.le]

/-- The differentials meeting the condition of the step of saddles form a convex set. -/
theorem convex_saddleStepSlope : Convex ℝ {s | IsSaddleStepSlope (ofJet (withSlope z s))} := by
  by_cases h : IsSaddle (ofJet z)
  · have e : {s | IsSaddleStepSlope (ofJet (withSlope z s))} =
        {s | IsConeSlope (ofJet (withSlope z s))} :=
      Set.ext fun s ↦ ⟨fun h' ↦ h' h, fun h' _ ↦ h'⟩
    rw [e]
    exact convex_coneSlope z
  · have e : {s | IsSaddleStepSlope (ofJet (withSlope z s))} = univ :=
      eq_univ_of_forall fun s h' ↦ absurd h' h
    rw [e]
    exact convex_univ

/-- The differentials meeting the condition of the step of births form a convex set. -/
theorem convex_birthStepSlope : Convex ℝ {s | IsBirthStepSlope (ofJet (withSlope z s))} := by
  by_cases h : IsBirthZeroOne (ofJet z)
  · have e : {s | IsBirthStepSlope (ofJet (withSlope z s))} =
        {s | IsConeSlope (ofJet (withSlope z s))} :=
      Set.ext fun s ↦ ⟨fun h' ↦ h' h, fun h' _ ↦ h'⟩
    rw [e]
    exact convex_coneSlope z
  · have e : {s | IsBirthStepSlope (ofJet (withSlope z s))} = univ :=
      eq_univ_of_forall fun s h' ↦ absurd h' h
    rw [e]
    exact convex_univ

/-- The differentials meeting the second step condition form a convex set. -/
theorem convex_secondStepSlope : Convex ℝ {s | IsSecondStepSlope (ofJet (withSlope z s))} := by
  by_cases h : IsBirthOneTwo (ofJet z)
  · have e : {s | IsSecondStepSlope (ofJet (withSlope z s))} =
        {s | IsFoldSlope (ofJet (withSlope z s))} :=
      Set.ext fun s ↦ ⟨fun h' ↦ h' h, fun h' _ ↦ h'⟩
    rw [e]
    exact convex_foldSlope z
  · have e : {s | IsSecondStepSlope (ofJet (withSlope z s))} = univ :=
      eq_univ_of_forall fun s h' ↦ absurd h' h
    rw [e]
    exact convex_univ

end Slope

end CobordismLow.DimensionTwo.Framed
