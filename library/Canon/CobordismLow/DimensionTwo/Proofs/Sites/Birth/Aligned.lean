import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes

/-!
# Frames and labels aligned with a fold

Let the last time be `m X + ε Y ^ 2` in coordinates `(X, Y)`, the first time being `X`, and let `c`
stand for the second derivative of `m`.  A frame, given by the coordinates of its two vectors, and
a label are aligned with the fold when they satisfy an open condition, convex in the label, under
which each critical point is allowed: the label is positive on the negative cone on the side of
increasing `X` when `ε = 1`; when `ε = -1` the second vector is negative for the Hessian, the label
does not vanish on it and is positive on the vector orthogonal to it, turned to increasing `X`.

## Main definitions

* `CobordismLow.Sites.frameDet`, `labelX`, `labelY`, `IsAligned`.

## Main results

* `CobordismLow.Sites.IsAligned.isMinimum`, `isSaddle`, `isBirthZeroOne` for `ε = 1`;
  `isMaximum`, `isSaddle_neg`, `isBirthOneTwo` for `ε = -1`.
* `CobordismLow.Sites.IsAligned.combine`: the labels aligned with a frame form a convex set.
-/

noncomputable section

namespace CobordismLow.Sites

open CobordismLow.DimensionTwo.Framed (CriticalData)

/-- The determinant of a frame in the coordinates. -/
def frameDet (M : Fin 2 → Fin 2 → ℝ) : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- A frame is independent exactly when its determinant is not zero. -/
theorem linearIndependent_iff_frameDet_ne_zero {M : Fin 2 → Fin 2 → ℝ} :
    LinearIndependent ℝ M ↔ frameDet M ≠ 0 := by
  rw [show frameDet M = (Matrix.of M).det from (Matrix.det_fin_two _).symm, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  rfl

/-- The determinant of an independent frame is not zero. -/
theorem frameDet_ne_zero {M : Fin 2 → Fin 2 → ℝ} (h : LinearIndependent ℝ M) : frameDet M ≠ 0 :=
  linearIndependent_iff_frameDet_ne_zero.1 h

/-- Frames with a nonzero determinant are independent. -/
theorem linearIndependent_of_frameDet {M : Fin 2 → Fin 2 → ℝ} (h : frameDet M ≠ 0) :
    LinearIndependent ℝ M :=
  linearIndependent_iff_frameDet_ne_zero.2 h

/-- The value on the first coordinate vector of the covector with given values on a frame. -/
def labelX (M : Fin 2 → Fin 2 → ℝ) (a : ℝ × ℝ) : ℝ := (a.1 * M 1 1 - a.2 * M 0 1) / frameDet M

/-- The value on the second coordinate vector of the covector with given values on a frame. -/
def labelY (M : Fin 2 → Fin 2 → ℝ) (a : ℝ × ℝ) : ℝ := (a.2 * M 0 0 - a.1 * M 1 0) / frameDet M

/-- The frame and the label are aligned with a fold of sign `ε` with curvature `c`. -/
def IsAligned (ε c : ℝ) (M : Fin 2 → Fin 2 → ℝ) (a : ℝ × ℝ) : Prop :=
  frameDet M ≠ 0 ∧
    (ε = 1 ∧ 0 < labelX M a ∧ -c * labelY M a ^ 2 < 2 * labelX M a ^ 2 ∨
      ε = -1 ∧ M 1 1 ≠ 0 ∧ c * M 1 0 ^ 2 < 2 * M 1 1 ^ 2 ∧ a.2 ≠ 0 ∧
        0 < labelX M a + labelY M a * (c * M 1 0 / (2 * M 1 1)))

variable {ε c : ℝ} {M : Fin 2 → Fin 2 → ℝ} {a : ℝ × ℝ}

/-- The first value of the covector with given values on a frame. -/
theorem label_fst (h : frameDet M ≠ 0) (a : ℝ × ℝ) :
    labelX M a * M 0 0 + labelY M a * M 0 1 = a.1 := by
  simp only [labelX, labelY]
  field_simp
  simp only [frameDet]
  ring

/-- The second value of the covector with given values on a frame. -/
theorem label_snd (h : frameDet M ≠ 0) (a : ℝ × ℝ) :
    labelX M a * M 1 0 + labelY M a * M 1 1 = a.2 := by
  simp only [labelX, labelY]
  field_simp
  simp only [frameDet]
  ring

/-- For `ε = 1` the label is positive on the negative cone. -/
theorem IsAligned.cone (h : IsAligned 1 c M a) :
    0 < labelX M a ∧ -c * labelY M a ^ 2 < 2 * labelX M a ^ 2 := by
  obtain ⟨-, h | h⟩ := h
  · exact h.2
  · norm_num at h

/-- For `ε = -1` the second vector is negative and the label nonzero on it. -/
theorem IsAligned.negative (h : IsAligned (-1) c M a) :
    M 1 1 ≠ 0 ∧ c * M 1 0 ^ 2 < 2 * M 1 1 ^ 2 ∧ a.2 ≠ 0 ∧
      0 < labelX M a + labelY M a * (c * M 1 0 / (2 * M 1 1)) := by
  obtain ⟨-, h | h⟩ := h
  · norm_num at h
  · exact h.2

section Data

variable {J : CriticalData}

/-- The data of a critical point of a fold in a frame: the Hessian is that of
`c X ^ 2 / 2 + ε Y ^ 2`. -/
def HasFoldHessian (ε c : ℝ) (M : Fin 2 → Fin 2 → ℝ) (J : CriticalData) : Prop :=
  ∀ v w, J.hessian v w =
    c * (v.1 * M 0 0 + v.2 * M 1 0) * (w.1 * M 0 0 + w.2 * M 1 0) +
      2 * ε * (v.1 * M 0 1 + v.2 * M 1 1) * (w.1 * M 0 1 + w.2 * M 1 1)

/-- The Hessian on the second vector. -/
theorem HasFoldHessian.hessVV (hH : HasFoldHessian ε c M J) :
    J.hessVV = c * M 1 0 ^ 2 + 2 * ε * M 1 1 ^ 2 := by
  rw [CriticalData.hessVV, hH]; ring

/-- The determinant of the Hessian. -/
theorem HasFoldHessian.det_eq (hH : HasFoldHessian ε c M J) :
    J.det = 2 * ε * c * frameDet M ^ 2 := by
  rw [CriticalData.det, CriticalData.hessVV, CriticalData.hessXV, CriticalData.hessXX, hH, hH, hH,
    frameDet]
  ring

/-- The vector orthogonal to the second one, in the coordinates. -/
theorem HasFoldHessian.normalVector_fst (hH : HasFoldHessian ε c M J) :
    J.normalVector.1 * M 0 0 + J.normalVector.2 * M 1 0 = 2 * ε * M 1 1 * frameDet M := by
  rw [CriticalData.normalVector, CriticalData.hessVV, CriticalData.hessXV, hH, hH, frameDet]
  ring

/-- The second coordinate of that vector. -/
theorem HasFoldHessian.normalVector_snd (hH : HasFoldHessian ε c M J) :
    J.normalVector.1 * M 0 1 + J.normalVector.2 * M 1 1 = -(c * M 1 0 * frameDet M) := by
  rw [CriticalData.normalVector, CriticalData.hessVV, CriticalData.hessXV, hH, hH, frameDet]
  ring

/-- The value of the label on that vector. -/
theorem HasFoldHessian.normalLabel_eq (hH : HasFoldHessian ε c M J) (hd : frameDet M ≠ 0)
    (ha : J.label = a) :
    J.normalLabel = frameDet M * (2 * ε * M 1 1 * labelX M a - c * M 1 0 * labelY M a) := by
  rw [CriticalData.normalLabel, ha]
  conv_lhs => rw [← label_fst hd a, ← label_snd hd a]
  rw [CriticalData.hessVV, CriticalData.hessXV, hH, hH, frameDet]
  ring

/-- A fold of positive curvature gives a minimum. -/
theorem IsAligned.isMinimum (h : IsAligned 1 c M a) (hH : HasFoldHessian 1 c M J) (hc : 0 < c) :
    J.IsMinimum := by
  have hd := h.1
  refine ⟨?_, ?_⟩
  · rw [hH.hessVV]
    rcases eq_or_ne (M 1 1) 0 with h1 | h1
    · have : M 1 0 ≠ 0 := fun h0 ↦ hd (by simp [frameDet, h0, h1])
      rw [h1]; positivity
    · positivity
  · rw [hH.det_eq]; positivity

variable (ha : J.label = a)
include ha

/-- A fold of negative curvature gives a saddle. -/
theorem IsAligned.isSaddle (h : IsAligned 1 c M a) (hH : HasFoldHessian 1 c M J) (hc : c < 0) :
    J.IsSaddle := by
  have hd := h.1
  obtain ⟨hX, hXY⟩ := h.cone
  have hMne : M 1 0 = 0 → M 1 1 ≠ 0 := fun h0 h1 ↦ hd (by simp [frameDet, h0, h1])
  refine ⟨?_, ?_⟩
  · rw [hH.det_eq]
    have : 0 < frameDet M ^ 2 := by positivity
    nlinarith
  rcases le_or_gt J.hessVV 0 with ha₀ | ha₀ <;> rw [hH.hessVV] at ha₀
  · refine Or.inl ⟨hH.hessVV.trans_le ha₀, fun hg ↦ ?_⟩
    have hg' : labelX M a * M 1 0 + labelY M a * M 1 1 = 0 := by
      rw [label_snd hd a, ← ha]; exact hg
    have hsq : M 1 0 ^ 2 * labelX M a ^ 2 = M 1 1 ^ 2 * labelY M a ^ 2 := by
      linear_combination (labelX M a * M 1 0 - labelY M a * M 1 1) * hg'
    rcases eq_or_ne (M 1 0) 0 with h0 | h0
    · rw [h0] at ha₀
      have : 0 < M 1 1 ^ 2 := pow_two_pos_of_ne_zero (hMne h0)
      nlinarith
    · have : 0 < M 1 0 ^ 2 := pow_two_pos_of_ne_zero h0
      nlinarith [mul_le_mul_of_nonneg_right ha₀ (sq_nonneg (labelY M a)),
        mul_lt_mul_of_pos_left hXY this]
  · refine Or.inr ⟨hH.hessVV.trans_gt ha₀, ?_⟩
    rw [hH.normalLabel_eq hd ha]
    refine mul_ne_zero hd fun h' ↦ ?_
    have hsq : 4 * M 1 1 ^ 2 * labelX M a ^ 2 = c ^ 2 * M 1 0 ^ 2 * labelY M a ^ 2 := by
      linear_combination (2 * M 1 1 * labelX M a + c * M 1 0 * labelY M a) * h'
    have hX2 : 0 < labelX M a ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right ha₀ hX2,
      mul_le_mul_of_nonneg_left hXY.le (mul_nonneg (neg_nonneg.2 hc.le) (sq_nonneg (M 1 0)))]

/-- A fold of negative curvature with `ε = -1` gives a maximum. -/
theorem IsAligned.isMaximum (h : IsAligned (-1) c M a) (hH : HasFoldHessian (-1) c M J)
    (hc : c < 0) : J.IsMaximum := by
  obtain ⟨hM, hneg, hg, hpos⟩ := h.negative
  refine ⟨?_, ?_, ha ▸ hg, ?_⟩
  · rw [hH.hessVV]; linarith
  · rw [hH.det_eq]
    have : 0 < frameDet M ^ 2 := pow_two_pos_of_ne_zero h.1
    nlinarith
  · rw [hH.normalLabel_eq h.1 ha,
      show 2 * (-1) * M 1 1 * labelX M a - c * M 1 0 * labelY M a =
        -(2 * M 1 1) * (labelX M a + labelY M a * (c * M 1 0 / (2 * M 1 1))) by
        field_simp; ring]
    exact mul_ne_zero h.1 (mul_ne_zero (by simp [hM]) hpos.ne')

/-- A fold of positive curvature with `ε = -1` gives a saddle. -/
theorem IsAligned.isSaddle_neg (h : IsAligned (-1) c M a) (hH : HasFoldHessian (-1) c M J)
    (hc : 0 < c) : J.IsSaddle := by
  obtain ⟨-, hneg, hg, -⟩ := h.negative
  refine ⟨?_, Or.inl ⟨?_, ha ▸ hg⟩⟩
  · rw [hH.det_eq]
    have : 0 < frameDet M ^ 2 := pow_two_pos_of_ne_zero h.1
    nlinarith
  · rw [hH.hessVV]; linarith

variable {m₃ : ℝ} (hm₃ : 0 < m₃)
  (hcubic : ∀ v, v.1 * M 0 1 + v.2 * M 1 1 = 0 → J.cubic v = m₃ * (v.1 * M 0 0 + v.2 * M 1 0) ^ 3)
include hm₃ hcubic

/-- A fold of curvature zero gives a birth of indices zero and one. -/
theorem IsAligned.isBirthZeroOne (h : IsAligned 1 0 M a) (hH : HasFoldHessian 1 0 M J) :
    J.IsBirthZeroOne := by
  have hd := h.1
  obtain ⟨hX, -⟩ := h.cone
  refine ⟨by rw [hH.det_eq]; ring, ?_⟩
  rcases eq_or_ne (M 1 1) 0 with h1 | h1
  · refine Or.inr ⟨by rw [hH.hessVV, h1]; ring, ?_, ?_⟩
    · rw [CriticalData.hessXX, hH]
      have : M 0 1 ≠ 0 := fun h0 ↦ hd (by simp [frameDet, h0, h1])
      have := mul_self_pos.2 this
      nlinarith
    · have h0 : M 1 0 ≠ 0 := fun h0 ↦ hd (by simp [frameDet, h0, h1])
      rw [hcubic (0, 1) (by simp [h1]), ha, ← label_snd hd a, h1,
        show (labelX M a * M 1 0 + labelY M a * 0) * (m₃ * (0 * M 0 0 + 1 * M 1 0) ^ 3) =
          labelX M a * m₃ * (M 1 0 ^ 2 * M 1 0 ^ 2) by ring]
      positivity
  · refine Or.inl ⟨by rw [hH.hessVV]; have := mul_self_pos.2 h1; nlinarith, ?_⟩
    rw [hH.normalLabel_eq hd ha, hcubic _ (by rw [hH.normalVector_snd]; ring),
      hH.normalVector_fst, show frameDet M * (2 * 1 * M 1 1 * labelX M a - 0 * M 1 0 * labelY M a) *
        (m₃ * (2 * 1 * M 1 1 * frameDet M) ^ 3) =
          16 * (labelX M a * m₃) * ((M 1 1 * frameDet M) ^ 2 * (M 1 1 * frameDet M) ^ 2) by ring]
    positivity

/-- A fold of curvature zero with `ε = -1` gives a birth of indices one and two. -/
theorem IsAligned.isBirthOneTwo (h : IsAligned (-1) 0 M a) (hH : HasFoldHessian (-1) 0 M J) :
    J.IsBirthOneTwo := by
  obtain ⟨hM, -, hg, hpos⟩ := h.negative
  have hd := h.1
  simp only [zero_mul, zero_div, mul_zero, add_zero] at hpos
  refine ⟨by rw [hH.det_eq]; ring, ?_, ha ▸ hg, ?_⟩
  · rw [hH.hessVV]; have := mul_self_pos.2 hM; nlinarith
  · rw [hH.normalLabel_eq hd ha, hcubic _ (by rw [hH.normalVector_snd]; ring),
      hH.normalVector_fst,
      show frameDet M * (2 * (-1) * M 1 1 * labelX M a - 0 * M 1 0 * labelY M a) *
        (m₃ * (2 * (-1) * M 1 1 * frameDet M) ^ 3) =
          16 * (labelX M a * m₃) * ((M 1 1 * frameDet M) ^ 2 * (M 1 1 * frameDet M) ^ 2) by ring]
    positivity

end Data

/-- Two labels aligned with one frame, with values on the second vector of one sign, give aligned
labels on the segment between them. -/
theorem IsAligned.combine {b : ℝ × ℝ} (h : IsAligned ε c M a) (h' : IsAligned ε c M b)
    (hsign : ε = -1 → 0 < a.2 * b.2) {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w = 1) :
    IsAligned ε c M (u • a + w • b) := by
  have hX : labelX M (u • a + w • b) = u * labelX M a + w * labelX M b := by
    simp [labelX]; ring
  have hY : labelY M (u • a + w • b) = u * labelY M a + w * labelY M b := by
    simp [labelY]; ring
  obtain ⟨hd, h | h⟩ := h
  · obtain ⟨rfl, hXa, ha⟩ := h
    obtain ⟨hXb, hb⟩ := h'.cone
    refine ⟨hd, Or.inl ⟨rfl, ?_⟩⟩
    rw [hX, hY]
    have hpos : 0 < u * labelX M a + w * labelX M b := by
      rcases hu.eq_or_lt with rfl | hu'
      · obtain rfl : w = 1 := by linarith
        linarith
      · nlinarith [mul_pos hu' hXa, mul_nonneg hw hXb.le]
    refine ⟨hpos, ?_⟩
    rcases le_or_gt 0 c with hc | hc
    · nlinarith [mul_nonneg hc (sq_nonneg (u * labelY M a + w * labelY M b)), mul_pos hpos hpos]
    · set k := Real.sqrt (-c / 2)
      have hk : 0 ≤ k := Real.sqrt_nonneg _
      have hk2 : k ^ 2 = -c / 2 := Real.sq_sqrt (by linarith)
      have hlt : ∀ {X Y : ℝ}, 0 < X → -c * Y ^ 2 < 2 * X ^ 2 → |k * Y| < X := fun {X Y} hX hY ↦
        abs_lt_of_sq_lt_sq (by rw [mul_pow, hk2]; linarith) hX.le
      have h₁ := abs_lt.1 (hlt hXa ha)
      have h₂ := abs_lt.1 (hlt hXb hb)
      have : |k * (u * labelY M a + w * labelY M b)| < u * labelX M a + w * labelX M b := by
        rcases hu.eq_or_lt with rfl | hu'
        · obtain rfl : w = 1 := by linarith
          simp only [zero_mul, one_mul, zero_add]
          exact hlt hXb hb
        · rw [abs_lt]
          constructor <;> nlinarith [mul_lt_mul_of_pos_left h₁.1 hu',
            mul_lt_mul_of_pos_left h₁.2 hu', mul_le_mul_of_nonneg_left h₂.1.le hw,
            mul_le_mul_of_nonneg_left h₂.2.le hw]
      have := sq_lt_sq' (abs_lt.1 this).1 (abs_lt.1 this).2
      rw [mul_pow, hk2] at this
      linarith
  · obtain ⟨rfl, hM, hc, hga, hpa⟩ := h
    obtain ⟨-, -, hgb, hpb⟩ := h'.negative
    refine ⟨hd, Or.inr ⟨rfl, hM, hc, ?_, ?_⟩⟩
    · have := hsign rfl
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      intro h0
      have e : u * a.2 ^ 2 + w * (a.2 * b.2) = 0 := by linear_combination a.2 * h0
      have := sq_pos_of_ne_zero hga
      rcases hu.eq_or_lt with rfl | hu' <;> nlinarith [mul_nonneg hw this.le]
    · rw [hX, hY]
      rcases hu.eq_or_lt with rfl | hu'
      · obtain rfl : w = 1 := by linarith
        linarith
      · nlinarith [mul_pos hu' hpa, mul_nonneg hw hpb.le]

end CobordismLow.Sites
