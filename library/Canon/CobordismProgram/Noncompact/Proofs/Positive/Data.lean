import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses

/-!
# Critical data with a positive direction, and their labels

A critical point has a positive direction when the Hessian is positive on some vector.  Its label
is adapted when the Hessian is positive on the vectors which the label kills and the label times
the cubic term is positive on the kernel of the Hessian.  Both conditions are open and neither
depends on the frame.  Adapted critical points are minima, saddles and births of indices zero and
one, and all of these have a positive direction.

## Main definitions

* `CobordismProgram.Noncompact.HasPositiveDirection`, `IsLabelled`: the two conditions.
* `CobordismProgram.Noncompact.IsBirthData`: minima, saddles and births of indices zero and one.

## Main results

* `CobordismProgram.Noncompact.isOpenCondition_isLabelled`.
* `CobordismProgram.Noncompact.isBirthData_of_isLabelled`.
* `CobordismProgram.Noncompact.hasPositiveDirection_of_isBirthData`.
* `CobordismProgram.Noncompact.isLabelled_of_isFramed`: a label killing a positive second vector.
* `CobordismProgram.Noncompact.isLabelled_killed`: killing a positive vector keeps adapted labels.
-/

open Set
open CobordismLow.DimensionTwo.Framed

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Noncompact

/-- The value on a vector of the covector with given values on the coordinate vectors. -/
def labelValue (l w : ℝ × ℝ) : ℝ :=
  l.1 * w.1 + l.2 * w.2

/-- The Hessian is positive on some vector. -/
def HasPositiveDirection (J : CriticalData) : Prop :=
  ∃ w, 0 < J.hessian w w

/-- The Hessian is positive on the nonzero vectors killed by the label, and the label times the
cubic term on the nonzero vectors of the kernel of the Hessian. -/
structure IsLabelled (J : CriticalData) : Prop where
  /-- Positive on the kernel of the label. -/
  positive : ∀ w ≠ 0, labelValue J.label w = 0 → 0 < J.hessian w w
  /-- Positive on the kernel of the Hessian. -/
  kernel : ∀ w ≠ 0, (∀ v, J.hessian w v = 0) → 0 < labelValue J.label w * J.cubic w

/-- Minima, saddles and births of indices zero and one: the data of `Generation.birthSub`. -/
abbrev IsBirthData (J : CriticalData) : Prop :=
  J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne

/-- An adapted label reads the cubic term on the kernel only. -/
theorem isKernelDetermined_isLabelled : IsKernelDetermined IsLabelled := by
  intro z z' _ h₁ h₂ h₃ h
  have hH : (ofJet z').hessian = (ofJet z).hessian := funext₂ fun v w ↦ by simp [ofJet, h₁]
  have hl : (ofJet z').label = (ofJet z).label := by simp [ofJet, h₂]
  refine ⟨fun w hw h0 ↦ ?_, fun w hw hk ↦ ?_⟩
  · rw [hH]
    exact h.positive w hw (hl ▸ h0)
  · have hk' : z.1 w = 0 := ContinuousLinearMap.ext fun v ↦ (congrFun₂ hH w v).symm.trans (hk v)
    rw [hl, show (ofJet z').cubic w = (ofJet z).cubic w from h₃ w hk']
    exact h.kernel w hw fun v ↦ (congrFun₂ hH w v).symm.trans (hk v)

/-- The data of a jet are quadratic and cubic in the vector. -/
theorem ofJet_smul (z : CriticalJet) (r : ℝ) (w : ℝ × ℝ) :
    (ofJet z).hessian (r • w) (r • w) = r ^ 2 * (ofJet z).hessian w w ∧
      (ofJet z).cubic (r • w) = r ^ 3 * (ofJet z).cubic w := by
  constructor <;> simp [ofJet] <;> ring

/-- An adapted label is an open condition. -/
theorem isOpenCondition_isLabelled : IsOpenCondition IsLabelled := by
  refine ⟨isOpen_iff_mem_nhds.2 fun z (hz : IsLabelled (ofJet z)) ↦ ?_,
    isKernelDetermined_isLabelled⟩
  let good : CriticalJet × (ℝ × ℝ) → Prop := fun p ↦
    (labelValue (ofJet p.1).label p.2 ≠ 0 ∨ 0 < p.1.1 p.2 p.2) ∧
      (p.1.1 p.2 ≠ 0 ∨ 0 < labelValue (ofJet p.1).label p.2 * (ofJet p.1).cubic p.2)
  have hl : Continuous fun p : CriticalJet × (ℝ × ℝ) ↦ labelValue (ofJet p.1).label p.2 := by
    simp only [labelValue, ofJet]
    fun_prop
  have hgood : IsOpen {p | good p} := by
    have h₁ : Continuous fun p : CriticalJet × (ℝ × ℝ) ↦ p.1.1 p.2 p.2 := by fun_prop
    have h₂ : Continuous fun p : CriticalJet × (ℝ × ℝ) ↦ p.1.1 p.2 := by fun_prop
    have h₃ : Continuous fun p : CriticalJet × (ℝ × ℝ) ↦ (ofJet p.1).cubic p.2 := by
      simp only [ofJet]
      fun_prop
    exact ((isOpen_ne_fun hl continuous_const).union (isOpen_lt continuous_const h₁)).inter
      ((isOpen_ne_fun h₂ continuous_const).union (isOpen_lt continuous_const (hl.mul h₃)))
  have hmem : ∀ w ∈ Metric.sphere (0 : ℝ × ℝ) 1, good (z, w) := fun w hw ↦ by
    have hw0 : w ≠ 0 := Metric.ne_of_mem_sphere hw one_ne_zero
    refine ⟨?_, ?_⟩
    · exact (em' (labelValue (ofJet z).label w = 0)).imp id (hz.positive w hw0)
    · exact (em' (z.1 w = 0)).imp id fun h ↦ hz.kernel w hw0 fun v ↦ by
        simp [ofJet, h]
  filter_upwards [(isCompact_sphere (0 : ℝ × ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun z w ↦ good (z, w)) fun w hw ↦ hgood.eventually_mem (hmem w hw)] with z' hz'
  have key : ∀ w : ℝ × ℝ, w ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ∃ u ∈ Metric.sphere (0 : ℝ × ℝ) 1, w = r • u := fun w hw ↦
    ⟨‖w‖, norm_pos_iff.2 hw, ‖w‖⁻¹ • w, by simp [norm_smul, hw],
      (smul_inv_smul₀ (norm_ne_zero_iff.2 hw) w).symm⟩
  refine ⟨fun w hw h0 ↦ ?_, fun w hw hk ↦ ?_⟩ <;> obtain ⟨r, hr, u, hu, rfl⟩ := key w hw
  · have h : 0 < (ofJet z').hessian u u := (hz' u hu).1.resolve_left fun h ↦ h (by
      simp only [labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
      refine (mul_eq_zero.1 ?_).resolve_left hr.ne'
      linear_combination h0)
    rw [(ofJet_smul z' r u).1]
    positivity
  · have h := (hz' u hu).2.resolve_left fun h ↦ h (ContinuousLinearMap.ext fun v ↦ by
      have := hk v
      simp only [ofJet, map_smul, smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hr.ne')
    rw [(ofJet_smul z' r u).2,
      show labelValue (ofJet z').label (r • u) = r * labelValue (ofJet z').label u by
        simp [labelValue]; ring]
    nlinarith [mul_pos (pow_pos hr 4) h]

/-- An adapted label has a positive direction. -/
theorem hasPositiveDirection_of_isLabelled {J : CriticalData} (h : IsLabelled J) :
    HasPositiveDirection J := by
  by_cases hl : J.label = 0
  · exact ⟨(1, 0), h.positive _ (by simp) (by simp [labelValue, hl])⟩
  · refine ⟨(-J.label.2, J.label.1), h.positive _ (fun h0 ↦ hl ?_) (by simp [labelValue]; ring)⟩
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h0
    exact Prod.ext h0.2 h0.1

/-- Minima, saddles and births of indices zero and one have a positive direction. -/
theorem hasPositiveDirection_of_isBirthData {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v)
    (h : IsBirthData (ofJet z)) :
    HasPositiveDirection (ofJet z) := by
  by_contra hneg
  simp only [HasPositiveDirection, not_exists, not_lt] at hneg
  have ha : (ofJet z).hessVV ≤ 0 := hneg (0, 1)
  have hc : (ofJet z).hessXX ≤ 0 := hneg (1, 0)
  rcases h with ⟨ha', -⟩ | ⟨hd, -⟩ | ⟨-, ⟨ha', -⟩ | ⟨-, hc', -⟩⟩
  · exact ha'.not_ge ha
  · have hval : ∀ p q : ℝ, p ^ 2 * (ofJet z).hessXX + 2 * p * q * (ofJet z).hessXV +
        q ^ 2 * (ofJet z).hessVV ≤ 0 := fun p q ↦ by
      have h := hneg (p • (1, 0) + q • (0, 1))
      simp only [CriticalData.hessXX, CriticalData.hessXV, CriticalData.hessVV, ofJet, map_add,
        map_smul, add_apply, smul_apply, smul_eq_mul, hz (0, 1) (1, 0)] at h ⊢
      linear_combination h
    rw [CriticalData.det] at hd
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [hval (ofJet z).hessVV (-(ofJet z).hessXV), mul_pos_of_neg_of_neg ha' hd]
    · have h := hval (2 * (ofJet z).hessXV) (1 - (ofJet z).hessXX)
      rw [ha'] at h hd
      nlinarith
  · exact ha'.not_ge ha
  · exact hc'.not_ge hc

/-- The Hessian of a symmetric jet on a vector. -/
theorem ofJet_hessian_eq {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v) (v w : ℝ × ℝ) :
    (ofJet z).hessian v w = v.1 * w.1 * (ofJet z).hessXX +
      (v.1 * w.2 + v.2 * w.1) * (ofJet z).hessXV + v.2 * w.2 * (ofJet z).hessVV := by
  have e : ∀ u : ℝ × ℝ, u = u.1 • (1, 0) + u.2 • (0, 1) := fun u ↦ by ext <;> simp
  show z.1 v w = _
  conv_lhs => rw [e v, e w]
  simp only [CriticalData.hessXX, CriticalData.hessXV, CriticalData.hessVV, ofJet, map_add,
    map_smul, add_apply, smul_apply, smul_eq_mul, hz (0, 1) (1, 0)]
  ring

/-- **Adapted data are minima, saddles or births of indices zero and one.** -/
theorem isBirthData_of_isLabelled {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v)
    (h : IsLabelled (ofJet z)) : IsBirthData (ofJet z) := by
  set a := (ofJet z).hessVV
  set b := (ofJet z).hessXV
  set c := (ofJet z).hessXX
  have hH := ofJet_hessian_eq hz
  obtain ⟨w, hw⟩ := hasPositiveDirection_of_isLabelled h
  rw [hH] at hw
  have hd' : (ofJet z).det = a * c - b ^ 2 := rfl
  rcases lt_trichotomy (ofJet z).det 0 with hd | hd | hd
  · refine .inr (.inl ⟨hd, (le_or_gt a 0).imp (fun ha ↦ ⟨ha, fun hl ↦ ?_⟩)
      fun ha ↦ ⟨ha, fun hl ↦ ?_⟩⟩)
    · have := h.positive (0, 1) (by simp) (by simp [labelValue, hl])
      exact this.not_ge ha
    · have := h.positive (ofJet z).normalVector
        (fun h0 ↦ ha.ne' (congrArg Prod.fst h0))
        ((show labelValue (ofJet z).label (ofJet z).normalVector = (ofJet z).normalLabel by
          simp only [labelValue, CriticalData.normalVector, CriticalData.normalLabel]; ring).trans
          hl)
      rw [hH, CriticalData.normalVector] at this
      nlinarith [mul_neg_of_pos_of_neg ha (hd' ▸ hd : a * c - b ^ 2 < 0)]
  · rw [hd'] at hd
    have hd₀ : (ofJet z).det = 0 := hd'.trans hd
    rcases lt_trichotomy a 0 with ha | ha | ha
    · nlinarith [sq_nonneg (a * w.2 + b * w.1), mul_neg_of_neg_of_pos ha hw]
    · have hb : b = 0 := by
        rw [ha, zero_mul, zero_sub, neg_eq_zero] at hd
        exact pow_eq_zero_iff two_ne_zero |>.1 hd
      refine .inr (.inr ⟨hd₀, .inr ⟨ha, ?_, ?_⟩⟩)
      · change 0 < c
        rw [show (ofJet z).hessVV = 0 from ha, show (ofJet z).hessXV = 0 from hb] at hw
        by_contra hc
        nlinarith [mul_self_nonneg w.1]
      · have := h.kernel (0, 1) (by simp) fun v ↦ by
          rw [hH]
          simp [show (ofJet z).hessVV = 0 from ha, show (ofJet z).hessXV = 0 from hb]
        simpa [labelValue] using this
    · refine .inr (.inr ⟨hd₀, .inl ⟨ha, ?_⟩⟩)
      have := h.kernel (ofJet z).normalVector
        (fun h0 ↦ ha.ne' (congrArg Prod.fst h0)) fun v ↦ by
          rw [hH, CriticalData.normalVector]
          linear_combination v.1 * hd
      rwa [show labelValue (ofJet z).label (ofJet z).normalVector = (ofJet z).normalLabel by
        simp only [labelValue, CriticalData.normalVector, CriticalData.normalLabel]; ring] at this
  · rw [hd'] at hd
    refine .inl ⟨?_, hd'.symm ▸ hd⟩
    change 0 < a
    by_contra ha
    rcases (not_lt.1 ha).lt_or_eq with ha | ha
    · nlinarith [sq_nonneg (a * w.2 + b * w.1), mul_neg_of_neg_of_pos ha hw, sq_nonneg w.1]
    · rw [ha, zero_mul] at hd
      nlinarith [sq_nonneg b]

/-- **A label killing a positive second vector.** Framed data with such a label are adapted. -/
theorem isLabelled_of_isFramed {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v)
    (ha : 0 < (ofJet z).hessVV) (hl : (ofJet z).label.2 = 0) (h : (ofJet z).IsFramed) :
    IsLabelled (ofJet z) := by
  set a := (ofJet z).hessVV
  set b := (ofJet z).hessXV
  set c := (ofJet z).hessXX
  have hH := ofJet_hessian_eq hz
  have hN : (ofJet z).normalLabel = a * (ofJet z).label.1 := by
    simp [CriticalData.normalLabel, hl, a]
  have hbirth : (ofJet z).det = 0 →
      0 < (ofJet z).normalLabel * (ofJet z).cubic (ofJet z).normalVector := fun hd ↦ by
    rcases h with ⟨-, hd'⟩ | ⟨hd', -⟩ | ⟨-, hd', -⟩ | ⟨-, ⟨-, h⟩ | ⟨h0, -⟩⟩ | ⟨-, h0, -⟩
    exacts [absurd hd hd'.ne', absurd hd hd'.ne, absurd hd hd'.ne', h, absurd h0 ha.ne',
      absurd h0 ha.not_gt]
  refine ⟨fun w hw h0 ↦ ?_, fun w hw hk ↦ ?_⟩
  · simp only [labelValue, hl, zero_mul, add_zero, mul_eq_zero] at h0
    rw [hH]
    rcases h0 with h0 | h0
    · have hd : 0 < a * c - b ^ 2 := by
        rcases h with ⟨-, hd⟩ | ⟨-, ⟨h', -⟩ | ⟨-, h'⟩⟩ | ⟨h', -⟩ | ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ |
          ⟨-, h', -⟩
        exacts [hd, absurd ha h'.not_gt, absurd (by simp [hN, h0]) h', absurd ha h'.not_gt,
          absurd h' (by simp [hN, h0]), absurd h' ha.ne', absurd ha h'.not_gt]
      rcases eq_or_ne w.1 0 with hp | hp
      · have hq : w.2 ≠ 0 := fun hq ↦ hw (Prod.ext hp hq)
        rw [hp]
        have : 0 < w.2 * w.2 * a := mul_pos (mul_self_pos.2 hq) ha
        nlinarith
      · nlinarith [sq_nonneg (a * w.2 + b * w.1), mul_pos hd (mul_self_pos.2 hp)]
    · have hq : w.2 ≠ 0 := fun hq ↦ hw (Prod.ext h0 hq)
      rw [h0]
      have : 0 < w.2 * w.2 * a := mul_pos (mul_self_pos.2 hq) ha
      nlinarith
  · have h₁ := hk (0, 1)
    have h₂ := hk (1, 0)
    rw [hH] at h₁ h₂
    simp only [mul_zero, mul_one, zero_add, add_zero, zero_mul] at h₁ h₂
    have hp : w.1 ≠ 0 := fun hp ↦ hw (Prod.ext hp (by
      rw [hp, zero_mul, zero_add] at h₁
      exact (mul_eq_zero.1 h₁).resolve_right ha.ne'))
    have hd : (ofJet z).det = 0 := (mul_eq_zero.1 (show w.1 * (a * c - b ^ 2) = 0 by
      linear_combination a * h₂ - b * h₁)).resolve_left hp
    have hwu : w = (w.1 / a) • (ofJet z).normalVector := by
      simp only [CriticalData.normalVector, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext (div_mul_cancel₀ _ ha.ne').symm ?_
      change w.2 = w.1 / a * -b
      field_simp
      linarith
    have hval : labelValue (ofJet z).label w * (ofJet z).cubic w =
        (w.1 / a) ^ 4 * ((ofJet z).normalLabel * (ofJet z).cubic (ofJet z).normalVector) := by
      conv_lhs => rw [hwu, (ofJet_smul z _ _).2]
      simp only [labelValue, CriticalData.normalVector, CriticalData.normalLabel, Prod.smul_mk,
        smul_eq_mul]
      ring
    rw [hval]
    have : 0 < (w.1 / a) ^ 4 := by positivity
    exact mul_pos this (hbirth hd)

/-- **Killing a positive vector keeps adapted labels.** Subtracting from a label part of its
multiple of the Hessian with a vector on which that is positive keeps it adapted. -/
theorem isLabelled_killed {z : CriticalJet} (hz : ∀ v w, z.1 v w = z.1 w v)
    (h : IsLabelled (ofJet z)) {E : ℝ × ℝ} (hE : 0 < z.1 E E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {l : ℝ × ℝ} (hl : ∀ w, labelValue l w =
      labelValue (ofJet z).label w - θ * labelValue (ofJet z).label E * (z.1 E w / z.1 E E)) :
    IsLabelled (ofJet (z.1, z.2.1, z.2.2.1, l)) := by
  refine ⟨fun w hw h0 ↦ ?_, fun w hw hk ↦ ?_⟩
  · change labelValue l w = 0 at h0
    rw [hl] at h0
    set q := z.1 E w / z.1 E E with hq
    have hqE : z.1 E w = q * z.1 E E := (div_mul_cancel₀ _ hE.ne').symm
    change 0 < z.1 w w
    by_cases hu : w - (θ * q) • E = 0
    · rw [sub_eq_zero] at hu
      have hq0 : θ * q ≠ 0 := fun h0 ↦ hw (by rw [hu, h0, zero_smul])
      rw [hu]
      simp only [map_smul, smul_apply, smul_eq_mul]
      nlinarith [mul_pos (mul_self_pos.2 hq0) hE]
    · have hpos := h.positive _ hu (by
        simp only [labelValue, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h0 ⊢
        linear_combination h0)
      change 0 < z.1 (w - (θ * q) • E) (w - (θ * q) • E) at hpos
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hz w E, hqE] at hpos
      have h2 : 0 ≤ θ * (2 - θ) := mul_nonneg hθ.1 (by linarith [hθ.2])
      nlinarith [mul_nonneg (mul_nonneg h2 (mul_self_nonneg q)) hE.le]
  · have hk' : ∀ v, (ofJet z).hessian w v = 0 := hk
    change 0 < labelValue l w * (ofJet z).cubic w
    rw [hl, show z.1 E w = 0 from (hz E w).trans (hk' E), zero_div, mul_zero, sub_zero]
    exact h.kernel w hw hk'

end CobordismProgram.Noncompact
