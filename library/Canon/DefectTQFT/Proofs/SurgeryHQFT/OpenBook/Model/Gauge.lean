/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit

/-!
# From the hexagon to the disc

Three gauges about the middle of the slots measure a rectangle around all slits, the hexagon and
the disc of the page.  Along each ray from the middle the point moves so that its size for the disc
becomes a new one: first the old one, bent smoothly to stay below one, then blended into one by a
product of cut-offs of the six linear forms of the hexagon, and outside the hexagon the size for
the hexagon.  So the map fixes the rectangle, takes the hexagon onto the disc, rim to rim, and is
smooth with positive Jacobian inside.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.newSize`: the size for the disc after the move.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.straighten`, `flatten`: hexagon and disc.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.flatten_straighten`, `straighten_flatten`.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_straighten_add_nine_le_iff`.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.contDiffAt_straighten`, `contDiffAt_flatten`: smooth
  with positive Jacobian inside.
-/

open Set Filter Topology
open Complex (I)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

/-- A continuous positively homogeneous size, zero only at the origin. -/
structure IsSize (g : ℂ → ℝ) : Prop where
  continuous : Continuous g
  smul : ∀ t : ℝ, 0 ≤ t → ∀ u, g (t • u) = t * g u
  pos : ∀ u, u ≠ 0 → 0 < g u

theorem IsSize.map_zero {g : ℂ → ℝ} (hg : IsSize g) : g 0 = 0 := by
  simpa using hg.smul 0 le_rfl 0

theorem IsSize.nonneg {g : ℂ → ℝ} (hg : IsSize g) (u : ℂ) : 0 ≤ g u := by
  rcases eq_or_ne u 0 with rfl | h
  · exact hg.map_zero.ge
  · exact (hg.pos u h).le

/-! ### The three gauges -/

variable {n : ℕ}

/-- The size for the rectangle about the slits. -/
def rectSize (n : ℕ) (u : ℂ) : ℝ :=
  max (|u.re| / ((n : ℝ) / 2 + 1 / 4)) (|u.im| / (3 / 4))

/-- The size for the disc of the page seen from the middle of the slots. -/
def discSize (n : ℕ) (u : ℂ) : ℝ :=
  (u.re * (mid n + 9) +
      √(((n : ℝ) + 9) ^ 2 * u.re ^ 2 + (((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2) * u.im ^ 2)) /
    (((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2)

theorem mid_add_nine_bounds (n : ℕ) : 0 < mid n + 9 ∧ mid n + 9 < (n : ℝ) + 9 := by
  have := (n.cast_nonneg : (0 : ℝ) ≤ n)
  constructor <;> unfold mid <;> linarith

theorem isSize_rectSize (n : ℕ) : IsSize (rectSize n) where
  continuous := by unfold rectSize; fun_prop
  smul t ht u := by
    simp only [rectSize, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      mul_max_of_nonneg _ _ ht, mul_div_assoc]
  pos u hu := by
    have : (0 : ℝ) < (n : ℝ) / 2 + 1 / 4 := by positivity
    rcases ne_or_eq u.re 0 with h | h
    · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    · have h' : u.im ≠ 0 := fun h' => hu (Complex.ext h h')
      exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

theorem isSize_hexSize (n : ℕ) : IsSize (hexSize n) where
  continuous := continuous_hexSize n
  smul t ht u := hexSize_smul n ht u
  pos u hu := by
    have := halfWide_pos n
    have := one_lt_peak n
    rcases ne_or_eq u.re 0 with h | h
    · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
    · have h' : u.im ≠ 0 := fun h' => hu (Complex.ext h h')
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [h, abs_zero, zero_mul, add_zero]
      positivity

theorem isSize_discSize (n : ℕ) : IsSize (discSize n) where
  continuous := by unfold discSize; fun_prop
  smul t ht u := by
    simp only [discSize, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [show ((n : ℝ) + 9) ^ 2 * (t * u.re) ^ 2 +
          (((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2) * (t * u.im) ^ 2 =
        t ^ 2 * (((n : ℝ) + 9) ^ 2 * u.re ^ 2 +
          (((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2) * u.im ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    ring
  pos u hu := by
    obtain ⟨h₀, h₁⟩ := mid_add_nine_bounds n
    set R := (n : ℝ) + 9
    set e := mid n + 9
    have hD : 0 < R ^ 2 - e ^ 2 := by nlinarith
    refine div_pos ?_ hD
    have hne : 0 < u.re ^ 2 + u.im ^ 2 := by
      have := Complex.normSq_pos.2 hu
      rw [Complex.normSq_apply] at this
      linarith
    have hlt : (u.re * e) ^ 2 < R ^ 2 * u.re ^ 2 + (R ^ 2 - e ^ 2) * u.im ^ 2 := by
      nlinarith [mul_pos hD hne]
    have := Real.lt_sqrt_of_sq_lt hlt
    have := (Real.sqrt_sq_eq_abs (u.re * e) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hlt)
    linarith [neg_abs_le (u.re * e)]

/-- The disc is the ball of its size. -/
theorem discSize_le_one_iff (n : ℕ) (u : ℂ) :
    (discSize n u ≤ 1 ↔ ‖u + mid n + 9‖ ≤ (n : ℝ) + 9) ∧
      (discSize n u = 1 ↔ ‖u + mid n + 9‖ = (n : ℝ) + 9) := by
  obtain ⟨h₀, h₁⟩ := mid_add_nine_bounds n
  have hn : ‖u + mid n + 9‖ ^ 2 = (u.re + (mid n + 9)) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hN := norm_nonneg (u + mid n + 9)
  generalize ‖u + mid n + 9‖ = N at *
  rw [discSize]
  set R := (n : ℝ) + 9
  set e := mid n + 9
  set x := u.re
  set y := u.im
  have hD : 0 < R ^ 2 - e ^ 2 := by nlinarith
  set D := R ^ 2 - e ^ 2 with hD'
  set S := √(R ^ 2 * x ^ 2 + D * y ^ 2) with hS
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hS₂ : S ^ 2 = R ^ 2 * x ^ 2 + D * y ^ 2 := Real.sq_sqrt (by positivity)
  have key : S ^ 2 - (D - x * e) ^ 2 = D * (N ^ 2 - R ^ 2) := by rw [hS₂, hn, hD']; ring
  have hxe : N ≤ R → x * e ≤ D := fun h => by
    have : x + e ≤ R := by nlinarith [sq_nonneg y]
    nlinarith
  rw [div_le_one hD, div_eq_one_iff_eq hD.ne']
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hsq : S ^ 2 ≤ (D - x * e) ^ 2 := pow_le_pow_left₀ hS₀ (by linarith) 2
    have hNR : N ^ 2 ≤ R ^ 2 := by
      have := nonpos_of_mul_nonpos_right (by linarith : D * (N ^ 2 - R ^ 2) ≤ 0) hD
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hNR
  · have hxe' := hxe h
    have hsq : D * (N ^ 2 - R ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.2 (pow_le_pow_left₀ hN h 2))
    have := abs_le_of_sq_le_sq' (show S ^ 2 ≤ (D - x * e) ^ 2 by linarith) (by linarith)
    linarith [this.2]
  · have : S ^ 2 = (D - x * e) ^ 2 := by rw [show S = D - x * e by linarith]
    have : N ^ 2 = R ^ 2 := by nlinarith
    nlinarith
  · have hle := hxe h.le
    have : S ^ 2 = (D - x * e) ^ 2 := by
      rw [h, sub_self, mul_zero, sub_eq_zero] at key
      exact key
    have := (sq_eq_sq₀ hS₀ (by linarith)).1 this
    linarith

/-- A unit of the rectangle is smaller than the hexagon and the disc. -/
theorem size_lt_rectSize (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    hexSize n u < rectSize n u ∧ discSize n u < rectSize n u := by
  have hk := (isSize_rectSize n).pos u hu
  set v := (1 / rectSize n u) • u with hv
  have hone : rectSize n v = 1 := by
    rw [hv, (isSize_rectSize n).smul _ (by positivity), one_div, inv_mul_cancel₀ hk.ne']
  obtain ⟨hx, hy⟩ := max_le_iff.1 hone.le
  rw [div_le_one (by positivity)] at hx hy
  have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
  have hP : hexSize n v < 1 := by
    have hH := one_lt_peak n
    have hw : (n : ℝ) / 2 + 1 / 4 < halfWide n := by unfold halfWide; linarith
    refine max_lt ((div_lt_one (halfWide_pos n)).2 (hx.trans_lt hw)) ?_
    calc |v.im| / peak n + |v.re| * ((1 - 1 / peak n) / halfWide n)
        ≤ 3 / 4 / peak n + |v.re| / halfWide n * (1 - 1 / peak n) := by
          rw [div_mul_eq_mul_div, ← mul_div_assoc]
          gcongr
      _ < 1 / peak n + 1 * (1 - 1 / peak n) := by
          have h1 : 0 < 1 - 1 / peak n := sub_pos.2 ((div_lt_one (by linarith)).2 hH)
          have h2 : |v.re| / halfWide n < 1 :=
            (div_lt_one (halfWide_pos n)).2 (hx.trans_lt hw)
          gcongr
          norm_num
      _ = 1 := by ring
  have hD : discSize n v < 1 := by
    refine lt_of_le_of_ne ((discSize_le_one_iff n v).1.2 ?_) fun e => ?_
    all_goals
      have hsq : ‖v + mid n + 9‖ ^ 2 = (v.re + (mid n + 9)) ^ 2 + v.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hlt : (v.re + (mid n + 9)) ^ 2 + v.im ^ 2 < ((n : ℝ) + 9) ^ 2 := by
        have := abs_le.1 hx
        have := abs_le.1 hy
        have h₀ : 0 ≤ v.re + (mid n + 9) := by unfold mid; linarith
        have h₁ : v.re + (mid n + 9) ≤ (n : ℝ) + 9 - 1 / 4 := by unfold mid; linarith
        nlinarith
    · exact abs_le_of_sq_le_sq' (hsq ▸ hlt.le) (by positivity) |>.2
    · rw [((discSize_le_one_iff n v).2).1 e] at hsq
      linarith
  rw [hv, (isSize_hexSize n).smul _ (by positivity), one_div, inv_mul_lt_iff₀ hk, mul_one] at hP
  rw [hv, (isSize_discSize n).smul _ (by positivity), one_div, inv_mul_lt_iff₀ hk, mul_one] at hD
  exact ⟨hP, hD⟩

/-! ### The bent size -/

/-- The identity up to `0`, bent below `1`. -/
def bend (y : ℝ) : ℝ :=
  y / (1 + y * expNegInvGlue y)

theorem bend_denom_pos (y : ℝ) : 0 < 1 + y * expNegInvGlue y := by
  rcases le_total y 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · linarith [mul_nonneg h (expNegInvGlue.nonneg y)]

theorem bend_of_nonpos {y : ℝ} (h : y ≤ 0) : bend y = y := by
  simp [bend, expNegInvGlue.zero_of_nonpos h]

theorem expNegInvGlue_lt_one (y : ℝ) : expNegInvGlue y < 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact one_pos
  · rw [expNegInvGlue, if_neg h.not_ge, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (inv_pos.2 h)

theorem bend_lt_one (y : ℝ) : bend y < 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [bend_of_nonpos h]
    linarith
  rw [bend, div_lt_one (bend_denom_pos y), expNegInvGlue, if_neg h.not_ge]
  have := Real.add_one_lt_exp (x := -y⁻¹) (by linarith [inv_pos.2 h])
  nlinarith [mul_lt_mul_of_pos_left this h, mul_inv_cancel₀ h.ne']

theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun y => (bend_denom_pos y).ne'

theorem deriv_bend_pos (y : ℝ) : 0 < deriv bend y := by
  have he : HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h := (hasDerivAt_id y).div (((hasDerivAt_id y).mul he).const_add 1) (bend_denom_pos y).ne'
  rw [show deriv bend y = _ from h.deriv]
  refine div_pos ?_ (pow_pos (bend_denom_pos y) 2)
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have := expNegInvGlue_lt_one y
    simp only [Pi.mul_apply, id]
    field_simp
    nlinarith

/-- The identity up to `κ`, bent below `1`. -/
def bendFrom (κ x : ℝ) : ℝ :=
  κ + (1 - κ) * bend ((x - κ) / (1 - κ))

theorem bendFrom_of_le {κ x : ℝ} (hκ : κ < 1) (hx : x ≤ κ) : bendFrom κ x = x := by
  have h : (1 : ℝ) - κ ≠ 0 := by linarith
  rw [bendFrom, bend_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    mul_div_cancel₀ _ h, add_sub_cancel]

theorem bendFrom_lt_one {κ : ℝ} (hκ : κ < 1) (x : ℝ) : bendFrom κ x < 1 := by
  rw [bendFrom]
  nlinarith [bend_lt_one ((x - κ) / (1 - κ))]

theorem contDiff_bendFrom (κ : ℝ) : ContDiff ℝ ∞ (bendFrom κ) :=
  contDiff_const.add (contDiff_const.mul
    (contDiff_bend.comp ((contDiff_id.sub contDiff_const).div_const _)))

theorem deriv_bendFrom_pos {κ : ℝ} (hκ : κ < 1) (x : ℝ) : 0 < deriv (bendFrom κ) x := by
  have h := (((contDiff_bend.differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id x).sub_const κ).div_const (1 - κ))).const_mul (1 - κ)).const_add κ
  rw [show deriv (bendFrom κ) x = _ from h.deriv]
  exact mul_pos (by linarith) (mul_pos (deriv_bend_pos _) (div_pos one_pos (by linarith)))

theorem strictMono_bendFrom {κ : ℝ} (hκ : κ < 1) : StrictMono (bendFrom κ) :=
  strictMono_of_deriv_pos (deriv_bendFrom_pos hκ)

/-! ### The blend into the rim -/

/-- The corner of the rectangle around the slits. -/
def corner (n : ℕ) : ℂ :=
  ⟨(n : ℝ) / 2 + 1 / 4, 3 / 4⟩

theorem rectSize_corner (n : ℕ) : rectSize n (corner n) = 1 := by
  have : (0 : ℝ) < (n : ℝ) / 2 + 1 / 4 := by positivity
  simp only [rectSize, corner]
  rw [abs_of_pos this, div_self this.ne', abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num),
    div_self (by norm_num), max_self]

theorem size_corner_lt_one (n : ℕ) :
    hexSize n (corner n) < 1 ∧ discSize n (corner n) < 1 := by
  have h := size_lt_rectSize n (u := corner n) fun h => by simp [corner, Complex.ext_iff] at h
  rwa [rectSize_corner] at h

theorem size_le_corner (n : ℕ) {u : ℂ} (hu : rectSize n u ≤ 1) :
    hexSize n u ≤ hexSize n (corner n) ∧ discSize n u ≤ discSize n (corner n) := by
  obtain ⟨hx, hy⟩ := max_le_iff.1 hu
  rw [div_le_one (by positivity)] at hx hy
  have hX : (0 : ℝ) < (n : ℝ) / 2 + 1 / 4 := by positivity
  have hw := halfWide_pos n
  have hP := one_lt_peak n
  obtain ⟨he, hR⟩ := mid_add_nine_bounds n
  have hD : 0 ≤ ((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2 := by nlinarith
  have ha : 0 ≤ (1 - 1 / peak n) / halfWide n :=
    div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hP.le)) hw.le
  constructor
  · simp only [hexSize, corner, abs_of_pos hX, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    gcongr
  · have hx' : u.re ^ 2 ≤ ((n : ℝ) / 2 + 1 / 4) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hX])
    have hy' : u.im ^ 2 ≤ (3 / 4) ^ 2 := sq_le_sq.2 (by
      rwa [abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)])
    simp only [discSize, corner]
    refine div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) he.le) (Real.sqrt_le_sqrt ?_)) hD
    gcongr

/-- The linear forms of the sides of the hexagon. -/
def rimForm (n : ℕ) (i : Fin 6) (u : ℂ) : ℝ :=
  ![u.re / halfWide n, -u.re / halfWide n,
    u.im / peak n + u.re * ((1 - 1 / peak n) / halfWide n),
    u.im / peak n + -u.re * ((1 - 1 / peak n) / halfWide n),
    -u.im / peak n + u.re * ((1 - 1 / peak n) / halfWide n),
    -u.im / peak n + -u.re * ((1 - 1 / peak n) / halfWide n)] i

theorem rimForm_smul (n : ℕ) (i : Fin 6) (t : ℝ) (u : ℂ) :
    rimForm n i (t • u) = t * rimForm n i u := by
  fin_cases i <;> simp [rimForm] <;> ring

theorem rimForm_le_hexSize (n : ℕ) (i : Fin 6) (u : ℂ) : rimForm n i u ≤ hexSize n u := by
  have hw := halfWide_pos n
  have hP := one_lt_peak n
  have ha : 0 ≤ (1 - 1 / peak n) / halfWide n :=
    div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hP.le)) hw.le
  have hre := le_abs_self u.re
  have hre' := neg_le_abs u.re
  have him := le_abs_self u.im
  have him' := neg_le_abs u.im
  fin_cases i <;> simp only [rimForm, hexSize] <;>
    first
    | exact le_max_of_le_left (div_le_div_of_nonneg_right (by assumption) hw.le)
    | exact le_max_of_le_right (add_le_add (div_le_div_of_nonneg_right (by assumption)
        (by linarith)) (mul_le_mul_of_nonneg_right (by assumption) ha))

theorem exists_rimForm_eq (n : ℕ) (u : ℂ) : ∃ i, rimForm n i u = hexSize n u := by
  rcases max_choice (|u.re| / halfWide n)
    (|u.im| / peak n + |u.re| * ((1 - 1 / peak n) / halfWide n)) with h | h <;>
    rcases abs_choice u.re with a | a <;> rcases abs_choice u.im with b | b <;>
    rw [hexSize, h, a] <;> try rw [b]
  exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩]

/-- The cut-off of one side. -/
def cutOff (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((1 - x) / (1 - hexSize n (corner n)))

/-- The blend: zero on the rectangle, one from the rim on. -/
def blend (n : ℕ) (u : ℂ) : ℝ :=
  1 - ∏ i, cutOff n (rimForm n i u)

theorem cutOff_antitone (n : ℕ) : Antitone (cutOff n) := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith)
    (sub_nonneg.2 (size_corner_lt_one n).1.le))

theorem cutOff_of_le (n : ℕ) {x : ℝ} (h : x ≤ hexSize n (corner n)) : cutOff n x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 (size_corner_lt_one n).1)).2 (by linarith))

theorem cutOff_pos (n : ℕ) {x : ℝ} (h : x < 1) : 0 < cutOff n x :=
  Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) (sub_pos.2 (size_corner_lt_one n).1))

theorem blend_mem (n : ℕ) (u : ℂ) : blend n u ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.2 (Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      fun _ _ => Real.smoothTransition.le_one _)
  · linarith [Finset.prod_nonneg (s := Finset.univ (α := Fin 6))
      (f := fun i => cutOff n (rimForm n i u)) fun _ _ => Real.smoothTransition.nonneg _,
      show blend n u = 1 - ∏ i, cutOff n (rimForm n i u) from rfl]

theorem blend_eq_zero (n : ℕ) {u : ℂ} (h : hexSize n u ≤ hexSize n (corner n)) :
    blend n u = 0 := by
  rw [blend, Finset.prod_eq_one fun i _ => cutOff_of_le n ((rimForm_le_hexSize n i u).trans h),
    sub_self]

theorem blend_lt_one (n : ℕ) {u : ℂ} (h : hexSize n u < 1) : blend n u < 1 :=
  sub_lt_self _ (Finset.prod_pos fun i _ => cutOff_pos n ((rimForm_le_hexSize n i u).trans_lt h))

theorem blend_eq_one (n : ℕ) {u : ℂ} (h : 1 ≤ hexSize n u) : blend n u = 1 := by
  obtain ⟨i, hi⟩ := exists_rimForm_eq n u
  rw [blend, Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (size_corner_lt_one n).1.le))),
    sub_zero]

theorem contDiff_blend (n : ℕ) : ContDiff ℝ ∞ (blend n) := by
  refine contDiff_const.sub (contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ?_).div_const _))
  have hre : ContDiff ℝ ∞ fun u : ℂ => u.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun u : ℂ => u.im := Complex.imCLM.contDiff
  unfold rimForm
  fin_cases i <;> simp <;> fun_prop

/-- Along a ray the blend grows. -/
theorem blend_smul_le (n : ℕ) (u : ℂ) {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') :
    blend n (t • u) ≤ blend n (t' • u) := by
  refine sub_le_sub_left (Finset.prod_le_prod (fun _ _ => Real.smoothTransition.nonneg _)
    fun i _ => ?_) _
  rw [rimForm_smul, rimForm_smul]
  show cutOff n _ ≤ cutOff n _
  rcases le_total (rimForm n i u) 0 with hl | hl
  · have hc := (isSize_hexSize n).nonneg (corner n)
    rw [cutOff_of_le n (x := t * rimForm n i u)
      ((mul_nonpos_of_nonneg_of_nonpos ht hl).trans hc)]
    exact Real.smoothTransition.le_one _
  · exact cutOff_antitone n (mul_le_mul_of_nonneg_right h hl)

/-- The size for the disc after the move. -/
def newSize (n : ℕ) (u : ℂ) : ℝ :=
  (1 - blend n u) * bendFrom (discSize n (corner n)) (discSize n u) +
    blend n u * max 1 (hexSize n u)

theorem newSize_of_rect (n : ℕ) {u : ℂ} (h : rectSize n u ≤ 1) : newSize n u = discSize n u := by
  rw [newSize, blend_eq_zero n (size_le_corner n h).1,
    bendFrom_of_le (size_corner_lt_one n).2 (size_le_corner n h).2]
  ring

theorem newSize_lt_one (n : ℕ) {u : ℂ} (h : hexSize n u < 1) : newSize n u < 1 := by
  rw [newSize, max_eq_left h.le]
  nlinarith [bendFrom_lt_one (size_corner_lt_one n).2 (discSize n u), blend_lt_one n h]

theorem newSize_of_one_le (n : ℕ) {u : ℂ} (h : 1 ≤ hexSize n u) : newSize n u = hexSize n u := by
  rw [newSize, blend_eq_one n h, max_eq_right h]
  ring

theorem continuous_newSize (n : ℕ) : Continuous (newSize n) :=
  ((continuous_const.sub (contDiff_blend n).continuous).mul
    ((contDiff_bendFrom _).continuous.comp (isSize_discSize n).continuous)).add
    ((contDiff_blend n).continuous.mul (continuous_const.max (continuous_hexSize n)))

/-- **Along a ray the new size grows strictly.** -/
theorem newSize_smul_lt (n : ℕ) {u : ℂ} (hu : u ≠ 0) {t t' : ℝ} (ht : 0 ≤ t) (h : t < t') :
    newSize n (t • u) < newSize n (t' • u) := by
  have hκ := (size_corner_lt_one n).2
  have hN : discSize n (t • u) < discSize n (t' • u) := by
    rw [(isSize_discSize n).smul t ht, (isSize_discSize n).smul t' (ht.trans h.le)]
    exact mul_lt_mul_of_pos_right h ((isSize_discSize n).pos u hu)
  have hH : hexSize n (t • u) < hexSize n (t' • u) := by
    rw [hexSize_smul n ht, hexSize_smul n (ht.trans h.le)]
    exact mul_lt_mul_of_pos_right h ((isSize_hexSize n).pos u hu)
  rcases le_or_gt 1 (hexSize n (t' • u)) with h' | h'
  · rw [newSize_of_one_le n h']
    rcases le_or_gt 1 (hexSize n (t • u)) with h'' | h''
    · rwa [newSize_of_one_le n h'']
    · exact (newSize_lt_one n h'').trans_le h'
  · rw [newSize, newSize, max_eq_left h'.le, max_eq_left (hH.trans h').le]
    nlinarith [blend_smul_le n u ht h.le, blend_lt_one n (hH.trans h'),
      strictMono_bendFrom hκ hN, bendFrom_lt_one hκ (discSize n (t' • u))]

/-! ### Hexagon and disc -/

/-- The move along the rays from `0`. -/
def radialMove (n : ℕ) (u : ℂ) : ℂ :=
  (newSize n u / discSize n u) • u

theorem newSize_pos (n : ℕ) {u : ℂ} (hu : u ≠ 0) : 0 < newSize n u := by
  have h := newSize_smul_lt n hu le_rfl zero_lt_one
  rwa [zero_smul, newSize_of_rect n (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one),
    (isSize_discSize n).map_zero, one_smul] at h

theorem radialMove_of_rect (n : ℕ) {u : ℂ} (h : rectSize n u ≤ 1) : radialMove n u = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [radialMove]
  rw [radialMove, newSize_of_rect n h, div_self ((isSize_discSize n).pos u hu).ne', one_smul]

theorem discSize_radialMove (n : ℕ) (u : ℂ) :
    discSize n (radialMove n u) = newSize n u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [newSize_of_rect n (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one)]
    simp [radialMove]
  have hd := (isSize_discSize n).pos u hu
  rw [radialMove, (isSize_discSize n).smul _ (div_nonneg (newSize_pos n hu).le hd.le),
    div_mul_cancel₀ _ hd.ne']

theorem radialMove_bijective (n : ℕ) : Function.Bijective (radialMove n) := by
  refine ⟨fun u v e => ?_, fun w => ?_⟩
  · have e' := congrArg (discSize n) e
    rw [discSize_radialMove, discSize_radialMove] at e'
    rcases eq_or_ne u 0 with rfl | hu
    · by_contra hv
      rw [newSize_of_rect n (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one),
        (isSize_discSize n).map_zero] at e'
      exact (newSize_pos n (Ne.symm hv)).ne e'
    rcases eq_or_ne v 0 with rfl | hv
    · rw [newSize_of_rect n (u := 0) (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one),
        (isSize_discSize n).map_zero] at e'
      exact absurd e' (newSize_pos n hu).ne'
    have hN := newSize_pos n hu
    set t := discSize n v / discSize n u
    have ht : v = t • u := by
      have := congrArg (fun z => (discSize n v / newSize n v) • z) e
      simp only [radialMove, smul_smul] at this
      have hv' := (isSize_discSize n).pos v hv
      have hu' := (isSize_discSize n).pos u hu
      have hNv := newSize_pos n hv
      rw [show discSize n v / newSize n v * (newSize n u / discSize n u) = t by
          rw [e']; simp only [t]; field_simp,
        show discSize n v / newSize n v * (newSize n v / discSize n v) = 1 by field_simp,
        one_smul] at this
      exact this.symm
    have hmono : StrictMonoOn (fun s : ℝ => newSize n (s • u)) (Ici 0) := fun a ha b _ hab =>
      newSize_smul_lt n hu ha hab
    have ht₁ : t = 1 := hmono.injOn (div_nonneg ((isSize_discSize n).nonneg v)
      ((isSize_discSize n).nonneg u)) (zero_le_one (α := ℝ))
      (show newSize n (t • u) = newSize n ((1 : ℝ) • u) by rw [← ht, one_smul, e'])
    rw [ht, ht₁, one_smul]
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp [radialMove]⟩
    have hd := (isSize_discSize n).pos w hw
    have hH := (isSize_hexSize n).pos w hw
    set T := max (1 / hexSize n w) (discSize n w / hexSize n w)
    have hT : 0 ≤ T := le_max_of_le_left (by positivity)
    have hTw : discSize n w ≤ newSize n (T • w) := by
      rw [newSize_of_one_le n, hexSize_smul n hT]
      · exact (div_le_iff₀ hH).1 (le_max_right _ _)
      · rw [hexSize_smul n hT]; exact (div_le_iff₀ hH).1 (le_max_left _ _)
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (f := fun t : ℝ => newSize n (t • w)) hT
      ((continuous_newSize n).comp (continuous_id.smul continuous_const)).continuousOn
      (show discSize n w ∈ Icc _ _ from ⟨by
        simp [newSize_of_rect n (u := 0) (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one),
          (isSize_discSize n).map_zero, hd.le], hTw⟩)
    simp only at e
    rcases ht.1.eq_or_lt with rfl | ht'
    · rw [zero_smul, newSize_of_rect n (by rw [(isSize_rectSize n).map_zero]; exact zero_le_one),
        (isSize_discSize n).map_zero] at e
      linarith
    refine ⟨t • w, ?_⟩
    rw [radialMove, e, (isSize_discSize n).smul t ht.1, smul_smul]
    conv_rhs => rw [← one_smul ℝ w]
    congr 1
    field_simp

theorem continuous_radialMove (n : ℕ) : Continuous (radialMove n) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · refine continuousAt_id.congr ?_
    filter_upwards [(isSize_rectSize n).continuous.continuousAt.eventually_lt continuousAt_const
      (show rectSize n 0 < 1 by rw [(isSize_rectSize n).map_zero]; exact one_pos)] with v hv
    exact (radialMove_of_rect n hv.le).symm
  · exact ((continuous_newSize n).continuousAt.div (isSize_discSize n).continuous.continuousAt
      ((isSize_discSize n).pos u hu).ne').smul continuousAt_id

/-- The map of the hexagon onto the disc. -/
def straighten (n : ℕ) (z : ℂ) : ℂ :=
  mid n + radialMove n (z - mid n)

/-- The map of the disc onto the hexagon. -/
def flatten (n : ℕ) : ℂ → ℂ :=
  Function.invFun (straighten n)

theorem straighten_injective (n : ℕ) : Function.Injective (straighten n) := fun _ _ e =>
  sub_left_injective ((radialMove_bijective n).1 (add_left_cancel e))

theorem straighten_surjective (n : ℕ) : Function.Surjective (straighten n) := fun w => by
  obtain ⟨u, hu⟩ := (radialMove_bijective n).2 (w - mid n)
  exact ⟨u + mid n, by rw [straighten, add_sub_cancel_right, hu, add_sub_cancel]⟩

theorem flatten_straighten (n : ℕ) (z : ℂ) : flatten n (straighten n z) = z :=
  Function.leftInverse_invFun (straighten_injective n) z

theorem straighten_flatten (n : ℕ) (z : ℂ) : straighten n (flatten n z) = z :=
  Function.rightInverse_invFun (straighten_surjective n) z

theorem continuous_straighten (n : ℕ) : Continuous (straighten n) :=
  continuous_const.add ((continuous_radialMove n).comp (continuous_id.sub continuous_const))

/-- **The hexagon goes onto the disc, rim to rim.** -/
theorem norm_straighten_add_nine_le_iff (n : ℕ) (z : ℂ) :
    (‖straighten n z + 9‖ ≤ (n : ℝ) + 9 ↔ z ∈ hexagon n) ∧
      (‖straighten n z + 9‖ = (n : ℝ) + 9 ↔ hexSize n (z - mid n) = 1) := by
  have e := discSize_le_one_iff n (radialMove n (z - mid n))
  rw [discSize_radialMove] at e
  have e' : straighten n z + 9 = radialMove n (z - mid n) + mid n + 9 := by
    rw [straighten]; ring
  rw [e']
  refine ⟨e.1.symm.trans ?_, e.2.symm.trans ?_⟩ <;>
    rcases lt_or_ge (hexSize n (z - mid n)) 1 with h | h
  · exact iff_of_true (newSize_lt_one n h).le h.le
  · rw [newSize_of_one_le n h]; rfl
  · exact iff_of_false (newSize_lt_one n h).ne h.ne
  · rw [newSize_of_one_le n h]

/-- Inside the hexagon goes inside the disc. -/
theorem norm_straighten_add_nine_lt (n : ℕ) {z : ℂ} (hz : hexSize n (z - mid n) < 1) :
    ‖straighten n z + 9‖ < (n : ℝ) + 9 :=
  ((norm_straighten_add_nine_le_iff n z).1.2 hz.le).lt_of_ne fun e =>
    hz.ne ((norm_straighten_add_nine_le_iff n z).2.1 e)

/-- On the rectangle the straightening is the identity. -/
theorem straighten_of_rect (n : ℕ) {z : ℂ} (hz : rectSize n (z - mid n) ≤ 1) :
    straighten n z = z := by
  rw [straighten, radialMove_of_rect n hz, add_sub_cancel]

/-- Near a centre both maps are the identity. -/
theorem straighten_of_near {c : Fin n → ℂ} (hc : IsCentres c) {k : Fin n} {z : ℂ}
    (hz : ‖z - c k‖ ≤ 1 / 10) : straighten n z = z := by
  have h₁ := abs_le.1 ((Complex.abs_re_le_norm (z - c k)).trans hz)
  have h₂ := abs_le.1 ((Complex.abs_im_le_norm (z - c k)).trans hz)
  rw [Complex.sub_re] at h₁
  rw [Complex.sub_im] at h₂
  have h₃ := hc.re_mem k
  have h₄ := abs_le.1 (hc.abs_im_le k)
  refine straighten_of_rect n ?_
  refine max_le ?_ ?_ <;> rw [div_le_one (by positivity), abs_le] <;>
    simp [mid] <;> constructor <;> linarith

/-- Distances from the centres below `1 / 10` are kept. -/
theorem norm_straighten_sub {c : Fin n → ℂ} (hc : IsCentres c) (k : Fin n) (z : ℂ) :
    straighten n z = z ∨ 1 / 10 < ‖straighten n z - c k‖ ∧ 1 / 10 < ‖z - c k‖ := by
  rcases le_or_gt ‖z - c k‖ (1 / 10) with h | h
  · exact Or.inl (straighten_of_near hc h)
  rcases le_or_gt ‖straighten n z - c k‖ (1 / 10) with h' | h'
  · exact Or.inl (straighten_injective n (straighten_of_near hc h'))
  · exact Or.inr ⟨h', h⟩

/-! ### Smoothness -/

theorem contDiffAt_discSize (n : ℕ) {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ∞ (discSize n) u := by
  obtain ⟨he, hR⟩ := mid_add_nine_bounds n
  have hD : 0 < ((n : ℝ) + 9) ^ 2 - (mid n + 9) ^ 2 := by nlinarith
  have hre : ContDiff ℝ ∞ fun u : ℂ => u.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun u : ℂ => u.im := Complex.imCLM.contDiff
  refine ((hre.contDiffAt.mul contDiffAt_const).add
    (((contDiff_const.mul (hre.pow 2)).add (contDiff_const.mul (him.pow 2))).contDiffAt.sqrt
      ?_)).div_const _
  have := Complex.normSq_pos.2 hu
  rw [Complex.normSq_apply] at this
  refine ne_of_gt ?_
  nlinarith [mul_pos hD this]

/-- **Inside the hexagon the move is smooth with positive Jacobian.** -/
theorem contDiffAt_straighten (n : ℕ) {z : ℂ} (hz : hexSize n (z - mid n) < 1) :
    ContDiffAt ℝ ∞ (straighten n) z ∧ 0 < (fderiv ℝ (straighten n) z).det := by
  suffices h : ∀ u, hexSize n u < 1 →
      ContDiffAt ℝ ∞ (radialMove n) u ∧ 0 < (fderiv ℝ (radialMove n) u).det by
    obtain ⟨h₁, h₂⟩ := h _ hz
    refine ⟨contDiffAt_const.add (h₁.comp z (contDiffAt_id.sub contDiffAt_const)), ?_⟩
    have hcomp := ((h₁.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (mid n : ℂ))).const_add (mid n : ℂ)
    rw [show fderiv ℝ (straighten n) z = _ from hcomp.fderiv, ContinuousLinearMap.comp_id]
    exact h₂
  intro u hu'
  rcases eq_or_ne u 0 with rfl | hu
  · have e : radialMove n =ᶠ[𝓝 0] id := by
      filter_upwards [(isSize_rectSize n).continuous.continuousAt.eventually_lt continuousAt_const
        (show rectSize n 0 < 1 by rw [(isSize_rectSize n).map_zero]; exact one_pos)] with v hv
      exact radialMove_of_rect n hv.le
    refine ⟨contDiffAt_id.congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_id, det_eq]
    simp
  set κ := discSize n (corner n)
  have hN := (isSize_discSize n).pos u hu
  have hdisc := contDiffAt_discSize n hu
  set g : ℂ → ℝ := fun v => (1 - blend n v) * bendFrom κ (discSize n v) + blend n v
  have heq : newSize n =ᶠ[𝓝 u] g := by
    filter_upwards [(continuous_hexSize n).continuousAt.eventually_lt continuousAt_const hu']
      with v hv
    rw [newSize, max_eq_left hv.le, mul_one]
  have hnew : ContDiffAt ℝ ∞ (newSize n) u :=
    ((((contDiff_const.sub (contDiff_blend n)).contDiffAt).mul
      ((contDiff_bendFrom κ).contDiffAt.comp u hdisc)).add
        (contDiff_blend n).contDiffAt).congr_of_eventuallyEq heq
  set f : ℂ → ℝ := fun v => newSize n v / discSize n v
  have hf : ContDiffAt ℝ ∞ f u := hnew.div hdisc hN.ne'
  refine ⟨hf.smul contDiffAt_id, ?_⟩
  have hD := ((hf.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id u))
  rw [show fderiv ℝ (radialMove n) u = _ from hD.fderiv, det_eq]
  set Df := fderiv ℝ f u
  have hlin : Df u = u.re * Df 1 + u.im * Df I := by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [map_add, ← Complex.real_smul, show (u.re : ℂ) = u.re • (1 : ℂ) by simp, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  have hfpos : 0 < f u := div_pos (newSize_pos n hu) hN
  -- along the ray the new size grows
  have hray : HasDerivAt (fun r : ℝ => Real.exp r • u) u 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const u
  have h1 : HasDerivAt (fun r : ℝ => f (Real.exp r • u)) (Df u) 0 :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  have h2 : HasDerivAt (fun r : ℝ => newSize n (Real.exp r • u))
      (discSize n u * (Df u + f u)) 0 := by
    refine (((h1.mul (Real.hasDerivAt_exp 0)).const_mul (discSize n u)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)).congr_deriv (by simp)
    have hv : Real.exp r • u ≠ 0 := smul_ne_zero (Real.exp_pos r).ne' hu
    simp only [f, (isSize_discSize n).smul _ (Real.exp_pos r).le, Pi.mul_apply]
    field_simp
  have hB : HasDerivAt (fun r : ℝ => blend n (Real.exp r • u)) (fderiv ℝ (blend n) u u) 0 :=
    ((contDiff_blend n).differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hray
      (by simp)
  have hS : HasDerivAt (fun r : ℝ => bendFrom κ (Real.exp r * discSize n u))
      (deriv (bendFrom κ) (discSize n u) * discSize n u) 0 := by
    simpa [Function.comp_def] using ((contDiff_bendFrom κ).differentiable (by simp)
      _).hasDerivAt.comp (0 : ℝ) ((Real.hasDerivAt_exp 0).mul_const (discSize n u))
  have hB0 : 0 ≤ fderiv ℝ (blend n) u u := by
    rw [← hB.deriv]
    exact Monotone.deriv_nonneg fun a b hab =>
      blend_smul_le n u (Real.exp_pos a).le (Real.exp_le_exp.2 hab)
  have hev : Tendsto (fun r : ℝ => Real.exp r • u) (𝓝 0) (𝓝 u) := by
    simpa using hray.continuousAt.tendsto
  have h3 : HasDerivAt (fun r : ℝ => newSize n (Real.exp r • u)) _ 0 :=
    (((hB.const_sub 1).mul hS).add hB).congr_of_eventuallyEq (by
      filter_upwards [hev.eventually heq] with r hr
      rw [hr]
      simp only [g, (isSize_discSize n).smul _ (Real.exp_pos r).le]
      rfl)
  have hmain : 0 < f u + Df u := by
    have he := h2.unique h3
    simp only [Real.exp_zero, one_smul, one_mul] at he
    have hb := blend_lt_one n hu'
    have hs := deriv_bendFrom_pos (size_corner_lt_one n).2 (discSize n u)
    have := mul_pos (mul_pos (sub_pos.2 hb) hs) hN
    have := mul_nonneg hB0 (sub_nonneg.2 (bendFrom_lt_one (size_corner_lt_one n).2
      (discSize n u)).le)
    exact pos_of_mul_pos_right (a := discSize n u) (by nlinarith) hN.le
  rw [hlin] at hmain
  simp
  nlinarith [mul_pos hfpos hmain]

/-- **Inside the disc the inverse move is smooth with positive Jacobian.** -/
theorem contDiffAt_flatten (n : ℕ) {w : ℂ} (hw : ‖w + 9‖ < (n : ℝ) + 9) :
    ContDiffAt ℝ ∞ (flatten n) w ∧ 0 < (fderiv ℝ (flatten n) w).det := by
  rw [← straighten_flatten n w] at hw
  have hin : hexSize n (flatten n w - mid n) < 1 :=
    ((norm_straighten_add_nine_le_iff n _).1.1 hw.le).lt_of_ne fun e =>
      hw.ne ((norm_straighten_add_nine_le_iff n _).2.2 e)
  obtain ⟨h₁, h₂⟩ := contDiffAt_straighten n hin
  have h := contDiffAt_inverse h₁ h₂ univ_mem fun x _ => flatten_straighten n x
  rwa [straighten_flatten] at h

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
