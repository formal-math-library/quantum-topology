/-
The height profile of a top arc and the reparametrization that lets it descend vertically.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a top arc

`exists_profile`: between prescribed parameters `l < a < m₁ < d < b` there is a smooth bump that
rises from `l` to a single maximum between `m₁` and `d`, falls to zero shortly after `b`, is
lower at `b` than at `a` and higher at `d` than at `m₁`.

`collapseMap c w`: the smooth monotone map of the line that sends the interval of radius `w` about
`c` to `c` and moves nothing outside the interval of radius `2 w`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

/-- The bump of a top arc: properties used by the lifts. -/
structure IsProfile (P : ℝ → ℝ) (l a m₁ m d b r : ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ P
  /-- It lies between `0` and `1`. -/
  mem_Icc : ∀ t, P t ∈ Icc (0 : ℝ) 1
  /-- It vanishes outside its interval. -/
  eq_zero : ∀ t, t ∉ Ioo l r → P t = 0
  /-- The maximum is after `m₁`. -/
  lt_max : m₁ < m
  /-- The maximum is before `d`. -/
  max_lt : m < d
  /-- It rises up to the maximum. -/
  deriv_pos : ∀ t ∈ Ioo l m, 0 < deriv P t
  /-- It falls after the maximum. -/
  deriv_neg : ∀ t ∈ Ioo m r, deriv P t < 0
  /-- It is positive at `a`. -/
  pos : 0 < P a
  /-- It is lower at `b` than at `a`. -/
  stop_lt : P b < P a
  /-- It is higher at `d` than at `m₁`. -/
  high : P m₁ < P d

/-- The product of the two exponential cut-offs. -/
def bumpProduct (l r k t : ℝ) : ℝ :=
  expNegInvGlue ((t - l) / k) * expNegInvGlue (r - t)

/-- Inside the interval the bump is the exponential `exp (-k/(t-l) - 1/(r-t))`. -/
theorem bumpProduct_eq_exp {l r k t : ℝ} (hk : 0 < k) (ht : t ∈ Ioo l r) :
    bumpProduct l r k t = Real.exp (-k / (t - l) - (r - t)⁻¹) := by
  have h1 : ¬ (t - l) / k ≤ 0 := not_le.2 (div_pos (sub_pos.2 ht.1) hk)
  simp only [bumpProduct, expNegInvGlue, if_neg h1, if_neg (not_le.2 (sub_pos.2 ht.2)),
    ← Real.exp_add]
  congr 1
  rw [inv_div]
  ring

/-- The derivative of the bump inside the interval. -/
theorem deriv_bumpProduct {l r k t : ℝ} (hk : 0 < k) (ht : t ∈ Ioo l r) :
    deriv (bumpProduct l r k) t =
      Real.exp (-k / (t - l) - (r - t)⁻¹) * (k / (t - l) ^ 2 - 1 / (r - t) ^ 2) := by
  have h1 : t - l ≠ 0 := (sub_pos.2 ht.1).ne'
  have h2 : r - t ≠ 0 := (sub_pos.2 ht.2).ne'
  have e : bumpProduct l r k =ᶠ[𝓝 t] fun s => Real.exp (-k / (s - l) - (r - s)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using bumpProduct_eq_exp hk hs
  rw [e.deriv_eq]
  refine HasDerivAt.deriv ?_
  exact ((((hasDerivAt_const t (-k)).div ((hasDerivAt_id t).sub_const l) h1).sub
    (((hasDerivAt_id t).const_sub r).inv h2)).exp).congr_deriv (by simp)

/-- A weight for which the maximum falls between `m₁` and `d`, with `d` higher than `m₁`. -/
theorem exists_weight {l m₁ d r : ℝ} (hlm : l < m₁) (hm₁d : m₁ < d) (hdr : d < r) :
    ∃ k S : ℝ, 0 < S ∧ S ^ 2 = k ∧ k ≤ (d - l) ^ 2 / (r - d) ^ 2 ∧
      (m₁ - l) * (d - l) < k * ((r - d) * (r - m₁)) ∧
        m₁ < (l + S * r) / (1 + S) ∧ (l + S * r) / (1 + S) < d := by
  have hrd : 0 < r - d := sub_pos.2 hdr
  have hrm : 0 < r - m₁ := by linarith
  have hml : 0 < m₁ - l := sub_pos.2 hlm
  set u : ℝ := (m₁ - l) / (r - m₁) with hu
  set v : ℝ := (d - l) / (r - d) with hv
  have hu0 : 0 < u := div_pos hml hrm
  have huv : u < v := by
    rw [hu, hv, div_lt_div_iff₀ hrm hrd]
    nlinarith
  have hk : u ^ 2 < u * v ∧ u * v < v ^ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨S, hS1, hS2⟩ : ∃ S, Real.sqrt (u * v) < S ∧ S < v := by
    refine exists_between ?_
    rw [Real.sqrt_lt' (by linarith)]
    exact hk.2
  have hS0 : 0 < S := lt_of_le_of_lt (Real.sqrt_nonneg _) hS1
  have hSu : u < S := lt_of_le_of_lt (Real.le_sqrt_of_sq_le hk.1.le) hS1
  refine ⟨S ^ 2, S, hS0, rfl, ?_, ?_, ?_, ?_⟩
  · rw [← div_pow]
    exact pow_le_pow_left₀ hS0.le hS2.le 2
  · have h := (Real.sqrt_lt' hS0).1 hS1
    rw [hu, hv, div_mul_div_comm, div_lt_iff₀ (mul_pos hrm hrd)] at h
    linarith [mul_comm (r - d) (r - m₁)]
  · rw [lt_div_iff₀ (by linarith)]
    have := hSu
    rw [hu, div_lt_iff₀ hrm] at this
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    have := hS2
    rw [hv, lt_div_iff₀ hrd] at this
    nlinarith

/-- The bump rises before its critical point and falls after it. -/
theorem deriv_bumpProduct_sign {l r S t : ℝ} (hS : 0 < S) (ht : t ∈ Ioo l r) :
    (t < (l + S * r) / (1 + S) → 0 < deriv (bumpProduct l r (S ^ 2)) t) ∧
      ((l + S * r) / (1 + S) < t → deriv (bumpProduct l r (S ^ 2)) t < 0) := by
  have h1 : 0 < t - l := sub_pos.2 ht.1
  have h2 : 0 < r - t := sub_pos.2 ht.2
  rw [deriv_bumpProduct (pow_pos hS 2) ht]
  constructor
  · intro h
    refine mul_pos (Real.exp_pos _) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (by linarith)] at h
    rw [div_lt_div_iff₀ (pow_pos h2 2) (pow_pos h1 2), one_mul, ← mul_pow]
    exact pow_lt_pow_left₀ (by linarith) h1.le two_ne_zero
  · intro h
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.2 ?_)
    rw [div_lt_iff₀ (by linarith)] at h
    rw [div_lt_div_iff₀ (pow_pos h1 2) (pow_pos h2 2), one_mul, ← mul_pow]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero

/-- The bump takes values in `[0, 1]`. -/
theorem bumpProduct_mem_Icc (l r k t : ℝ) : bumpProduct l r k t ∈ Icc (0 : ℝ) 1 := by
  have hle : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
    rcases le_or_gt x 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h]; exact zero_le_one
    · simp only [expNegInvGlue, if_neg (not_le.2 h)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_pos.2 h).le)
  exact ⟨mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _),
    mul_le_one₀ (hle _) (expNegInvGlue.nonneg _) (hle _)⟩

/-- **Profiles exist**, ending as soon after `b` as wanted. -/
theorem exists_profile {l a m₁ d b r₀ : ℝ} (hla : l < a) (ham₁ : a < m₁) (hm₁d : m₁ < d)
    (hdb : d < b) (hbr : b < r₀) :
    ∃ P m r, IsProfile P l a m₁ m d b r ∧ b < r ∧ r ≤ r₀ := by
  have hlm : l < m₁ := hla.trans ham₁
  have hba : 0 < b - a := sub_pos.2 ((ham₁.trans hm₁d).trans hdb)
  have hal : 0 < a - l := sub_pos.2 hla
  obtain ⟨K₀, hK₀⟩ : ∃ K, K = (d - l) ^ 2 / (b - d) ^ 2 := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨ε, hε0, hεr, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ - b ∧
      K₀ / (a - l) + 1 / (b - a) < ε⁻¹ := by
    refine ⟨min (r₀ - b) (1 / (K₀ / (a - l) + 1 / (b - a) + 1)),
      lt_min (sub_pos.2 hbr) (by positivity), min_le_left _ _, ?_⟩
    refine lt_of_lt_of_le ?_ (inv_anti₀ (lt_min (sub_pos.2 hbr) (by positivity)) (min_le_right _ _))
    simp
  obtain ⟨r, rfl⟩ : ∃ r, r = b + ε := ⟨_, rfl⟩
  have hdr : d < b + ε := by linarith
  obtain ⟨k, S, hS, rfl, hkhi, hklo, hm₁, hmd⟩ := exists_weight hlm hm₁d hdr
  obtain ⟨m, rfl⟩ : ∃ m, m = (l + S * (b + ε)) / (1 + S) := ⟨_, rfl⟩
  have hk : 0 < S ^ 2 := pow_pos hS 2
  have hmem : ∀ t, l < t → t ≤ b → t ∈ Ioo l (b + ε) := fun t h h' => ⟨h, by linarith⟩
  have hlb : l < b := by linarith
  refine ⟨bumpProduct l (b + ε) (S ^ 2), _, b + ε, ⟨?_, bumpProduct_mem_Icc _ _ _, ?_, hm₁, hmd,
    ?_, ?_, ?_, ?_, ?_⟩, by linarith, by linarith⟩
  · exact (expNegInvGlue.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro t ht
    rw [bumpProduct]
    rcases le_or_gt t l with h | h
    · rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hk.le),
        zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos (x := b + ε - t) ?_, mul_zero]
      exact sub_nonpos.2 (not_lt.1 fun h' => ht ⟨h, h'⟩)
  · exact fun t ht => (deriv_bumpProduct_sign hS ⟨ht.1, ht.2.trans (hmd.trans hdr)⟩).1 ht.2
  · exact fun t ht => (deriv_bumpProduct_sign hS ⟨(hlm.trans hm₁).trans ht.1, ht.2⟩).2 ht.1
  · rw [bumpProduct_eq_exp hk (hmem a hla (sub_pos.1 hba).le)]
    exact Real.exp_pos _
  · rw [bumpProduct_eq_exp hk (hmem a hla (sub_pos.1 hba).le),
      bumpProduct_eq_exp hk (hmem b hlb le_rfl)]
    refine Real.exp_lt_exp.2 ?_
    have hkK : S ^ 2 ≤ K₀ := hkhi.trans (by
      rw [hK₀]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by
          have : 0 < b - d := sub_pos.2 hdb
          positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2))
    have h1 : S ^ 2 / (a - l) ≤ K₀ / (a - l) := div_le_div_of_nonneg_right hkK hal.le
    have h2 : (b + ε - a)⁻¹ ≤ 1 / (b - a) := by
      rw [one_div]
      exact inv_anti₀ hba (by linarith)
    have h3 : 0 < S ^ 2 / (b - l) := div_pos hk (sub_pos.2 hlb)
    simp only [neg_div, add_sub_cancel_left]
    linarith
  · rw [bumpProduct_eq_exp hk (hmem m₁ hlm (by linarith)),
      bumpProduct_eq_exp hk (hmem d (by linarith) hdb.le)]
    refine Real.exp_lt_exp.2 ?_
    have h1 : 0 < m₁ - l := sub_pos.2 hlm
    have h2 : 0 < d - l := by linarith
    have h3 : 0 < b + ε - d := by linarith
    have h4 : 0 < b + ε - m₁ := by linarith
    have e : (-S ^ 2 / (d - l) - (b + ε - d)⁻¹) - (-S ^ 2 / (m₁ - l) - (b + ε - m₁)⁻¹) =
        (d - m₁) * (S ^ 2 * ((b + ε - d) * (b + ε - m₁)) - (m₁ - l) * (d - l)) /
          ((m₁ - l) * (d - l) * ((b + ε - d) * (b + ε - m₁))) := by
      field_simp
      ring
    refine sub_pos.1 ?_
    rw [e]
    exact div_pos (mul_pos (sub_pos.2 hm₁d) (sub_pos.2 hklo))
      (mul_pos (mul_pos h1 h2) (mul_pos h3 h4))

/-- The map of the line that sends `[c - w, c + w]` to `c` and is the identity outside
`[c - 2 w, c + 2 w]`. -/
def collapseMap (c w t : ℝ) : ℝ :=
  c + (t - c) * Real.smoothTransition (((t - c) ^ 2 - w ^ 2) / (3 * w ^ 2))

/-- The collapse is smooth. -/
theorem contDiff_collapseMap (c w : ℝ) : ContDiff ℝ ∞ (collapseMap c w) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)))

/-- The collapse sends `[c - w, c + w]` to `c`. -/
theorem collapseMap_of_abs_le {c w t : ℝ} (h : |t - c| ≤ w) : collapseMap c w t = c := by
  have : (t - c) ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [collapseMap, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero, add_zero]

/-- The collapse is the identity at distance at least `2 w` from `c`. -/
theorem collapseMap_of_le_abs {c w t : ℝ} (hw : 0 < w) (h : 2 * w ≤ |t - c|) :
    collapseMap c w t = t := by
  have : (2 * w) ^ 2 ≤ (t - c) ^ 2 := by
    rw [← sq_abs (t - c)]; exact pow_le_pow_left₀ (by linarith) h 2
  rw [collapseMap, Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).2 (by linarith)), mul_one, add_sub_cancel]

/-- The collapse moves every point towards the centre. -/
theorem collapseMap_mem_uIcc (c w t : ℝ) : collapseMap c w t ∈ uIcc c t := by
  have h0 := Real.smoothTransition.nonneg (((t - c) ^ 2 - w ^ 2) / (3 * w ^ 2))
  have h1 := Real.smoothTransition.le_one (((t - c) ^ 2 - w ^ 2) / (3 * w ^ 2))
  rw [mem_uIcc, collapseMap]
  rcases le_total c t with h | h
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- The collapse has nonnegative derivative, positive at distance more than `w` from `c`. -/
theorem deriv_collapseMap_nonneg (c w t : ℝ) : 0 ≤ deriv (collapseMap c w) t ∧
    (0 < w → w < |t - c| → 0 < deriv (collapseMap c w) t) := by
  set σ := Real.smoothTransition
  set v := ((t - c) ^ 2 - w ^ 2) / (3 * w ^ 2) with hv
  have hd : HasDerivAt (collapseMap c w)
      (σ v + (t - c) * (deriv σ v * (2 * (t - c) / (3 * w ^ 2)))) t := by
    have h1 : HasDerivAt (fun s => ((s - c) ^ 2 - w ^ 2) / (3 * w ^ 2))
        (2 * (t - c) / (3 * w ^ 2)) t := by
      simpa using ((((hasDerivAt_id t).sub_const c).pow 2).sub_const (w ^ 2)).div_const (3 * w ^ 2)
    have h2 := ((hasDerivAt_id t).sub_const c).mul
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) v).hasDerivAt.comp t h1)
    exact (h2.const_add c).congr_deriv (by simp [v, σ])
  have hσ : 0 ≤ deriv σ v := Real.smoothTransition.monotone.deriv_nonneg
  have hsnd : 0 ≤ (t - c) * (deriv σ v * (2 * (t - c) / (3 * w ^ 2))) := by
    rw [show (t - c) * (deriv σ v * (2 * (t - c) / (3 * w ^ 2))) =
      deriv σ v * (2 * (t - c) ^ 2 / (3 * w ^ 2)) by ring]
    exact mul_nonneg hσ (by positivity)
  rw [hd.deriv]
  refine ⟨add_nonneg (Real.smoothTransition.nonneg _) hsnd, fun hw h => ?_⟩
  refine add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (div_pos ?_ (by positivity))) hsnd
  have : w ^ 2 < (t - c) ^ 2 := by
    rw [← sq_abs (t - c)]; exact pow_lt_pow_left₀ h hw.le two_ne_zero
  linarith

end Diagram.Layout
