/-
Diffeomorphisms of the disc which squeeze most of it towards one pole.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc

/-!
# Squeezing the disc towards a pole

A translation of the disc towards a pole `(0, ±1)` shifts the function `2 s y / (1 + x² + y²)`,
`s = ±1`, by one projective map of `[-1, 1]`.  Letting its amount grow with this function, from
`0` below some level, gives a diffeomorphism which fixes the part beyond the level and carries
all the rest into a small neighbourhood of the pole.

## Main definitions

* `DefectTQFT.FlatDisc.translate τ p`: the translations along the second axis.

## Main results

* `DefectTQFT.FlatDisc.exists_squeeze`: the squeeze.
-/

open Set
open DefectTQFT.FRS (side)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FlatDisc

/-- The denominator of the translation by `τ`. -/
def translateDen (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + τ * p.2) ^ 2 + τ ^ 2 * p.1 ^ 2

/-- The translation of the disc by `τ` along the second axis: `ζ ↦ (ζ + τ) / (1 + τ ζ)` in
`ζ = y + i x`. -/
def translate (τ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - τ ^ 2) / translateDen τ p,
    ((p.2 + τ) * (1 + τ * p.2) + τ * p.1 ^ 2) / translateDen τ p)

/-- The function the translations shift. -/
def poleLevel (p : ℝ × ℝ) : ℝ :=
  2 * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2)

/-- The sum of two levels as velocities. -/
def levelAdd (w T : ℝ) : ℝ :=
  (w + T) / (1 + w * T)

variable {τ : ℝ} {p : ℝ × ℝ}

theorem translateDen_pos (hτ : |τ| < 1) (hp : p ∈ disc) : 0 < translateDen τ p := by
  have h1 : |p.2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp, sq_nonneg p.1]
  have h2 : |τ * p.2| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg τ, abs_nonneg p.2]
  have h3 : 0 < 1 + τ * p.2 := by linarith [(abs_lt.1 h2).1]
  unfold translateDen
  nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg p.1)]

theorem translate_mem (hτ : |τ| < 1) (hp : p ∈ disc) : translate τ p ∈ disc := by
  have hd := translateDen_pos hτ hp
  have hτ2 : τ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one τ).2 hτ
  show (translate τ p).1 ^ 2 + (translate τ p).2 ^ 2 ≤ 1
  rw [translate]
  simp only [div_pow]
  rw [← add_div, div_le_one (pow_pos hd 2)]
  have key : translateDen τ p ^ 2 - ((p.1 * (1 - τ ^ 2)) ^ 2 +
      ((p.2 + τ) * (1 + τ * p.2) + τ * p.1 ^ 2) ^ 2) =
      translateDen τ p * ((1 - τ ^ 2) * (1 - p.1 ^ 2 - p.2 ^ 2)) := by
    unfold translateDen; ring
  nlinarith [mul_nonneg hd.le (mul_nonneg (sub_nonneg.2 hτ2.le)
    (show 0 ≤ 1 - p.1 ^ 2 - p.2 ^ 2 by linarith [show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp]))]

theorem translate_neg_translate (hτ : |τ| < 1) (hp : p ∈ disc) :
    translate (-τ) (translate τ p) = p := by
  have hd := (translateDen_pos hτ hp).ne'
  have hτ2 : 1 - τ ^ 2 ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one τ).2 hτ
    linarith
  obtain ⟨D, hD⟩ : ∃ D, translateDen τ p = D := ⟨_, rfl⟩
  rw [hD] at hd
  have hD' : (1 + τ * p.2) ^ 2 + τ ^ 2 * p.1 ^ 2 = D := hD
  have key : translateDen (-τ) (translate τ p) = (1 - τ ^ 2) ^ 2 / D := by
    rw [translate, hD]
    simp only [translateDen]
    field_simp
    rw [← hD']
    ring
  rw [translate, key, translate, hD]
  refine Prod.ext ?_ ?_
  · field_simp
  · field_simp
    rw [← hD']
    ring

theorem translate_zero (p : ℝ × ℝ) : translate 0 p = p := by
  ext <;> simp [translate, translateDen]

theorem translate_pole (hτ : |τ| < 1) : translate τ (0, 1) = (0, 1) := by
  have h : translateDen τ (0, 1) ≠ 0 := (translateDen_pos hτ (by norm_num [disc])).ne'
  ext
  · simp [translate]
  · simp only [translate]
    rw [div_eq_one_iff_eq h, translateDen]
    ring

theorem abs_poleLevel_le (p : ℝ × ℝ) : |poleLevel p| ≤ 1 := by
  have h : (0 : ℝ) < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [poleLevel, abs_div, abs_of_pos h, div_le_one h, abs_le]
  constructor <;> nlinarith [sq_nonneg (p.2 - 1), sq_nonneg (p.2 + 1), sq_nonneg p.1]

theorem poleLevel_translate (hτ : |τ| < 1) (hp : p ∈ disc) :
    poleLevel (translate τ p) = levelAdd (poleLevel p) (2 * τ / (1 + τ ^ 2)) := by
  have hd := (translateDen_pos hτ hp).ne'
  have h1 : (1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have h2 : (1 + τ ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have h3 : (0 : ℝ) < (1 + τ ^ 2) * (1 + p.1 ^ 2 + p.2 ^ 2) + 2 * p.2 * (2 * τ) := by
    have : 0 < translateDen τ p + ((p.2 + τ) ^ 2 + p.1 ^ 2) :=
      add_pos_of_pos_of_nonneg (translateDen_pos hτ hp) (by positivity)
    unfold translateDen at this
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D, translateDen τ p = D := ⟨_, rfl⟩
  rw [hD] at hd
  have hD' : (1 + τ * p.2) ^ 2 + τ ^ 2 * p.1 ^ 2 = D := hD
  have h4 : 1 + (translate τ p).1 ^ 2 + (translate τ p).2 ^ 2 =
      ((1 + τ ^ 2) * (1 + p.1 ^ 2 + p.2 ^ 2) + 2 * p.2 * (2 * τ)) / D := by
    rw [translate, hD]
    field_simp
    rw [← hD']
    ring
  rw [levelAdd, poleLevel, h4, poleLevel, translate, hD]
  field_simp
  ring

theorem dist_pole_le {η : ℝ} (hp : p ∈ disc) (h : 1 - η ≤ poleLevel p) :
    p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ 2 * η := by
  have hpos : (0 : ℝ) < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [poleLevel, le_div_iff₀ hpos] at h
  have hη : 0 ≤ η := by nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1)]
  nlinarith [show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp]

/-- Beyond the level of a negative height lie only points below it. -/
theorem poleLevel_le {w : ℝ} (hw : w ≤ 0) (hp : p ∈ disc) (h : p.2 ≤ w) : poleLevel p ≤ w := by
  have hpos : (0 : ℝ) < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [poleLevel, div_le_iff₀ hpos]
  nlinarith [show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp]

theorem two_mul_le_poleLevel {w : ℝ} (hw : w ≤ 0) (h : w ≤ p.2) : 2 * w ≤ poleLevel p := by
  have hpos : (0 : ℝ) < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [poleLevel, le_div_iff₀ hpos]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The level profile: for `0 ≤ ℓ < 1` and `-1 < a₀ < a₁ < 0` the amount grows from `0` to `ℓ`. -/
theorem exists_levelShift {a₀ a₁ ℓ : ℝ} (h0 : -1 < a₀) (h01 : a₀ < a₁) (h1 : a₁ < 0)
    (hℓ : ℓ ∈ Ico (0 : ℝ) 1) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ w, τ w ∈ Icc 0 ℓ) ∧ (∀ w ≤ a₀, τ w = 0) ∧
      (∀ w, a₁ ≤ w → τ w = ℓ) ∧ ContDiff ℝ ∞ (fun w => levelAdd w (2 * τ w / (1 + τ w ^ 2))) ∧
      ∀ w, 0 < deriv (fun w => levelAdd w (2 * τ w / (1 + τ w ^ 2))) w := by
  set χ : ℝ → ℝ := fun w => Real.smoothTransition ((w - a₀) / (a₁ - a₀)) with hχdef
  set τ : ℝ → ℝ := fun w => ℓ * χ w with hτdef
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hlow : ∀ w ≤ a₀, τ w = 0 := fun w hw => by
    simp only [hτdef, hχdef]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), mul_zero]
  have hhigh : ∀ w, a₁ ≤ w → τ w = ℓ := fun w hw => by
    simp only [hτdef, hχdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one]
  have hmem : ∀ w, τ w ∈ Icc 0 ℓ := fun w =>
    ⟨mul_nonneg hℓ.1 (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hℓ.1 (Real.smoothTransition.le_one _)⟩
  have hτmono : Monotone τ := fun v w hvw => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))) hℓ.1
  set T : ℝ → ℝ := fun w => 2 * τ w / (1 + τ w ^ 2) with hTdef
  have hTs : ContDiff ℝ ∞ T :=
    (contDiff_const.mul hτs).div (contDiff_const.add (hτs.pow 2)) fun w => ne_of_gt (by positivity)
  have hT : ∀ w, T w ∈ Ico (0 : ℝ) 1 := fun w => by
    have h := hmem w
    have h' : τ w < 1 := h.2.trans_lt hℓ.2
    refine ⟨by simp only [hTdef]; exact div_nonneg (by linarith [h.1]) (by positivity), ?_⟩
    simp only [hTdef]
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.2 h')]
  have hden : ∀ w, 0 < 1 + w * T w := fun w => by
    rcases le_or_gt w a₀ with hw | hw
    · simp [hTdef, hlow w hw]
    · nlinarith [(hT w).1, (hT w).2]
  have hTd : ∀ w, 0 ≤ deriv T w ∧ (w ∉ Icc a₀ a₁ → deriv T w = 0) := fun w => by
    constructor
    · refine Monotone.deriv_nonneg fun v v' hvv => ?_
      simp only [hTdef]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hv := hmem v
      have hv' := hmem v'
      have hm := hτmono hvv
      have : τ v * τ v' ≤ 1 := by nlinarith [hℓ.2, hv.1, hv'.1, hv.2, hv'.2]
      nlinarith
    · intro hw
      rw [mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with hw | hw
      · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [eventually_lt_nhds hw] with v hv
        simp [hTdef, hlow v hv.le]
      · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 2 * ℓ / (1 + ℓ ^ 2)) ?_).trans
          (deriv_const _ _)
        filter_upwards [eventually_gt_nhds hw] with v hv
        simp [hTdef, hhigh v hv.le]
  refine ⟨τ, hτs, hmem, hlow, hhigh,
    (contDiff_id.add hTs).div (contDiff_const.add (contDiff_id.mul hTs)) fun w => (hden w).ne',
    fun w => ?_⟩
  have hd : HasDerivAt (fun v => levelAdd v (T v))
      (((1 + deriv T w) * (1 + w * T w) - (w + T w) * (1 * T w + w * deriv T w)) /
        (1 + w * T w) ^ 2) w := by
    have h := (hTs.differentiable (by simp) w).hasDerivAt
    exact ((hasDerivAt_id w).add h).div (((hasDerivAt_id w).mul h).const_add 1) (hden w).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (hden w) 2)
  by_cases hw : w ∈ Icc a₀ a₁
  · nlinarith [(hTd w).1, (hT w).1, (hT w).2,
      mul_nonneg (hTd w).1 (show 0 ≤ 1 - w ^ 2 by nlinarith [hw.1, hw.2])]
  · rw [(hTd w).2 hw]
    nlinarith [(hT w).1, (hT w).2]

/-- The points of the disc with the second coordinate turned by a sign. -/
theorem mirror_mem {s : ℝ} (hs : s ^ 2 = 1) (hp : p ∈ disc) : (p.1, s * p.2) ∈ disc := by
  show p.1 ^ 2 + (s * p.2) ^ 2 ≤ 1
  rw [mul_pow, hs, one_mul]
  exact hp

/-- **The squeeze.**  A diffeomorphism of the disc fixes the points at height at most `w₀` on the
side `b` and the pole, and the points above `w₁` come from points near the pole. -/
theorem exists_squeeze (b : Bool) {w₀ w₁ η : ℝ} (h₀ : -1 < w₀) (h₀₁ : w₀ < 2 * w₁) (h₁ : w₁ < 0)
    (hη : 0 < η) :
    ∃ F : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier,
      (∀ x, side b * (flatCoord x).2 ≤ w₀ → F x = x) ∧ F (flatPt (0, side b)) = flatPt (0, side b) ∧
      ∀ x, w₁ ≤ side b * (flatCoord x).2 →
        (flatCoord (F.symm x)).1 ^ 2 + ((flatCoord (F.symm x)).2 - side b) ^ 2 < η := by
  set s := side b with hs_def
  have hs : s ^ 2 = 1 := by cases b <;> simp [hs_def, side]
  have hss : ∀ y : ℝ, s * (s * y) = y := fun y => by rw [← mul_assoc, ← sq, hs, one_mul]
  -- the amount at the top
  set δ := min (η / 4) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hw : (1 + 2 * w₁) * δ ≤ 2 := by
    have h1 : 1 + 2 * w₁ ≤ 1 := by linarith
    nlinarith [min_le_right (η / 4) 1, hδ0.le, (show 0 ≤ 1 + 2 * w₁ by linarith)]
  obtain ⟨ℓ, hℓ, hℓw⟩ : ∃ ℓ ∈ Ico (0 : ℝ) 1,
      1 - δ ≤ levelAdd (2 * w₁) (2 * ℓ / (1 + ℓ ^ 2)) := by
    set c := (1 + 2 * w₁) * δ / 4 with hc
    have hc0 : 0 < c := div_pos (mul_pos (by linarith) hδ0) (by norm_num)
    refine ⟨1 - c, ⟨by linarith, by linarith⟩, ?_⟩
    have hden : (0 : ℝ) < 1 + (1 - c) ^ 2 := by positivity
    set T := 2 * (1 - c) / (1 + (1 - c) ^ 2) with hT
    have hT1 : 1 - c ≤ T ∧ T ≤ 1 := by
      rw [hT, le_div_iff₀ hden, div_le_one hden]
      constructor <;> nlinarith [sq_nonneg c, sq_nonneg (1 - c)]
    rw [levelAdd, le_div_iff₀ (by nlinarith [hT1.1, hT1.2])]
    nlinarith [hT1.1, hT1.2]
  obtain ⟨τ, hτs, hτmem, hτlow, hτhigh, hH, hH'⟩ := exists_levelShift h₀ h₀₁ (by linarith) hℓ
  set H : ℝ → ℝ := fun w => levelAdd w (2 * τ w / (1 + τ w ^ 2)) with hHdef
  have hHm : StrictMono H := strictMono_of_deriv_pos hH'
  have hτabs : ∀ w, |τ w| < 1 := fun w => by
    rw [abs_of_nonneg (hτmem w).1]
    exact (hτmem w).2.trans_lt hℓ.2
  have hinv : ∀ w, Function.invFun H (H w) = w := fun w => MonotoneInterpolation.invFun_apply hH' w
  -- the maps of the plane
  set fwd : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((translate (τ (poleLevel (p.1, s * p.2))) (p.1, s * p.2)).1,
      s * (translate (τ (poleLevel (p.1, s * p.2))) (p.1, s * p.2)).2) with hfwd
  set bwd : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((translate (-τ (Function.invFun H (poleLevel (p.1, s * p.2)))) (p.1, s * p.2)).1,
      s * (translate (-τ (Function.invFun H (poleLevel (p.1, s * p.2)))) (p.1, s * p.2)).2)
    with hbwd
  have hlevel : ∀ p ∈ disc, poleLevel (translate (τ (poleLevel p)) p) = H (poleLevel p) :=
    fun p hp => poleLevel_translate (hτabs _) hp
  have hend : H (-1) = -1 ∧ H 1 = 1 := by
    constructor
    · rw [hHdef]
      simp [levelAdd, hτlow (-1) (by linarith)]
    · simp only [hHdef, levelAdd, one_mul]
      refine div_self (ne_of_gt ?_)
      have := div_nonneg (show 0 ≤ 2 * τ 1 by linarith [(hτmem 1).1])
        (show (0 : ℝ) ≤ 1 + τ 1 ^ 2 by positivity)
      linarith
  have hrange : ∀ w : ℝ, |w| ≤ 1 → ∃ v, |v| ≤ 1 ∧ H v = w := fun w hw => by
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      hH.continuous.continuousOn (show w ∈ Icc (H (-1)) (H 1) by
        rw [hend.1, hend.2]
        exact abs_le.1 hw)
    exact ⟨v, abs_le.2 hv, e⟩
  have hfwd_mem : ∀ p ∈ disc, fwd p ∈ disc := fun p hp =>
    mirror_mem hs (translate_mem (hτabs _) (mirror_mem hs hp))
  have hbwd_mem : ∀ p ∈ disc, bwd p ∈ disc := fun p hp =>
    mirror_mem hs (translate_mem (by rw [abs_neg]; exact hτabs _) (mirror_mem hs hp))
  have hbt : ∀ p ∈ disc, bwd (fwd p) = p := fun p hp => by
    simp only [hbwd, hfwd, hss, Prod.mk.eta, hlevel _ (mirror_mem hs hp), hinv,
      translate_neg_translate (hτabs _) (mirror_mem hs hp)]
  have htb : ∀ p ∈ disc, fwd (bwd p) = p := fun p hp => by
    have hq := mirror_mem hs hp
    set q : ℝ × ℝ := (p.1, s * p.2)
    obtain ⟨v, -, hv⟩ := hrange (poleLevel q) (abs_poleLevel_le q)
    have hv' : Function.invFun H (poleLevel q) = v := by rw [← hv, hinv]
    have hτv : |-τ v| < 1 := by rw [abs_neg]; exact hτabs v
    have hw' : poleLevel (translate (-τ v) q) = v := by
      rw [poleLevel_translate hτv hq, ← hv]
      simp only [hHdef, levelAdd, mul_neg, neg_sq, neg_div]
      set T := 2 * τ v / (1 + τ v ^ 2) with hT
      have hT1 : T < 1 := by
        rw [hT, div_lt_one (by positivity)]
        nlinarith [sq_pos_of_pos (show 0 < 1 - τ v by linarith [(abs_lt.1 (hτabs v)).2])]
      have hT0 : 0 ≤ T := div_nonneg (by linarith [(hτmem v).1]) (by positivity)
      have h1 : 1 + v * T ≠ 0 := by
        by_cases hva : v ≤ w₀
        · simp [hT, hτlow v hva]
        · nlinarith
      have h2 : (1 : ℝ) - T ^ 2 ≠ 0 := by nlinarith
      have h3 : 1 - (v + T) / (1 + v * T) * T = (1 - T ^ 2) / (1 + v * T) := by
        field_simp
        ring
      rw [show 1 + -((v + T) / (1 + v * T) * T) = 1 - (v + T) / (1 + v * T) * T by ring, h3]
      field_simp
      ring
    simp only [hbwd, hfwd, hss, Prod.mk.eta, show (p.1, s * p.2) = q from rfl, hv', hw']
    have := translate_neg_translate hτv hq
    rw [neg_neg] at this
    rw [this]
    simp [q, hss]
  -- smoothness
  have hflip : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, s * p.2) := by fun_prop
  have hlev : ContDiff ℝ ∞ poleLevel :=
    (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2).div
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 + p.1 ^ 2 + p.2 ^ 2)
      fun p => ne_of_gt (by positivity)
  have htr : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g disc → (∀ p, |g p| < 1) →
      ContDiffOn ℝ ∞ (fun p => ((translate (g p) (p.1, s * p.2)).1,
        s * (translate (g p) (p.1, s * p.2)).2)) disc := fun {g} hg hg1 => by
    have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => s * p.2) disc := by fun_prop
    have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1) disc := by fun_prop
    have hden : ContDiffOn ℝ ∞ (fun p => translateDen (g p) (p.1, s * p.2)) disc :=
      ((contDiffOn_const.add (hg.mul hy)).pow 2).add ((hg.pow 2).mul (hx.pow 2))
    have hne : ∀ p ∈ disc, translateDen (g p) (p.1, s * p.2) ≠ 0 := fun p hp =>
      (translateDen_pos (hg1 p) (mirror_mem hs hp)).ne'
    exact ((hx.mul (contDiffOn_const.sub (hg.pow 2))).div hden hne).prodMk
      (contDiffOn_const.mul ((((hy.add hg).mul (contDiffOn_const.add (hg.mul hy))).add
        (hg.mul (hx.pow 2))).div hden hne))
  have hfwd_s : ContDiffOn ℝ ∞ fwd disc :=
    htr ((hτs.comp (hlev.comp hflip)).contDiffOn) fun p => hτabs _
  have hbwd_s : ContDiffOn ℝ ∞ bwd disc := by
    refine htr (g := fun p => -τ (Function.invFun H (poleLevel (p.1, s * p.2))))
      (hτs.comp_contDiffOn ((MonotoneInterpolation.contDiffOn_invFun hH hH').comp
        (hlev.comp hflip).contDiffOn fun p _ => ?_)).neg (fun p => by rw [abs_neg]; exact hτabs _)
    obtain ⟨v, -, hv⟩ := hrange _ (abs_poleLevel_le (p.1, s * p.2))
    exact ⟨v, hv⟩
  have hlift : ∀ {g : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ ∞ g disc → (∀ p ∈ disc, g p ∈ disc) →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => flatPt (g (flatCoord x)) := fun {g} hg hgm =>
    contMDiffOn_flatPt.comp_contMDiff (hg.contMDiffOn.comp_contMDiff contMDiff_flatCoord
      flatCoord_mem) fun x => hgm _ (flatCoord_mem x)
  let F : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier :=
    { toFun := fun x => flatPt (bwd (flatCoord x))
      invFun := fun x => flatPt (fwd (flatCoord x))
      left_inv := fun x => by
        dsimp only
        rw [flatCoord_flatPt (hbwd_mem _ (flatCoord_mem x)), htb _ (flatCoord_mem x),
          flatPt_flatCoord]
      right_inv := fun x => by
        dsimp only
        rw [flatCoord_flatPt (hfwd_mem _ (flatCoord_mem x)), hbt _ (flatCoord_mem x),
          flatPt_flatCoord]
      contMDiff_toFun := hlift hbwd_s hbwd_mem
      contMDiff_invFun := hlift hfwd_s hfwd_mem }
  refine ⟨F, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · show flatPt (bwd (flatCoord x)) = x
    have hq := mirror_mem hs (flatCoord_mem x)
    have hv : poleLevel ((flatCoord x).1, s * (flatCoord x).2) ≤ w₀ :=
      poleLevel_le (by linarith) hq hx
    have he : bwd (flatCoord x) = flatCoord x := by
      obtain ⟨v, -, hv'⟩ := hrange _ (abs_poleLevel_le ((flatCoord x).1, s * (flatCoord x).2))
      have hv0 : v ≤ w₀ := by
        by_contra hlt
        have h1 := hHm (lt_of_not_ge hlt)
        rw [hv', show H w₀ = w₀ by simp [hHdef, levelAdd, hτlow w₀ le_rfl]] at h1
        linarith
      simp only [hbwd]
      rw [← hv', hinv, hτlow v hv0, neg_zero, translate_zero]
      simp [hss]
    rw [he, flatPt_flatCoord]
  · show flatPt (bwd (flatCoord (flatPt (0, s)))) = flatPt (0, s)
    rw [flatCoord_flatPt (show (0 : ℝ) ^ 2 + s ^ 2 ≤ 1 by rw [hs]; norm_num)]
    simp only [hbwd, ← sq, hs]
    rw [translate_pole (by rw [abs_neg]; exact hτabs _)]
    simp
  · show (flatCoord (flatPt (fwd (flatCoord x)))).1 ^ 2 +
      ((flatCoord (flatPt (fwd (flatCoord x)))).2 - s) ^ 2 < η
    rw [flatCoord_flatPt (hfwd_mem _ (flatCoord_mem x))]
    have hq := mirror_mem hs (flatCoord_mem x)
    set q : ℝ × ℝ := ((flatCoord x).1, s * (flatCoord x).2)
    set m := translate (τ (poleLevel q)) q with hm
    have hge : 1 - δ ≤ poleLevel m := by
      rw [hm, hlevel q hq]
      refine hℓw.trans (le_trans (le_of_eq ?_) (hHm.monotone (two_mul_le_poleLevel h₁.le hx)))
      simp [hHdef, hτhigh (2 * w₁) le_rfl]
    have hd := dist_pole_le (translate_mem (hτabs _) hq) hge
    show m.1 ^ 2 + (s * m.2 - s) ^ 2 < η
    rw [show (s * m.2 - s) ^ 2 = (m.2 - 1) ^ 2 by linear_combination (m.2 - 1) ^ 2 * hs]
    linarith [min_le_left (η / 4) 1]

end DefectTQFT.FlatDisc

end
