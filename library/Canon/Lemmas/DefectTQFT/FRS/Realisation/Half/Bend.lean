/-
The bend of the bottom edge under a half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfCoord
import Canon.Lemmas.Analysis.SmoothWave

/-!
# Bending the bottom edge

The map of the coordinates `(v, q)` sends the top edge `q = 1` onto the height `0` and the bottom
edge onto a graph which rises linearly in `v` and passes the height `-1` at `w`; near the bottom
the vertical over `w` runs along the height `-1`, so that it leaves the rectangle downwards.  It
keeps the sides of `v = 0` and is straight up to `v₁`.

## Main definitions

* `DefectTQFT.FRS.bendMap v₁ v₂ w a δ`: the map, on `DefectTQFT.FRS.bendDom w a`.
* `DefectTQFT.FRS.IsRectangleBend v₁ v₂ w a δ`: the conditions on its constants.

## Main results

* `DefectTQFT.FRS.IsRectangleBend.injOn`, `DefectTQFT.FRS.IsRectangleBend.det_pos`: it is an oriented embedding.
* `DefectTQFT.FRS.IsRectangleBend.exists_eq`: which points are covered.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- How far a height is on the way from the bottom to the top. -/
def bendTime (q : ℝ) : ℝ :=
  Real.smoothStep (1 / 4) (3 / 4) q

/-- The bend: the shift to the right near the bottom and the height. -/
def bendMap (v₁ v₂ w a δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + δ * (1 - p.2) * Real.smoothStep v₁ v₂ p.1,
    -((1 - bendTime p.2) * (1 + a * (w - p.1) + δ * (p.2 - 1) * Real.smoothStep v₁ v₂ p.1)) +
      δ * (p.2 - 1))

/-- The domain of the bend. -/
def bendDom (w a : ℝ) : Set (ℝ × ℝ) :=
  {p | a * (p.1 - w) < 1 / 2 ∧ p.2 ∈ Ioo (-2) 3}

/-- The conditions on the constants of a bend. -/
structure IsRectangleBend (v₁ v₂ w a δ : ℝ) : Prop where
  v₁_pos : 0 < v₁
  v₁_lt : v₁ < v₂
  v₂_lt : v₂ < w
  a_pos : 0 < a
  δ_pos : 0 < δ
  δ_small : 100 * δ ≤ v₂ - v₁
  δ_le : 12 * δ ≤ 1
  δ_lt : 3 * δ < v₁

/-- The time is `0` at the bottom and `1` at the top. -/
theorem bendTime_of_le {q : ℝ} (h : q ≤ 1 / 4) : bendTime q = 0 :=
  Real.smoothStep_of_le (by norm_num) h

/-- The time is `1` at the top. -/
theorem bendTime_of_ge {q : ℝ} (h : 3 / 4 ≤ q) : bendTime q = 1 :=
  Real.smoothStep_of_ge (by norm_num) h

/-- The time is between `0` and `1`. -/
theorem bendTime_mem (q : ℝ) : bendTime q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time increases. -/
theorem monotone_bendTime : Monotone bendTime :=
  Real.monotone_smoothStep (by norm_num)

/-- The step of the shift is between `0` and `1`. -/
theorem bendStep_mem (v₁ v₂ v : ℝ) : Real.smoothStep v₁ v₂ v ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Near the top the height is linear. -/
theorem bendMap_snd_of_ge {v₁ v₂ w a δ : ℝ} {p : ℝ × ℝ} (hp : 3 / 4 ≤ p.2) :
    (bendMap v₁ v₂ w a δ p).2 = δ * (p.2 - 1) := by
  simp [bendMap, bendTime_of_ge hp]

/-- The bend is smooth. -/
theorem contDiff_bendMap {v₁ v₂ w a δ : ℝ} : ContDiff ℝ ∞ (bendMap v₁ v₂ w a δ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothStep v₁ v₂ p.1 :=
    (Real.contDiff_smoothStep v₁ v₂).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bendTime p.2 :=
    (Real.contDiff_smoothStep (1 / 4) (3 / 4)).comp contDiff_snd
  unfold bendMap
  fun_prop

namespace IsRectangleBend

variable {v₁ v₂ w a δ : ℝ} (h : IsRectangleBend v₁ v₂ w a δ)

include h

/-- The step has a small slope. -/
theorem hasDerivAt_step (v : ℝ) : ∃ d, HasDerivAt (Real.smoothStep v₁ v₂) d v ∧ 0 ≤ d ∧
    3 * δ * d ≤ 1 / 2 := by
  have hw : 0 < v₂ - v₁ := sub_pos.2 h.v₁_lt
  set d₀ := deriv Real.smoothTransition ((v - v₁) / (v₂ - v₁)) with hd₀
  refine ⟨d₀ * (1 / (v₂ - v₁)), ?_, ?_, ?_⟩
  · exact HasDerivAt.comp v (Real.hasDerivAt_smoothTransition _ |>.differentiableAt.hasDerivAt)
      (((hasDerivAt_id v).sub_const v₁).div_const _)
  · exact mul_nonneg (Real.deriv_smoothTransition_nonneg _) (one_div_nonneg.2 hw.le)
  · rw [mul_one_div, mul_div_assoc', div_le_iff₀ hw]
    nlinarith [Real.deriv_smoothTransition_le ((v - v₁) / (v₂ - v₁)), h.δ_pos, h.δ_small]

/-- Beyond `v₂` the step is `1`. -/
theorem step_of_ge {v : ℝ} (hv : v₂ ≤ v) : Real.smoothStep v₁ v₂ v = 1 :=
  Real.smoothStep_of_ge h.v₁_lt hv

/-- Up to `v₁` the step is `0`. -/
theorem step_of_le {v : ℝ} (hv : v ≤ v₁) : Real.smoothStep v₁ v₂ v = 0 :=
  Real.smoothStep_of_le h.v₁_lt hv

/-- The factor of the height is positive on the domain. -/
theorem factor_pos {p : ℝ × ℝ} (hp : p ∈ bendDom w a) :
    0 < 1 + a * (w - p.1) + δ * (p.2 - 1) * Real.smoothStep v₁ v₂ p.1 := by
  obtain ⟨h1, h2⟩ := bendStep_mem v₁ v₂ p.1
  nlinarith [hp.1, hp.2.1, h.δ_pos, h.δ_le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h.δ_pos.le (by norm_num : (0 : ℝ) ≤ 3)),
    mul_le_mul_of_nonneg_right (show -3 * δ ≤ δ * (p.2 - 1) by nlinarith [hp.2.1, h.δ_pos]) h1]

/-- Up to `v₁` only the height changes. -/
theorem fst_of_le {p : ℝ × ℝ} (hp : p.1 ≤ v₁) : (bendMap v₁ v₂ w a δ p).1 = p.1 := by
  simp [bendMap, h.step_of_le hp]

/-- The shift is small. -/
theorem fst_mem {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-2 : ℝ) 3) :
    (bendMap v₁ v₂ w a δ p).1 ∈ Icc (p.1 - 2 * δ) (p.1 + 3 * δ) ∧
      (p.2 ≤ 1 → p.1 ≤ (bendMap v₁ v₂ w a δ p).1) ∧
      (0 ≤ p.2 → (bendMap v₁ v₂ w a δ p).1 ≤ p.1 + δ) := by
  obtain ⟨h1, h2⟩ := bendStep_mem v₁ v₂ p.1
  have hδ := h.δ_pos
  simp only [bendMap]
  refine ⟨⟨?_, ?_⟩, fun hq => ?_, fun hq => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show -2 * δ ≤ δ * (1 - p.2) by nlinarith [hp.2]) h1]
  · nlinarith [mul_le_mul_of_nonneg_right (show δ * (1 - p.2) ≤ 3 * δ by nlinarith [hp.1]) h1]
  · nlinarith [mul_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hq)) h1]
  · nlinarith [mul_le_mul_of_nonneg_right (show δ * (1 - p.2) ≤ δ by nlinarith) h1]

/-- The sides of `v = 0` are kept. -/
theorem fst_sign {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-2 : ℝ) 3) :
    (p.1 < 0 → (bendMap v₁ v₂ w a δ p).1 < 0) ∧ (p.1 = 0 → (bendMap v₁ v₂ w a δ p).1 = 0) ∧
      (0 < p.1 → 0 < (bendMap v₁ v₂ w a δ p).1) := by
  have h0 := h.v₁_pos
  refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · rwa [h.fst_of_le (by linarith)]
  · rw [h.fst_of_le (by linarith), hv]
  · rcases le_or_gt p.1 v₁ with hle | hlt
    · rwa [h.fst_of_le hle]
    · linarith [(h.fst_mem hp).1.1, h.δ_lt, h.δ_pos]

/-- Near the bottom the height is below the rising graph, and on it beyond `v₂`. -/
theorem snd_of_le {p : ℝ × ℝ} (hp : p.2 ≤ 1 / 4) :
    (bendMap v₁ v₂ w a δ p).2 ≤ -(1 + a * (w - p.1)) ∧
      (v₂ ≤ p.1 → (bendMap v₁ v₂ w a δ p).2 = -(1 + a * (w - p.1))) := by
  simp only [bendMap, bendTime_of_le hp]
  refine ⟨?_, fun hv => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (bendStep_mem v₁ v₂ p.1).2
      (mul_nonneg h.δ_pos.le (by linarith : (0 : ℝ) ≤ 1 - p.2))]
  · rw [h.step_of_ge hv]
    ring

/-- On the domain the height is small above and negative below the top. -/
theorem snd_lt {p : ℝ × ℝ} (hp : p ∈ bendDom w a) :
    (bendMap v₁ v₂ w a δ p).2 ≤ 2 * δ ∧ (p.2 ≤ 1 → (bendMap v₁ v₂ w a δ p).2 ≤ 0) ∧
      (p.2 < 1 → (bendMap v₁ v₂ w a δ p).2 < 0) := by
  have h1 := mul_nonneg (sub_nonneg.2 (bendTime_mem p.2).2) (h.factor_pos hp).le
  simp only [bendMap]
  refine ⟨?_, fun hq => ?_, fun hq => ?_⟩
  · nlinarith [hp.2.2, h.δ_pos]
  · nlinarith [h.δ_pos]
  · nlinarith [h.δ_pos, mul_neg_of_pos_of_neg h.δ_pos (sub_neg.2 hq)]

/-- Right of `w` the height stays above `-1`. -/
theorem neg_one_lt_snd {p : ℝ × ℝ} (hp : p ∈ bendDom w a) (hv : w < p.1) (hq : -1 ≤ p.2) :
    -1 < (bendMap v₁ v₂ w a δ p).2 := by
  have h1 : 0 < 1 + a * (w - p.1) := by nlinarith [hp.1]
  have h2 : a * (w - p.1) < 0 := mul_neg_of_pos_of_neg h.a_pos (sub_neg.2 hv)
  obtain ⟨ht0, ht1⟩ := bendTime_mem p.2
  simp only [bendMap, h.step_of_ge (h.v₂_lt.le.trans hv.le)]
  rcases ht0.lt_or_eq with ht | ht
  · nlinarith [h.δ_le, h.δ_pos, mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left (show -(2 * δ) ≤ δ * (p.2 - 1) by nlinarith [h.δ_pos]) ht0,
      mul_lt_mul_of_pos_left (show 2 * δ < 1 by linarith [h.δ_le, h.δ_pos]) ht]
  · rw [← ht]
    linarith

/-- The shift grows with a slope at least `1 / 2`. -/
theorem fst_slope {q : ℝ} (hq : q ∈ Icc (-2 : ℝ) 3) :
    Monotone fun v => (bendMap v₁ v₂ w a δ (v, q)).1 - v / 2 := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun v =>
    1 + δ * (1 - q) * deriv (Real.smoothStep v₁ v₂) v - 1 / 2) (fun v => ?_) fun v => ?_
  · obtain ⟨d, hd, -, -⟩ := h.hasDerivAt_step v
    have := (((hasDerivAt_id v).fun_add (hd.const_mul (δ * (1 - q)))).fun_sub
      ((hasDerivAt_id v).div_const 2))
    rw [hd.deriv]
    exact this.congr_deriv (by simp)
  · obtain ⟨d, hd, hd0, hd1⟩ := h.hasDerivAt_step v
    show (0 : ℝ) ≤ 1 + δ * (1 - q) * deriv (Real.smoothStep v₁ v₂) v - 1 / 2
    rw [hd.deriv]
    nlinarith [mul_le_mul_of_nonneg_right (show -(3 * δ) ≤ δ * (1 - q) by
      nlinarith [hq.2, h.δ_pos]) hd0]

/-- The height grows with `v`, strictly at the bottom. -/
theorem snd_mono {q v v' : ℝ} (hv : v < v') :
    (bendMap v₁ v₂ w a δ (v, q)).2 ≤ (bendMap v₁ v₂ w a δ (v', q)).2 ∧
      (bendTime q = 0 → (bendMap v₁ v₂ w a δ (v, q)).2 < (bendMap v₁ v₂ w a δ (v', q)).2) := by
  rcases le_or_gt (3 / 4 : ℝ) q with hq | hq
  · rw [bendMap_snd_of_ge (p := (v, q)) hq, bendMap_snd_of_ge (p := (v', q)) hq]
    exact ⟨le_rfl, fun e => absurd (bendTime_of_ge hq ▸ e) one_ne_zero⟩
  have h1 : a * v < a * v' := mul_lt_mul_of_pos_left hv h.a_pos
  have h2 : δ * (q - 1) * Real.smoothStep v₁ v₂ v' ≤ δ * (q - 1) * Real.smoothStep v₁ v₂ v :=
    mul_le_mul_of_nonpos_left (Real.monotone_smoothStep h.v₁_lt hv.le)
      (mul_nonpos_of_nonneg_of_nonpos h.δ_pos.le (by linarith))
  obtain ⟨-, ht⟩ := bendTime_mem q
  simp only [bendMap]
  refine ⟨?_, fun e => ?_⟩
  · nlinarith [sub_nonneg.2 ht]
  · rw [e]
    linarith

/-- The bend separates points. -/
theorem injOn : InjOn (bendMap v₁ v₂ w a δ) (bendDom w a) := by
  have key : ∀ p ∈ bendDom w a, ∀ p' ∈ bendDom w a, p.2 < p'.2 →
      bendMap v₁ v₂ w a δ p ≠ bendMap v₁ v₂ w a δ p' := by
    rintro ⟨v, q⟩ hp ⟨v', q'⟩ hp' (hlt : q < q') e
    have eV : v + δ * (1 - q) * Real.smoothStep v₁ v₂ v =
        v' + δ * (1 - q') * Real.smoothStep v₁ v₂ v' := congrArg Prod.fst e
    have eT := congrArg Prod.snd e
    have hs := bendStep_mem v₁ v₂ v
    have hs' := bendStep_mem v₁ v₂ v'
    have hvv : v ≤ v' := le_of_not_gt fun hgt => by
      have := h.fst_slope (q := q) ⟨hp.2.1.le, hp.2.2.le⟩ hgt.le
      simp only [bendMap] at this
      nlinarith [mul_le_mul_of_nonneg_right
        (show δ * (1 - q') ≤ δ * (1 - q) by nlinarith [h.δ_pos]) hs'.1]
    have hB' := h.factor_pos hp'
    have hπ := monotone_bendTime hlt.le
    obtain ⟨hπ0, hπ1⟩ := bendTime_mem q
    have hgrow : (bendMap v₁ v₂ w a δ (v', q')).2 - (bendMap v₁ v₂ w a δ (v', q)).2 =
        (bendTime q' - bendTime q) *
            (1 + a * (w - v') + δ * (q' - 1) * Real.smoothStep v₁ v₂ v') +
          δ * (q' - q) * (1 - (1 - bendTime q) * Real.smoothStep v₁ v₂ v') := by
      simp only [bendMap]
      ring
    have hle : (1 - bendTime q) * Real.smoothStep v₁ v₂ v' ≤ 1 :=
      mul_le_one₀ (by linarith) hs'.1 hs'.2
    have h0 : 0 ≤ δ * (q' - q) * (1 - (1 - bendTime q) * Real.smoothStep v₁ v₂ v') :=
      mul_nonneg (mul_nonneg h.δ_pos.le (by linarith)) (by linarith)
    have h1 : 0 ≤ (bendTime q' - bendTime q) *
        (1 + a * (w - v') + δ * (q' - 1) * Real.smoothStep v₁ v₂ v') :=
      mul_nonneg (by linarith) hB'.le
    rcases hvv.lt_or_eq with hv | rfl
    · obtain ⟨m1, m2⟩ := h.snd_mono (q := q) hv
      rcases hle.lt_or_eq with hl | hl
      · nlinarith [mul_pos (mul_pos h.δ_pos (sub_pos.2 hlt)) (sub_pos.2 hl)]
      · have : bendTime q = 0 := le_antisymm
          (by nlinarith [mul_le_mul_of_nonneg_left hs'.2 (sub_nonneg.2 hπ1)]) hπ0
        linarith [m2 this]
    · have hz : Real.smoothStep v₁ v₂ v = 0 := by
        have : δ * (q' - q) * Real.smoothStep v₁ v₂ v = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (mul_pos h.δ_pos (sub_pos.2 hlt)).ne'
      rw [hz] at hgrow h1
      simp only [mul_zero, sub_zero, mul_one, add_zero] at hgrow h1
      nlinarith [mul_pos h.δ_pos (sub_pos.2 hlt)]
  rintro ⟨v, q⟩ hp ⟨v', q'⟩ hp' e
  rcases lt_trichotomy q q' with hlt | rfl | hlt
  · exact absurd e (key _ hp _ hp' hlt)
  · refine Prod.ext ?_ rfl
    have eV : (bendMap v₁ v₂ w a δ (v, q)).1 = (bendMap v₁ v₂ w a δ (v', q)).1 :=
      congrArg Prod.fst e
    have hm := h.fst_slope (q := q) ⟨hp.2.1.le, hp.2.2.le⟩
    rcases lt_trichotomy v v' with hv | hv | hv
    · have := hm hv.le
      simp only at this
      linarith
    · exact hv
    · have := hm hv.le
      simp only at this
      linarith
  · exact absurd e.symm (key _ hp' _ hp hlt)

/-- The bend keeps the orientation. -/
theorem det_pos {p : ℝ × ℝ} (hp : p ∈ bendDom w a) :
    0 < pairDet (fderiv ℝ (bendMap v₁ v₂ w a δ) p (1, 0))
      (fderiv ℝ (bendMap v₁ v₂ w a δ) p (0, 1)) := by
  have hB := h.factor_pos hp
  obtain ⟨v, q⟩ := p
  obtain ⟨hs0, hs1⟩ := bendStep_mem v₁ v₂ v
  obtain ⟨d, hd, hd0, hd1⟩ := h.hasDerivAt_step v
  set d' := deriv bendTime q with hd'
  have hd'0 : 0 ≤ d' := monotone_bendTime.deriv_nonneg
  have hπ := ((Real.contDiff_smoothStep (1 / 4) (3 / 4)).differentiable (by simp) q).hasDerivAt
  have hF := ((contDiff_bendMap (v₁ := v₁) (v₂ := v₂) (w := w) (a := a) (δ := δ)).differentiable
    (by simp) (v, q)).hasFDerivAt
  have g1 := hF.comp_hasDerivAt v (f := fun x => (x, q))
    (HasDerivAt.prodMk (hasDerivAt_id v) (hasDerivAt_const v q))
  have g2 := hF.comp_hasDerivAt q (f := fun x => (v, x))
    (HasDerivAt.prodMk (hasDerivAt_const q v) (hasDerivAt_id q))
  have e11 : (fderiv ℝ (bendMap v₁ v₂ w a δ) (v, q) (1, 0)).1 = 1 + δ * (1 - q) * d :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := bendMap v₁ v₂ w a δ (v, q))).comp_hasDerivAt v g1).unique
      ((hasDerivAt_id v).fun_add (hd.const_mul (δ * (1 - q))))
  have e12 : (fderiv ℝ (bendMap v₁ v₂ w a δ) (v, q) (1, 0)).2 =
      (1 - bendTime q) * (a - δ * (q - 1) * d) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := bendMap v₁ v₂ w a δ (v, q))).comp_hasDerivAt v
      g1).unique ?_
    refine HasDerivAt.congr_deriv (((((((hasDerivAt_id v).const_sub w).const_mul a).const_add 1
      ).fun_add (hd.const_mul (δ * (q - 1)))).const_mul (1 - bendTime q)).fun_neg.add_const
      (δ * (q - 1))) ?_
    ring
  have e21 : (fderiv ℝ (bendMap v₁ v₂ w a δ) (v, q) (0, 1)).1 =
      -(δ * Real.smoothStep v₁ v₂ v) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := bendMap v₁ v₂ w a δ (v, q))).comp_hasDerivAt q
      g2).unique ?_
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id q).const_sub 1).const_mul δ).mul_const
      (Real.smoothStep v₁ v₂ v)).const_add v) ?_
    ring
  have e22 : (fderiv ℝ (bendMap v₁ v₂ w a δ) (v, q) (0, 1)).2 =
      d' * (1 + a * (w - v) + δ * (q - 1) * Real.smoothStep v₁ v₂ v) +
        δ * (1 - (1 - bendTime q) * Real.smoothStep v₁ v₂ v) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := bendMap v₁ v₂ w a δ (v, q))).comp_hasDerivAt q
      g2).unique ?_
    refine HasDerivAt.congr_deriv (((hπ.const_sub 1).fun_mul
      (((((hasDerivAt_id q).sub_const 1).const_mul δ).mul_const
        (Real.smoothStep v₁ v₂ v)).const_add (1 + a * (w - v)))).fun_neg.fun_add
      (((hasDerivAt_id q).sub_const 1).const_mul δ)) ?_
    rw [hd']
    unfold bendTime
    simp only [id]
    ring
  simp only [pairDet, e11, e12, e21, e22]
  obtain ⟨hπ0, hπ1⟩ := bendTime_mem q
  have hVv : 1 / 2 ≤ 1 + δ * (1 - q) * d := by
    nlinarith [mul_le_mul_of_nonneg_right (show -(3 * δ) ≤ δ * (1 - q) by
      nlinarith [hp.2.2, h.δ_pos]) hd0]
  have hTv : 0 ≤ (1 - bendTime q) * (a - δ * (q - 1) * d) := by
    rcases le_or_gt (3 / 4 : ℝ) q with hq | hq
    · rw [bendTime_of_ge hq, sub_self, zero_mul]
    · refine mul_nonneg (by linarith) ?_
      nlinarith [h.a_pos, mul_nonneg (mul_nonneg h.δ_pos.le (show (0 : ℝ) ≤ 1 - q by linarith)) hd0]
  have hle : (1 - bendTime q) * Real.smoothStep v₁ v₂ v ≤ 1 :=
    mul_le_one₀ (by linarith) hs0 hs1
  have h3 : 0 ≤ d' * (1 + a * (w - v) + δ * (q - 1) * Real.smoothStep v₁ v₂ v) :=
    mul_nonneg hd'0 hB.le
  have h4 : 0 ≤ δ * Real.smoothStep v₁ v₂ v := mul_nonneg h.δ_pos.le hs0
  rcases hle.lt_or_eq with hl | hl
  · nlinarith [mul_pos (lt_of_lt_of_le one_half_pos hVv) (mul_pos h.δ_pos (sub_pos.2 hl)),
      mul_nonneg (le_trans one_half_pos.le hVv) h3, mul_nonneg h4 hTv]
  · have e0 : bendTime q = 0 :=
      le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 hπ1)]) hπ0
    have e1 : Real.smoothStep v₁ v₂ v = 1 := by rwa [e0, sub_zero, one_mul] at hl
    have hq : q < 3 / 4 := not_le.1 fun hq => one_ne_zero (bendTime_of_ge hq ▸ e0)
    rw [e0, e1]
    rw [e1] at h3
    nlinarith [mul_nonneg (le_trans one_half_pos.le hVv) h3, mul_pos h.δ_pos h.a_pos,
      mul_nonneg (mul_nonneg (mul_nonneg h.δ_pos.le h.δ_pos.le)
        (show (0 : ℝ) ≤ 1 - q by linarith)) hd0]

/-- The points above the bottom edge are covered. -/
theorem exists_eq {V t : ℝ} (ht : t ≤ 0)
    (hbot : ∀ v, v + δ * Real.smoothStep v₁ v₂ v = V → -(1 + a * (w - v)) < t) :
    ∃ p : ℝ × ℝ, bendMap v₁ v₂ w a δ p = (V, t) ∧ p.1 ∈ Icc (V - δ) V ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧
      (t < 0 → p.2 < 1) := by
  have hex : ∀ q ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (V - δ) V, (bendMap v₁ v₂ w a δ (v, q)).1 = V := by
    intro q hq
    refine intermediate_value_Icc (by linarith [h.δ_pos])
      ((continuous_fst.comp contDiff_bendMap.continuous).comp
        (continuous_id.prodMk continuous_const)).continuousOn ⟨?_, ?_⟩
    · show (bendMap v₁ v₂ w a δ (V - δ, q)).1 ≤ V
      linarith [(h.fst_mem (p := (V - δ, q)) ⟨by linarith [hq.1], by linarith [hq.2]⟩).2.2 hq.1]
    · exact (h.fst_mem (p := (V, q)) ⟨by linarith [hq.1], by linarith [hq.2]⟩).2.1 hq.2
  choose! g hg hgV using hex
  have hlip : LipschitzOnWith (Real.toNNReal (2 * δ)) g (Icc 0 1) := by
    refine LipschitzOnWith.of_le_add_mul _ fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (by linarith [h.δ_pos]), Real.dist_eq]
    rcases le_or_gt (g x) (g y) with hle | hgt
    · linarith [mul_nonneg (mul_nonneg (two_pos (α := ℝ)).le h.δ_pos.le) (abs_nonneg (x - y))]
    · have hm := h.fst_slope (q := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hgt.le
      have e1 := hgV x hx
      have e2 := hgV y hy
      simp only [bendMap] at hm e1 e2
      obtain ⟨hs0, hs1⟩ := bendStep_mem v₁ v₂ (g y)
      have : δ * (x - y) * Real.smoothStep v₁ v₂ (g y) ≤ δ * |x - y| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos h.δ_pos, abs_of_nonneg hs0]
        exact mul_le_of_le_one_right (mul_nonneg h.δ_pos.le (abs_nonneg _)) hs1
      nlinarith
  have hgc : ContinuousOn (fun q => (bendMap v₁ v₂ w a δ (g q, q)).2) (Icc 0 1) :=
    (continuous_snd.comp contDiff_bendMap.continuous).comp_continuousOn
      (hlip.continuousOn.prodMk continuousOn_id)
  have hv0 := hg 0 ⟨le_rfl, zero_le_one⟩
  have h0 : g 0 + δ * Real.smoothStep v₁ v₂ (g 0) = V := by
    simpa [bendMap] using hgV 0 ⟨le_rfl, zero_le_one⟩
  have hlow : (bendMap v₁ v₂ w a δ (g 0, 0)).2 < t := by
    have e : (bendMap v₁ v₂ w a δ (g 0, 0)).2 =
        -(1 + a * (w - g 0)) - δ * (1 - Real.smoothStep v₁ v₂ (g 0)) := by
      simp only [bendMap, bendTime_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      ring
    rw [e]
    nlinarith [hbot _ h0, h.δ_pos, (bendStep_mem v₁ v₂ (g 0)).2]
  have htop : t ≤ (bendMap v₁ v₂ w a δ (g 1, 1)).2 := by
    rw [bendMap_snd_of_ge (by norm_num), sub_self, mul_zero]
    exact ht
  obtain ⟨q, hq, hqt⟩ := intermediate_value_Icc zero_le_one hgc ⟨hlow.le, htop⟩
  refine ⟨(g q, q), Prod.ext (hgV q hq) hqt, hg q hq, ⟨lt_of_le_of_ne hq.1 ?_, hq.2⟩, fun ht' =>
    lt_of_le_of_ne hq.2 ?_⟩
  · rintro rfl
    exact hlow.ne hqt
  · rintro rfl
    have h1 := bendMap_snd_of_ge (v₁ := v₁) (v₂ := v₂) (w := w) (a := a) (δ := δ) (p := (g 1, 1))
      (by norm_num)
    exact ht'.ne (hqt.symm.trans (h1.trans (by ring)))

end IsRectangleBend

end DefectTQFT.FRS

end
