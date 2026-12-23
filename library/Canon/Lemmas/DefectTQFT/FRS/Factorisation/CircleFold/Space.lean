/-
The fold of the two columns over the caps of a cut circle onto the band times an interval.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFold.Map
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Mathlib.Analysis.Complex.Circle

/-!
# The fold on the band

A point `p` of a cap of width `r` with a level `u` is folded to a point of the band `|z| < r` in
the direction of `p` with a height `U`; the lower cap fills the side `z ≥ 0` and the upper cap the
side `z ≤ 0`.  Near the pole the image is read by a tube about the loop `z = U = 0`: the radius
and direction of `p` are the disc about the new core and the level is the angle along it.

## Main definitions

* `DefectTQFT.FRS.CircleFold.bandFold r b`: the fold.
* `DefectTQFT.FRS.CircleFold.tubePoint r`: the tube about the loop.
* `DefectTQFT.FRS.CircleFold.axisTurn b`, `DefectTQFT.FRS.CircleFold.poleDisc`: the coordinates of
  the new core near a pole, the second linear in the point.

## Main results

* `DefectTQFT.FRS.CircleFold.bandFold_eq_iff`, `DefectTQFT.FRS.CircleFold.exists_bandFold_eq`.
* `DefectTQFT.FRS.CircleFold.bandFold_eq_tubePoint`: the form near the pole.
-/

open Real Set Filter
open DefectTQFT.RoundSphere
open scoped Topology ContDiff

noncomputable section

namespace DefectTQFT.FRS.CircleFold

/-- The point at height `z` in the direction of `p` on the sphere. -/
def slideTo (p : ℝ × ℝ × ℝ) (z : ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - z ^ 2) / √(1 - p.2.2 ^ 2) * p.1, √(1 - z ^ 2) / √(1 - p.2.2 ^ 2) * p.2.1, z)

/-- The fold of the column over the cap `b`. -/
def bandFold (r : ℝ) (b : Bool) (x : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  (slideTo x.1 (-side b * (r / 2) * (fold r (side b * x.1.2.2, x.2)).1),
    (fold r (side b * x.1.2.2, x.2)).2)

/-- The point at height `z` over a point of the unit circle. -/
def latitude (c : Circle) (z : ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - z ^ 2) * (c : ℂ).re, √(1 - z ^ 2) * (c : ℂ).im, z)

/-- The tube about the loop, of radius `1 / 2` in the coordinates `(2 z / r, U)`. -/
def tubePoint (r : ℝ) (q : Circle × ℂ) : (ℝ × ℝ × ℝ) × ℝ :=
  (latitude q.1 (r / 2 * (q.2.re / (2 * √(1 + ‖q.2‖ ^ 2)))),
    q.2.im / (2 * √(1 + ‖q.2‖ ^ 2)))

/-- The angle along the new core of the level `u` over the cap `b`. -/
def axisTurn (b : Bool) (u : ℝ) : Circle :=
  Circle.exp (if b then π - π * u / 2 else π * u / 2)

/-- The point of the disc about the new core of a point of the sphere near a pole. -/
def poleDisc (p : ℝ × ℝ × ℝ) : ℂ :=
  (p.1 + p.2.1 * Complex.I) / 16

variable {r : ℝ} {b b' : Bool} {p p' : ℝ × ℝ × ℝ} {u u' : ℝ}

theorem side_mul_side (b : Bool) : side b * side b = 1 := by cases b <;> norm_num [side]

theorem side_mul_side_mul' (b : Bool) (x : ℝ) : side b * (side b * x) = x := by
  rw [← mul_assoc, side_mul_side, one_mul]

theorem abs_side_mul' (b : Bool) (x : ℝ) : |side b * x| = |x| := by
  cases b <;> simp [side]

theorem eq_of_mem_roundSphere_of_planar {q q' : ℝ × ℝ × ℝ} (h1 : q.1 = q'.1)
    (h2 : q.2.1 = q'.2.1) (h3 : q.2.2 = q'.2.2) : q = q' :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem slideTo_self (hz : p.2.2 ^ 2 < 1) : slideTo p p.2.2 = p := by
  have h : √(1 - p.2.2 ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  simp [slideTo, h]

theorem slideTo_mem {z : ℝ} (hp : p ∈ roundSphere) (hz : p.2.2 ^ 2 < 1) (hz' : z ^ 2 ≤ 1) :
    slideTo p z ∈ roundSphere := by
  have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  show (√(1 - z ^ 2) / √(1 - p.2.2 ^ 2) * p.1) ^ 2 +
    (√(1 - z ^ 2) / √(1 - p.2.2 ^ 2) * p.2.1) ^ 2 + z ^ 2 = 1
  rw [mul_pow, mul_pow, div_pow, sq_sqrt (by linarith), sq_sqrt (by linarith), ← mul_add,
    show p.1 ^ 2 + p.2.1 ^ 2 = 1 - p.2.2 ^ 2 by linarith, div_mul_cancel₀ _ (by linarith)]
  ring

/-- Sliding back. -/
theorem slideTo_slideTo {z : ℝ} (hz : p.2.2 ^ 2 < 1) (hz' : z ^ 2 < 1) (w : ℝ) :
    slideTo (slideTo p z) w = slideTo p w := by
  have h1 : √(1 - p.2.2 ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have h2 : √(1 - z ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  refine eq_of_mem_roundSphere_of_planar ?_ ?_ rfl <;>
    simp only [slideTo] <;> field_simp

theorem sq_snd_snd_lt_one (hp : p ∈ sphereCap r b) (hne : p ≠ pole b) (hr : r ≤ 1) :
    p.2.2 ^ 2 < 1 := by
  have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
  have hle : p.2.2 ^ 2 ≤ 1 := by nlinarith
  refine hle.lt_of_ne fun h => hne ?_
  have h1 : p.1 = 0 := by nlinarith
  have h2 : p.2.1 = 0 := by nlinarith
  have h4 : -r < side b * p.2.2 := hp.2
  have h3 : side b * p.2.2 = 1 := by
    rcases sq_eq_one_iff.1 h with e | e <;> cases b <;> simp [side, e] at h4 ⊢ <;> linarith
  refine eq_of_mem_roundSphere_of_planar h1 h2 ?_
  show p.2.2 = if b then 1 else -1
  cases b <;> simp [side] at h3 ⊢ <;> linarith

/-- The column coordinates of a point. -/
theorem mem_column (hp : p ∈ sphereCap r b) (hne : p ≠ pole b) (hr : r ≤ 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) : (side b * p.2.2, u) ∈ column r :=
  ⟨⟨hp.2, (abs_lt.1 ((abs_side_mul' b _).trans_lt
    (abs_lt_one_of_sq_lt_one (sq_snd_snd_lt_one hp hne hr)))).2⟩, hu⟩
where
  abs_lt_one_of_sq_lt_one {x : ℝ} (h : x ^ 2 < 1) : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 h

theorem bandFold_snd_snd (r : ℝ) (b : Bool) (x : (ℝ × ℝ × ℝ) × ℝ) :
    (bandFold r b x).1.2.2 = -side b * (r / 2) * (fold r (side b * x.1.2.2, x.2)).1 :=
  rfl

/-- The fold stays in the band, between the two levels, and off the loop. -/
theorem bandFold_mem (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ sphereCap r b) (hne : p ≠ pole b)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    (bandFold r b (p, u)).1 ∈ equatorialAnnulus r ∧ (bandFold r b (p, u)).2 ∈ Icc (-1 : ℝ) 1 ∧
      side b * (bandFold r b (p, u)).1.2.2 ≤ 0 ∧
      ((bandFold r b (p, u)).1.2.2 ≠ 0 ∨ (bandFold r b (p, u)).2 ≠ 0) := by
  have hc := mem_column hp hne hr' hu
  have h0 := fold_fst_nonneg hr' hc
  have h2 := fold_fst_lt_two hr hr' hc
  have hz : |-side b * (r / 2) * (fold r (side b * p.2.2, u)).1| < r := by
    rw [neg_mul, neg_mul, abs_neg, mul_assoc, abs_side_mul', abs_of_nonneg (by positivity)]
    nlinarith
  refine ⟨⟨slideTo_mem hp.1 (sq_snd_snd_lt_one hp hne hr') ?_, hz⟩,
    abs_le.1 ((abs_fold_snd_le hc).trans (rise_le_one (by linarith [hc.1.1]))), ?_, ?_⟩
  · exact (sq_le_one_iff_abs_le_one _).2 (hz.le.trans hr')
  · rw [bandFold_snd_snd, ← mul_assoc, ← mul_assoc, mul_neg, side_mul_side]
    nlinarith
  · by_contra h
    push Not at h
    refine fold_ne_zero hr hr' hc (Prod.ext ?_ h.2)
    have h1 : -side b * (r / 2) * (fold r (side b * p.2.2, u)).1 = 0 := h.1
    have h3 : -side b * (r / 2) ≠ 0 := by cases b <;> simp [side, hr.ne']
    exact (mul_eq_zero.1 h1).resolve_left h3

/-- Away from the loop the fold is the identity. -/
theorem bandFold_eq_self (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ sphereCap r b)
    (h : side b * p.2.2 ≤ -(r / 8)) : bandFold r b (p, u) = (p, u) := by
  have hband : 1 / 4 ≤ band r (side b * p.2.2) := (le_div_iff₀ hr).2 (by linarith)
  have hs : p.2.2 ^ 2 < 1 := by
    have h4 : -r < side b * p.2.2 := hp.2
    rw [sq_lt_one_iff_abs_lt_one, ← abs_side_mul' b]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hval : -side b * (r / 2) * band r (side b * p.2.2) = p.2.2 := by
    rw [band]
    field_simp
    linear_combination p.2.2 * side_mul_side b
  rw [bandFold, fold_eq_self (p := (side b * p.2.2, u)) hband hr]
  simp only [hval, slideTo_self hs]

/-- At the top and the bottom below the equator the fold is the identity. -/
theorem bandFold_of_abs_eq_one (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ sphereCap r b)
    (h : side b * p.2.2 ≤ 0) (hu : |u| = 1) : bandFold r b (p, u) = (p, u) := by
  have hs : p.2.2 ^ 2 < 1 := by
    have h4 : -r < side b * p.2.2 := hp.2
    rw [sq_lt_one_iff_abs_lt_one, ← abs_side_mul' b]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hval : -side b * (r / 2) * band r (side b * p.2.2) = p.2.2 := by
    rw [band]
    field_simp
    linear_combination p.2.2 * side_mul_side b
  rw [bandFold, fold_of_abs_snd_eq_one (p := (side b * p.2.2, u)) hr h hu]
  simp only [hval, slideTo_self hs]

theorem slideTo_inj {z : ℝ} (hp : p.2.2 ^ 2 < 1) (hp' : p'.2.2 ^ 2 < 1) (hz : z ^ 2 < 1)
    (h : slideTo p z = slideTo p' z) {w : ℝ} : slideTo p w = slideTo p' w := by
  rw [← slideTo_slideTo hp hz w, h, slideTo_slideTo hp' hz w]

/-- Two points folded to one. -/
theorem bandFold_eq_iff (hr : 0 < r) (hr' : r ≤ 1) (hp : p ∈ sphereCap r b) (hne : p ≠ pole b)
    (hp' : p' ∈ sphereCap r b') (hne' : p' ≠ pole b') (hu : u ∈ Icc (-1 : ℝ) 1)
    (hu' : u' ∈ Icc (-1 : ℝ) 1) :
    bandFold r b (p, u) = bandFold r b' (p', u') ↔
      u = u' ∧ ((b = b' ∧ p = p') ∨
        (b ≠ b' ∧ p' = flipZ p ∧ |u| = 1 ∧ 0 ≤ side b * p.2.2)) := by
  have hc := mem_column hp hne hr' hu
  have hc' := mem_column hp' hne' hr' hu'
  have hs := sq_snd_snd_lt_one hp hne hr'
  have hs' := sq_snd_snd_lt_one hp' hne' hr'
  obtain ⟨hmem, -, -, -⟩ := bandFold_mem hr hr' hp hne hu
  have hz : (bandFold r b (p, u)).1.2.2 ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact hmem.2.trans_le hr'
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have e3 : -side b * (r / 2) * (fold r (side b * p.2.2, u)).1 =
        -side b' * (r / 2) * (fold r (side b' * p'.2.2, u')).1 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e1
    have hsl : ∀ w, slideTo p w = slideTo p' w := fun w => slideTo_inj hs hs' hz
      (e1.trans (congrArg (slideTo p') e3.symm))
    by_cases hbb : b = b'
    · subst hbb
      have hf : fold r (side b * p.2.2, u) = fold r (side b * p'.2.2, u') := by
        refine Prod.ext (mul_left_cancel₀ ?_ e3) e2
        cases b <;> simp [side, hr.ne']
      obtain ⟨hζ, hu''⟩ := Prod.ext_iff.1 (injOn_fold hr hr' hc hc' hf)
      dsimp only at hζ hu''
      subst hu''
      have hz' : p.2.2 = p'.2.2 := by
        rw [← side_mul_side_mul' b p.2.2, hζ, side_mul_side_mul']
      refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
      rw [← slideTo_self hs, ← slideTo_self hs', hsl, hz']
    · have hbb' : side b' = -side b := by cases b <;> cases b' <;> simp_all [side]
      have ha : (fold r (side b * p.2.2, u)).1 + (fold r (side b' * p'.2.2, u')).1 = 0 := by
        rw [hbb'] at e3 ⊢
        have h3 : side b * (r / 2) ≠ 0 := by cases b <;> simp [side, hr.ne']
        refine (mul_eq_zero.1 ?_).resolve_left h3
        linear_combination -e3
      have h0 := fold_fst_nonneg hr' hc
      have h0' := fold_fst_nonneg hr' hc'
      obtain ⟨hζ, h1⟩ := (fold_fst_eq_zero_iff hr hr' hc).1 (by linarith)
      obtain ⟨hζ', h1'⟩ := (fold_fst_eq_zero_iff hr hr' hc').1 (by linarith)
      dsimp only at hζ h1 hζ' h1'
      have hlev : ∀ {η v : ℝ}, |v| = 1 → level η v = v := by
        intro η v hv
        rcases (abs_eq (zero_le_one (α := ℝ))).1 hv with rfl | rfl
        exacts [level_one η, level_neg_one η]
      have e4 : rise (side b * p.2.2) * u = rise (side b' * p'.2.2) * u' := by
        have h := e2
        simp only [bandFold, fold, hlev h1, hlev h1'] at h
        exact h
      have hm : rise (side b * p.2.2) = rise (side b' * p'.2.2) := by
        have h := congrArg abs e4
        rwa [abs_mul, abs_mul, h1, h1', mul_one, mul_one, abs_of_pos (rise_pos hc.1.2),
          abs_of_pos (rise_pos hc'.1.2)] at h
      have hzz : side b * p.2.2 = side b' * p'.2.2 :=
        rise_strictAntiOn.injOn ⟨hζ, hc.1.2.le⟩ ⟨hζ', hc'.1.2.le⟩ hm
      refine ⟨mul_left_cancel₀ (rise_pos hc.1.2).ne' (e4.trans (by rw [← hm])),
        Or.inr ⟨hbb, ?_, h1, hζ⟩⟩
      have hneg : p'.2.2 = -p.2.2 := by
        rw [← side_mul_side_mul' b' p'.2.2, ← hzz, hbb', neg_mul, side_mul_side_mul']
      rw [← slideTo_self hs', ← hsl, hneg]
      have h5 : √(1 - p.2.2 ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
      simp [slideTo, flipZ, h5]
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨hbb, rfl, h1, hζ⟩⟩
    · rfl
    · have hbb' : side b' = -side b := by cases b <;> cases b' <;> simp_all [side]
      have ha : (fold r (side b * p.2.2, u)).1 = 0 :=
        (fold_fst_eq_zero_iff hr hr' hc).2 ⟨hζ, h1⟩
      simp [bandFold, flipZ, hbb', slideTo, ha]

/-- The two columns fill the band off the loop. -/
theorem exists_bandFold_eq (hr : 0 < r) (hr' : r ≤ 1) {q : ℝ × ℝ × ℝ} {U : ℝ}
    (hq : q ∈ equatorialAnnulus r) (hU : U ∈ Icc (-1 : ℝ) 1) (hne : q.2.2 ≠ 0 ∨ U ≠ 0) :
    ∃ (b : Bool) (p : ℝ × ℝ × ℝ), p ∈ sphereCap r b ∧ p ≠ pole b ∧
      ∃ u ∈ Icc (-1 : ℝ) 1, bandFold r b (p, u) = (q, U) := by
  obtain ⟨b, hb⟩ : ∃ b, side b * q.2.2 ≤ 0 := by
    rcases le_total q.2.2 0 with h | h
    exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
  set a := -(side b * q.2.2) * (2 / r) with ha
  have hq2 : |q.2.2| < r := hq.2
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) (by positivity)
  have ha2 : a < 2 := by
    rw [ha, ← lt_div_iff₀ (by positivity), div_div_eq_mul_div, mul_div_cancel_left₀ r two_ne_zero]
    exact lt_of_le_of_lt (neg_le_abs _) ((abs_side_mul' b _).trans_lt hq2)
  have hval : -side b * (r / 2) * a = q.2.2 := by
    rw [ha]
    field_simp
    linear_combination q.2.2 * side_mul_side b
  obtain ⟨⟨ζ, u⟩, ⟨hζ, hu⟩, hf⟩ := exists_fold_eq hr hr' ⟨ha0, ha2⟩ hU (fun h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rcases hne with hne | hne
    · exact hne (by rw [← hval, show a = 0 from h1, mul_zero])
    · exact hne h2)
  have hq1 : q.2.2 ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact hq2.trans_le hr'
  have hz1 : (side b * ζ) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_side_mul']
    exact abs_lt.2 ⟨by linarith [hζ.1], hζ.2⟩
  have hside : side b * (slideTo q (side b * ζ)).2.2 = ζ := side_mul_side_mul' b ζ
  refine ⟨b, slideTo q (side b * ζ), ⟨slideTo_mem hq.1 hq1 hz1.le, hside.symm ▸ hζ.1⟩, fun e => ?_,
    u, hu, ?_⟩
  · have h1 : side b * (pole b).2.2 = 1 := by cases b <;> simp [side, pole]
    rw [← e, hside] at h1
    exact hζ.2.ne h1
  · simp only [bandFold, hside, hf, hval]
    exact Prod.ext ((slideTo_slideTo hq1 hz1 _).trans (slideTo_self hq1)) rfl

/-- The turn of a level has the height of the fold. -/
theorem coe_axisTurn (b : Bool) (u : ℝ) : (axisTurn b u : ℂ) =
    (-side b * cos (π * u / 2) : ℝ) + (sin (π * u / 2) : ℝ) * Complex.I := by
  rw [axisTurn, Circle.coe_exp, Complex.exp_mul_I]
  cases b <;> simp [side, Complex.cos_pi_sub, Complex.sin_pi_sub]

/-- **Near the pole the fold runs through the tube about the loop.** -/
theorem bandFold_eq_tubePoint (hr : 0 < r) (hp : p ∈ roundSphere)
    (hζ : 1 / 2 ≤ side b * p.2.2) (hne : p ≠ pole b) (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ (c : Circle) (w : ℂ), w ≠ 0 ∧ tubePoint r (c, w) = bandFold r b (p, u) ∧
      Circle.exp w.arg = axisTurn b u ∧ (‖w‖ : ℂ) * c = poleDisc p := by
  set ζ := side b * p.2.2 with hζdef
  have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  have hz2 : p.2.2 ^ 2 = ζ ^ 2 := by rw [hζdef, mul_pow]; cases b <;> simp [side]
  have hζ1 : ζ < 1 := by
    refine lt_of_le_of_ne (by nlinarith) fun h => hne ?_
    have h1 : p.1 = 0 := by nlinarith
    have h2 : p.2.1 = 0 := by nlinarith
    refine eq_of_mem_roundSphere_of_planar h1 h2 ?_
    show p.2.2 = if b then 1 else -1
    rw [← side_mul_side_mul' b p.2.2, ← hζdef, h, mul_one]
    cases b <;> simp [side]
  set ρ := poleRadius ζ with hρdef
  have hρ : 0 < ρ := poleRadius_pos hζ1
  set s := √(1 - p.2.2 ^ 2) with hsdef
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  have hρs : ρ = s / (2 * √(256 + s ^ 2)) := by
    rw [hρdef, poleRadius, poleSq_of_half_le hζ, ← hz2]
  set K := s / 16 with hKdef
  have hK : 0 < K := by positivity
  let c : Circle := ⟨(p.1 / s : ℝ) + (p.2.1 / s : ℝ) * Complex.I, by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_add_mul_I,
      sqrt_eq_one, div_pow, div_pow, ← add_div, sq_sqrt (by nlinarith), div_eq_one_iff_eq
      (by nlinarith)]
    linarith⟩
  refine ⟨c, (K : ℂ) * axisTurn b u, mul_ne_zero (by exact_mod_cast hK.ne') (Circle.coe_ne_zero _),
    ?_, ?_, ?_⟩
  · have hnorm : ‖(K : ℂ) * axisTurn b u‖ = K := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hK.le]
    have hden : 2 * √(1 + K ^ 2) = K / ρ := by
      have h : 1 + K ^ 2 = (256 + s ^ 2) / 16 ^ 2 := by
        rw [hKdef]
        ring
      rw [h, sqrt_div' _ (by norm_num), sqrt_sq (by norm_num), hρs, hKdef]
      field_simp
    have hre : ((K : ℂ) * axisTurn b u).re = K * (-side b * cos (π * u / 2)) := by
      rw [coe_axisTurn, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
    have him : ((K : ℂ) * axisTurn b u).im = K * sin (π * u / 2) := by
      rw [coe_axisTurn, Complex.im_ofReal_mul]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    simp only [tubePoint, bandFold, ← hζdef]
    rw [hnorm, hden, hre, him, fold_eq_polar (p := (ζ, u)) hr hζ hu]
    have e : r / 2 * (K * (-side b * cos (π * u / 2)) / (K / ρ)) =
        -side b * (r / 2) * (ρ * cos (π * u / 2)) := by field_simp
    refine Prod.ext ?_ (by rw [← hρdef]; field_simp)
    rw [e]
    exact eq_of_mem_roundSphere_of_planar (by simp [latitude, slideTo, c, ← hsdef]; ring)
      (by simp [latitude, slideTo, c, ← hsdef]; ring) rfl
  · refine Circle.ext ?_
    have h := Complex.norm_mul_exp_arg_mul_I ((K : ℂ) * axisTurn b u)
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hK.le] at h
    rw [Circle.coe_exp]
    exact mul_left_cancel₀ (by exact_mod_cast hK.ne') h
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hK.le]
    rw [poleDisc]
    show (K : ℂ) * ((p.1 / s : ℝ) + (p.2.1 / s : ℝ) * Complex.I) = _
    rw [hKdef]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp

theorem poleDisc_pole (b : Bool) : poleDisc (pole b) = 0 := by simp [poleDisc, pole]

end DefectTQFT.FRS.CircleFold

end
