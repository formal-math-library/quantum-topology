/-
The framing of the bent arc in the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArcHeight

/-!
# The framing of the pulled arc

Before the turn at `-3 R / 5` the place of the framing across the pulled arc has imaginary part
not above `0`; after it, it is not on the negative real axis.  So along any part of the arc it
omits a ray in the second quarter, which depends on `ε` and `R`.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.depthCoord_arcPulled`: the sign rules.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-- The place of the framing across the pulled arc. -/
def arcDepthCoord (ε R x : ℝ) : ℂ :=
  depthCoord (-deriv (arcPulled ε R) x)
    (fderiv ℝ (risingPull ε R) (arcPlace R x) (arcFraming R x))

/-- The two vectors, from the rates of the pull along the arc and along its framing. -/
theorem arcDepthCoord_eq (hε : 0 < ε) (hR : 0 < R) {x : ℝ} {V W : ℝ × ℝ × ℝ}
    (hV : HasDerivAt (arcPulled ε R) V x)
    (hW : HasDerivAt (fun s : ℝ => risingPull ε R (arcPlace R x + s • arcFraming R x)) W 0) :
    arcDepthCoord ε R x = depthCoord (-V) W := by
  have hc : HasDerivAt (fun s : ℝ => arcPlace R x + s • arcFraming R x) (arcFraming R x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (arcFraming R x)).const_add (arcPlace R x)
  have hF := ((contDiffAt_risingPull_arc hε hR x).differentiableAt (by simp)).hasFDerivAt
  rw [arcDepthCoord, hV.deriv,
    ← hW.unique (hF.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp))]

/-- The curve along the framing. -/
theorem hasDerivAt_framingCurve (R x : ℝ) :
    HasDerivAt (fun s : ℝ => arcPlace R x + s • arcFraming R x)
      ((arcFraming R x).1, (arcFraming R x).2.1, (arcFraming R x).2.2) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (arcFraming R x)).const_add (arcPlace R x)

/-! ### The algebra of the three regimes -/

/-- Near the upper pole. -/
theorem re_pos_upper {d C X H c s u' a' du da db g : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hid : c * X + s * H = 1) (hX : 0 ≤ X) (hc : 0 ≤ c) (hs : 0 ≤ s) (hw : 0 ≤ -db)
    (hΔ : 0 ≤ da * u' - du * a')
    (hpos : (0 < X ∧ 0 < -db ∧ u' < 0) ∨
      (0 < a' - g * u' ∧ (0 < -db ∨ 0 < da * u' - du * a')))
    (him : (depthCoord (-(5 / 12 * (-H * u'), d * (-X * u'), (-a' + g * u') * C))
      (5 / 12 * (-H * du - c * db), d * (-X * du + s * db), (-da + g * du) * C)).im = 0) :
    0 < (depthCoord (-(5 / 12 * (-H * u'), d * (-X * u'), (-a' + g * u') * C))
      (5 / 12 * (-H * du - c * db), d * (-X * du + s * db), (-da + g * du) * C)).re := by
  rw [im_depthCoord] at him
  rw [re_depthCoord]
  simp only [Prod.fst_neg, Prod.snd_neg] at him ⊢
  set k := a' - g * u' with hk
  set w := -db with hwdef
  set Δ := da * u' - du * a' with hΔdef
  have e1 : X * Δ - s * w * k = 0 := by
    refine (mul_eq_zero.1 (?_ : d * C * (X * Δ - s * w * k) = 0)).resolve_left
      (mul_pos hd hC).ne'
    rw [← him, hk, hwdef, hΔdef]
    ring
  suffices 0 < (d * u') ^ 2 * (w * X) + C ^ 2 * (k * (c * w * k + H * Δ)) by
    calc (0 : ℝ) < 5 / 12 * ((d * u') ^ 2 * (w * X) + C ^ 2 * (k * (c * w * k + H * Δ))) := by
          linarith
      _ = _ := by
          rw [hk, hwdef, hΔdef]
          linear_combination 5 / 12 * d ^ 2 * u' ^ 2 * db * X * hid
  have hb : 0 ≤ k * (c * w * k + H * Δ) := by
    rcases hs.eq_or_lt with h | h
    · have hX0 : X ≠ 0 := fun h0 => by simp [← h, h0] at hid
      have hΔ0 : Δ = 0 := (mul_eq_zero.1 (by rw [← h] at e1; linarith : X * Δ = 0)).resolve_left hX0
      rw [hΔ0, mul_zero, add_zero, show k * (c * w * k) = c * w * k ^ 2 by ring]
      positivity
    · have e2 : s * (c * w * k + H * Δ) = Δ := by linear_combination Δ * hid - c * e1
      have hb2 : 0 ≤ c * w * k + H * Δ := nonneg_of_mul_nonneg_right (by rw [e2]; exact hΔ) h
      rcases le_or_gt 0 k with hk0 | hk0
      · exact mul_nonneg hk0 hb2
      · have h1 : s * w * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hw) hk0.le
        rcases mul_eq_zero.1 (le_antisymm (by linarith) (mul_nonneg hX hΔ) : X * Δ = 0) with h2 | h2
        · -- then the bracket is `Δ / s` and `w = 0`
          have hw0 : w = 0 := by
            by_contra hne
            exact absurd (mul_neg_of_pos_of_neg (mul_pos h (hw.lt_of_ne' hne)) hk0)
              (by rw [h2] at e1; linarith)
          rcases hpos with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd h2 h3.ne'
          · linarith
        · rw [h2, mul_zero, add_zero, show k * (c * w * k) = c * w * k ^ 2 by ring]
          positivity
  rcases hpos with ⟨hX0, hw0, hu0⟩ | ⟨hk0, hor⟩
  · have : 0 < (d * u') ^ 2 * (w * X) :=
      mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero hd.ne' hu0.ne)) (mul_pos hw0 hX0)
    nlinarith [mul_nonneg (sq_nonneg C) hb]
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (mul_nonneg hw hX))
      (mul_pos (pow_pos hC 2) (mul_pos hk0 ?_))
    rcases hs.eq_or_lt with h | h
    · have hX0 : X ≠ 0 := fun h0 => by simp [← h, h0] at hid
      have hΔ0 : Δ = 0 := (mul_eq_zero.1 (by rw [← h] at e1; linarith : X * Δ = 0)).resolve_left hX0
      have hc0 : 0 < c := hc.lt_of_ne fun h0 => by simp [← h, ← h0] at hid
      rw [hΔ0, mul_zero, add_zero]
      exact mul_pos (mul_pos hc0 (hor.resolve_right (by rw [hΔ0]; exact lt_irrefl 0))) hk0
    · have e2 : s * (c * w * k + H * Δ) = Δ := by linear_combination Δ * hid - c * e1
      refine pos_of_mul_pos_right (?_ : 0 < s * (c * w * k + H * Δ)) hs
      rw [e2]
      refine hΔ.lt_of_ne fun h0 => ?_
      have h1 : s * w * k = 0 := by rw [← h0, mul_zero] at e1; linarith
      exact absurd h1 (mul_pos (mul_pos h (hor.resolve_right (by rw [← h0]; exact lt_irrefl 0)))
        hk0).ne'

/-- In the middle, after the turn at `-3 R / 5`. -/
theorem re_pos_turn {d C c s a θ' u' a' du da db g : ℝ} (hd : 0 < d) (hC : 0 < C) (hs : 0 ≤ s)
    (hcs : s = 0 → c = -1) (hu : u' < 0) (hw : 0 < -db) (hΔ : 0 ≤ da * u' - du * a')
    (him : (depthCoord (-(5 / 12 * (-a' * s + a * c * θ' * u'), d * -u',
        (a' * c + a * s * θ' * u' + g * u') * C))
      (5 / 12 * (-da * s + a * c * θ' * du + c * db), d * -du,
        (da * c + a * s * θ' * du + s * db + g * du) * C)).im = 0) :
    0 < (depthCoord (-(5 / 12 * (-a' * s + a * c * θ' * u'), d * -u',
        (a' * c + a * s * θ' * u' + g * u') * C))
      (5 / 12 * (-da * s + a * c * θ' * du + c * db), d * -du,
        (da * c + a * s * θ' * du + s * db + g * du) * C)).re := by
  rw [im_depthCoord] at him
  rw [re_depthCoord]
  simp only [Prod.fst_neg, Prod.snd_neg] at him ⊢
  set w := -db with hwdef
  set Δ := da * u' - du * a' with hΔdef
  have e1 : c * Δ = u' * s * w := by
    have : d * C * (c * Δ - u' * s * w) = 0 := by
      rw [hwdef, hΔdef]
      linear_combination -him
    linarith [(mul_eq_zero.1 this).resolve_left (mul_pos hd hC).ne']
  set Tz := -((a' * c + a * s * θ' * u' + g * u') * C)
  have key : -s * Δ - u' * w * c < 0 := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, hcs h.symm]
      nlinarith
    · have h1 : c * Δ < 0 := by
        rw [e1]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hu h) hw
      have hc : c < 0 := neg_of_mul_neg_left h1 hΔ
      nlinarith [mul_pos (mul_pos (neg_pos.2 hu) hw) (neg_pos.2 hc)]
  refine pos_of_mul_neg_left ?_ (mul_nonpos_of_nonneg_of_nonpos hd.le hu.le)
  have hsum : 0 < (d * u') ^ 2 + Tz ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero (mul_ne_zero hd.ne' hu.ne)) (sq_nonneg _)
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hsum
    (mul_neg_of_pos_of_neg (mul_pos (show (0 : ℝ) < 5 / 12 by norm_num) hd) key))
  rw [hwdef, hΔdef]
  simp only [Tz]
  linear_combination
    5 / 12 * (-a' * s + a * c * θ' * u') * ((a' * c + a * s * θ' * u' + g * u') * C) * him

/-- In the middle: the imaginary part, and the two do not both vanish. -/
theorem im_turn {d C c s a θ' u' a' du da db g : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hcs : s ^ 2 + c ^ 2 = 1) (hu : u' < 0) (hw : 0 < -db) :
    let z := depthCoord (-(5 / 12 * (-a' * s + a * c * θ' * u'), d * -u',
        (a' * c + a * s * θ' * u' + g * u') * C))
      (5 / 12 * (-da * s + a * c * θ' * du + c * db), d * -du,
        (da * c + a * s * θ' * du + s * db + g * du) * C)
    z.im = d * C * (u' * s * -db - c * (da * u' - du * a')) ∧ z ≠ 0 := by
  intro z
  have him : z.im = d * C * (u' * s * -db - c * (da * u' - du * a')) := by
    rw [im_depthCoord]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  refine ⟨him, fun h0 => ?_⟩
  have e1 : u' * s * -db - c * (da * u' - du * a') = 0 := (mul_eq_zero.1
    (by rw [← him, h0, Complex.zero_im] :
      d * C * (u' * s * -db - c * (da * u' - du * a')) = 0)).resolve_left (mul_pos hd hC).ne'
  have hre : z.re = 0 := by rw [h0, Complex.zero_re]
  rw [re_depthCoord] at hre
  simp only [Prod.fst_neg, Prod.snd_neg] at hre
  set Tz := -((a' * c + a * s * θ' * u' + g * u') * C) with hTz
  have hsum : (d * u') ^ 2 + Tz ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero (mul_ne_zero hd.ne' hu.ne))
      (sq_nonneg _)).ne'
  have e2 : -s * (da * u' - du * a') - u' * -db * c = 0 := by
    have key : 5 / 12 * d * (((d * u') ^ 2 + Tz ^ 2) *
        (-s * (da * u' - du * a') - u' * -db * c)) = 0 := by
      rw [hTz]
      linear_combination d * u' * hre -
        5 / 12 * (-a' * s + a * c * θ' * u') * ((a' * c + a * s * θ' * u' + g * u') * C) * d * C *
          e1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (by positivity))).resolve_left hsum
  have hΔ : da * u' - du * a' = 0 := by
    linear_combination -(da * u' - du * a') * hcs - c * e1 - s * e2
  rw [hΔ, mul_zero, sub_zero] at e1
  rw [hΔ, mul_zero, zero_sub, neg_eq_zero] at e2
  have hs : s = 0 :=
    ((mul_eq_zero.1 e1).resolve_right hw.ne' |> mul_eq_zero.1).resolve_left hu.ne
  have hc : c = 0 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero hu.ne hw.ne')
  simp [hs, hc] at hcs

/-- Near the lower pole: the imaginary part is not positive, and the two do not both vanish. -/
theorem im_lower {d C X H c s u' a' du da db g : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hid : c * X + s * H = 1) (hX : 0 ≤ X) (hc : 0 ≤ c) (hs : 0 ≤ s) (hw : 0 ≤ -db)
    (hΔ : 0 ≤ da * u' - du * a') (hor : 0 < -db ∨ 0 < da * u' - du * a')
    (hk : a' + g * u' < 0) :
    let z := depthCoord (-(5 / 12 * (H * u'), d * (-X * u'), (a' + g * u') * C))
      (5 / 12 * (H * du + c * db), d * (-X * du + s * db), (da + g * du) * C)
    z.im ≤ 0 ∧ z ≠ 0 := by
  intro z
  set k := a' + g * u' with hkdef
  set w := -db with hwdef
  set Δ := da * u' - du * a' with hΔdef
  have him : z.im = d * C * (s * w * k - X * Δ) := by
    rw [im_depthCoord, hkdef, hwdef, hΔdef]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  have h1 : s * w * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hw) hk.le
  have h2 : 0 ≤ X * Δ := mul_nonneg hX hΔ
  refine ⟨by rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hC).le (by linarith),
    fun h0 => ?_⟩
  have e1 : s * w * k - X * Δ = 0 := (mul_eq_zero.1
    (by rw [← him, h0, Complex.zero_im] : d * C * (s * w * k - X * Δ) = 0)).resolve_left
      (mul_pos hd hC).ne'
  have hre : z.re = 0 := by rw [h0, Complex.zero_re]
  rw [re_depthCoord] at hre
  simp only [Prod.fst_neg, Prod.snd_neg] at hre
  have e2 : (d * u') ^ 2 * (X * w) + C ^ 2 * (k * (c * w * k + H * Δ)) = 0 := by
    rw [hkdef, hwdef, hΔdef]
    linear_combination -12 / 5 * hre + d ^ 2 * u' ^ 2 * X * db * hid
  have e3 : X * Δ = 0 := by linarith
  rcases hs.eq_or_lt with h | h
  · have hX0 : X ≠ 0 := fun h0 => by simp [← h, h0] at hid
    have hc0 : 0 < c := hc.lt_of_ne fun h0 => by simp [← h, ← h0] at hid
    have hΔ0 := (mul_eq_zero.1 e3).resolve_left hX0
    have hw0 : 0 < w := hor.resolve_right (by rw [hΔ0]; exact lt_irrefl 0)
    have : 0 < C ^ 2 * (k * (c * w * k + H * Δ)) := by
      rw [hΔ0, mul_zero, add_zero]
      exact mul_pos (pow_pos hC 2) (mul_pos_of_neg_of_neg hk (mul_neg_of_pos_of_neg
        (mul_pos hc0 hw0) hk))
    nlinarith [mul_nonneg (sq_nonneg (d * u')) (mul_nonneg hX hw)]
  · have hw0 : w = 0 := by
      by_contra hne
      exact absurd (mul_neg_of_pos_of_neg (mul_pos h (hw.lt_of_ne' hne)) hk)
        (by rw [e3] at e1; linarith)
    have hΔ0 : 0 < Δ := hor.resolve_left (by rw [hw0]; exact lt_irrefl 0)
    have hX0 : X = 0 := (mul_eq_zero.1 e3).resolve_right hΔ0.ne'
    rw [hX0, mul_zero, zero_add] at hid
    have hH : 0 < H := pos_of_mul_pos_right (by rw [hid]; exact one_pos) hs
    rw [hX0, hw0] at e2
    nlinarith [mul_pos (pow_pos hC 2) (mul_pos (neg_pos.2 hk) (mul_pos hH hΔ0))]

/-! ### The signs along the arc -/

/-- The signs of the data of the arc. -/
theorem arcData (hR : 0 < R) (x : ℝ) {u' a' : ℝ}
    (hid : -a' * cos (arcPlace R x).1 + (arcPlace R x).2.1 * sin (arcPlace R x).1 * u' = 1) :
    0 ≤ -(arcFraming R x).2.2 ∧
    0 ≤ (arcFraming R x).2.1 * u' - (arcFraming R x).1 * a' ∧
    (0 < -(arcFraming R x).2.2 ∨ 0 < (arcFraming R x).2.1 * u' - (arcFraming R x).1 * a') ∧
    (bendHeight R x ≠ 0 → 0 < -(arcFraming R x).2.2 ∧ FRS.bendCutoff (x / R) ≠ 0) := by
  obtain ⟨h1, h2⟩ := arcFraming_rates hR x hid
  rw [h1, h2, neg_neg]
  have hn := neg_arcPlace_snd_pos hR x
  obtain ⟨t0, t1⟩ := FRS.bendCutoff_mem (x / R)
  have hsq : FRS.bendCutoff (x / R) ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  refine ⟨by positivity, div_nonneg (by linarith) hn.le, ?_, fun h => ?_⟩
  · rcases t0.eq_or_lt with h | h
    · exact Or.inr (by rw [← h]; exact div_pos (by norm_num) hn)
    · exact Or.inl (by positivity)
  · have hT : FRS.bendCutoff (x / R) ≠ 0 := fun h0 => h (by simp [bendHeight, h0])
    have := t0.lt_of_ne' hT
    exact ⟨by positivity, hT⟩

/-- Strictly between the poles the bent line is off the axis. -/
theorem bendHeight_ne_zero (hR : 0 < R) {x : ℝ} (h : (arcPlace R x).1 ∈ Ioo 0 π) :
    bendHeight R x ≠ 0 := by
  rw [← (arcPlace_coords R x).2]
  exact (mul_pos (neg_arcPlace_snd_pos hR x) (sin_pos_of_mem_Ioo h)).ne'

/-- After the turn at `-3 R / 5` and before the line. -/
theorem re_arcDepthCoord_pos (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x : ℝ} (hx : x ∈ Icc (-(4 / 5 * R)) (-(3 / 5 * R))) (him : (arcDepthCoord ε R x).im = 0) :
    0 < (arcDepthCoord ε R x).re := by
  have hπ := pi_gt_three
  have hx8 : |x| ≤ 4 / 5 * R := abs_le.2 ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨u', a', hA, hu', hu'', hid⟩ := exists_arcRates hR x
  obtain ⟨hw, hΔ, hor, hne⟩ := arcData hR x hid
  have hu0 := arcPlace_fst_mem hR x
  have ha := arcPlace_snd_mem hR hRε (hx8.trans (by linarith))
  have ha' : (arcPlace R x).2.1 ∈ Icc (-(ε / 32)) 0 := ⟨ha.1, by linarith [ha.2]⟩
  have hC : (0 : ℝ) < (50 * ε)⁻¹ := by positivity
  obtain ⟨g, hg, -, hg2⟩ := exists_hasDerivAt_archShift hR (arcPlace R x).1
  have hF := hasDerivAt_framingCurve R x
  have h00 : (fun s : ℝ => arcPlace R x + s • arcFraming R x) 0 =
      ((arcPlace R x).1, (arcPlace R x).2.1, 0) := by
    dsimp only
    rw [zero_smul, add_zero]
    rfl
  have h0A : arcPlace R x = ((arcPlace R x).1, (arcPlace R x).2.1, 0) := rfl
  rcases le_or_gt (π - (arcPlace R x).1) (3 / 4) with hv | hv
  · obtain ⟨X, H, hX, hH, hX0, hX1, hXH⟩ :=
      exists_hasDerivAt_pole (t := π - (arcPlace R x).1) (by linarith [hu0.2])
    obtain ⟨-, hp1, hp2⟩ :=
      polePlace_mem (t := π - (arcPlace R x).1) ⟨by linarith [hu0.2], by linarith⟩
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_columnAcross
      (x := polePlace (π - (arcPlace R x).1)) ⟨by linarith, by linarith⟩
    obtain ⟨hc, hs⟩ := spiralTurn_mem ((π - (arcPlace R x).1) ^ 2)
    have hu2 : (arcPlace R x).1 ∈ Icc (π - 3 / 4) π := ⟨by linarith, hu0.2⟩
    have e := arcDepthCoord_eq hε hR
      (hasDerivAt_risingPull_upper hε hε1 hR hRε hA h0A hu2 ha' (by linarith [ha.2]) hg hX hH hd')
      (hasDerivAt_risingPull_upper hε hε1 hR hRε hF h00 hu2 ha' (by linarith [ha.2]) hg hX hH hd')
    simp only [mul_zero, sub_zero, add_zero, div_eq_mul_inv (b := 50 * ε)] at e
    rw [e] at him ⊢
    refine re_pos_upper hd hC hXH hX0 hc hs hw hΔ ?_ him
    rcases le_or_gt (π - (arcPlace R x).1) (7 / 20) with h | h
    · refine Or.inr ⟨?_, hor⟩
      have hk := heightRate_neg_of_le (θ' := 0) hR ⟨hx.1, by linarith [hx.2]⟩ h hu' hid
        (hg2 (abs_le.2 ⟨by linarith [hu0.2], h⟩))
      rw [tubeTurn_of_le (by linarith), cos_pi, mul_zero, zero_mul, add_zero] at hk
      linarith
    · obtain ⟨h1, h2⟩ := hne (bendHeight_ne_zero hR ⟨by linarith, by linarith⟩)
      exact Or.inl ⟨hX1 h, h1, hu'' h2⟩
  · -- in the middle turn
    have hv2 : π - (arcPlace R x).1 < 6 / 5 := by
      by_contra hcon
      have h1 := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 3 by positivity)
        (show π - (arcPlace R x).1 ≤ π by linarith [hu0.1])
        (show π / 3 ≤ π - (arcPlace R x).1 by linarith [pi_lt_d2, not_lt.1 hcon])
      rw [cos_pi_sub, cos_pi_div_three] at h1
      have hn := neg_arcPlace_snd_mem hR hx8
      nlinarith [(arcPlace_coords R x).1, hn.1, hn.2, hx.2]
    obtain ⟨θ', -, hθ⟩ := exists_hasDerivAt_tubeTurn (π - (arcPlace R x).1)
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_columnAcross
      (x := π - (arcPlace R x).1) ⟨by linarith, by linarith⟩
    have hvm : π - (arcPlace R x).1 ∈ Ioo (7 / 10) (π - 3 / 5) := ⟨by linarith, by linarith⟩
    have e := arcDepthCoord_eq hε hR
      (hasDerivAt_risingPull_turn hε hε1 hR hRε hA h0A hvm ha' hθ hg hd')
      (hasDerivAt_risingPull_turn hε hε1 hR hRε hF h00 hvm ha' hθ hg hd')
    simp only [mul_zero, add_zero, div_eq_mul_inv (b := 50 * ε)] at e
    rw [e] at him ⊢
    obtain ⟨h1, h2⟩ := hne (bendHeight_ne_zero hR ⟨by linarith, by linarith⟩)
    refine re_pos_turn hd hC (sin_nonneg_of_mem_Icc (tubeTurn_mem _)) (fun h => ?_) (hu'' h2) h1
      hΔ him
    rcases le_or_gt (π - (arcPlace R x).1) (4 / 5) with h3 | h3
    · rw [tubeTurn_of_le h3, cos_pi]
    · exact absurd h (sin_tubeTurn_pos ⟨h3, hv2⟩).ne'

/-- From the turn at `-3 R / 5` down to the start of the arc. -/
theorem im_arcDepthCoord_nonpos (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) {x : ℝ} (hx : x ∈ Ico (-(3 / 5 * R)) (ε / 32)) :
    (arcDepthCoord ε R x).im ≤ 0 ∧ arcDepthCoord ε R x ≠ 0 := by
  have hπ := pi_gt_three
  have habs : |x| < ε / 32 := abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨u', a', hA, hu', hu'', hid⟩ := exists_arcRates hR x
  obtain ⟨hw, hΔ, hor, hne⟩ := arcData hR x hid
  have hu0 := arcPlace_fst_mem hR x
  have ha := arcPlace_snd_mem hR hRε habs.le
  have ha' : (arcPlace R x).2.1 ∈ Icc (-(ε / 32)) 0 := ⟨ha.1, by linarith [ha.2]⟩
  have hC : (0 : ℝ) < (50 * ε)⁻¹ := by positivity
  obtain ⟨g, hg, -, -⟩ := exists_hasDerivAt_archShift hR (arcPlace R x).1
  have hF := hasDerivAt_framingCurve R x
  have h00 : (fun s : ℝ => arcPlace R x + s • arcFraming R x) 0 =
      ((arcPlace R x).1, (arcPlace R x).2.1, 0) := by
    dsimp only
    rw [zero_smul, add_zero]
    rfl
  have h0A : arcPlace R x = ((arcPlace R x).1, (arcPlace R x).2.1, 0) := rfl
  have h7 := seven_tenths_lt hR hx.1
  rcases le_or_gt (arcPlace R x).1 (13 / 20) with hu | hu
  · obtain ⟨X, H, hX, hH, hX0, -, hXH⟩ := exists_hasDerivAt_pole (t := (arcPlace R x).1) hu0.1
    obtain ⟨-, hp1, hp2⟩ := polePlace_mem (t := (arcPlace R x).1) ⟨by linarith [hu0.1], by linarith⟩
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_columnAcross
      (x := π - polePlace (arcPlace R x).1) ⟨by linarith, by linarith⟩
    obtain ⟨hc, hs⟩ := spiralTurn_mem ((arcPlace R x).1 ^ 2)
    have hu2 : (arcPlace R x).1 ∈ Icc 0 (13 / 20) := ⟨hu0.1, hu⟩
    have e := arcDepthCoord_eq hε hR
      (hasDerivAt_risingPull_lower hε hε1 hR hRε hA h0A hu2 ha' hg hX hH hd')
      (hasDerivAt_risingPull_lower hε hε1 hR hRε hF h00 hu2 ha' hg hX hH hd')
    simp only [mul_zero, add_zero, div_eq_mul_inv (b := 50 * ε)] at e
    rw [e]
    refine im_lower hd hC hXH hX0 hc hs hw hΔ hor ?_
    obtain ⟨θ', -, hθ⟩ := exists_hasDerivAt_tubeTurn (π - (arcPlace R x).1)
    have hk := (arcPulled_height hε hε1 hR hRε).1 x hx.1
    rw [(hasDerivAt_arcPulled_height hε hε1 hR hRε habs hA hθ hg).deriv,
      tubeTurn_of_ge (by linarith), cos_zero, sin_zero, mul_zero, zero_mul, zero_mul,
      add_zero, mul_one, div_neg_iff] at hk
    exact (hk.resolve_left fun h => h.2.not_ge (by positivity)).1
  · obtain ⟨θ', -, hθ⟩ := exists_hasDerivAt_tubeTurn (π - (arcPlace R x).1)
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_columnAcross
      (x := π - (arcPlace R x).1) ⟨by linarith, by linarith⟩
    have hvm : π - (arcPlace R x).1 ∈ Ioo (7 / 10) (π - 3 / 5) := ⟨h7, by linarith⟩
    have e := arcDepthCoord_eq hε hR
      (hasDerivAt_risingPull_turn hε hε1 hR hRε hA h0A hvm ha' hθ hg hd')
      (hasDerivAt_risingPull_turn hε hε1 hR hRε hF h00 hvm ha' hθ hg hd')
    simp only [mul_zero, add_zero, div_eq_mul_inv (b := 50 * ε)] at e
    obtain ⟨hw0, hT0⟩ := hne (bendHeight_ne_zero hR ⟨by linarith, by linarith⟩)
    obtain ⟨him, hz⟩ := im_turn (a := (arcPlace R x).2.1) (θ' := θ') (g := g) (a' := a')
      (du := (arcFraming R x).1) (da := (arcFraming R x).2.1) hd hC
      (sin_sq_add_cos_sq (tubeTurn (π - (arcPlace R x).1))) (hu'' hT0) hw0
    rw [e]
    refine ⟨him.trans_le (mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hC).le ?_), hz⟩
    have hs := sin_nonneg_of_mem_Icc (tubeTurn_mem (π - (arcPlace R x).1))
    have h1 : u' * sin (tubeTurn (π - (arcPlace R x).1)) * -(arcFraming R x).2.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu' hs) hw
    rcases le_or_gt x (3 / 5 * R) with h | h
    · have hT : FRS.bendCutoff (x / R) = 1 := FRS.bendCutoff_of_abs_le (by
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
        exact abs_le.2 ⟨hx.1, h⟩)
      rw [(arcFraming_rates hR x hid).1, hT, one_pow, sub_self, zero_div, mul_zero, sub_zero]
      exact h1
    · have hu2 : (arcPlace R x).1 ≤ π / 2 := (le_abs_self _).trans
        (Complex.abs_arg_le_pi_div_two_iff.2 (show (0 : ℝ) ≤ x by linarith))
      rw [tubeTurn_of_ge (show 6 / 5 ≤ π - (arcPlace R x).1 by linarith), cos_zero, sin_zero,
        mul_zero, zero_mul, one_mul, zero_sub]
      linarith

/-- Past the arc, on the vertical at the upper pole, the framing points forward. -/
theorem re_arcDepthCoord_line (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x : ℝ} (hx' : x < -(4 / 5 * R)) : 0 < (arcDepthCoord ε R x).re := by
  have hπ := pi_gt_three
  have h : x < 0 := hx'.trans (by linarith)
  have hV := (((contDiff_arcPulled (ε := ε) hε hR).differentiable (by simp)) x).hasDerivAt
  have hFd := ((contDiffAt_risingPull_arc hε hR x).differentiableAt (by simp)).hasFDerivAt
  set V := deriv (arcPulled ε R) x with hVdef
  set W := fderiv ℝ (risingPull ε R) (arcPlace R x) (arcFraming R x) with hWdef
  have hc : arcDepthCoord ε R x = depthCoord (-V) W := rfl
  have hW : HasDerivAt (fun s : ℝ => risingPull ε R (arcPlace R x + s • arcFraming R x)) W 0 :=
    hFd.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_framingCurve R x) (by simp)
  have hpl := arcPlace_of_ge hR hx'.le
  have hev : ∀ᶠ y in 𝓝 x, (arcPulled ε R y).1 = 1 / 2 ∧ (arcPulled ε R y).2.1 = 1 / 4 := by
    filter_upwards [Iio_mem_nhds hx'] with y hy
    rw [(arcPulled_line hε hε1 hR hRε).2 y (le_of_lt hy)]
    exact ⟨rfl, rfl⟩
  have hVy : HasDerivAt (fun x => (arcPulled ε R x).2.1) V.2.1 x := hV.snd.fst
  have v2 : V.2.1 = 0 := hVy.unique
    ((hasDerivAt_const x (1 / 4 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ e => e.2))
  have hVx : HasDerivAt (fun x => (arcPulled ε R x).1) V.1 x := hV.fst
  have v1 : V.1 = 0 := hVx.unique
    ((hasDerivAt_const x (1 / 2 : ℝ)).congr_of_eventuallyEq (hev.mono fun _ e => e.1))
  have v3 : V.2.2 < 0 := by
    have hVz : HasDerivAt (fun x => (arcPulled ε R x).2.2) V.2.2 x := hV.snd.snd
    rw [← hVz.deriv]
    exact deriv_arcPulled_line_neg hε hε1 hR hRε (by rw [abs_of_neg h]; linarith)
  -- along the framing the depth moves forward
  have hq : ∀ s : ℝ, arcPlace R x + s • arcFraming R x = (π + s / x, x, 0) := fun s => by
    rw [hpl.1, hpl.2]
    simp [div_eq_mul_inv]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ),
      risingPull ε R (arcPlace R x + s • arcFraming R x) = columnUndo ε
        (-(s / x), 0, -x + shearWeight ε R (-(s / x), 0, -x)) := by
    have c1 : Tendsto (fun s : ℝ => π + s / x) (𝓝 0) (𝓝 π) :=
      ((continuous_const.add (continuous_id.div_const x)).tendsto' 0 π (by simp))
    have c2 : Tendsto (fun s : ℝ => -x + shearWeight ε R (-(s / x), 0, -x)) (𝓝 0)
        (𝓝 (-x + shearWeight ε R (0, 0, -x))) :=
      ((continuous_const.add ((contDiff_shearWeight (ε := ε) (R := R)).continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (-(s / x), (0 : ℝ), -x)))).tendsto' 0 _
          (by simp))
    filter_upwards [c1.eventually (Ioo_mem_nhds (show π - 1 / 5 < π by linarith)
        (show π < π + ε / 16 by linarith)),
      c2.eventually (Ioi_mem_nhds (show 0 < -x + shearWeight ε R (0, 0, -x) by
        linarith [shearWeight_upperPole hε hR (show R ≤ ε / 32 by linarith) (-x)
          (show |(0 : ℝ)| ≤ 1 / 4 by norm_num)]))] with s hs1 hs2
    have hlw : lowerWeight (-(s / x) / ε) = 0 :=
      lowerWeight_div_of_ge hε (by linarith [hs1.2])
    rw [hq]
    simp only [risingPull, Function.comp_apply]
    rw [polesUndo_upperPole hε hε1 ⟨hs1.1.le, hs1.2.le⟩ (by norm_num), sub_add_cancel_left]
    simp only [risingShear, bendUndo, hlw, mul_zero, zero_mul, add_zero,
      cubeDepth_of_nonneg (div_nonneg (le_of_lt hs2) hε.le)]
  have hWy : HasDerivAt (fun s : ℝ => (risingPull ε R (arcPlace R x + s • arcFraming R x)).2.1)
      W.2.1 0 := hW.snd.fst
  have w2 : W.2.1 = 0 := hWy.unique
    ((hasDerivAt_const (0 : ℝ) (columnAcross 0)).congr_of_eventuallyEq
      (hnear.mono fun s e => by simp only [e]; rfl))
  have hWx : HasDerivAt (fun s : ℝ => (risingPull ε R (arcPlace R x + s • arcFraming R x)).1)
      W.1 0 := hW.fst
  have w1 : W.1 = 5 / 12 * -(1 / x) := hWx.unique
    (((((hasDerivAt_id (0 : ℝ)).div_const x).neg.const_mul (5 / 12)).add_const (1 / 2)
      ).congr_of_eventuallyEq (hnear.mono fun s e => by simp only [e]; rfl))
  rw [hc, re_depthCoord]
  simp only [Prod.fst_neg, Prod.snd_neg, v1, v2, w2, neg_zero, zero_mul, mul_zero, sub_zero,
    zero_add]
  rw [w1]
  refine mul_pos (mul_pos (by norm_num) (neg_pos.2 (div_neg_of_pos_of_neg one_pos h))) ?_
  simpa using pow_two_pos_of_ne_zero v3.ne

/-- **The framing of the arc**: below the axis before the turn at `-3 R / 5`, off the negative half
of the axis after it; never at the origin. -/
theorem depthCoord_arcPulled (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) :
    (∀ x ∈ Ico (-(3 / 5 * R)) (ε / 32),
      (arcDepthCoord ε R x).im ≤ 0 ∧ arcDepthCoord ε R x ≠ 0) ∧
      ∀ x ≤ -(3 / 5 * R), (arcDepthCoord ε R x).im = 0 → 0 < (arcDepthCoord ε R x).re := by
  refine ⟨fun x hx => im_arcDepthCoord_nonpos hε hε1 hR hRε hx, fun x hx him => ?_⟩
  rcases le_or_gt (-(4 / 5 * R)) x with h | h
  · exact re_arcDepthCoord_pos hε hε1 hR hRε ⟨h, hx⟩ him
  · exact re_arcDepthCoord_line hε hε1 hR hRε h

end DefectTQFT.FRS.Horseshoe

end
