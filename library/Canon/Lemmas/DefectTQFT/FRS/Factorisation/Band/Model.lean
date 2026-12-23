/-
The band of a half-disc bent onto the line of depth one and the leg of its field coupon.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Polar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Profiles
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The bent band of a half-disc

In polar coordinates around the centre of a half-disc a diffeomorphism of the disc carries the
thin band `ρ = 1 - κ t` under the circle onto the band whose line of depth `1` is straight near
the ends of the diameter, and bends the line of depth coordinates over the pole towards the
bottom of the field coupon, which stands beside the diameter.  It fixes the circle near the
diameter and the line over the pole near the circle.

## Main definitions

* `DefectTQFT.FRS.IsLineRadius r`: the radius of the curve of depth `1`.
* `DefectTQFT.FRS.CapBand b r δ κ`: the diffeomorphism with its coordinates.

## Main results

* `DefectTQFT.FRS.exists_capBand`: existence.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology Real
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch)

noncomputable section

namespace DefectTQFT.FRS

open FlatDisc

/-- The curve of depth `1` in both half-discs, in polar coordinates. -/
structure IsLineRadius (r : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ r
  mem : ∀ φ, r φ ∈ Ico (2 / 5 : ℝ) 1
  neg : ∀ φ, r (-φ) = r φ
  mirror : ∀ φ, r (π - φ) = r φ
  straight : ∀ φ, 1 / 2 ≤ |Real.cos φ| → r φ * |Real.cos φ| = 2 / 5

/-- A diffeomorphism of the disc which carries a thin polar band to the bent one. -/
structure CapBand (b : Bool) (r : ℝ → ℝ) (δ κ : ℝ) where
  /-- The diffeomorphism. -/
  move : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier
  fixed : ∀ x, side b * (flatCoord x).2 ≤ -δ → move x = x
  /-- The radius of the image at a depth and an angle. -/
  radius : ℝ → ℝ → ℝ
  radius_eq : ∀ t φ, radius t φ = BandProfile.radiusAt (r φ) t
  /-- The angle of the image of a point of the band. -/
  angle : ℝ → ℝ → ℝ
  radius_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => radius p.1 p.2
  angle_smooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle p.1 p.2
  move_polar : ∀ t ∈ Icc (0 : ℝ) 5, ∀ φ ∈ Icc (-δ / 4) (π + δ / 4),
    flatCoord (move (flatPt (capPolar b (1 - κ * t) φ))) =
      capPolar b (radius t (angle t φ)) (angle t φ)
  radius_anti : ∀ φ, StrictAntiOn (radius · φ) (Icc 0 5)
  radius_pos : ∀ t φ, 0 < radius t φ
  radius_band : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, radius t φ = 1 - t * (1 - r φ)
  radius_five : ∀ φ, radius 5 φ ∈ Ioc 0 (1 / 5)
  outside : ∀ t ∈ Icc (0 : ℝ) 5, ∀ φ ∈ Icc (-(π / 2)) (-δ / 4) ∪ Icc (π + δ / 4) (3 * π / 2),
    side b * (flatCoord (move (flatPt (capPolar b (1 - κ * t) φ)))).2 ≤ -δ / 50
  angle_zero : ∀ φ, angle 0 φ = φ
  angle_deriv : ∀ t φ, 0 < deriv (angle t) φ
  angle_eq : ∀ t φ, φ ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) → angle t φ = φ
  angle_shallow : ∀ t ≤ (1 / 4 : ℝ), ∀ φ, angle t φ = φ
  leg_mem : ∀ t ∈ Icc (0 : ℝ) 1, angle t (π / 2) ∈ Ioc 0 (π / 2)
  leg_upper : b = true → (∀ t ∈ Icc (1 / 2 : ℝ) 1, angle t (π / 2) = Real.arctan (3 / 4)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Real.arctan (3 / 4) ≤ angle t (π / 2)
  leg_lower : b = false →
    (∀ t ∈ Icc (2 / 3 : ℝ) 1, Real.tan (angle t (π / 2)) = 3 / 4 - 5 / 3 * (1 - t)) ∧
    ∀ t ∈ Icc (11 / 20 : ℝ) (2 / 3), Real.tan (angle t (π / 2)) ≤ 1 / 5
  leg_early : b = false → (∀ t ∈ Icc (0 : ℝ) (1 / 3), π / 4 ≤ angle t (π / 2)) ∧
    ∀ t ∈ Icc (1 / 2 : ℝ) 1, angle t (π / 2) < π / 2

/-- The angle of the image increases with the angle. -/
theorem CapBand.angle_mono {b : Bool} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ) (t : ℝ) :
    StrictMono (B.angle t) :=
  strictMono_of_deriv_pos (B.angle_deriv t)

open BandProfile in
/-- **The bent band exists.** -/
theorem exists_capBand (b : Bool) {r : ℝ → ℝ} (hr : IsLineRadius r) {δ κ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 200)) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 50)) :
    Nonempty (CapBand b r δ κ) := by
  have hπ := Real.two_le_pi
  obtain ⟨Ψ, hΨ, hΨd, hΨi, hΨmid⟩ := exists_pull
  have hr01 : ∀ φ, r φ ∈ Ioo (4 / 25 : ℝ) 1 := fun φ =>
    ⟨(show (4 / 25 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1, (hr.mem φ).2⟩
  obtain ⟨P, Q, c, hc, hP, hQ, hQP, hPQ, hfix, hone, hband, hrest⟩ :=
    exists_planeBend hr.smooth hr01 hδ hκ hΨ hΨd hΨi (contDiff_legWeight b) (legWeight_mem b)
  obtain ⟨move, hmove, hpolar⟩ := exists_diffeomorph_capPolar b hP hQ hQP hPQ hc
    (η := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hfix hone
  have hmid : ∀ t, π / 2 + legWeight b t * (Ψ (π / 2) - π / 2) =
      π / 2 - switch (1 / 4) (1 / 2) t * (π / 2 - Real.arctan (legSlope b t)) := fun t => by
    rw [hΨmid, pull_legWeight]
  have hhalf : ∀ t : ℝ, 1 / 2 ≤ t → switch (1 / 4) (1 / 2) t = 1 := fun t ht =>
    switch_of_ge (by norm_num) ht
  refine ⟨{
    move := move
    fixed := fun x hx => hmove x (hx.trans (by linarith [hδ.1]))
    radius := fun t φ => radiusAt (r φ) t
    radius_eq := fun _ _ => rfl
    angle := fun t φ => φ + legWeight b t * (Ψ φ - φ)
    radius_smooth := contDiff_radiusAt (hr.smooth.comp contDiff_snd)
      (fun p => (sub_pos.2 (hr01 p.2).1).ne') contDiff_fst
    angle_smooth := contDiff_snd.add (((contDiff_legWeight b).comp contDiff_fst).mul
      ((hΨ.comp contDiff_snd).sub contDiff_snd))
    move_polar := fun t ht φ hφ => ?_
    radius_anti := fun φ => (strictAnti_radiusAt (hr01 φ)).strictAntiOn _
    radius_pos := fun t φ => radiusAt_pos (hr01 φ) t
    radius_band := fun t ht φ => radiusAt_of_le (hr01 φ) ht.2
    radius_five := fun φ => ⟨radiusAt_pos (hr01 φ) 5, radiusAt_five (hr01 φ)⟩
    outside := fun t ht φ hφ => ?_
    angle_zero := fun φ => ?_
    angle_deriv := fun t φ => ?_
    angle_eq := fun t φ hφ => by simp only [hΨi φ hφ, sub_self, mul_zero, add_zero]
    angle_shallow := fun t ht φ => ?_
    leg_mem := fun t _ => ?_
    leg_upper := fun hb => ⟨fun t ht => ?_, fun t _ => ?_⟩
    leg_lower := fun hb => ⟨fun t ht => ?_, fun t ht => ?_⟩
    leg_early := fun _ => ⟨fun t ht => ?_, fun t ht => ?_⟩ }⟩
  · have hρ : (9 / 10 : ℝ) ≤ 1 - κ * t := by nlinarith [ht.1, ht.2, hκ.1, hκ.2]
    rw [hpolar (1 - κ * t) ⟨by linarith, by nlinarith [ht.1, hκ.1]⟩ φ
      ⟨by linarith [hφ.1, hδ.2], by linarith [hφ.2, hδ.2]⟩, hband t ht φ hφ]
  · have hρ : (1 / 2 : ℝ) ≤ 1 - κ * t := by nlinarith [ht.1, ht.2, hκ.1, hκ.2]
    have hφ' : φ ∈ Ioc (-(π / 2)) (3 * π / 2) ∨ φ = -(π / 2) := by
      rcases hφ with h | h
      · rcases h.1.eq_or_lt with h1 | h1
        · exact Or.inr h1.symm
        · exact Or.inl ⟨h1, by linarith [h.2, hδ.1]⟩
      · exact Or.inl ⟨by linarith [h.1, hδ.1], h.2⟩
    -- the opposite half line is reached from both ends
    wlog hmem : φ ∈ Ioc (-(π / 2)) (3 * π / 2) generalizing φ
    · obtain rfl : φ = -(π / 2) := hφ'.resolve_left hmem
      have he : capPolar b (1 - κ * t) (-(π / 2)) = capPolar b (1 - κ * t) (3 * π / 2) := by
        rw [capPolar, capPolar, show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [he]
      exact this _ (Or.inr ⟨by linarith [hδ.2], le_rfl⟩) (Or.inl ⟨by linarith, le_rfl⟩)
        ⟨by linarith, le_rfl⟩
    rw [hpolar (1 - κ * t) ⟨by linarith, by nlinarith [ht.1, hκ.1]⟩ φ hmem, side_mul_capPolar_snd]
    obtain ⟨hR, hang⟩ := hrest (1 - κ * t) φ hρ fun h => by
      rcases hφ with h' | h'
      · linarith [h.1, h'.2, hδ.1]
      · linarith [h.2, h'.1, hδ.1]
    have hs : Real.sin φ ≤ -(δ / 8) := by
      rcases hφ with h | h
      · have h2 := Real.mul_le_sin (x := -φ) (by linarith [h.2, hδ.1]) (by linarith [h.1])
        rw [Real.sin_neg] at h2
        have h3 : δ / 8 ≤ 2 / π * -φ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
          nlinarith [h.2, Real.pi_le_four, hδ.1]
        linarith
      · have h2 := Real.mul_le_sin (x := φ - π) (by linarith [h.1, hδ.1]) (by linarith [h.2])
        rw [Real.sin_sub_pi] at h2
        have h3 : δ / 8 ≤ 2 / π * (φ - π) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
          nlinarith [h.1, Real.pi_le_four, hδ.1]
        linarith
    rw [hang]
    have h4 : 0 ≤ δ / 8 := by linarith [hδ.1]
    nlinarith [mul_le_mul_of_nonneg_left hs (le_trans (by norm_num) hR),
      mul_le_mul_of_nonneg_right hR h4]
  · simp only [legWeight, switch_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num), zero_mul, add_zero]
  · have h : HasDerivAt (fun u => u + legWeight b t * (Ψ u - u))
        (1 + legWeight b t * (deriv Ψ φ - 1)) φ :=
      (hasDerivAt_id φ).add (((hΨ.differentiable (by simp) φ).hasDerivAt.sub
        (hasDerivAt_id φ)).const_mul _)
    rw [h.deriv]
    obtain ⟨h0, h1⟩ := legWeight_mem b t
    rcases le_or_gt (legWeight b t) (1 / 2) with hh | hh
    · nlinarith [hΨd φ]
    · nlinarith [hΨd φ]
  · simp only [legWeight, switch_of_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num) ht, zero_mul,
      add_zero]
  · show π / 2 + legWeight b t * (Ψ (π / 2) - π / 2) ∈ Ioc 0 (π / 2)
    rw [hmid]
    have h0 := switch_nonneg (1 / 4) (1 / 2) t
    have h1 := switch_le_one (1 / 4) (1 / 2) t
    have h2 := Real.arctan_lt_pi_div_two (legSlope b t)
    have h3 := one_tenth_le_arctan (le_legSlope b t)
    constructor <;> nlinarith
  · show π / 2 + legWeight b t * (Ψ (π / 2) - π / 2) = _
    rw [hmid, hhalf t ht.1, one_mul, sub_sub_cancel]
    simp [legSlope, hb]
  · show _ ≤ π / 2 + legWeight b t * (Ψ (π / 2) - π / 2)
    rw [hmid]
    have h1 := switch_le_one (1 / 4) (1 / 2) t
    have h2 := Real.arctan_lt_pi_div_two (3 / 4)
    have hs : legSlope b t = 3 / 4 := by simp [legSlope, hb]
    rw [hs]
    nlinarith
  · show Real.tan (π / 2 + legWeight b t * (Ψ (π / 2) - π / 2)) = _
    rw [hmid, hhalf t (by linarith [ht.1]), one_mul, sub_sub_cancel, Real.tan_arctan, legSlope,
      hb, if_neg Bool.false_ne_true, switch_of_ge (by norm_num) ht.1]
    ring
  · show Real.tan (π / 2 + legWeight b t * (Ψ (π / 2) - π / 2)) ≤ _
    rw [hmid, hhalf t (by linarith [ht.1]), one_mul, sub_sub_cancel, Real.tan_arctan, legSlope,
      hb, if_neg Bool.false_ne_true]
    have h0 := switch_nonneg (13 / 20) (2 / 3) t
    have h1 := switch_le_one (13 / 20) (2 / 3) t
    nlinarith [ht.2]
  · show _ ≤ π / 2 + legWeight b t * (Ψ (π / 2) - π / 2)
    rw [hmid]
    have h0 := switch_nonneg (1 / 4) (1 / 2) t
    have h1 : switch (1 / 4) (1 / 2) t ≤ 1 / 2 :=
      (MonotoneInterpolation.monotone_switch (by norm_num)
        (show t ≤ 3 / 8 by linarith [ht.2])).trans_eq (by
          rw [switch, show ((3 / 8 : ℝ) - 1 / 4) / (1 / 2 - 1 / 4) = 1 / 2 by norm_num,
            Skein.smoothTransition_half])
    have h2 := one_tenth_le_arctan (le_legSlope b t)
    have h3 := Real.arctan_lt_pi_div_two (legSlope b t)
    nlinarith
  · show π / 2 + legWeight b t * (Ψ (π / 2) - π / 2) < _
    rw [hmid, hhalf t ht.1, one_mul, sub_sub_cancel]
    exact Real.arctan_lt_pi_div_two _

end DefectTQFT.FRS

end
