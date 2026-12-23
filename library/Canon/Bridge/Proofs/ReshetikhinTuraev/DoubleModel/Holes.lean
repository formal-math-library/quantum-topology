/-
The squeezing of the holes of the planar handlebody.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Radial

/-!
# Squeezing the holes of a disc

The disc of radius `3 g + 2` has `g` holes of radius one about the centres `3 (i + 1)`.  Squeezing
carries the plane without the closed holes onto the plane without the centres, and is the identity
away from the holes.

## Main definitions

* `Canon.DoubleModel.squeezeHoles`, `Canon.DoubleModel.unsqueezeHoles`.

## Main results

* `Canon.DoubleModel.unsqueezeHoles_squeezeHoles`, `Canon.DoubleModel.squeezeHoles_unsqueezeHoles`;
* `Canon.DoubleModel.planeProfile_of_outer`, `Canon.DoubleModel.planeProfile_of_hole`.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology

namespace Canon.DoubleModel

open HandlebodyProfile (factor profile edge)

variable {g : ℕ}

/-- The centre of a hole. -/
def holeCentre (g : ℕ) (i : Fin g) : ℝ := 3 * ((i : ℕ) + 1)

/-- The radius of the disc. -/
def discRadius (g : ℕ) : ℝ := 3 * g + 2

/-- The factor of a hole at a point of the plane. -/
def holeGap (g : ℕ) (i : Fin g) (z : ℂ) : ℝ := normSq (z - holeCentre g i) - 1

/-- The profile as a function on the plane. -/
def planeProfile (g : ℕ) (z : ℂ) : ℝ := profile g !₂[z.re, z.im, 0]

/-- The radius of the disc with holes is at least two. -/
theorem two_le_discRadius (g : ℕ) : 2 ≤ discRadius g := by
  have := Nat.cast_nonneg (α := ℝ) g
  simp [discRadius]

/-- On the plane the outer factor is the squared disc radius less the squared modulus. -/
theorem factor_none (z : ℂ) :
    factor g none !₂[z.re, z.im, 0] = discRadius g ^ 2 - normSq z := by
  simp [factor, discRadius, normSq_apply, sq]

/-- On the plane the factor of the hole `i` is its gap. -/
theorem factor_some (i : Fin g) (z : ℂ) :
    factor g (some i) !₂[z.re, z.im, 0] = holeGap g i z := by
  simp [factor, holeGap, holeCentre, normSq_apply, sq]

/-- The profile at a point is the planar profile at its first two coordinates. -/
theorem profile_eq_planeProfile (q : EuclideanSpace ℝ (Fin 3)) :
    profile g q = planeProfile g ⟨q 0, q 1⟩ :=
  HandlebodyProfile.profile_congr (by simp) (by simp)

/-- Near the rim of the disc the planar profile depends only on the distance to the origin. -/
theorem planeProfile_of_outer {z : ℂ} (h : discRadius g ^ 2 - 1 / 2 < normSq z) :
    planeProfile g z = edgeFun (discRadius g ^ 2 - normSq z) := by
  rw [planeProfile, HandlebodyProfile.profile_eq_of_factor_lt (k := none)
    (by rw [factor_none]; linarith), factor_none]
  rfl

/-- Near the rim of a hole the planar profile depends only on the gap of that hole. -/
theorem planeProfile_of_hole {z : ℂ} {i : Fin g} (h : holeGap g i z < 1 / 2) :
    planeProfile g z = edgeFun (holeGap g i z) := by
  rw [planeProfile, HandlebodyProfile.profile_eq_of_factor_lt (k := some i)
    (by rw [factor_some]; exact h), factor_some]
  rfl

/-- The planar profile is positive exactly inside the disc and outside all the closed holes. -/
theorem planeProfile_pos_iff {z : ℂ} :
    0 < planeProfile g z ↔ normSq z < discRadius g ^ 2 ∧ ∀ i, 0 < holeGap g i z := by
  rw [planeProfile, HandlebodyProfile.profile_pos_iff, Option.forall, factor_none]
  simp only [factor_some, sub_pos]

/-- Where the planar profile is nonnegative one is in the closed disc and outside every open hole.
-/
theorem le_of_planeProfile_nonneg {z : ℂ} (h : 0 ≤ planeProfile g z) :
    normSq z ≤ discRadius g ^ 2 ∧ ∀ i, 0 ≤ holeGap g i z := by
  refine ⟨?_, fun i => ?_⟩
  · have := HandlebodyProfile.factor_nonneg h none
    rw [factor_none] at this
    linarith
  · have := HandlebodyProfile.factor_nonneg h (some i)
    rwa [factor_some] at this

/-- Two holes are apart. -/
theorem holeGap_half_le {z : ℂ} {i j : Fin g} (h : holeGap g i z < 1 / 2) (hij : i ≠ j) :
    1 / 2 ≤ holeGap g j z := by
  have := HandlebodyProfile.half_le_factor (k := some i) (l := some j)
    (q := !₂[z.re, z.im, 0]) (by rw [factor_some]; exact h) (by simpa using hij)
  rwa [factor_some] at this

/-- A hole is away from the outer circle. -/
theorem normSq_le_of_holeGap {z : ℂ} {i : Fin g} (h : holeGap g i z < 1 / 2) :
    normSq z ≤ discRadius g ^ 2 - 1 / 2 := by
  have := HandlebodyProfile.half_le_factor (k := some i) (l := none)
    (q := !₂[z.re, z.im, 0]) (by rw [factor_some]; exact h) (by simp)
  rw [factor_none] at this
  linarith

/-- The outer circle is away from the holes. -/
theorem holeGap_half_le_of_outer {z : ℂ} (h : discRadius g ^ 2 - 1 / 2 < normSq z) (i : Fin g) :
    1 / 2 ≤ holeGap g i z := by
  by_contra hc
  linarith [normSq_le_of_holeGap (not_le.1 hc)]

/-- The distance to the centre of a hole is the square root of one plus the gap. -/
theorem sqrt_one_add_holeGap (i : Fin g) (z : ℂ) :
    √(1 + holeGap g i z) = ‖z - holeCentre g i‖ := by
  rw [holeGap, add_sub_cancel, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The gap of a hole is smooth. -/
theorem contDiff_holeGap (i : Fin g) : ContDiff ℝ ∞ (holeGap g i) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => ‖z - holeCentre g i‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have e : holeGap g i = fun z : ℂ => ‖z - holeCentre g i‖ ^ 2 - 1 := by
    funext z; rw [holeGap, normSq_eq_norm_sq]
  rw [e]
  exact h.sub contDiff_const

/-- Squeezing of the holes. -/
def squeezeHoles (g : ℕ) (z : ℂ) : ℂ :=
  z + ∑ i, (holeRadius (holeGap g i z) / √(1 + holeGap g i z) - 1) • (z - holeCentre g i)

/-- The inverse of squeezing. -/
def unsqueezeHoles (g : ℕ) (z : ℂ) : ℂ :=
  z + ∑ i, (√(1 + holeFactor ‖z - holeCentre g i‖) / ‖z - holeCentre g i‖ - 1) •
    (z - holeCentre g i)

/-- Squeezing is trivial where the gap is at least `3/8`. -/
theorem ratio_eq_one {f : ℝ} (h : 3 / 8 ≤ f) : holeRadius f / √(1 + f) = 1 := by
  rw [holeRadius_of_ge h, div_self (Real.sqrt_ne_zero'.2 (by linarith))]

/-- The inverse of squeezing is trivial where the squared distance to the centre is at least
`11/8`. -/
theorem inverseRatio_eq_one {r : ℝ} (hr : 0 ≤ r) (h : 11 / 8 ≤ r ^ 2) :
    √(1 + holeFactor r) / r = 1 := by
  have e : holeFactor r = r ^ 2 - 1 := by
    have e1 : holeRadius (r ^ 2 - 1) = r := by
      rw [holeRadius_of_ge (by linarith), add_sub_cancel, Real.sqrt_sq hr]
    conv_lhs => rw [← e1]
    exact holeFactor_holeRadius (by linarith)
  rw [e, add_sub_cancel, Real.sqrt_sq hr, div_self (fun h0 => by subst h0; norm_num at h)]

/-- Squeezing fixes the points far from all the holes. -/
theorem squeezeHoles_of_far {z : ℂ} (h : ∀ i, 3 / 8 ≤ holeGap g i z) : squeezeHoles g z = z := by
  simp [squeezeHoles, ratio_eq_one (h _)]

/-- Near the hole `i` squeezing is radial about its centre, with the new distance given by the gap.
-/
theorem squeezeHoles_of_near {z : ℂ} {i : Fin g} (h : holeGap g i z < 1 / 2) :
    squeezeHoles g z = holeCentre g i +
      (holeRadius (holeGap g i z) / √(1 + holeGap g i z)) • (z - holeCentre g i) := by
  rw [squeezeHoles, Finset.sum_eq_single i (fun j _ hj => by
    rw [ratio_eq_one (by linarith [holeGap_half_le h (Ne.symm hj)]), sub_self, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), sub_smul, one_smul]
  ring

/-- Unsqueezing fixes the points far from all the holes. -/
theorem unsqueezeHoles_of_far {z : ℂ} (h : ∀ i, 3 / 8 ≤ holeGap g i z) :
    unsqueezeHoles g z = z := by
  have : ∀ i, √(1 + holeFactor ‖z - holeCentre g i‖) / ‖z - holeCentre g i‖ = 1 := fun i =>
    inverseRatio_eq_one (norm_nonneg _) (by
      have := h i
      rw [holeGap, normSq_eq_norm_sq] at this
      linarith)
  simp [unsqueezeHoles, this]

/-- Near the hole `i` unsqueezing is radial about its centre. -/
theorem unsqueezeHoles_of_near {z : ℂ} {i : Fin g} (h : holeGap g i z < 1 / 2) :
    unsqueezeHoles g z = holeCentre g i +
      (√(1 + holeFactor ‖z - holeCentre g i‖) / ‖z - holeCentre g i‖) • (z - holeCentre g i) := by
  rw [unsqueezeHoles, Finset.sum_eq_single i (fun j _ hj => by
    rw [inverseRatio_eq_one (norm_nonneg _) (by
      have := holeGap_half_le h (Ne.symm hj)
      rw [holeGap, normSq_eq_norm_sq] at this
      linarith), sub_self, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), sub_smul, one_smul]
  ring

/-- The squeezed distance from the centre of a hole. -/
theorem norm_squeezeHoles_sub {z : ℂ} {i : Fin g} (h0 : 0 ≤ holeGap g i z)
    (h : holeGap g i z < 1 / 2) :
    ‖squeezeHoles g z - holeCentre g i‖ = holeRadius (holeGap g i z) := by
  have hs : 0 < √(1 + holeGap g i z) := Real.sqrt_pos.2 (by linarith)
  have hρ : 0 ≤ holeRadius (holeGap g i z) := by
    rcases h0.lt_or_eq with h' | h'
    · exact (holeRadius_pos h').le
    · rw [← h', holeRadius_zero]
  rw [squeezeHoles_of_near h, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hρ hs.le), ← sqrt_one_add_holeGap i z,
    div_mul_cancel₀ _ hs.ne']

/-- For a gap below `1/2` the squeezed squared distance is below `3/2`. -/
theorem holeRadius_lt_of_lt {f : ℝ} (h0 : 0 ≤ f) (h : f < 1 / 2) :
    holeRadius f ^ 2 < 3 / 2 := by
  have h1 : holeRadius f < holeRadius (1 / 2) :=
    strictMonoOn_holeRadius h0 (mem_Ici.2 (by norm_num)) h
  rw [holeRadius_of_ge (show (3 : ℝ) / 8 ≤ 1 / 2 by norm_num)] at h1
  have h2 : 0 ≤ holeRadius f := by
    rcases h0.lt_or_eq with h' | h'
    · exact (holeRadius_pos h').le
    · rw [← h', holeRadius_zero]
  calc holeRadius f ^ 2 < √(1 + 1 / 2) ^ 2 := by nlinarith
    _ = 3 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- A point near a hole stays near it. -/
theorem holeGap_squeezeHoles_lt {z : ℂ} {i : Fin g} (h0 : 0 ≤ holeGap g i z)
    (h : holeGap g i z < 1 / 2) : holeGap g i (squeezeHoles g z) < 1 / 2 := by
  rw [holeGap, normSq_eq_norm_sq, norm_squeezeHoles_sub h0 h]
  linarith [holeRadius_lt_of_lt h0 h]

/-- Squeezing sends no point outside the closed holes to a centre. -/
theorem squeezeHoles_ne_centre {z : ℂ} (h : ∀ i, 0 < holeGap g i z) (i : Fin g) :
    squeezeHoles g z ≠ holeCentre g i := by
  by_cases hj : ∃ j, holeGap g j z < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    have hn := norm_squeezeHoles_sub (h j).le hj
    intro e
    rcases eq_or_ne i j with rfl | hij
    · rw [e, sub_self, norm_zero] at hn
      exact (holeRadius_pos (h i)).ne hn
    · have h1 := holeGap_half_le (holeGap_squeezeHoles_lt (h j).le hj) (Ne.symm hij)
      rw [e] at h1
      simp [holeGap] at h1
      norm_num at h1
  · push Not at hj
    rw [squeezeHoles_of_far fun j => by linarith [hj j]]
    intro e
    have := h i
    rw [e] at this
    simp [holeGap] at this
    norm_num at this

/-- Unsqueezing undoes squeezing outside the closed holes. -/
theorem unsqueezeHoles_squeezeHoles {z : ℂ} (h : ∀ i, 0 < holeGap g i z) :
    unsqueezeHoles g (squeezeHoles g z) = z := by
  by_cases hj : ∃ j, holeGap g j z < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    have hn := norm_squeezeHoles_sub (h j).le hj
    rw [unsqueezeHoles_of_near (holeGap_squeezeHoles_lt (h j).le hj), hn,
      holeFactor_holeRadius (h j), squeezeHoles_of_near hj, add_sub_cancel_left, smul_smul]
    have h1 : √(1 + holeGap g j z) / holeRadius (holeGap g j z) *
        (holeRadius (holeGap g j z) / √(1 + holeGap g j z)) = 1 := by
      rw [div_mul_div_cancel₀ (holeRadius_pos (h j)).ne',
        div_self (Real.sqrt_ne_zero'.2 (by linarith [h j]))]
    rw [h1, one_smul, add_sub_cancel]
  · push Not at hj
    rw [squeezeHoles_of_far fun j => by linarith [hj j],
      unsqueezeHoles_of_far fun j => by linarith [hj j]]

/-- A point near a centre is unsqueezed near the hole. -/
theorem holeGap_unsqueezeHoles {z : ℂ} {i : Fin g} (h : holeGap g i z < 1 / 2)
    (hz : z ≠ holeCentre g i) :
    holeGap g i (unsqueezeHoles g z) = holeFactor ‖z - holeCentre g i‖ ∧
      holeFactor ‖z - holeCentre g i‖ < 1 / 2 := by
  have hr : 0 < ‖z - holeCentre g i‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  obtain ⟨hf, e⟩ := holeFactor_spec hr
  refine ⟨?_, ?_⟩
  · rw [holeGap, normSq_eq_norm_sq, unsqueezeHoles_of_near h, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le), div_mul_cancel₀ _ hr.ne',
      Real.sq_sqrt (by linarith), add_sub_cancel_left]
  · by_contra hge
    have h1 : √(1 + 1 / 2) ≤ ‖z - holeCentre g i‖ := by
      have h2 := strictMonoOn_holeRadius.monotoneOn (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (mem_Ici.2 hf.le) (not_lt.1 hge)
      rwa [holeRadius_of_ge (by norm_num : (3 : ℝ) / 8 ≤ 1 / 2), e] at h2
    rw [holeGap, normSq_eq_norm_sq] at h
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 1 / 2 by norm_num),
      Real.sqrt_nonneg (1 + 1 / 2 : ℝ)]

/-- Unsqueezing sends the plane without the centres outside the closed holes. -/
theorem holeGap_unsqueezeHoles_pos {z : ℂ} (hz : ∀ i, z ≠ holeCentre g i) (i : Fin g) :
    0 < holeGap g i (unsqueezeHoles g z) := by
  by_cases hj : ∃ j, holeGap g j z < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨e, hlt⟩ := holeGap_unsqueezeHoles hj (hz j)
    rcases eq_or_ne j i with rfl | hji
    · rw [e]
      exact (holeFactor_spec (norm_pos_iff.2 (sub_ne_zero.2 (hz j)))).1
    · linarith [holeGap_half_le (e.trans_lt hlt) hji]
  · push Not at hj
    rw [unsqueezeHoles_of_far fun j => by linarith [hj j]]
    linarith [hj i]

/-- Squeezing undoes unsqueezing away from the centres. -/
theorem squeezeHoles_unsqueezeHoles {z : ℂ} (hz : ∀ i, z ≠ holeCentre g i) :
    squeezeHoles g (unsqueezeHoles g z) = z := by
  by_cases hj : ∃ j, holeGap g j z < 1 / 2
  · obtain ⟨j, hj⟩ := hj
    obtain ⟨e, hlt⟩ := holeGap_unsqueezeHoles hj (hz j)
    have hr : 0 < ‖z - holeCentre g j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz j))
    obtain ⟨hf, hfe⟩ := holeFactor_spec hr
    rw [squeezeHoles_of_near (e.trans_lt hlt), e, hfe, unsqueezeHoles_of_near hj,
      add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith)),
      div_self hr.ne', one_smul, add_sub_cancel]
  · push Not at hj
    rw [unsqueezeHoles_of_far fun j => by linarith [hj j],
      squeezeHoles_of_far fun j => by linarith [hj j]]

/-- Squeezing is smooth outside the closed holes. -/
theorem contDiffAt_squeezeHoles {z : ℂ} (h : ∀ i, 0 < holeGap g i z) :
    ContDiffAt ℝ ∞ (squeezeHoles g) z := by
  refine contDiffAt_id.add (ContDiffAt.sum fun i _ => ?_)
  have hr : ContDiffAt ℝ ∞
      (fun z => holeRadius (holeGap g i z) / √(1 + holeGap g i z) - 1) z :=
    (((contDiffAt_holeRadius (h i)).comp z (contDiff_holeGap i).contDiffAt).div
      ((contDiffAt_const.add (contDiff_holeGap i).contDiffAt).sqrt
        (show (1 + holeGap g i z : ℝ) ≠ 0 by linarith [h i]))
      (Real.sqrt_ne_zero'.2 (by linarith [h i]))).sub contDiffAt_const
  exact hr.smul (contDiffAt_id.sub contDiffAt_const)

/-- Unsqueezing is smooth away from the centres. -/
theorem contDiffAt_unsqueezeHoles {z : ℂ} (hz : ∀ i, z ≠ holeCentre g i) :
    ContDiffAt ℝ ∞ (unsqueezeHoles g) z := by
  refine contDiffAt_id.add (ContDiffAt.sum fun i _ => ?_)
  have hr0 : 0 < ‖z - holeCentre g i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz i))
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z - holeCentre g i‖) z :=
    (contDiffAt_norm ℝ (sub_ne_zero.2 (hz i))).comp z (contDiffAt_id.sub contDiffAt_const)
  have hr : ContDiffAt ℝ ∞ (fun z : ℂ =>
      √(1 + holeFactor ‖z - holeCentre g i‖) / ‖z - holeCentre g i‖ - 1) z :=
    (((contDiffAt_const.add ((contDiffAt_holeFactor hr0).comp z hn)).sqrt
      (show (1 + holeFactor ‖z - holeCentre g i‖ : ℝ) ≠ 0 by
        linarith [(holeFactor_spec hr0).1])).div hn hr0.ne').sub contDiffAt_const
  exact hr.smul (contDiffAt_id.sub contDiffAt_const)

end Canon.DoubleModel

end
