/-
The knot around the box as a function of the parameter of the serpentine.
-/
import Canon.Lemmas.Braid.SerpentineOdd
import Canon.Lemmas.Braid.ShortCircuitClosure.Layered

/-!
# The model knot of a short-circuit closure

The planar serpentine `Braid.OddSerpentine.planar k hk` runs through the `2 * k + 1` vertical
segments of the box of the braids on `2 * k + 1` strands.  Putting a braid `Γ` in the place of
these segments (`Braid.BoxFamily.curve`) gives the knot that is the short-circuit closure of `Γ`.
This file describes this knot as a function of the parameter `u` of the serpentine, which has
the period `2 * k + 2`: the stage `r` is the stretch from `r + 1 / 4` to `r + 5 / 4`.

## Main definitions

* `Braid.ShortCircuitClosure.model hk Γ u`: the point of the knot at the parameter `u`.
* `Braid.ShortCircuitClosure.bulge k u`: the function `T (1 - T)` of the share `T` of the way
  back under the box that is done, and zero elsewhere.
* `Braid.ShortCircuitClosure.IsBoxContent v σ Γ`: the braid `Γ` on `2 * k + 1` strands carries
  the strands of the pure word `v` on its even strands, at the time `σ`, behind straight odd
  strands.
* `Braid.ShortCircuitClosure.radius hk Γ u`, `Braid.ShortCircuitClosure.roundCurve hk Γ u`,
  `Braid.ShortCircuitClosure.midCurve hk Γ u`: the model wound round the first axis, and the
  curve halfway between the round curve and the model.
* `Braid.ShortCircuitClosure.loopRadius hk Γ`, `Braid.ShortCircuitClosure.loopHeight hk Γ`: the
  loop of configurations of the round curve.

## Main results

* `Braid.ShortCircuitClosure.model_of_X_eq`: over the point `r` the knot is on the strand `r`
  of `Γ`, at the depth `1 - Z`.
* `Braid.ShortCircuitClosure.model_of_notMem`: where the serpentine is outside the box the knot
  follows it.
* `Braid.ShortCircuitClosure.contDiff_model`, `Braid.ShortCircuitClosure.model_add`: the model is
  smooth and periodic.
-/

open scoped ContDiff Manifold

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-- The point at the parameter `u` of the knot that follows the planar serpentine outside the box
and runs through the strands of the braid `Γ` inside it. -/
def model (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  BoxFamily.curve (planar k hk) ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0
    (π * u / (k + 1))

theorem planar_mul_div (hk : 1 ≤ k) (u : ℝ) : planar k hk 0 (π * u / (k + 1)) = pt k u := by
  rw [planar_apply, curve_mul_div]

variable (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ)

/-- The model at the knot parameter `t`. -/
theorem curve_eq_model (t : ℝ) :
    BoxFamily.curve (planar k hk) ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 t =
      model hk Γ ((k + 1) * t / π) := by
  have hπ := pi_pos
  have hk' : (0 : ℝ) < k + 1 := by positivity
  rw [model]
  congr 1
  field_simp

/-- The model has the height of the serpentine. -/
theorem model_apply_two (u : ℝ) : model hk Γ u 2 = Z k u := by
  rw [model, BoxFamily.curve_apply_two, planar_mul_div]
  rfl

/-- Over the point `r` the model is on the strand `r` of the braid, at the depth `1 - Z`. -/
theorem model_of_X_eq {u : ℝ} {r : Fin (2 * k + 1)} (h : X k u = r.val) :
    model hk Γ u = !₂[(Γ r (1 - Z k u)).re, (Γ r (1 - Z k u)).im, Z k u] := by
  have hp : planar k hk 0 (π * u / (k + 1)) =
      Traversal.point ([] : List (Fin (2 * k + 1 - 1) × Bool)) r
        (1 - planar k hk 0 (π * u / (k + 1)) 2) := by
    rw [planar_mul_div]
    ext i
    fin_cases i <;> simp [pt, Traversal.point, h]
  rw [model, BoxFamily.curve_of_eq_point _ _ hp, planar_mul_div]
  rfl

variable {Γ}

/-- Where the serpentine is outside the box the model follows it. -/
theorem model_of_notMem
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {u : ℝ} (h : pt k u ∉ braidBox (2 * k + 1)) : model hk Γ u = pt k u := by
  rw [model, BoxFamily.curve_of_notMem hΓ 0 (by rwa [planar_mul_div]), planar_mul_div]

/-- The model is a smooth function of the parameter. -/
theorem contDiff_model
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) : ContDiff ℝ ∞ (model hk Γ) :=
  (BoxFamily.contDiff_curve_apply (planar_carrier_inter_braidBox hk) hΓ 0).comp
    ((contDiff_const.mul contDiff_id).div_const _)

variable (Γ)

/-- The model has the period `2 * k + 2`. -/
theorem model_add (u : ℝ) : model hk Γ (u + (2 * k + 2)) = model hk Γ u := by
  have hπ := pi_pos
  have hk' : (0 : ℝ) < k + 1 := by positivity
  have e : π * (u + (2 * k + 2)) / (k + 1) = π * u / (k + 1) + 2 * π := by
    field_simp
  rw [model, model, e, BoxFamily.periodic_curve]

theorem model_add_int_mul (u : ℝ) (m : ℤ) : model hk Γ (u + m * (2 * k + 2)) = model hk Γ u :=
  (show Function.Periodic (model hk Γ) (2 * k + 2) from model_add hk Γ).int_mul m u

/-! ### The model, stage by stage -/

/-- In the first part of a stage the model is on the strand of the braid, at the depth
`1 - Z`. -/
theorem model_flat {r : ℕ} (hr : r ≤ 2 * k) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3 / 4) :
    model hk Γ (r + v) = !₂[(Γ ⟨r, by omega⟩ (1 - Z k (r + v))).re,
      (Γ ⟨r, by omega⟩ (1 - Z k (r + v))).im, Z k (r + v)] :=
  model_of_X_eq hk Γ (r := ⟨r, by omega⟩) (X_flat hr h1 h2)

variable {Γ}

/-- Before the time `1 / 3` and after the time `2 / 3` of a stage, and during the whole stage of
the way up along the line over `-1`, the model follows the serpentine. -/
theorem model_stage_eq_pt
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {r : ℕ} (hr : r < 2 * k + 2) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v < 5 / 4)
    (hv : v < 1 / 3 ∨ 2 / 3 < v ∨ r = 2 * k + 1) : model hk Γ (r + v) = pt k (r + v) :=
  model_of_notMem hk hΓ (pt_stage_notMem hk hr h1 h2 hv)

/-! ### The bulge of the way back -/

variable (k)

/-- The product of the staircases that rise and fall during the way back under the box: it is
`T (1 - T)` there, where `T` is the share of the way that is done, and zero elsewhere. -/
def bulge (u : ℝ) : ℝ :=
  Real.stair (up k) (2 * u - 1 / 2) * Real.stair (down k) (2 * u - 1 / 2)

theorem contDiff_bulge : ContDiff ℝ ∞ (bulge k) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => 2 * u - 1 / 2 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact ((Real.contDiff_stair _).comp h).mul ((Real.contDiff_stair _).comp h)

/-- The height of the serpentine is the cosine lowered by the bulge. -/
theorem Z_eq (u : ℝ) : Z k u = 1 / 2 + cos (π * u) - (2 * k + 1) ^ 2 * bulge k u :=
  rfl

theorem bulge_add (u : ℝ) : bulge k (u + (2 * k + 2)) = bulge k u := by
  have h1 := Real.stair_add (up k) (p := 2 * k + 2) (up_add k) (2 * u - 1 / 2)
  have h2 := Real.stair_add (down k) (p := 2 * k + 2) (down_add k) (2 * u - 1 / 2)
  have e : 2 * (u + (2 * (k : ℝ) + 2)) - 1 / 2 = 2 * u - 1 / 2 + 2 * ((2 * k + 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [bulge, bulge, e, h1, h2]

theorem bulge_add_int_mul (u : ℝ) (m : ℤ) : bulge k (u + m * (2 * k + 2)) = bulge k u :=
  (show Function.Periodic (bulge k) (2 * k + 2) from bulge_add k).int_mul m u

variable {k}

/-- During the stage of the way back the bulge is `T (1 - T)`. -/
theorem bulge_stage_last {r : ℕ} (hr : r = 2 * k) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    bulge k (r + v) = T v * (1 - T v) := by
  subst hr
  have h := stair_stage (up k) ((2 * k : ℕ) : ℤ) h1 h2
  have h' := stair_stage (down k) ((2 * k : ℕ) : ℤ) h1 h2
  rw [Int.cast_natCast] at h h'
  have e : (((2 * k : ℕ) : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [bulge, h, h', e, up_natCast k le_rfl, up_back, down_last,
    down_natCast k (r := 2 * k + 1) (by omega) (by omega), T]
  ring

/-- During the other stages the bulge vanishes. -/
theorem bulge_stage (hk : 1 ≤ k) {r : ℕ} (hr : r < 2 * k + 2) (hne : r ≠ 2 * k) {v : ℝ}
    (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) : bulge k (r + v) = 0 := by
  have h := stair_stage (up k) (r : ℤ) h1 h2
  have h' := stair_stage (down k) (r : ℤ) h1 h2
  rw [Int.cast_natCast] at h h'
  rcases Nat.lt_or_ge r (2 * k) with hlt | hge
  · rw [bulge, h, up_natCast k (by omega),
      show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, up_natCast k (by omega)]
    ring
  · have e : r = 2 * k + 1 := by omega
    subst e
    have e2 : (((2 * k + 1 : ℕ) : ℤ) + 1) = ((0 : ℕ) : ℤ) + (2 * k + 2 : ℤ) := by
      push_cast
      ring
    rw [bulge, h', e2, down_add, down_natCast k (r := 2 * k + 1) (by omega) (by omega),
      down_natCast k (r := 0) (by omega) (by omega)]
    ring

/-- The bulge is not negative. -/
theorem bulge_nonneg (hk : 1 ≤ k) (u : ℝ) : 0 ≤ bulge k u := by
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage k u
  rw [bulge_add_int_mul]
  by_cases h : r = 2 * k
  · rw [bulge_stage_last h hv (by linarith)]
    exact mul_nonneg (T_nonneg v) (by linarith [T_le_one v])
  · rw [bulge_stage hk hr h hv (by linarith)]

/-! ### The braid in the box -/

/-- The braid `Γ` on `2 * k + 1` strands carries the word `v` on `k + 1` strands: its even
strands follow the strands of `v` at the time `σ`, with the positions doubled, its odd strands
stay over their points, two even strands over the same point are one behind the other as the
strands of `v` are, and an even strand over the point of an odd strand is behind it. -/
structure IsBoxContent (v : List (Fin (k + 1 - 1) × Bool)) (σ : ℝ → ℝ)
    (Γ : Fin (2 * k + 1) → ℝ → ℂ) : Prop where
  /-- The braid is smooth, stays in the box, and is straight above and below it. -/
  isBraidFamily : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
    (fun _ : ℝ => Γ)
  /-- The time is a smooth function of the depth. -/
  contDiff_time : ContDiff ℝ ∞ σ
  /-- The time is `0` above the box. -/
  time_of_nonpos : ∀ s ≤ 0, σ s = 0
  /-- The time is `1` below the box. -/
  time_of_one_le : ∀ s, 1 ≤ s → σ s = 1
  /-- The time is at most `1`. -/
  time_le_one : ∀ s, σ s ≤ 1
  /-- The even strands follow the strands of the word, with the positions doubled. -/
  re_evenStrand : ∀ (a : Fin (k + 1)) (s : ℝ),
    (Γ (evenStrand k a) s).re = 2 * (strand v a (v.length * σ s)).re
  /-- The odd strands stay over their points. -/
  re_oddStrand : ∀ (q : Fin k) (s : ℝ), (Γ (oddStrand k q) s).re = 2 * q + 1
  /-- Two even strands over the same point are one behind the other as the strands of the word
  are. -/
  im_evenStrand : ∀ (a b : Fin (k + 1)) (s : ℝ), a ≠ b →
    (strand v a (v.length * σ s)).re = (strand v b (v.length * σ s)).re →
    0 < ((strand v a (v.length * σ s)).im - (strand v b (v.length * σ s)).im) *
      ((Γ (evenStrand k a) s).im - (Γ (evenStrand k b) s).im)
  /-- An even strand over the point of an odd strand is behind it. -/
  im_oddStrand_lt : ∀ (a : Fin (k + 1)) (q : Fin k) (s : ℝ),
    (Γ (evenStrand k a) s).re = (Γ (oddStrand k q) s).re →
    (Γ (oddStrand k q) s).im < (Γ (evenStrand k a) s).im
  /-- The strands are disjoint. -/
  injective : ∀ s, Function.Injective fun i => Γ i s

/-- The word carried by a braid in the box is pure: its strands end where they begin. -/
theorem IsBoxContent.strandPerm_eq_one {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
    {Γ : Fin (2 * k + 1) → ℝ → ℂ} (h : IsBoxContent v σ Γ) : strandPerm v = 1 := by
  ext a
  have h1 := h.re_evenStrand a 1
  rw [h.isBraidFamily.bot 0 _ 1 le_rfl, strand_nil, h.time_of_one_le 1 le_rfl, mul_one,
    strand_of_length_le v a le_rfl, Complex.natCast_re, Complex.natCast_re, evenStrand_val] at h1
  push_cast at h1
  have h2 : ((strandPerm v a).val : ℝ) = (a.val : ℝ) := by linarith
  rw [Equiv.Perm.one_apply]
  exact_mod_cast h2

/-! ### The round curve -/

/-- The distance from the axis of the point of parameter `u` of the model wound round the first
axis: `2`, plus the depth of the model, plus the bulge of the way back. -/
def radius (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) : ℝ :=
  2 + model hk Γ u 1 + bulge k u

/-- The model wound round the first axis: the first coordinate of the model, at the angle `π u`
round the axis, at the distance `radius hk Γ u` from it. -/
def roundCurve (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[model hk Γ u 0, radius hk Γ u * sin (π * u), radius hk Γ u * cos (π * u)]

/-- The curve with the first coordinate and the height of the model and the depth of the round
curve. -/
def midCurve (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[model hk Γ u 0, radius hk Γ u * sin (π * u), Z k u]

/-- The distance from the vertical axis of the strand `a` of the loop of configurations of the
round curve, at the angle `θ`: the strand `a` is the turn that begins at the parameter `2 a`. -/
def loopRadius (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (a : Fin (k + 1)) (θ : ℝ) : ℝ :=
  (k + 1 : ℝ) - model hk Γ (2 * a + θ / π) 0 / 2

/-- The height of the strand `a` of the loop of configurations of the round curve, at the angle
`θ`. -/
def loopHeight (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (a : Fin (k + 1)) (θ : ℝ) : ℝ :=
  2 - radius hk Γ (2 * a + θ / π)

theorem radius_add (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) :
    radius hk Γ (u + (2 * k + 2)) = radius hk Γ u := by
  rw [radius, radius, model_add, bulge_add]

theorem radius_add_int_mul (hk : 1 ≤ k) (Γ : Fin (2 * k + 1) → ℝ → ℂ) (u : ℝ) (m : ℤ) :
    radius hk Γ (u + m * (2 * k + 2)) = radius hk Γ u :=
  (show Function.Periodic (radius hk Γ) (2 * k + 2) from radius_add hk Γ).int_mul m u

section

variable (hk : 1 ≤ k) {Γ : Fin (2 * k + 1) → ℝ → ℂ}
  (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
    (fun _ : ℝ => Γ))

include hΓ

/-- The coordinates of the model are smooth functions of the parameter. -/
theorem contDiff_model_apply (j : Fin 3) : ContDiff ℝ ∞ fun u => model hk Γ u j :=
  contDiff_euclidean.1 (contDiff_model hk hΓ) j

theorem contDiff_radius : ContDiff ℝ ∞ (radius hk Γ) :=
  (contDiff_const.add (contDiff_model_apply hk hΓ 1)).add (contDiff_bulge k)

/-- The depth of the model is at most `1` in absolute value. -/
theorem abs_model_apply_one_le (u : ℝ) : |model hk Γ u 1| ≤ 1 := by
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage k u
  rw [model_add_int_mul]
  by_cases h : r ≤ 2 * k ∧ v ≤ 3 / 4
  · rw [model_flat hk Γ h.1 hv h.2]
    exact hΓ.abs_im_le 0 (Set.mem_univ _) _ _
  · have hv' : 2 / 3 < v ∨ r = 2 * k + 1 := by
      by_contra hcon
      rw [not_or] at hcon
      exact h ⟨by omega, by linarith [hcon.1]⟩
    rw [model_stage_eq_pt hk hΓ hr hv hv2 (Or.inr hv')]
    simp [pt]

/-- The round curve stays at a distance at least `1` from its axis. -/
theorem one_le_radius (u : ℝ) : 1 ≤ radius hk Γ u := by
  have h1 := abs_le.1 (abs_model_apply_one_le hk hΓ u)
  have h2 := bulge_nonneg hk u
  rw [radius]
  linarith [h1.1]

end

end ShortCircuitClosure

end Braid
