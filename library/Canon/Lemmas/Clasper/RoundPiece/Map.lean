/-
The standard disc of the claspers mapped into the round disc.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Shapes
import Canon.Lemmas.Clasper.RadialMap

/-!
# The standard disc in the round disc

The standard disc, which is cut off along three chords, is carried by a radial map into the closed
unit disc so that the chords go to arcs of the unit circle and only a small notch is missing next
to the end of each of these arcs.

## Main results

* `Clasper.exists_roundMap`
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The factor by which a point near the rim of the standard disc is multiplied, in dependence of
its direction `u`: it carries the chords to the unit circle and, in directions farther than `δ`
from them, the circle of radius `29/10`. -/
def rimFactor (δ : ℝ) (u : ℂ) : ℝ :=
  10 / 29 + ∑ k, Real.smoothTransition ((slotCoord k u - 20 / 29 + δ) * (2 / δ)) *
    (slotCoord k u / 2 - 10 / 29)

variable {δ : ℝ} {u : ℂ}

/-- A direction near that of a slot is far from those of the other slots. -/
theorem slotCoord_le_half (hu : ‖u‖ = 1) {j k : Fin 3} (hk : 17 / 25 ≤ slotCoord k u)
    (hj : j ≠ k) : slotCoord j u ≤ 1 / 2 := by
  have h := slotCoord_other k (slotCoord k u) (slotSide k u) hj
  rw [slotDir_mul_coords] at h
  have h1 := sq_slotCoord_add_sq_slotSide k u
  rw [hu] at h1
  have h2 : (slotCoord j u + slotCoord k u / 2) ^ 2 = 3 / 4 * slotSide k u ^ 2 := by
    rw [← sq_abs, h, mul_pow, div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  by_contra hc
  rw [not_le] at hc
  nlinarith

/-- The factor is smooth. -/
theorem contDiff_rimFactor (δ : ℝ) : ContDiff ℝ ∞ (rimFactor δ) := by
  refine contDiff_const.add (ContDiff.sum fun k _ => ?_)
  exact (Real.smoothTransition.contDiff.comp
    ((((slotCoord k).contDiff.sub contDiff_const).add contDiff_const).mul contDiff_const)).mul
    (((slotCoord k).contDiff.div_const 2).sub contDiff_const)

/-- A slot whose direction is far from `u` does not contribute to the factor. -/
theorem rimTerm_eq_zero (hδ : 0 < δ) {k : Fin 3} (hk : slotCoord k u ≤ 20 / 29 - δ) :
    Real.smoothTransition ((slotCoord k u - 20 / 29 + δ) * (2 / δ)) *
      (slotCoord k u / 2 - 10 / 29) = 0 := by
  rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The factor in the directions far from the slots. -/
theorem rimFactor_of_le (hδ : 0 < δ) (h : ∀ k, slotCoord k u ≤ 20 / 29 - δ) :
    rimFactor δ u = 10 / 29 := by
  rw [rimFactor, Finset.sum_eq_zero fun k _ => rimTerm_eq_zero hδ (h k), add_zero]

/-- The factor in the directions near a slot. -/
theorem rimFactor_of_ge (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hu : ‖u‖ = 1) {k : Fin 3}
    (hk : 20 / 29 - δ ≤ slotCoord k u) :
    rimFactor δ u = 10 / 29 + Real.smoothTransition ((slotCoord k u - 20 / 29 + δ) * (2 / δ)) *
      (slotCoord k u / 2 - 10 / 29) := by
  rw [rimFactor, Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => ?_]
  exact rimTerm_eq_zero hδ ((slotCoord_le_half hu (by linarith) hj).trans (by linarith))

/-- The factor in the direction of a point of a chord. -/
theorem rimFactor_chord (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hu : ‖u‖ = 1) {k : Fin 3}
    (hk : 20 / 29 - δ / 2 ≤ slotCoord k u) : rimFactor δ u = slotCoord k u / 2 := by
  rw [rimFactor_of_ge hδ hδ' hu (k := k) (by linarith), Real.smoothTransition.one_of_one_le]
  · ring
  · rw [mul_div_assoc', le_div_iff₀ hδ]
    linarith

/-- Bounds for the factor in the directions near a slot. -/
theorem rimFactor_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hu : ‖u‖ = 1) {k : Fin 3}
    (hk : 20 / 29 - δ ≤ slotCoord k u) :
    rimFactor δ u ∈ uIcc (10 / 29) (slotCoord k u / 2) := by
  rw [rimFactor_of_ge hδ hδ' hu hk, ← segment_eq_uIcc]
  refine ⟨1 - Real.smoothTransition ((slotCoord k u - 20 / 29 + δ) * (2 / δ)),
    Real.smoothTransition ((slotCoord k u - 20 / 29 + δ) * (2 / δ)),
    sub_nonneg.2 (Real.smoothTransition.le_one _), Real.smoothTransition.nonneg _, by ring, ?_⟩
  simp only [smul_eq_mul]
  ring

/-- The factor is more than `1/3`. -/
theorem lt_rimFactor (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hu : ‖u‖ = 1) : 1 / 3 < rimFactor δ u := by
  by_cases h : ∃ k, 20 / 29 - δ ≤ slotCoord k u
  · obtain ⟨k, hk⟩ := h
    refine lt_of_lt_of_le ?_ (rimFactor_mem hδ hδ' hu hk).1
    exact lt_min (by norm_num) (by linarith)
  · push Not at h
    rw [rimFactor_of_le hδ fun k => (h k).le]
    norm_num

/-- The distance from the origin of the image of the point at the distance `t` in the direction
`u`: it is `a + b t` up to `t = 8 / 5` and given by the factor at the rim from `17 / 10` on. -/
def roundRadius (a b δ : ℝ) (u : ℂ) (t : ℝ) : ℝ :=
  a + b * t + Real.smoothTransition ((t - 8 / 5) * 10) * (t * rimFactor δ u - (a + b * t))

variable {a b t : ℝ}

/-- The distance in the inner part. -/
theorem roundRadius_of_le (ht : t ≤ 8 / 5) : roundRadius a b δ u t = a + b * t := by
  rw [roundRadius, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- The distance near the rim. -/
theorem roundRadius_of_ge (ht : 17 / 10 ≤ t) : roundRadius a b δ u t = t * rimFactor δ u := by
  rw [roundRadius, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Beyond the inner part the distance near the rim is the greater one. -/
theorem lt_mul_rimFactor (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hu : ‖u‖ = 1) (hb : b ≤ 1 / 3)
    (hab : a + b * (8 / 5) ≤ 8 / 15) (ht : 8 / 5 ≤ t) : a + b * t < t * rimFactor δ u := by
  nlinarith [lt_rimFactor hδ hδ' hu]

/-- The distance is positive. -/
theorem roundRadius_pos (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (ha : 0 ≤ a) (hb0 : 0 < b)
    (hb : b ≤ 1 / 3) (hab : a + b * (8 / 5) ≤ 8 / 15) (hu : ‖u‖ = 1) (ht : 0 < t) :
    0 < roundRadius a b δ u t := by
  have h : 0 < a + b * t := by positivity
  rcases le_total t (8 / 5) with h1 | h1
  · rwa [roundRadius_of_le h1]
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (lt_mul_rimFactor hδ hδ' hu hb hab h1).le))

/-- The distance increases with positive derivative. -/
theorem exists_hasDerivAt_roundRadius (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hb0 : 0 < b)
    (hb : b ≤ 1 / 3) (hab : a + b * (8 / 5) ≤ 8 / 15) (hu : ‖u‖ = 1) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (roundRadius a b δ u) d t := by
  have hχ : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t - 8 / 5) * 10))
      (deriv Real.smoothTransition ((t - 8 / 5) * 10) * 10) t := by
    have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      ((t - 8 / 5) * 10)).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => (t - 8 / 5) * 10) 10 t := by
      simpa using ((hasDerivAt_id t).sub_const (8 / 5)).mul_const 10
    exact h.comp t hl
  have h1 : HasDerivAt (fun t : ℝ => a + b * t) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t * rimFactor δ u) (rimFactor δ u) t :=
    ((hasDerivAt_id t).mul_const _).congr_deriv (by simp)
  refine ⟨_, ?_, h1.add (hχ.mul (h2.sub h1))⟩
  have hr := lt_rimFactor hδ hδ' hu
  have hn := Real.smoothTransition.nonneg ((t - 8 / 5) * 10)
  rcases lt_or_ge t (8 / 5) with h | h
  · have h0 : deriv Real.smoothTransition ((t - 8 / 5) * 10) = 0 := by
      have he : Real.smoothTransition =ᶠ[𝓝 ((t - 8 / 5) * 10)] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds (show (t - 8 / 5) * 10 < 0 by linarith)] with x hx
          using Real.smoothTransition.zero_of_nonpos hx.le
      rw [he.deriv_eq, deriv_const]
    rw [h0, zero_mul, zero_mul, zero_add]
    exact add_pos_of_pos_of_nonneg hb0 (mul_nonneg hn (by linarith))
  · have h0 : 0 ≤ deriv Real.smoothTransition ((t - 8 / 5) * 10) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h3 := lt_mul_rimFactor hδ hδ' hu hb hab h
    exact add_pos_of_pos_of_nonneg hb0 (add_nonneg
      (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hn (by linarith)))

/-- The distance is a strictly increasing function. -/
theorem strictMono_roundRadius (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hb0 : 0 < b)
    (hb : b ≤ 1 / 3) (hab : a + b * (8 / 5) ≤ 8 / 15) (hu : ‖u‖ = 1) :
    StrictMono (roundRadius a b δ u) := strictMono_of_deriv_pos fun t => by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_roundRadius hδ hδ' hb0 hb hab hu t
  rwa [h.deriv]

/-- A point near the corner at the end of a chord. -/
theorem norm_sub_corner_le {x y r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hxy : x ^ 2 + y ^ 2 = 1)
    (hx : 20 / 29 - δ ≤ x) (hx' : x ≤ 20 / 29) (hr : 1 - 3 / 2 * δ ≤ r) (hr1 : r ≤ 1) :
    ∃ w : ℂ, w.re = 20 / 29 ∧ |w.im| = 21 / 29 ∧
      ‖(r : ℂ) * ((x : ℂ) + y * Complex.I) - w‖ ≤ 5 * δ := by
  have hY : 21 / 29 ≤ |y| ∧ |y| ≤ 21 / 29 + δ := by
    constructor
    · refine abs_le_of_sq_le_sq' ?_ (abs_nonneg y) |>.2
      rw [sq_abs]
      nlinarith
    · refine abs_le_of_sq_le_sq ?_ (by linarith)
      nlinarith
  obtain ⟨s, hs, hys⟩ : ∃ s : ℝ, |s| = 1 ∧ y = s * |y| := by
    rcases le_total 0 y with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨⟨20 / 29, s * (21 / 29)⟩, rfl, by simp [abs_mul, hs]; norm_num, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : ((r : ℂ) * ((x : ℂ) + y * Complex.I) - ⟨20 / 29, s * (21 / 29)⟩).re =
      r * x - 20 / 29 := by
    simp
  have h2 : ((r : ℂ) * ((x : ℂ) + y * Complex.I) - ⟨20 / 29, s * (21 / 29)⟩).im =
      s * (r * |y| - 21 / 29) := by
    conv_lhs => rw [hys]
    simp
    ring
  rw [h1, h2, abs_mul, hs, one_mul]
  have h3 : |r * x - 20 / 29| ≤ 5 / 2 * δ := by
    rw [abs_le]
    constructor <;> nlinarith
  have h4 : |r * |y| - 21 / 29| ≤ 5 / 2 * δ := by
    rw [abs_le]
    constructor <;> nlinarith
  linarith

/-- An open set around the images of the corners of the standard disc contains the points near
them. -/
theorem exists_ball_corner_subset {V : Set ℂ} (hV : IsOpen V)
    (hVc : ∀ k, ∀ w : ℂ, w.re = 20 / 29 → |w.im| = 21 / 29 → slotDir k * w ∈ V) :
    ∃ ε > 0, ∀ k, ∀ w : ℂ, w.re = 20 / 29 → |w.im| = 21 / 29 → ball (slotDir k * w) ε ⊆ V := by
  have hfin : ({w : ℂ | w.re = 20 / 29 ∧ |w.im| = 21 / 29}).Finite := by
    refine (Set.toFinite {(⟨20 / 29, 21 / 29⟩ : ℂ), ⟨20 / 29, -(21 / 29)⟩}).subset ?_
    rintro ⟨x, y⟩ ⟨rfl, hy⟩
    rcases (abs_eq (by norm_num)).1 hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨ε, hε, h⟩ := ((finite_univ (α := Fin 3)).image2 (fun k w => slotDir k * w)
    hfin).isCompact.exists_thickening_subset_open hV (by
      rintro _ ⟨k, -, w, ⟨h1, h2⟩, rfl⟩
      exact hVc k w h1 h2)
  exact ⟨ε, hε, fun k w h1 h2 => (ball_subset_thickening
    (mem_image2_of_mem (mem_univ k) (show w ∈ {w : ℂ | w.re = 20 / 29 ∧ |w.im| = 21 / 29} from
      ⟨h1, h2⟩)) ε).trans h⟩

/-- **The standard disc in the round disc.**  A radial embedding of the punctured plane carries
the standard disc into the unit disc and its chords to arcs of the unit circle; the points of the
unit disc which are missing lie in a given neighbourhood of the end points of these arcs.  In the
inner part it is the given map `z ↦ (a + b |z|) z / |z|`. -/
theorem exists_roundMap (ha : 0 ≤ a) (hb0 : 0 < b) (hb : b ≤ 1 / 3)
    (hab : a + b * (8 / 5) ≤ 8 / 15) {V : Set ℂ} (hV : IsOpen V)
    (hVc : ∀ k, ∀ w : ℂ, w.re = 20 / 29 → |w.im| = 21 / 29 → slotDir k * w ∈ V) :
    ∃ P : ℂ → ℂ, (∀ z ≠ 0, ContDiffAt ℝ ∞ P z ∧ 0 < (fderiv ℝ P z).det) ∧ InjOn P {0}ᶜ ∧
      (∀ z, ‖z‖ ≤ 8 / 5 → P z = ((a + b * ‖z‖) / ‖z‖) • z) ∧
      (∀ z ≠ 0, ∀ r ∈ Ioc 0 (8 / 5 : ℝ), r < ‖z‖ ↔ a + b * r < ‖P z‖) ∧
      (∀ k, ∀ w : ℂ, w.re = 2 → |w.im| ≤ 21 / 10 → ∀ᶠ z in 𝓝 w,
        P (slotDir k * z) = (z.re / (2 * ‖z‖)) • (slotDir k * z)) ∧
      (∀ z ∈ discPlane, ‖P z‖ ≤ 1) ∧
      ∀ ζ, a < ‖ζ‖ → ‖ζ‖ ≤ 1 → ζ ∉ V →
        ∃ z ∈ discPlane, z ≠ 0 ∧ P z = ζ ∧ (‖ζ‖ < 1 → z ∈ interior discPlane) := by
  obtain ⟨ε, hε, hεV⟩ := exists_ball_corner_subset hV hVc
  obtain ⟨δ, hδ, hδ', hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 200 ∧ 5 * δ < ε :=
    ⟨min (1 / 200) (ε / 6), lt_min (by norm_num) (by linarith), min_le_left _ _, by
      linarith [min_le_right (1 / 200) (ε / 6)]⟩
  have hpos : ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t → 0 < roundRadius a b δ u t := fun u t =>
    roundRadius_pos hδ hδ' ha hb0 hb hab
  have hsm : ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
      ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => roundRadius a b δ q.1 q.2) (u, t) := fun u t _ _ => by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => a + b * q.2 :=
      contDiff_const.add (contDiff_const.mul contDiff_snd)
    exact (h1.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).mul contDiff_const)).mul
        ((contDiff_snd.mul ((contDiff_rimFactor δ).comp contDiff_fst)).sub h1))).contDiffAt
  have hmono : ∀ u : ℂ, ‖u‖ = 1 → StrictMono (roundRadius a b δ u) := fun u =>
    strictMono_roundRadius hδ hδ' hb0 hb hab
  have hnorm : ∀ {z : ℂ}, z ≠ 0 → ‖radialMap (roundRadius a b δ) z‖ =
      roundRadius a b δ (‖z‖⁻¹ • z) ‖z‖ := fun hz => norm_radialMap hpos hz
  refine ⟨radialMap (roundRadius a b δ), fun z hz => ⟨contDiffAt_radialMap hsm hz,
    det_fderiv_radialMap_pos hpos hsm (fun u t hu _ =>
      exists_hasDerivAt_roundRadius hδ hδ' hb0 hb hab hu t) hz⟩,
    radialMap_injOn hpos fun u hu => (hmono u hu).strictMonoOn _, fun z hz => ?_,
    fun z hz r hr => ?_, fun k w h1 h2 => ?_, fun z hz => ?_, fun ζ h1 h2 h3 => ?_⟩
  · rw [radialMap, roundRadius_of_le hz]
  · rw [hnorm hz, ← roundRadius_of_le (δ := δ) (u := ‖z‖⁻¹ • z) hr.2,
      (hmono _ (norm_inv_smul_self hz)).lt_iff_lt]
  · -- the chords
    have hw : ‖w‖ ^ 2 = 4 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1]
      ring
    have hw1 : ‖w‖ ≤ 29 / 10 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [hw, ← sq_abs]
      nlinarith [abs_nonneg w.im]
    have hw2 : 2 ≤ ‖w‖ := h1 ▸ Complex.re_le_norm w
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show 17 / 10 < ‖w‖ by linarith), (isOpen_lt (continuous_const.mul continuous_norm)
        Complex.continuous_re).mem_nhds (show (20 / 29 - δ / 2) * ‖w‖ < w.re by nlinarith)]
      with z (hz : 17 / 10 < ‖z‖) (hz' : (20 / 29 - δ / 2) * ‖z‖ < z.re)
    have hz0 : 0 < ‖z‖ := by linarith
    have hn : ‖slotDir k * z‖ = ‖z‖ := by rw [norm_mul, norm_slotDir, one_mul]
    have hc : slotCoord k (‖z‖⁻¹ • (slotDir k * z)) = z.re / ‖z‖ := by
      rw [map_smul, slotCoord_mul_self, smul_eq_mul, inv_mul_eq_div]
    rw [radialMap, hn, roundRadius_of_ge hz.le, rimFactor_chord hδ hδ'
      (by rw [← hn]; exact norm_inv_smul_self (norm_pos_iff.1 (by rwa [hn]))) (k := k)
      (by rw [hc, le_div_iff₀ hz0]; exact hz'.le), hc]
    congr 1
    field_simp
  · -- the values lie in the unit disc
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [radialMap]
    have hu := norm_inv_smul_self hz0
    have hc : ∀ k, ‖z‖ * slotCoord k (‖z‖⁻¹ • z) = slotCoord k z := fun k => by
      rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hz0)]
    have h2 : max ‖z‖ (17 / 10) * rimFactor δ (‖z‖⁻¹ • z) ≤ 1 := by
      have h3 : max ‖z‖ (17 / 10) ≤ 29 / 10 := max_le hz.1 (by norm_num)
      have h4 : (17 / 10 : ℝ) ≤ max ‖z‖ (17 / 10) := le_max_right _ _
      by_cases h : ∃ k, 20 / 29 - δ ≤ slotCoord k (‖z‖⁻¹ • z)
      · obtain ⟨k, hk⟩ := h
        have h5 : max ‖z‖ (17 / 10) * slotCoord k (‖z‖⁻¹ • z) ≤ 2 := by
          rcases max_cases ‖z‖ (17 / 10) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · rw [hc]
            exact hz.2 k
          · linarith [(le_abs_self _).trans (abs_slotCoord_le k (‖z‖⁻¹ • z))]
        rcases le_max_iff.1 (rimFactor_mem hδ hδ' hu hk).2 with h | h <;> nlinarith
      · push Not at h
        rw [rimFactor_of_le hδ fun k => (h k).le]
        linarith
    rw [hnorm hz0]
    refine ((hmono _ hu).monotone (le_max_left ‖z‖ (17 / 10))).trans ?_
    rwa [roundRadius_of_ge (le_max_right _ _)]
  · -- the missing points
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (ha.trans_lt h1)
    have hu := norm_inv_smul_self hζ0
    set u := ‖ζ‖⁻¹ • ζ with hudef
    have hζu : ‖ζ‖ • u = ζ := smul_inv_smul₀ (norm_ne_zero_iff.2 hζ0) ζ
    obtain ⟨t, ⟨ht0, -⟩, ht⟩ : ‖ζ‖ ∈ roundRadius a b δ u '' Icc 0 3 := by
      refine intermediate_value_Icc (by norm_num) (fun t _ => ?_) ⟨?_, ?_⟩
      · obtain ⟨d, -, hd⟩ := exists_hasDerivAt_roundRadius (a := a) hδ hδ' hb0 hb hab hu t
        exact hd.continuousAt.continuousWithinAt
      · rw [roundRadius_of_le (by norm_num), mul_zero, add_zero]
        exact h1.le
      · rw [roundRadius_of_ge (by norm_num)]
        linarith [lt_rimFactor hδ hδ' hu]
    replace ht0 : 0 < t := lt_of_le_of_ne ht0 fun h => by
      rw [← h, roundRadius_of_le (by norm_num), mul_zero, add_zero] at ht
      exact h1.ne ht
    have hn : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le]
    have hz : radialMap (roundRadius a b δ) (t • u) = ζ := by
      rw [radialMap_eq, hn, inv_smul_smul₀ ht0.ne', ht, hζu]
    have hx : ∀ k, slotCoord k (t • u) = t * slotCoord k u := fun k => by
      rw [map_smul, smul_eq_mul]
    have key : (t ≤ 29 / 10 ∧ ∀ k, t * slotCoord k u ≤ 2) ∧
        (‖ζ‖ < 1 → t < 29 / 10 ∧ ∀ k, t * slotCoord k u < 2) := by
      have hx1 : ∀ k, slotCoord k u ≤ 1 := fun k =>
        (le_abs_self _).trans ((abs_slotCoord_le k u).trans hu.le)
      rcases lt_or_ge t 2 with h | h
      · have h4 : ∀ k, t * slotCoord k u < 2 := fun k => by nlinarith [hx1 k]
        exact ⟨⟨by linarith, fun k => (h4 k).le⟩, fun _ => ⟨by linarith, h4⟩⟩
      rw [roundRadius_of_ge (by linarith)] at ht
      by_cases hk : ∃ k, 20 / 29 - δ < slotCoord k u
      swap
      · push Not at hk
        rw [rimFactor_of_le hδ hk] at ht
        have h4 : t ≤ 29 / 10 := by linarith
        have h5 : ∀ k, t * slotCoord k u < 2 := fun k => by nlinarith [hk k]
        exact ⟨⟨h4, fun k => (h5 k).le⟩, fun h6 => ⟨by linarith, h5⟩⟩
      obtain ⟨k, hk⟩ := hk
      have hj : ∀ j, j ≠ k → slotCoord j u ≤ 1 / 2 := fun j =>
        slotCoord_le_half hu (by linarith)
      rcases le_or_gt (20 / 29) (slotCoord k u) with h4 | h4
      · rw [rimFactor_chord hδ hδ' hu (k := k) (by linarith)] at ht
        have h5 : t ≤ 29 / 10 := by nlinarith
        refine ⟨⟨h5, fun j => ?_⟩, fun h6 => ⟨by nlinarith, fun j => ?_⟩⟩
        · rcases eq_or_ne j k with rfl | hjk
          · linarith
          · nlinarith [hj j hjk]
        · rcases eq_or_ne j k with rfl | hjk
          · linarith
          · nlinarith [hj j hjk]
      · have h5 : t < 29 / 10 := by
          by_contra h5
          rw [not_lt] at h5
          have h6 := (rimFactor_mem hδ hδ' hu hk.le).1
          rw [min_eq_right (by linarith)] at h6
          obtain ⟨w, hw1, hw2, hw3⟩ := norm_sub_corner_le (r := ‖ζ‖) (y := slotSide k u) hδ hδ'
            (by rw [sq_slotCoord_add_sq_slotSide, hu, one_pow]) hk.le h4.le
            (by rw [← ht]; nlinarith) h2
          refine h3 (hεV k w hw1 hw2 (mem_ball_iff_norm.2 (lt_of_eq_of_lt ?_ (hw3.trans_lt hδε))))
          have e : ζ = slotDir k * ((‖ζ‖ : ℂ) *
              ((slotCoord k u : ℂ) + slotSide k u * Complex.I)) := by
            rw [mul_left_comm, slotDir_mul_coords, ← Complex.real_smul, hζu]
          conv_lhs => rw [e]
          rw [← mul_sub, norm_mul, norm_slotDir, one_mul]
        have h6 : ∀ j, t * slotCoord j u < 2 := fun j => by
          rcases eq_or_ne j k with rfl | hjk
          · nlinarith
          · nlinarith [hj j hjk]
        exact ⟨⟨h5.le, fun j => (h6 j).le⟩, fun _ => ⟨h5, h6⟩⟩
    refine ⟨t • u, ⟨hn.le.trans key.1.1, fun k => (hx k).le.trans (key.1.2 k)⟩,
      smul_ne_zero ht0.ne' (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)), hz, fun h => ?_⟩
    rw [interior_discPlane]
    exact ⟨hn.trans_lt (key.2 h).1, fun k => (hx k).trans_lt ((key.2 h).2 k)⟩

end Clasper
