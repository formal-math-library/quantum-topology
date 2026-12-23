/-
Radial changes of coordinates in the square and the wall inside the solid torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Model
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Planar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Radii

The boundary torus of the solid torus is the square of the two angles with opposite sides glued;
in it lies the round disc of radius `radius`.  The wall, at the distance `wall` from the core, is
at the boundary on that disc and half way to the core beyond the unit disc.

## Main results

* `BorderedFloer.SolidModel.place`: polar coordinates between the round circle and the square.
* `BorderedFloer.SolidModel.swell`: the increasing map carrying `(0, ∞)` to `(radius, ∞)`,
  the identity from one on, smooth on `(0, ∞)` with positive derivative.
* `BorderedFloer.SolidModel.torusDist_exp`: the distance from `(1, 1)` in angles.
-/

open scoped ContDiff Real Topology
open Set Complex Filter BorderedFloer.PlanarBand

noncomputable section

namespace BorderedFloer.SolidModel

/-- The radius of the marked disc. -/
def radius : ℝ := 1 / 4

/-- The radius is strictly between zero and one. -/
theorem radius_mem : radius ∈ Ioo (0 : ℝ) 1 := by norm_num [radius]

/-- How far the wall is from the boundary over the distance `s` from the centre. -/
def depth (s : ℝ) : ℝ := Real.smoothTransition ((s - radius) / (1 - radius)) / 2

/-- The depth lies in `[0, 1/2]`, vanishes exactly on the disc and is constant from one on. -/
theorem depth_spec (s : ℝ) : 0 ≤ depth s ∧ depth s ≤ 1 / 2 ∧ (depth s = 0 ↔ s ≤ radius) ∧
    (radius < s → 0 < depth s) ∧ (1 ≤ s → depth s = 1 / 2) := by
  obtain ⟨-, h1⟩ := radius_mem
  have hR : (0 : ℝ) < 1 - radius := by linarith
  have hz : depth s = 0 ↔ s ≤ radius := by
    rw [depth, div_eq_zero_iff, Real.smoothTransition.zero_iff_nonpos, div_nonpos_iff]
    constructor
    · rintro ((⟨-, h⟩ | ⟨h, -⟩) | h) <;> linarith
    · intro h
      exact Or.inl (Or.inr ⟨by linarith, hR.le⟩)
  have h0 : 0 ≤ depth s := div_nonneg (Real.smoothTransition.nonneg _) two_pos.le
  refine ⟨h0, ?_, hz, fun h => h0.lt_of_ne fun e => not_le.2 h (hz.1 e.symm), fun h => ?_⟩
  · have := Real.smoothTransition.le_one ((s - radius) / (1 - radius))
    unfold depth
    linarith
  · rw [depth, Real.smoothTransition.one_of_one_le ((one_le_div hR).2 (by linarith))]

/-- The depth is smooth. -/
theorem contDiff_depth : ContDiff ℝ ∞ depth :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)).div_const _

/-! ### Swelling the puncture to the round circle -/

/-- The map `swell` is the inverse of, extended below the radius by a translation. -/
def shrink (s : ℝ) : ℝ :=
  if s ≤ radius then s - radius else s * Real.smoothTransition ((s - radius) / (1 - radius))

/-- The shrinking is continuous. -/
theorem continuous_shrink : Continuous shrink := by
  refine Continuous.if_le (by fun_prop)
    (continuous_id.mul (Real.smoothTransition.continuous.comp (by fun_prop))) continuous_id
    continuous_const fun s hs => ?_
  simp [show s = radius from hs]

/-- The shrinking is strictly increasing. -/
theorem strictMono_shrink : StrictMono shrink := by
  obtain ⟨h0, h1⟩ := radius_mem
  have hR : (0 : ℝ) < 1 - radius := by linarith
  intro a b hab
  simp only [shrink]
  have hS := Real.smoothTransition.nonneg
  split_ifs with ha hb hb
  · linarith
  · nlinarith [Real.smoothTransition.pos_of_pos (x := (b - radius) / (1 - radius))
      (div_pos (by linarith [not_le.1 hb]) hR)]
  · exact absurd (hab.le.trans hb) ha
  · have hm := Real.smoothTransition.monotone
      (show (a - radius) / (1 - radius) ≤ (b - radius) / (1 - radius) by gcongr)
    have hp := Real.smoothTransition.pos_of_pos (x := (b - radius) / (1 - radius))
      (div_pos (by linarith [not_le.1 hb]) hR)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by linarith [not_le.1 ha]))
      (mul_lt_mul_of_pos_right hab hp)

/-- From one on the shrinking is the identity. -/
theorem shrink_of_one_le {s : ℝ} (h : 1 ≤ s) : shrink s = s := by
  obtain ⟨-, h1⟩ := radius_mem
  rw [shrink, if_neg (by linarith),
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one]

/-- The shrinking takes every value. -/
theorem surjective_shrink : Function.Surjective shrink := by
  refine continuous_shrink.surjective (tendsto_id.congr' ?_) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using (shrink_of_one_le hs).symm
  · refine (tendsto_atBot_add_const_right atBot (-radius) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot radius] with s hs
    simp [shrink, hs, sub_eq_add_neg]

/-- The shrinking as a homeomorphism of the line. -/
def shrinkHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective shrink strictMono_shrink surjective_shrink).toHomeomorph

/-- The inverse map: it carries `(0, ∞)` onto `(radius, ∞)`. -/
def swell (r : ℝ) : ℝ := shrinkHomeo.symm r

/-- Swelling undoes shrinking. -/
theorem swell_shrink (s : ℝ) : swell (shrink s) = s := shrinkHomeo.symm_apply_apply s

/-- Shrinking undoes swelling. -/
theorem shrink_swell (r : ℝ) : shrink (swell r) = r := shrinkHomeo.apply_symm_apply r

/-- The values of the swelling. -/
theorem swell_spec : Continuous swell ∧ StrictMono swell ∧ swell 0 = radius ∧
    (∀ r, 0 < r → radius < swell r) ∧ (∀ r, 1 ≤ r → swell r = r) ∧
    ∀ r, r < 1 → swell r < 1 := by
  have hm : StrictMono swell := fun a b h => strictMono_shrink.lt_iff_lt.1 (by
    rwa [shrink_swell, shrink_swell])
  have h0 : swell 0 = radius := by
    rw [show (0 : ℝ) = shrink radius by simp [shrink], swell_shrink]
  have h1 : ∀ r, 1 ≤ r → swell r = r := fun r hr => by
    conv_lhs => rw [← shrink_of_one_le hr]
    exact swell_shrink r
  exact ⟨shrinkHomeo.symm.continuous, hm, h0, fun r hr => h0 ▸ hm hr, h1,
    fun r hr => (hm hr).trans_eq (h1 1 le_rfl)⟩

/-- Off zero the swelling is smooth, with positive derivative. -/
theorem contDiffAt_swell {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ swell r ∧ 0 < deriv swell r := by
  obtain ⟨hR0, hR1⟩ := radius_mem
  have hR : (0 : ℝ) < 1 - radius := by linarith
  obtain ⟨-, -, -, hgt, -, -⟩ := swell_spec
  set a := swell r with ha
  have har : radius < a := hgt r hr
  set S : ℝ → ℝ := fun s => Real.smoothTransition ((s - radius) / (1 - radius)) with hSdef
  have hS : ContDiff ℝ ∞ S := (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hev : shrink =ᶠ[𝓝 a] fun s => s * S s := by
    filter_upwards [eventually_gt_nhds har] with s hs using if_neg (not_le.2 hs)
  have hd : HasDerivAt (fun s => s * S s) (1 * S a + a * deriv S a) a :=
    (hasDerivAt_id a).mul ((hS.differentiable (by simp)).differentiableAt.hasDerivAt)
  have hpos : 0 < 1 * S a + a * deriv S a := by
    have hmono : Monotone S := fun s t h => Real.smoothTransition.monotone (by gcongr)
    have h1 : 0 < S a := Real.smoothTransition.pos_of_pos (div_pos (by linarith) hR)
    have h2 : 0 ≤ deriv S a := hmono.deriv_nonneg
    have := mul_nonneg (hR0.trans har).le h2
    linarith
  have hd' := hd.congr_of_eventuallyEq hev
  have hc : ContDiffAt ℝ ∞ swell r :=
    shrinkHomeo.toOpenPartialHomeomorph.contDiffAt_symm_deriv hpos.ne' (mem_univ r) hd'
      ((contDiffAt_id.mul hS.contDiffAt).congr_of_eventuallyEq hev)
  refine ⟨hc, ?_⟩
  have hinv := HasDerivAt.of_local_left_inverse (g := swell) (a := r) hc.continuousAt hd'
    hpos.ne' (Filter.Eventually.of_forall shrink_swell)
  rw [hinv.deriv]
  exact inv_pos.2 hpos

/-! ### Between the round circle and the square -/

/-- How far the square is in the direction of `w`. -/
def reach (w : ℂ) : ℝ := π * ‖w‖ / side w

/-- The point in the direction of `w` at the proportion `l` from the round circle to the
square. -/
def place (w : ℂ) (l : ℝ) : ℂ := (((radius + l * (reach w - radius)) / ‖w‖ : ℝ) : ℂ) * w

/-- The square lies beyond the round circle. -/
theorem radius_lt_reach {w : ℂ} (hw : w ≠ 0) : radius < reach w ∧ π ≤ reach w := by
  have h : π ≤ reach w := by
    rw [reach, le_div_iff₀ (side_pos hw)]
    exact mul_le_mul_of_nonneg_left (side_le_norm w) Real.pi_pos.le
  exact ⟨radius_mem.2.trans_le ((show (1 : ℝ) ≤ π by linarith [Real.pi_gt_three]).trans h), h⟩

/-- The reach depends on the direction only. -/
theorem reach_smul {c : ℝ} (hc : 0 < c) (w : ℂ) : reach ((c : ℂ) * w) = reach w := by
  rw [reach, reach, side_smul hc.le, norm_mul, norm_real, Real.norm_of_nonneg hc.le,
    mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-- Polar coordinates: the norm, the size and uniqueness. -/
theorem place_spec {w : ℂ} (hw : w ≠ 0) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖place w l‖ = radius + l * (reach w - radius) ∧ radius ≤ ‖place w l‖ ∧
      side (place w l) ≤ π ∧ (side (place w l) = π ↔ l = 1) ∧
      (‖place w l‖ = radius ↔ l = 0) := by
  obtain ⟨hlt, -⟩ := radius_lt_reach hw
  have h0 : 0 ≤ radius + l * (reach w - radius) := by
    have := mul_nonneg hl.1 (sub_nonneg.2 hlt.le)
    linarith [radius_mem.1]
  have hn := norm_pos_iff.2 hw
  have hs := side_pos hw
  have e1 : ‖place w l‖ = radius + l * (reach w - radius) := by
    rw [place, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg h0 hn.le),
      div_mul_cancel₀ _ hn.ne']
  have e2 : side (place w l) = (radius + l * (reach w - radius)) / reach w * π := by
    rw [place, side_smul (div_nonneg h0 hn.le), reach]
    field_simp
  have hr : 0 < reach w := radius_mem.1.trans hlt
  refine ⟨e1, by rw [e1]; nlinarith [hl.1], ?_, ?_, ?_⟩
  · rw [e2]
    refine mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hr).2 ?_)
    nlinarith [hl.2]
  · rw [e2, mul_left_eq_self₀, or_iff_left Real.pi_pos.ne', div_eq_one_iff_eq hr.ne']
    constructor
    · intro h
      have : (l - 1) * (reach w - radius) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
    · rintro rfl
      ring
  · rw [e1]
    constructor
    · intro h
      exact (mul_eq_zero.1 (by linarith)).resolve_right (by linarith : reach w - radius ≠ 0)
    · rintro rfl
      ring

/-- Two such points agree only for one direction and proportion. -/
theorem place_eq {w w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0) {l l' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hl' : l' ∈ Icc (0 : ℝ) 1) (e : place w l = place w' l') :
    l = l' ∧ ∃ c : ℝ, 0 < c ∧ w' = (c : ℂ) * w := by
  obtain ⟨n1, g1, -⟩ := place_spec hw hl
  obtain ⟨n2, g2, -⟩ := place_spec hw' hl'
  have hp := norm_pos_iff.2 hw
  have hp' := norm_pos_iff.2 hw'
  have hA : 0 < radius + l * (reach w - radius) := n1 ▸ radius_mem.1.trans_le g1
  have hA' : 0 < radius + l' * (reach w' - radius) := n2 ▸ radius_mem.1.trans_le g2
  set c : ℝ := (radius + l * (reach w - radius)) / ‖w‖ /
    ((radius + l' * (reach w' - radius)) / ‖w'‖) with hcdef
  have hc : 0 < c := div_pos (div_pos hA hp) (div_pos hA' hp')
  have hww : w' = (c : ℂ) * w := by
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (div_pos hA' hp').ne') ?_
    rw [← mul_assoc, ← ofReal_mul, hcdef, mul_div_cancel₀ _ (div_pos hA' hp').ne']
    exact e.symm
  refine ⟨?_, c, hc, hww⟩
  have hn : radius + l * (reach w - radius) = radius + l' * (reach w' - radius) := by
    rw [← n1, ← n2, e]
  have hr : reach w' = reach w := (congrArg reach hww).trans (reach_smul hc w)
  rw [hr] at hn
  exact mul_right_cancel₀ (sub_ne_zero.2 (radius_lt_reach hw).1.ne') (by linarith)

/-- Positive factors do not move the point. -/
theorem place_smul {c : ℝ} (hc : 0 < c) (w : ℂ) (l : ℝ) : place ((c : ℂ) * w) l = place w l := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have := norm_pos_iff.2 hw
  rw [place, place, reach_smul hc, norm_mul, norm_real, Real.norm_of_nonneg hc.le, ← mul_assoc,
    ← ofReal_mul]
  congr 2
  field_simp

/-- The proportion of a point of the square beyond the round circle. -/
def proportion (z : ℂ) : ℝ := (‖z‖ - radius) / (reach z - radius)

/-- Every point of the square beyond the round circle is placed at its proportion. -/
theorem place_proportion {z : ℂ} (hz : radius ≤ ‖z‖) (hs : side z ≤ π) :
    z ≠ 0 ∧ proportion z ∈ Icc (0 : ℝ) 1 ∧ place z (proportion z) = z := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (radius_mem.1.trans_le hz)
  obtain ⟨hlt, -⟩ := radius_lt_reach h0
  have hle : ‖z‖ ≤ reach z := by
    rw [reach, le_div_iff₀ (side_pos h0), mul_comm π]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg z)
  refine ⟨h0, ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
  rw [place, proportion, div_mul_cancel₀ _ (by linarith : reach z - radius ≠ 0), add_sub_cancel,
    div_self (norm_ne_zero_iff.2 h0), ofReal_one, one_mul]

/-- Polar coordinates are continuous off the origin. -/
theorem continuousAt_place {x : ℂ × ℝ} (hw : x.1 ≠ 0) :
    ContinuousAt (fun y : ℂ × ℝ => place y.1 y.2) x := by
  have hr : ContinuousAt (fun y : ℂ × ℝ => reach y.1) x :=
    (continuousAt_const.mul continuousAt_fst.norm).div
      (continuous_side.continuousAt.comp continuousAt_fst) (side_pos hw).ne'
  exact (continuous_ofReal.continuousAt.comp (((continuousAt_const.add
    (continuousAt_snd.mul (hr.sub continuousAt_const))).div continuousAt_fst.norm
      (norm_ne_zero_iff.2 hw)))).mul continuousAt_fst

/-! ### The torus of angles -/

/-- The distance in angles from `(1, 1)`. -/
def torusDist (u v : ℂ) : ℝ := √(Real.arccos u.re ^ 2 + Real.arccos v.re ^ 2)

/-- It is continuous. -/
theorem continuous_torusDist : Continuous fun p : ℂ × ℂ => torusDist p.1 p.2 := by
  unfold torusDist
  exact ((Real.continuous_arccos.comp (continuous_re.comp continuous_fst)).pow 2 |>.add
    ((Real.continuous_arccos.comp (continuous_re.comp continuous_snd)).pow 2)).sqrt

/-- On the square it is the norm. -/
theorem torusDist_exp {z : ℂ} (hz : side z ≤ π) :
    torusDist (exp ((z.re : ℂ) * I)) (exp ((z.im : ℂ) * I)) = ‖z‖ := by
  have key : ∀ x : ℝ, |x| ≤ π → Real.arccos (exp ((x : ℂ) * I)).re = |x| := fun x hx => by
    rw [exp_ofReal_mul_I_re, ← Real.cos_abs, Real.arccos_cos (abs_nonneg x) hx]
  rw [torusDist, key _ ((le_max_left _ _).trans hz), key _ ((le_max_right _ _).trans hz), sq_abs,
    sq_abs, Complex.norm_eq_sqrt_sq_add_sq]

end BorderedFloer.SolidModel
