import Canon.CobordismLurie.FibrewiseBounded.Proofs.Basic
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Calculus of the compression of the auxiliary coordinates

The compression of the line is injective, smooth in the time and the point together, has positive
derivative, increases no absolute value and at time `1` has values of absolute value at most `1`.
Hence a family of bordisms, bounded or not, compressed at a time that varies smoothly over the
extended simplex is a family again, its vertical tangent spaces move by the derivative, and its
image in `ℝ^r` stays bounded, and is always bounded when the time is `1`.

## Main results

* `CobordismLurie.Compression.isFamily_total`: compressed families are families.
* `CobordismLurie.Compression.mem_verticalSpace_total`: their vertical tangent spaces.
-/

open Filter Topology HigherBord
open scoped ContDiff

namespace CobordismLurie.Compression

/-! ### The map of the line -/

/-- The denominator of the compression is positive. -/
theorem sqrt_pos (c u : ℝ) : 0 < √(1 + (c * u) ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The derivative of the compression is positive. -/
theorem slope_pos (c u : ℝ) : 0 < slope c u := inv_pos.2 (pow_pos (sqrt_pos c u) 3)

/-- The compression has the stated derivative. -/
theorem hasDerivAt_scale (c u : ℝ) : HasDerivAt (scale c) (slope c u) u := by
  have hne : (1 + (c * u) ^ 2) ≠ 0 := by positivity
  have hu : HasDerivAt (fun y : ℝ => 1 + (c * y) ^ 2) (2 * (c * u) * c) u := by
    simpa using (((hasDerivAt_id u).const_mul c).pow 2).const_add (1 : ℝ)
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (c * u) ^ 2)
  have hsp := sqrt_pos c u
  refine ((hasDerivAt_id' u).div (hu.sqrt hne) hsp.ne').congr_deriv ?_
  rw [slope]
  field_simp
  rw [← mul_pow c u 2, hs]
  ring

/-- The compression is smooth in the time and the point together. -/
theorem contDiff_scale : ContDiff ℝ ∞ fun p : ℝ × ℝ => scale p.1 p.2 :=
  contDiff_snd.div ((contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)).sqrt
    fun p => (by positivity : (0 : ℝ) < 1 + (p.1 * p.2) ^ 2).ne') fun p => (sqrt_pos p.1 p.2).ne'

/-- The derivative of the compression is continuous in the time and the point together. -/
theorem continuous_slope : Continuous fun p : ℝ × ℝ => slope p.1 p.2 :=
  (Continuous.pow (by fun_prop) 3).inv₀ fun p => (pow_pos (sqrt_pos p.1 p.2) 3).ne'

/-- The compression is injective. -/
theorem scale_injective (c : ℝ) : Function.Injective (scale c) :=
  (strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_scale c x).deriv]
    exact slope_pos c x).injective

/-- The compression increases no absolute value. -/
theorem abs_scale_le (c u : ℝ) : |scale c u| ≤ |u| := by
  rw [scale, abs_div, abs_of_pos (sqrt_pos c u)]
  exact div_le_self (abs_nonneg u) (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))

/-- At time `1` the values of the compression have absolute value at most `1`. -/
theorem abs_scale_one_le (u : ℝ) : |scale 1 u| ≤ 1 := by
  rw [scale, abs_div, abs_of_pos (sqrt_pos 1 u), div_le_one (sqrt_pos 1 u), one_mul]
  exact Real.abs_le_sqrt (by linarith)

/-- The compressed line lies where the inverse is smooth. -/
theorem mul_scale_sq_lt_one (c u : ℝ) : (c * scale c u) ^ 2 < 1 := by
  rw [scale, mul_div_assoc', div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

/-- The inverse undoes the compression. -/
theorem unscale_scale (c u : ℝ) : unscale c (scale c u) = u := by
  have h := sqrt_pos c u
  have h1 : √(1 - (c * scale c u) ^ 2) = 1 / √(1 + (c * u) ^ 2) := by
    rw [scale, mul_div_assoc', div_pow, Real.sq_sqrt (by positivity), ← Real.sqrt_one,
      ← Real.sqrt_div zero_le_one, Real.sqrt_one]
    congr 1
    field_simp
    ring
  rw [unscale, h1, scale]
  field_simp

/-- The inverse of the compression is continuous where it is defined. -/
theorem continuousOn_unscale :
    ContinuousOn (fun p : ℝ × ℝ => unscale p.1 p.2) {p | (p.1 * p.2) ^ 2 < 1} :=
  continuous_snd.continuousOn.div (by fun_prop) fun p (hp : (p.1 * p.2) ^ 2 < 1) =>
    (Real.sqrt_pos.2 (by linarith)).ne'

/-! ### Compressed families -/

variable {r d l n : ℕ}

/-- The extended first coordinates are smooth. -/
theorem contDiff_ambient (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (ambient (r := r) (d := d) w) :=
  contDiff_pi.2 fun i => contDiff_scale.comp
    ((Real.smoothTransition.contDiff.comp (ContDiff.sum fun j _ =>
      (((contDiff_apply ℝ ℝ j).comp contDiff_snd).comp contDiff_snd).mul contDiff_const)).prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst))

/-- On vectors that keep the point of the simplex the derivative of the extended first coordinates
multiplies by the derivative of the compression. -/
theorem fderiv_ambient_apply (w : Fin (l + 1) → ℝ) (x : Total r d l) (v1 : Fin r → ℝ)
    (v2 : Fin d → ℝ) :
    fderiv ℝ (ambient w) x.toAmbient (v1, v2, 0) =
      fun i => slope (ExtSimplex.stepTime w x.2.2) (x.1 i) * v1 i := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_ambient w).differentiable (by simp) _) (hasDerivAt_pi.2 fun i => ?_)
  have h1 : HasDerivAt (fun t : ℝ => x.1 i + t * v1 i) (v1 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v1 i)).const_add (x.1 i)
  have h2 := (hasDerivAt_scale (ExtSimplex.stepTime w x.2.2) (x.1 i + 0 * v1 i)).comp (0 : ℝ) h1
  simp only [zero_mul, add_zero] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [ambient, Total.toAmbient, ExtSimplex.stepTime, ExtSimplex.affine]

/-- The derivative of the extended first coordinates is injective along `ℝ^r`. -/
theorem fderiv_ambient_injective (w : Fin (l + 1) → ℝ) (x : Total r d l) (u : Fin r → ℝ)
    (h : fderiv ℝ (ambient w) x.toAmbient (u, 0, 0) = 0) : u = 0 := by
  rw [fderiv_ambient_apply] at h
  funext i
  exact (mul_eq_zero.1 (congrFun h i)).resolve_left (slope_pos _ _).ne'

/-- The compression of `ℝ^r × ℝ^d × |Δ^l|_e` is injective. -/
theorem total_injective (w : Fin (l + 1) → ℝ) :
    Function.Injective (total (r := r) (d := d) w) := by
  intro x y h
  have h2 : x.2 = y.2 := (congrArg Prod.snd h :)
  refine Prod.ext (funext fun i => scale_injective (ExtSimplex.stepTime w x.2.2) ?_) h2
  simpa [total, h2] using congrFun (congrArg Prod.fst h) i

/-- The compression of `ℝ^∞ × ℝ^d × |Δ^l|_e` is injective. -/
theorem inf_injective (w : Fin (l + 1) → ℝ) : Function.Injective (inf (d := d) w) := by
  intro x y h
  have h2 : x.2 = y.2 := (congrArg Prod.snd h :)
  refine Prod.ext (funext fun i => scale_injective (ExtSimplex.stepTime w x.2.2) ?_) h2
  simpa [inf, h2] using congrFun (congrArg Prod.fst h) i

variable {k : Fin d → ℕ} {J : ∀ i, IntSimplex (k i) l} {M : Set (Total r d l)}

/-- A compressed family is a family over the same boxes. -/
theorem isFamily_total (hM : IsFamily n J M) (w : Fin (l + 1) → ℝ) :
    IsFamily n J (total w '' M) :=
  hM.image (fun x => (total w x).1)
    (fun x _ => ⟨ambient w, contDiff_ambient w, fderiv_ambient_injective w x,
      Eventually.of_forall fun _ => rfl⟩)
    (total_injective w).injOn

/-- The vertical tangent spaces of a compressed family: the derivative of the compression in the
coordinates of `ℝ^r`, nothing in the others. -/
theorem mem_verticalSpace_total (hM : IsFamily n J M) (w : Fin (l + 1) → ℝ) {x : Total r d l}
    (hx : x ∈ M) (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (total w '' M) (total w x) ↔
      ∃ v ∈ verticalSpace M x,
        (fun i => slope (ExtSimplex.stepTime w x.2.2) (x.1 i) * v.1 i) = u.1 ∧ v.2 = u.2 := by
  have h := hM.verticalSpace_image (fun x => (total w x).1)
    (fun x _ => ⟨ambient w, contDiff_ambient w, fderiv_ambient_injective w x,
      Eventually.of_forall fun _ => rfl⟩)
    (total_injective w).injOn hx (contDiff_ambient w) (fderiv_ambient_injective w x)
    (Eventually.of_forall fun _ => rfl) u
  simp only [fderiv_ambient_apply] at h
  exact h

/-- Compressing keeps a bounded image in `ℝ^r` bounded. -/
theorem isBounded_fst_image_total (w : Fin (l + 1) → ℝ)
    (h : Bornology.IsBounded (Prod.fst '' M)) :
    Bornology.IsBounded (Prod.fst '' (total w '' M)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine le_trans ?_ (hC _ ⟨x, hx, rfl⟩)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (abs_scale_le _ _).trans (norm_le_pi_norm x.1 i)

/-- At time `1` every compressed set has bounded image in `ℝ^r`. -/
theorem isBounded_fst_image_total_one (M : Set (Total r d l)) :
    Bornology.IsBounded (Prod.fst '' (total (fun _ => 1) '' M)) := by
  refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, total, ExtSimplex.stepTime_one]
  exact abs_scale_one_le _

/-- The time of the compression is continuous on the total space. -/
theorem continuous_time (w : Fin (l + 1) → ℝ) :
    Continuous fun x : Total r d l => ExtSimplex.stepTime w x.2.2 :=
  Real.smoothTransition.continuous.comp (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul continuous_const)

/-- The inverse of the compression is continuous on its image. -/
theorem continuousOn_unscale_total (w : Fin (l + 1) → ℝ) :
    ContinuousOn (fun y : Total r d l =>
      ((fun i => unscale (ExtSimplex.stepTime w y.2.2) (y.1 i)), y.2))
      (Set.range (total w)) := by
  refine (continuousOn_pi.2 fun i => continuousOn_unscale.comp
    ((continuous_time w).prodMk ((continuous_apply i).comp continuous_fst)).continuousOn ?_).prodMk
      continuous_snd.continuousOn
  rintro _ ⟨x, rfl⟩
  exact mul_scale_sq_lt_one _ _

end CobordismLurie.Compression
