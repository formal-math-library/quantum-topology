/-
The radial profile and the frame of a disc with an exact collar.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Discs with an exact collar

The plane is mapped into the closed unit disc radially: identically near the origin, onto the unit
circle outside it.  A frame of the plane is carried along by a linear change which is the identity
near the origin and outside makes the squared radius and the angle grow at unit rate.  So outside
the unit circle the picture only sees the direction: it is a product of the circle with the squared
radius.  Orthogonal maps commute with both changes.

## Main definitions

* `FusionFieldTheory.RotationSphere.shrink`: the radial map.
* `FusionFieldTheory.RotationSphere.collarFrame`: the change of frames.

## Main results

* `FusionFieldTheory.RotationSphere.fderiv_shrink_collarFrame`: on the collar the changed frame is
  moved to its part across the radius.
* `FusionFieldTheory.RotationSphere.dot_collarFrame`: and its last time is its part along it.
-/

open Matrix Set
open scoped ContDiff Topology

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The product of two vectors of the plane by coordinates. -/
theorem dot_two (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- An orthogonal matrix keeps products. -/
theorem dot_mulVec_mulVec (R : orthogonalGroup (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
    (mem_orthogonalGroup_iff' (Fin 2) ℝ).1 R.2, one_mulVec]

/-- The squared radius of the profile: one near the origin, the argument from one on. -/
def profile (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) * (t - 1) + 1

/-- The profile is positive. -/
theorem profile_pos (t : ℝ) : 0 < profile t := by
  have h₀ := Real.smoothTransition.nonneg (2 * t - 1)
  have h₁ := Real.smoothTransition.le_one (2 * t - 1)
  rw [profile]
  rcases le_or_gt (2 * t - 1) 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · nlinarith

/-- From one on the profile is the argument. -/
theorem profile_eq {t : ℝ} (h : 1 ≤ t) : profile t = t := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is at least the argument. -/
theorem le_profile (t : ℝ) : t ≤ profile t := by
  rcases le_total 1 t with h | h
  · exact (profile_eq h).ge
  · have := Real.smoothTransition.le_one (2 * t - 1)
    rw [profile]
    nlinarith

/-- The radial factor. -/
def radialScale (t : ℝ) : ℝ := (√(profile t))⁻¹

/-- The radial factor is smooth. -/
theorem contDiff_radialScale : ContDiff ℝ ∞ radialScale := by
  have h : ContDiff ℝ ∞ profile := by
    unfold profile
    exact ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).mul (contDiff_id.sub contDiff_const)).add contDiff_const
  exact (h.sqrt fun t ↦ (profile_pos t).ne').inv fun t ↦
    (Real.sqrt_pos.2 (profile_pos t)).ne'

/-- The radial factor is positive. -/
theorem radialScale_pos (t : ℝ) : 0 < radialScale t :=
  inv_pos.2 (Real.sqrt_pos.2 (profile_pos t))

/-- From one on the radial factor is the inverse of the root. -/
theorem radialScale_eq {t : ℝ} (h : 1 ≤ t) : radialScale t = (√t)⁻¹ := by
  rw [radialScale, profile_eq h]

/-- The plane shrunk radially into the closed unit disc. -/
def shrink (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  radialScale (u ⬝ᵥ u) • u

/-- The shrunk plane lies in the closed unit disc. -/
theorem dot_shrink_le_one (u : Fin 2 → ℝ) : shrink u ⬝ᵥ shrink u ≤ 1 := by
  have hp := profile_pos (u ⬝ᵥ u)
  rw [shrink, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, radialScale,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_le_one₀ hp]
  exact le_profile _

/-- On the collar only the direction is kept. -/
theorem shrink_collar {u : Fin 2 → ℝ} (h : 1 ≤ u ⬝ᵥ u) : shrink u = (√(u ⬝ᵥ u))⁻¹ • u := by
  rw [shrink, radialScale_eq h]

/-- Points of the same radius are determined by their shrunk points. -/
theorem eq_of_shrink_eq {u v : Fin 2 → ℝ} (h : u ⬝ᵥ u = v ⬝ᵥ v) (e : shrink u = shrink v) :
    u = v := by
  rw [shrink, shrink, h] at e
  exact smul_right_injective _ (radialScale_pos _).ne' e

/-- Shrinking commutes with orthogonal maps. -/
theorem shrink_mulVec (R : orthogonalGroup (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    shrink (R.1 *ᵥ u) = R.1 *ᵥ shrink u := by
  rw [shrink, shrink, dot_mulVec_mulVec, mulVec_smul]

/-- Shrinking is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  have hd : ContDiff ℝ ∞ fun u : Fin 2 → ℝ ↦ u ⬝ᵥ u := by simp only [dot_two]; fun_prop
  exact (contDiff_radialScale.comp hd).smul contDiff_id

/-- The derivative of shrinking. -/
theorem fderiv_shrink_apply (u v : Fin 2 → ℝ) :
    fderiv ℝ shrink u v =
      radialScale (u ⬝ᵥ u) • v + (deriv radialScale (u ⬝ᵥ u) * (2 * (u ⬝ᵥ v))) • u := by
  let A : ∀ i : Fin 2, (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hA : ∀ i, HasFDerivAt (fun w : Fin 2 → ℝ ↦ w i) (A i) u := fun i ↦ hasFDerivAt_apply i u
  have hd : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w ⬝ᵥ w)
      ((u 0 • A 0 + u 0 • A 0) + (u 1 • A 1 + u 1 • A 1)) u := by
    have e : (fun w : Fin 2 → ℝ ↦ w ⬝ᵥ w) = fun w ↦ w 0 * w 0 + w 1 * w 1 :=
      funext fun w ↦ dot_two w w
    rw [e]
    exact ((hA 0).mul (hA 0)).add ((hA 1).mul (hA 1))
  have hs := (HasDerivAt.comp_hasFDerivAt (f := fun w : Fin 2 → ℝ ↦ w ⬝ᵥ w) u
    (contDiff_radialScale.differentiable (by simp) _).hasDerivAt hd).smul (hasFDerivAt_id u)
  rw [show fderiv ℝ shrink u = _ from hs.fderiv]
  simp [A]
  module

/-- On the collar the derivative of the radial factor. -/
theorem deriv_radialScale {t : ℝ} (h : 1 < t) : deriv radialScale t = -(1 / (2 * √t)) / t := by
  have ht : (0 : ℝ) < t := one_pos.trans h
  have he : radialScale =ᶠ[𝓝 t] fun x ↦ (√x)⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds h) fun x hx ↦ radialScale_eq (le_of_lt hx)
  have hd : HasDerivAt (fun x ↦ (√x)⁻¹) (-(1 / (2 * √t)) / √t ^ 2) t :=
    (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  rw [he.deriv_eq, hd.deriv, Real.sq_sqrt ht.le]

/-- The change of the frame across the radius. -/
def frameWidth (t : ℝ) : ℝ := √(max t 1)

/-- The correction of the frame along the radius. -/
def frameStretch (t : ℝ) : ℝ := (1 / (2 * √(max t (1 / 4))) - frameWidth t) / max t (1 / 4)

/-- The width of the frame is positive. -/
theorem frameWidth_pos (t : ℝ) : 0 < frameWidth t :=
  Real.sqrt_pos.2 (lt_max_of_lt_right one_pos)

/-- Along the radius the frame keeps a positive size. -/
theorem frameWidth_add_stretch_pos (t : ℝ) : 0 < frameWidth t + frameStretch t * t := by
  rcases le_total t (1 / 4) with h | h
  · have hz : frameStretch t = 0 := by
      rw [frameStretch, frameWidth, max_eq_right h, max_eq_right (h.trans (by norm_num)),
        Real.sqrt_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    simp [hz, frameWidth_pos]
  · have hp : (0 : ℝ) < t := by linarith
    rw [frameStretch, max_eq_left h, div_mul_cancel₀ _ hp.ne', add_sub_cancel]
    exact one_div_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 hp))

/-- The frame at a point of the plane changed so that it is constant along the collar. -/
def collarFrame (u v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  frameWidth (u ⬝ᵥ u) • v + (frameStretch (u ⬝ᵥ u) * (u ⬝ᵥ v)) • u

/-- The change of frames is continuous. -/
theorem continuous_collarFrame :
    Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ collarFrame z.1 z.2 := by
  have hu : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.1 ⬝ᵥ z.1 := by
    simp only [dot_two]; fun_prop
  have hv : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.1 ⬝ᵥ z.2 := by
    simp only [dot_two]; fun_prop
  have hw := (hu.max (continuous_const (y := (1 : ℝ)))).sqrt
  have hm := hu.max (continuous_const (y := (1 / 4 : ℝ)))
  have hne : ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), max (z.1 ⬝ᵥ z.1) (1 / 4) ≠ 0 := fun z ↦
    (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  exact (hw.smul continuous_snd).add (((((continuous_const.div (continuous_const.mul hm.sqrt)
    fun z ↦ (mul_pos two_pos (Real.sqrt_pos.2 (lt_max_of_lt_right
      (by norm_num : (0 : ℝ) < 1 / 4)))).ne').sub hw).div hm hne).mul hv).smul continuous_fst)

/-- The change of frames is linear. -/
theorem collarFrame_sum (u : Fin 2 → ℝ) (c : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) :
    collarFrame u (∑ i, c i • f i) = ∑ i, c i • collarFrame u (f i) := by
  simp only [collarFrame, Fin.sum_univ_two, dotProduct_add, dotProduct_smul, smul_eq_mul]
  module

/-- The change of frames keeps independence. -/
theorem linearIndependent_collarFrame (u : Fin 2 → ℝ) {f : Fin 2 → Fin 2 → ℝ}
    (hf : LinearIndependent ℝ f) : LinearIndependent ℝ fun j ↦ collarFrame u (f j) := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ Fintype.linearIndependent_iff.1 hf c ?_
  rw [← collarFrame_sum] at hc
  generalize ∑ i, c i • f i = v at hc ⊢
  have hu : u ⬝ᵥ v = 0 := by
    have h := congrArg (u ⬝ᵥ ·) hc
    simp only [collarFrame, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
    exact (mul_eq_zero.1 (show (frameWidth (u ⬝ᵥ u) + frameStretch (u ⬝ᵥ u) * (u ⬝ᵥ u)) *
      (u ⬝ᵥ v) = 0 by linear_combination h)).resolve_left (frameWidth_add_stretch_pos _).ne'
  rw [collarFrame, hu, mul_zero, zero_smul, add_zero] at hc
  exact (smul_eq_zero.1 hc).resolve_left (frameWidth_pos _).ne'

/-- The change of frames commutes with orthogonal maps. -/
theorem collarFrame_mulVec (R : orthogonalGroup (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    collarFrame (R.1 *ᵥ u) (R.1 *ᵥ v) = R.1 *ᵥ collarFrame u v := by
  simp only [collarFrame, dot_mulVec_mulVec, mulVec_add, mulVec_smul]

/-- **Along the collar the changed frame grows the squared radius at the rate of its part along
the radius.** -/
theorem dot_collarFrame {u : Fin 2 → ℝ} (h : 1 ≤ u ⬝ᵥ u) (v : Fin 2 → ℝ) :
    2 * (u ⬝ᵥ collarFrame u v) = (√(u ⬝ᵥ u))⁻¹ * (u ⬝ᵥ v) := by
  have hp : (0 : ℝ) < u ⬝ᵥ u := one_pos.trans_le h
  have hs := Real.sqrt_pos.2 hp
  simp only [collarFrame, frameWidth, frameStretch, dotProduct_add, dotProduct_smul, smul_eq_mul,
    max_eq_left h, max_eq_left ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans h)]
  field_simp
  ring

/-- **Along the collar the changed frame is moved to its part across the radius.** -/
theorem fderiv_shrink_collarFrame {u : Fin 2 → ℝ} (h : 1 < u ⬝ᵥ u) (v : Fin 2 → ℝ) :
    fderiv ℝ shrink u (collarFrame u v) = v - ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  have hp : (0 : ℝ) < u ⬝ᵥ u := one_pos.trans h
  have hs := Real.sqrt_pos.2 hp
  rw [fderiv_shrink_apply, dot_collarFrame h.le, radialScale_eq h.le, deriv_radialScale h]
  simp only [collarFrame, frameWidth, frameStretch, max_eq_left h.le,
    max_eq_left ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans h.le)]
  match_scalars
  · field_simp
  · field_simp
    ring

end FusionFieldTheory.RotationSphere
