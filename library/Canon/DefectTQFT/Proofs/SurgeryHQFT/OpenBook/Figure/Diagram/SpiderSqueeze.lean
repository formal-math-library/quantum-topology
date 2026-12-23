/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Squeeze

/-!
# Squeezing the middle of a spider

The squeeze of the model with an arbitrary factor at the centre, reached by a straight homotopy
of rates.  It moves each point along its ray, keeps the order along a ray and is the identity
outside a sphere inside the tetrahedron.  The two radii are a little above those of the squeeze of
the cells, so that the coupon in any order of the vertices is where it is linear.

## Main definitions

* `DefectTQFT.MoveBall.squeezeTo`: the squeeze by the factor `l` in the proportion `r`.

## Main results

* `DefectTQFT.MoveBall.squeezeTo_eq_self`, `squeezeTo_of_inner`: outside and at the centre.
* `DefectTQFT.MoveBall.squeezeTo_injective`, `bijective_fderiv_squeezeTo`: it is a diffeomorphism.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- The square of the radius up to which the squeeze of a spider is linear. -/
def squeezeInnerSq : ℝ :=
  100 / 99 * innerRadiusSq

/-- The square of the radius from which on the squeeze of a spider is the identity. -/
def squeezeOuterSq : ℝ :=
  100 / 99 * outerRadiusSq

/-- The factor at a squared distance. -/
def rateTo (l r s : ℝ) : ℝ :=
  1 - r * (1 - l) * (50 / 49 * (1 - squeezeRate (99 / 100 * s)))

/-- **The squeeze by the factor `l`** in the proportion `r`. -/
def squeezeTo (l r : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  rateTo l r (radiusSq w) • w

variable {l r : ℝ}

theorem rateTo_zero (l s : ℝ) : rateTo l 0 s = 1 := by simp [rateTo]

theorem squeezeTo_zero (l : ℝ) (w : ℝ × ℝ × ℝ) : squeezeTo l 0 w = w := by
  simp [squeezeTo, rateTo_zero]

/-- Outside the sphere nothing moves. -/
theorem squeezeTo_eq_self (l r : ℝ) {w : ℝ × ℝ × ℝ} (h : squeezeOuterSq ≤ radiusSq w) :
    squeezeTo l r w = w := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeezeOuterSq] at h
  rw [squeezeTo, rateTo, squeezeRate, Real.smoothTransition.one_of_one_le
    ((one_le_div hd).2 (by linarith))]
  norm_num

/-- Near the centre it is linear. -/
theorem squeezeTo_of_inner (l r : ℝ) {w : ℝ × ℝ × ℝ} (h : radiusSq w ≤ squeezeInnerSq) :
    squeezeTo l r w = (1 - r * (1 - l)) • w := by
  have hd : 0 < outerRadiusSq - innerRadiusSq := by norm_num [outerRadiusSq, innerRadiusSq]
  rw [squeezeInnerSq] at h
  rw [squeezeTo, rateTo, squeezeRate, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
  norm_num

theorem rateTo_mem (hl : l ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    rateTo l r s ∈ Icc l 1 := by
  obtain ⟨h₀, h₁⟩ := squeezeRate_mem (99 / 100 * s)
  have ha : r * (1 - l) ∈ Icc 0 (1 - l) :=
    ⟨mul_nonneg hr.1 (by linarith [hl.2]), mul_le_of_le_one_left (by linarith [hl.2]) hr.2⟩
  constructor <;> unfold rateTo
  · nlinarith [ha.1, ha.2]
  · nlinarith [ha.1]

theorem monotone_rateTo (hl : l ≤ 1) (hr : 0 ≤ r) : Monotone (rateTo l r) := fun s t h => by
  have hm := monotone_squeezeRate (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 99 / 100))
  have ha : 0 ≤ r * (1 - l) := mul_nonneg hr (by linarith)
  unfold rateTo
  nlinarith

theorem contDiff_squeezeTo (l : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => squeezeTo l p.1 p.2 := by
  unfold squeezeTo rateTo
  exact (contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul (contDiff_const.mul
    (contDiff_const.sub (contDiff_squeezeRate.comp
      (contDiff_const.mul (contDiff_radiusSq.comp contDiff_snd))))))).smul
    contDiff_snd

/-- **It is injective.** -/
theorem squeezeTo_injective (hl : l ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    Injective (squeezeTo l r) := fun w w' h => by
  have hn : ∀ x : ℝ × ℝ × ℝ, 0 ≤ radiusSq x := fun x => by unfold radiusSq; positivity
  have e₂ : ∀ x,
      radiusSq (squeezeTo l r x) = rateTo l r (radiusSq x) ^ 2 * radiusSq x := fun x => by
    simp only [squeezeTo, radiusSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hp : ∀ s, 0 < rateTo l r s := fun s => hl.1.trans_le (rateTo_mem hl hr s).1
  have mono : ∀ {s t : ℝ}, 0 ≤ s → s < t → rateTo l r s ^ 2 * s < rateTo l r t ^ 2 * t :=
    fun {s t} hs hst => (mul_lt_mul_of_pos_left hst (pow_pos (hp s) 2)).trans_le
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hp s).le (monotone_rateTo hl.2 hr.1 hst.le) 2) (hs.trans hst.le))
  have hR := congrArg radiusSq h
  rw [e₂, e₂] at hR
  have e : radiusSq w = radiusSq w' := by
    rcases lt_trichotomy (radiusSq w) (radiusSq w') with hlt | he | hlt
    exacts [absurd hR (mono (hn w) hlt).ne, he, absurd hR.symm (mono (hn w') hlt).ne]
  simp only [squeezeTo, e] at h
  exact smul_right_injective _ (hp _).ne' h

/-- **It is an immersion.** -/
theorem bijective_fderiv_squeezeTo (hl : l ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (w : ℝ × ℝ × ℝ) : Bijective (fderiv ℝ (squeezeTo l r) w) := by
  have hg : ContDiff ℝ ∞ (rateTo l r) := by
    unfold rateTo
    exact contDiff_const.sub (contDiff_const.mul
      (contDiff_const.mul (contDiff_const.sub
        (contDiff_squeezeRate.comp (contDiff_const.mul contDiff_id)))))
  set g := rateTo l r (radiusSq w)
  set d := deriv (rateTo l r) (radiusSq w)
  have hv : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (squeezeTo l r) w v =
      g • v + (d * (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2))) • w := fun v => by
    have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have h₁ : HasDerivAt (fun t : ℝ => squeezeTo l r (w + t • v))
        (fderiv ℝ (squeezeTo l r) w v) 0 :=
      ((((contDiff_squeezeTo l).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) w).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hq : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * (a * b)) 0 := fun a b => by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a |>.fun_pow 2).congr_deriv ?_
      simp
      ring
    have hs : HasDerivAt (fun t : ℝ => radiusSq (w + t • v))
        (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2)) 0 := by
      refine (((hq w.1 v.1).add (hq w.2.1 v.2.1)).add (hq w.2.2 v.2.2)).congr_deriv ?_
      ring
    refine h₁.unique ((((hg.differentiable (by simp) (radiusSq w)).hasDerivAt
      |>.comp_of_eq 0 hs (by simp)).smul hline).congr_deriv ?_)
    simp [g, d]
  have hg₀ : 0 < g := hl.1.trans_le (rateTo_mem hl hr _).1
  have hd : 0 ≤ d * radiusSq w :=
    mul_nonneg (monotone_rateTo hl.2 hr.1).deriv_nonneg (by unfold radiusSq; positivity)
  refine ⟨?_, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (squeezeTo l r) w : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)) ?_⟩ <;>
  · refine (injective_iff_map_eq_zero _).2 fun v hv₀ => ?_
    replace hv₀ := (hv v).symm.trans hv₀
    set a := d * (2 * (w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2)) with ha
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv₀
    obtain ⟨h₁, h₂, h₃⟩ := hv₀
    have : a * (g + 2 * (d * radiusSq w)) = 0 := by
      rw [radiusSq]
      linear_combination (2 * d * w.1) * h₁ + (2 * d * w.2.1) * h₂ + (2 * d * w.2.2) * h₃ + g * ha
    have ha₀ := (mul_eq_zero.1 this).resolve_right (by linarith)
    simp only [ha₀, zero_mul, add_zero, mul_eq_zero, hg₀.ne', false_or] at h₁ h₂ h₃
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

end DefectTQFT.MoveBall

end
