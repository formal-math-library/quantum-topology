/-
The round closure of a box carried to the belt by an ambient isotopy.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Stadium
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Skein.Wall.SmoothInverse
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The round closure is the bent one

A box of the half plane turned about the axis, the height of the cube giving the angle, is the
round closure of the cube.  It is carried to the bent closure by an isotopy of space with compact
support: the angle is first made the linear one, then the angle, the radius and the centre are
mixed with those of the belt, and the picture is laid into the plane of the centres.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.boxMap`: the round closure.
* `DefectTQFT.SurgeryHQFT.OpenBook.IsBox`: the conditions on its data.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.IsBox.exists_straighten`: the isotopy.
-/

open scoped ContDiff Topology
open Real Set Filter Function Manifold

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- The round closure: the point `(x, y)` of the square at the height `z` goes to the radius
`R - b * y`, the height `μ * (x - 1 / 2)` and the turn `τ z`. -/
def boxMap (R b μ : ℝ) (τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((R - b * p.2.1) * cos (2 * π * τ p.2.2), (R - b * p.2.1) * sin (2 * π * τ p.2.2),
    μ * (p.1 - 1 / 2))

/-- The conditions on a round closure: the box avoids the axis, and time runs back smoothly, one
turn over the height `4`. -/
structure IsBox (R b μ : ℝ) (τ : ℝ → ℝ) : Prop where
  pos : 0 < b
  lt : b < R
  scale_pos : 0 < μ
  contDiff : ContDiff ℝ ∞ τ
  deriv_neg : ∀ z, deriv τ z < 0
  add_four : ∀ z, τ (z + 4) = τ z - 1

/-- The angle mixed from that of the round closure, in the proportion `a`, with `mixedAngle c`. -/
def sweepAngle (τ : ℝ → ℝ) (a c u : ℝ) : ℝ :=
  (1 - a) * (2 * π * τ u) + a * mixedAngle c u

/-- The radius mixed in the proportion `c`. -/
def sweepRadius (R b c y : ℝ) : ℝ :=
  (1 - c) * (R - b * y) + c * (1 - y)

/-- The stages between the round closure and the bent one, before laying down. -/
def sweep (R b μ : ℝ) (τ : ℝ → ℝ) (a c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (sweepRadius R b c p.2.1 * cos (sweepAngle τ a c p.2.2),
    sweepRadius R b c p.2.1 * sin (sweepAngle τ a c p.2.2) + 4 * c * centreShift p.2.2,
    ((1 - c) * μ + c) * (p.1 - 1 / 2))

/-- Laying the picture into the plane of the centres, in the proportion `c`. -/
def tilt (c : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - c) * q.1 + c * (1 / 2 + q.2.2), (1 - c) * q.2.1 + c * (1 / 2 - q.1 / 2),
    (1 - c) * q.2.2 + c * (1 / 2 - q.2.1 / 16))

theorem tilt_zero (q : ℝ × ℝ × ℝ) : tilt 0 q = q := by
  simp [tilt]

theorem tilt_injective {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : Injective (tilt c) := by
  intro q q' h
  simp only [tilt, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hd : 0 < (1 - c) ^ 3 + c ^ 3 / 32 := by
    rcases hc.2.lt_or_eq with h | rfl
    · have := pow_pos (sub_pos.2 h) 3
      have := pow_nonneg hc.1 3
      linarith
    · norm_num
  have k₁ : ((1 - c) ^ 3 + c ^ 3 / 32) * (q.1 - q'.1) = 0 := by
    linear_combination (1 - c) ^ 2 * h₁ - (c ^ 2 / 16) * h₂ - c * (1 - c) * h₃
  have e₁ : q.1 = q'.1 := sub_eq_zero.1 ((mul_eq_zero.1 k₁).resolve_left hd.ne')
  rcases hc.2.lt_or_eq with h | rfl
  · have h' := (sub_pos.2 h).ne'
    have e₂ : q.2.1 = q'.2.1 := by
      rw [e₁] at h₂
      exact mul_left_cancel₀ h' (by linarith)
    refine Prod.ext e₁ (Prod.ext e₂ ?_)
    rw [e₂] at h₃
    exact mul_left_cancel₀ h' (by linarith)
  · exact Prod.ext e₁ (Prod.ext (by linarith) (by linarith))

theorem contDiff_tilt : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => tilt x.1 x.2 := by
  unfold tilt
  fun_prop

/-- The sweep at the end is the bent closure. -/
theorem tilt_sweep_one (R b μ : ℝ) (τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    tilt 1 (sweep R b μ τ 1 1 p) = stadium p := by
  simp only [tilt, sweep, sweepRadius, sweepAngle, stadium, swept, sub_self, zero_mul, zero_add,
    one_mul, Prod.mk.injEq]
  ring_nf
  simp

theorem sweep_zero (R b μ : ℝ) (τ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    sweep R b μ τ 0 0 p = boxMap R b μ τ p := by
  simp [sweep, sweepRadius, sweepAngle, boxMap]

variable {R b μ : ℝ} {τ : ℝ → ℝ}

theorem mixedAngle_add_four (c u : ℝ) : mixedAngle c (u + 4) = mixedAngle c u - 2 * π := by
  rw [show u + 4 = u + 2 + 2 by ring, mixedAngle_add_two, mixedAngle_add_two]
  ring

/-- At every parameter the signs are those of a representative in the middle. -/
theorem exists_middle (c u : ℝ) : ∃ v ∈ Ico (-(1 / 2) : ℝ) (3 / 2),
    cos (bend u) * cos (mixedAngle c u) = cos (bend v) * cos (mixedAngle c v) ∧
      deriv bend u = deriv bend v := by
  have h2 : (0 : ℝ) < 2 := two_pos
  refine ⟨toIcoMod h2 (-(1 / 2)) u, ⟨(toIcoMod_mem_Ico h2 _ u).1,
    (toIcoMod_mem_Ico h2 _ u).2.trans_eq (by norm_num)⟩, ?_, ?_⟩
  · have hp : Periodic (fun v => cos (bend v) * cos (mixedAngle c v)) 2 := fun v => by
      simp only [bend_add_two, mixedAngle_add_two, cos_sub_pi, neg_mul_neg]
    rw [toIcoMod, zsmul_eq_mul]
    exact ((hp.sub_int_mul_eq _).symm :)
  · rw [toIcoMod, zsmul_eq_mul]
    exact ((Periodic.sub_int_mul_eq (f := deriv bend) deriv_bend_add_two _).symm :)

theorem hasDerivAt_mixedAngle (c u : ℝ) :
    HasDerivAt (mixedAngle c) ((1 - c) * -(π / 2) + c * deriv bend u) u := by
  have h₁ : HasDerivAt (fun v => -(π / 2) * (v - 1 / 2)) (-(π / 2)) u :=
    (((hasDerivAt_id u).sub_const (1 / 2)).const_mul (-(π / 2))).congr_deriv (by ring)
  exact (h₁.const_mul (1 - c)).add
    ((contDiff_bend.differentiable (by simp) u).hasDerivAt.const_mul c)

namespace IsBox

variable (hB : IsBox R b μ τ)

include hB

theorem sweepRadius_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    0 < sweepRadius R b c y := by
  have h₁ : 0 < R - b * y := by nlinarith [hB.pos, hB.lt, hy.2]
  rcases hc.1.lt_or_eq with h | rfl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) h₁.le)
      (mul_pos h (sub_pos.2 hy.2))
  · simpa [sweepRadius] using h₁

theorem hasDerivAt_sweepAngle (a c u : ℝ) :
    HasDerivAt (sweepAngle τ a c)
      ((1 - a) * (2 * π * deriv τ u) + a * ((1 - c) * -(π / 2) + c * deriv bend u)) u :=
  (((hB.contDiff.differentiable (by simp) u).hasDerivAt.const_mul (2 * π)).const_mul (1 - a)).add
    ((hasDerivAt_mixedAngle c u).const_mul a)

theorem deriv_sweepAngle_neg_zero {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    deriv (sweepAngle τ a 0) u < 0 := by
  rw [(hB.hasDerivAt_sweepAngle a 0 u).deriv]
  have h := mul_pos (mul_pos two_pos pi_pos) (neg_pos.2 (hB.deriv_neg u))
  rcases ha.2.lt_or_eq with h' | rfl
  · nlinarith [mul_pos (sub_pos.2 h') h, mul_nonneg ha.1 pi_pos.le]
  · nlinarith [pi_pos]

theorem sweepAngle_add_four (a c u : ℝ) :
    sweepAngle τ a c (u + 4) = sweepAngle τ a c u - 2 * π := by
  simp only [sweepAngle, hB.add_four, mixedAngle_add_four]
  ring

theorem periodic_sweep (μ' a c : ℝ) (x y : ℝ) :
    Periodic (fun u => sweep R b μ' τ a c (x, y, u)) 4 := fun u => by
  simp only [sweep, hB.sweepAngle_add_four, centreShift_add_four, cos_sub_two_pi, sin_sub_two_pi]

theorem periodic_boxMap (x y : ℝ) : Periodic (fun u => boxMap R b μ τ (x, y, u)) 4 := fun u => by
  simpa only [sweep_zero] using hB.periodic_sweep μ 0 0 x y u

/-- The parameters of one point of a stage differ by whole periods. -/
theorem exists_of_sweep_eq {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hac : c = 0 ∨ a = 1) {p p' : ℝ × ℝ × ℝ} (hy : p.2.1 ∈ Ico (0 : ℝ) 1)
    (hy' : p'.2.1 ∈ Ico (0 : ℝ) 1) (h : sweep R b μ τ a c p = sweep R b μ τ a c p') :
    p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ ∃ k : ℤ, p'.2.2 = p.2.2 + k * 4 := by
  simp only [sweep, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hκ : (1 - c) * μ + c ≠ 0 := by
    rcases hc.1.lt_or_eq with h | rfl
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) hB.scale_pos.le) h).ne'
    · simpa using hB.scale_pos.ne'
  have hr := hB.sweepRadius_pos hc hy
  have hr' := hB.sweepRadius_pos hc hy'
  have hk : sweepRadius R b c p.2.1 = sweepRadius R b c p'.2.1 ∧
      ∃ k : ℤ, p'.2.2 = p.2.2 + k * 4 := by
    rcases hac with rfl | rfl
    · set β := sweepAngle τ a 0 with hβ
      simp only [mul_zero, zero_mul, add_zero] at h₂
      have hsq : sweepRadius R b 0 p.2.1 ^ 2 = sweepRadius R b 0 p'.2.1 ^ 2 := by
        linear_combination
          (sweepRadius R b 0 p.2.1 * cos (β p.2.2) + sweepRadius R b 0 p'.2.1 * cos (β p'.2.2)) *
              h₁ +
            (sweepRadius R b 0 p.2.1 * sin (β p.2.2) + sweepRadius R b 0 p'.2.1 * sin (β p'.2.2)) *
              h₂ -
            sweepRadius R b 0 p.2.1 ^ 2 * cos_sq_add_sin_sq (β p.2.2) +
            sweepRadius R b 0 p'.2.1 ^ 2 * cos_sq_add_sin_sq (β p'.2.2)
      have hrr : sweepRadius R b 0 p.2.1 = sweepRadius R b 0 p'.2.1 :=
        (sq_eq_sq₀ hr.le hr'.le).1 hsq
      rw [← hrr] at h₁ h₂
      have hc' := mul_left_cancel₀ hr.ne' h₁
      have hs' := mul_left_cancel₀ hr.ne' h₂
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc' hs')
      have hper : β (p.2.2 + (k : ℝ) * 4) = β p.2.2 - (k : ℝ) * (2 * π) := by
        have hp : Periodic (fun u => β u + u * (π / 2)) 4 := fun u => by
          simp only [hβ, hB.sweepAngle_add_four]
          ring
        have := hp.int_mul k p.2.2
        linarith
      have hanti : StrictAnti β := strictAnti_of_deriv_neg (hB.deriv_sweepAngle_neg_zero ha)
      exact ⟨hrr, k, hanti.injective (by rw [hper]; linarith)⟩
    · simp only [sweepAngle, sub_self, zero_mul, one_mul, zero_add] at h₁ h₂
      exact exists_of_swept_eq hc hr hr' (Prod.ext h₁ h₂)
  refine ⟨by linarith [mul_left_cancel₀ hκ h₃], ?_, hk.2⟩
  have hs : 0 < (1 - c) * b + c := by
    rcases hc.1.lt_or_eq with h | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) hB.pos.le) h
    · simpa using hB.pos
  refine mul_left_cancel₀ hs.ne' ?_
  simp only [sweepRadius] at hk
  linarith [hk.1]

/-- The plane part of a stage turns the one way. -/
theorem turning_neg {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hac : c = 0 ∨ a = 1) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    r * deriv (sweepAngle τ a c) u - 4 * c * (cos (bend u) * cos (sweepAngle τ a c u)) < 0 := by
  rcases hac with rfl | rfl
  · simpa using mul_neg_of_pos_of_neg hr (hB.deriv_sweepAngle_neg_zero ha u)
  · have e : sweepAngle τ 1 c = mixedAngle c := by
      funext v
      simp [sweepAngle]
    rw [e, (hasDerivAt_mixedAngle c u).deriv]
    obtain ⟨v, hv, he, he'⟩ := exists_middle c u
    rw [he, he']
    have hn := cos_bend_mul_cos_mixedAngle_nonneg hc (u := v) ⟨hv.1, by linarith [hv.2]⟩
    have hb := deriv_bend_nonpos v
    rcases hc.2.lt_or_eq with h | rfl
    · have hsum : (1 - c) * -(π / 2) + c * deriv bend v < 0 := by
        nlinarith [mul_pos (sub_pos.2 h) pi_pos, mul_nonpos_of_nonneg_of_nonpos hc.1 hb]
      nlinarith [mul_neg_of_pos_of_neg hr hsum, mul_nonneg hc.1 hn]
    · rw [mixedAngle_one]
      simp only [sub_self, zero_mul, zero_add, one_mul, mul_one]
      rcases hv.1.lt_or_eq with h | rfl
      · nlinarith [mul_pos (cos_bend_pos ⟨h, hv.2⟩) (cos_bend_pos ⟨h, hv.2⟩),
          mul_nonpos_of_nonneg_of_nonpos hr.le hb]
      · have hd : deriv bend (-(1 / 2)) = deriv bend (3 / 2) := by
          rw [← deriv_bend_add_two (-(1 / 2))]
          norm_num
        rw [← mixedAngle_one, mixedAngle_neg_half, cos_pi_div_two, hd]
        simpa using mul_neg_of_pos_of_neg hr deriv_bend_three_halves

omit hB in
theorem contDiff_sweep (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => sweep R b μ τ x.1.1 x.1.2 x.2 := by
  have h₁ : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => centreShift x.2.2.2 :=
    contDiff_centreShift.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h₂ : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => bend x.2.2.2 :=
    contDiff_bend.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h₃ : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => τ x.2.2.2 :=
    hτ.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  simp only [sweep, sweepRadius, sweepAngle, mixedAngle]
  fun_prop

theorem hasFDerivAt_sweep (a c : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (sweep R b μ τ a c) L p ∧ ∀ v,
      L v = (-((1 - c) * b + c) * v.2.1 * cos (sweepAngle τ a c p.2.2) -
          sweepRadius R b c p.2.1 * sin (sweepAngle τ a c p.2.2) *
            deriv (sweepAngle τ a c) p.2.2 * v.2.2,
        -((1 - c) * b + c) * v.2.1 * sin (sweepAngle τ a c p.2.2) +
          (sweepRadius R b c p.2.1 * cos (sweepAngle τ a c p.2.2) *
            deriv (sweepAngle τ a c) p.2.2 - 4 * c * cos (bend p.2.2)) * v.2.2,
        ((1 - c) * μ + c) * v.1) := by
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hr := (((h2.const_mul b).const_sub R).const_mul (1 - c)).add
    ((h2.const_sub 1).const_mul c)
  have hβ := (hB.hasDerivAt_sweepAngle a c p.2.2).differentiableAt.hasDerivAt
  have hcos := hβ.cos.comp_hasFDerivAt p h3
  have hsin := hβ.sin.comp_hasFDerivAt p h3
  have he := ((hasDerivAt_centreShift p.2.2).comp_hasFDerivAt p h3).const_mul (4 * c)
  have hx := ((hasFDerivAt_fst (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).sub_const
    (1 / 2)).const_mul ((1 - c) * μ + c)
  refine ⟨_, (hr.mul hcos).prodMk (((hr.mul hsin).add he).prodMk hx), fun v => ?_⟩
  simp [sweepRadius]
  refine ⟨?_, ?_⟩ <;> ring

theorem injective_fderiv_tilt_sweep {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hac : c = 0 ∨ a = 1) {p : ℝ × ℝ × ℝ} (hy : p.2.1 ∈ Ico (0 : ℝ) 1) :
    Injective (fderiv ℝ (fun q => tilt c (sweep R b μ τ a c q)) p) := by
  obtain ⟨L, hL, hLv⟩ := hB.hasFDerivAt_sweep a c p
  have hT : DifferentiableAt ℝ (tilt c) (sweep R b μ τ a c p) :=
    ((contDiff_tilt.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  have hTinj : Injective (fderiv ℝ (tilt c) (sweep R b μ τ a c p)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hlin : HasFDerivAt (fun t : ℝ => tilt c (sweep R b μ τ a c p + t • v))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (tilt c v - tilt c 0)) 0 := by
      refine ((ContinuousLinearMap.id ℝ ℝ).smulRight (tilt c v - tilt c 0)).hasFDerivAt.const_add
        (tilt c (sweep R b μ τ a c p)) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [tilt, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    have hline : HasDerivAt (fun t : ℝ => sweep R b μ τ a c p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (sweep R b μ τ a c p)
    have h1 := hT.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h2 : HasDerivAt (tilt c ∘ fun t : ℝ => sweep R b μ τ a c p + t • v)
        (tilt c v - tilt c 0) 0 := hlin.hasDerivAt.congr_deriv (by simp)
    rw [h1.unique h2] at hv
    exact tilt_injective hc (sub_eq_zero.1 hv)
  rw [show (fun q => tilt c (sweep R b μ τ a c q)) = tilt c ∘ sweep R b μ τ a c from rfl,
    fderiv_comp p hT hL.differentiableAt, hL.fderiv]
  refine hTinj.comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  change L v = 0 at hv
  rw [hLv] at hv
  simp only [Prod.mk_eq_zero] at hv
  obtain ⟨e₁, e₂, e₃⟩ := hv
  set r := sweepRadius R b c p.2.1
  set β := sweepAngle τ a c p.2.2
  set β' := deriv (sweepAngle τ a c) p.2.2
  have k : v.2.2 * (r * β' - 4 * c * (cos (bend p.2.2) * cos β)) = 0 := by
    linear_combination cos β * e₂ - sin β * e₁ -
      r * β' * v.2.2 * cos_sq_add_sin_sq β
  have h22 : v.2.2 = 0 :=
    (mul_eq_zero.1 k).resolve_right (hB.turning_neg ha hc hac (hB.sweepRadius_pos hc hy) _).ne
  have hs : (1 - c) * b + c ≠ 0 := by
    rcases hc.1.lt_or_eq with h | rfl
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) hB.pos.le) h).ne'
    · simpa using hB.pos.ne'
  have hκ : (1 - c) * μ + c ≠ 0 := by
    rcases hc.1.lt_or_eq with h | rfl
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc.2) hB.scale_pos.le) h).ne'
    · simpa using hB.scale_pos.ne'
  have h21 : v.2.1 = 0 := by
    rw [h22] at e₁ e₂
    refine (mul_eq_zero.1 (?_ : ((1 - c) * b + c) * v.2.1 = 0)).resolve_left hs
    linear_combination (-cos β) * e₁ - sin β * e₂ -
      ((1 - c) * b + c) * v.2.1 * cos_sq_add_sin_sq β
  exact Prod.ext ((mul_eq_zero.1 e₃).resolve_left hκ) (Prod.ext h21 h22)

theorem surjective : Surjective τ := by
  have hper : Periodic (fun z => τ z + z / 4) 4 := fun z => by
    simp only [hB.add_four]
    ring
  have hk : ∀ k : ℤ, τ ((k : ℝ) * 4) = τ 0 - k := fun k => by
    have := hper.int_mul k 0
    simp only [zero_add] at this
    linarith
  refine fun t => mem_range_of_exists_le_of_exists_ge hB.contDiff.continuous ?_ ?_
  · exact ⟨((⌈τ 0 - t⌉ : ℤ) : ℝ) * 4, by rw [hk]; linarith [Int.le_ceil (τ 0 - t)]⟩
  · exact ⟨((⌊τ 0 - t⌋ : ℤ) : ℝ) * 4, by rw [hk]; linarith [Int.floor_le (τ 0 - t)]⟩

theorem exists_timeInv : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, τ (g t) = t) ∧
    ∀ z, g (τ z) = z := by
  obtain ⟨g, -, -, hg, h₁, h₂, -⟩ :=
    Skein.KRel.exists_contDiff_inverse hB.contDiff (fun z => (hB.deriv_neg z).ne) hB.surjective
  exact ⟨g, hg, h₁, h₂⟩

/-- **The round closure is carried to the bent one by an isotopy with compact support.** -/
theorem exists_straighten {y₁ : ℝ} (hy₁ : y₁ < 1) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Θ ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2.1 ∈ Icc (0 : ℝ) y₁ →
        (fun q => Θ 1 (boxMap R b μ τ q)) =ᶠ[𝓝 p] stadium := by
  obtain ⟨g, hg, hτg, hgτ⟩ := hB.exists_timeInv
  have hgint : ∀ (t : ℝ) (k : ℤ), g (t + k) = g t - k * 4 := fun t k => by
    have hper : Periodic (fun z => τ z + z / 4) 4 := fun z => by
      simp only [hB.add_four]
      ring
    have := hper.sub_int_mul_eq (x := g t) k
    rw [hτg] at this
    conv_lhs => rw [show t + k = τ (g t - k * 4) by linarith]
    exact hgτ _
  let A : ℝ → ℝ := fun s => smoothTransition (2 * s)
  let Cc : ℝ → ℝ := fun s => smoothTransition (2 * s - 1)
  let inv : ℝ × ℝ × ℝ → ℝ → ℝ × ℝ × ℝ := fun q θ =>
    (q.2.2 / μ + 1 / 2, (R - ‖Complex.mk q.1 q.2.1‖) / b, g (θ / (2 * π)))
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s q =>
    tilt (Cc s) (sweep R b μ τ (A s) (Cc s) (inv q (Complex.mk q.1 q.2.1).arg))
  let W : Set (ℝ × ℝ × ℝ) := {q | Complex.mk q.1 q.2.1 ≠ 0}
  have hcont : Continuous fun q : ℝ × ℝ × ℝ => Complex.mk q.1 q.2.1 := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hW : IsOpen W := isOpen_ne_fun hcont continuous_const
  -- a turn of the angle by whole turns does not change the stage
  have hshift : ∀ (s : ℝ) (q : ℝ × ℝ × ℝ) (θ : ℝ) (k : ℤ),
      tilt (Cc s) (sweep R b μ τ (A s) (Cc s) (inv q (θ + k * (2 * π)))) =
        tilt (Cc s) (sweep R b μ τ (A s) (Cc s) (inv q θ)) := fun s q θ k => by
    have e : g ((θ + k * (2 * π)) / (2 * π)) = g (θ / (2 * π)) - k * 4 := by
      rw [← hgint]
      congr 1
      field_simp
    simp only [inv, e]
    exact congrArg (tilt _) ((hB.periodic_sweep μ _ _ _ _).sub_int_mul_eq k)
  have hsmooth : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    rintro ⟨s₀, q₀⟩ ⟨-, hq₀⟩
    refine ContDiffAt.contDiffWithinAt ?_
    set z₀ := Complex.mk q₀.1 q₀.2.1 with hz₀
    let lift : ℝ × ℝ × ℝ → ℝ := fun q =>
      z₀.arg + (Complex.log (Complex.mk q.1 q.2.1 / z₀)).im
    have hz : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ × ℝ) => Complex.mk x.2.1 x.2.2.1 :=
      Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    have hlift : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => lift x.2) (s₀, q₀) := by
      refine contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp
        (f := fun x : ℝ × (ℝ × ℝ × ℝ) => Complex.log (Complex.mk x.2.1 x.2.2.1 / z₀)) (s₀, q₀) ?_)
      exact ((Complex.contDiffAt_log (x := z₀ / z₀)
        (by rw [div_self hq₀]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ).comp
          (f := fun x : ℝ × (ℝ × ℝ × ℝ) => Complex.mk x.2.1 x.2.2.1 / z₀) (s₀, q₀)
          (hz.contDiffAt.div_const z₀)
    have hnorm : ContDiffAt ℝ ∞
        (fun x : ℝ × (ℝ × ℝ × ℝ) => ‖Complex.mk x.2.1 x.2.2.1‖) (s₀, q₀) :=
      (contDiffAt_norm ℝ hq₀).comp (f := fun x : ℝ × (ℝ × ℝ × ℝ) => Complex.mk x.2.1 x.2.2.1)
        (s₀, q₀) hz.contDiffAt
    have hA : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ × ℝ) => A x.1 :=
      smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
    have hC : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ × ℝ) => Cc x.1 :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have hinv : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => inv x.2 (lift x.2)) (s₀, q₀) :=
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).div_const μ).add
        contDiff_const).contDiffAt.prodMk
          (((contDiffAt_const.sub hnorm).div_const b).prodMk
            (hg.contDiffAt.comp _ (hlift.div_const _)))
    have hF : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) =>
        tilt (Cc x.1) (sweep R b μ τ (A x.1) (Cc x.1) (inv x.2 (lift x.2)))) (s₀, q₀) :=
      contDiff_tilt.contDiffAt.comp (f := fun x : ℝ × (ℝ × ℝ × ℝ) =>
          (Cc x.1, sweep R b μ τ (A x.1) (Cc x.1) (inv x.2 (lift x.2)))) (s₀, q₀)
        (hC.contDiffAt.prodMk ((contDiff_sweep hB.contDiff).contDiffAt.comp
          (f := fun x : ℝ × (ℝ × ℝ × ℝ) => ((A x.1, Cc x.1), inv x.2 (lift x.2))) (s₀, q₀)
          ((hA.contDiffAt.prodMk hC.contDiffAt).prodMk hinv)))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hW).mem_nhds ⟨mem_univ s₀, hq₀⟩] with x hx
    have h : (((Complex.mk x.2.1 x.2.2.1).arg : ℝ) : Real.Angle) =
        ((z₀.arg + (Complex.mk x.2.1 x.2.2.1 / z₀).arg : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Complex.arg_div_coe_angle hx.2 hq₀]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    show f x.1 x.2 = _
    simp only [f, lift, Complex.log_im]
    rw [show (Complex.mk x.2.1 x.2.2.1).arg =
      z₀.arg + (Complex.mk x.2.1 x.2.2.1 / z₀).arg + (k : ℝ) * (2 * π) by linarith, hshift]
  have h0 : ∀ q ∈ W, f 0 q = q := fun q _ => by
    have hA0 : A 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have hC0 : Cc 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    simp only [f, hA0, hC0, tilt_zero, sweep_zero, boxMap, inv, hτg]
    have hb := hB.pos.ne'
    rw [show R - b * ((R - ‖Complex.mk q.1 q.2.1‖) / b) = ‖Complex.mk q.1 q.2.1‖ by
      field_simp; ring,
      show 2 * π * ((Complex.mk q.1 q.2.1).arg / (2 * π)) = (Complex.mk q.1 q.2.1).arg by
        field_simp,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    have hμ := hB.scale_pos.ne'
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
    ring
  have hrad : ∀ y ≤ (1 : ℝ), 0 < R - b * y := fun y hy => by nlinarith [hB.pos, hB.lt]
  have hbW : ∀ p : ℝ × ℝ × ℝ, 0 < R - b * p.2.1 → boxMap R b μ τ p ∈ W := fun p hp h => by
    simp only [boxMap, Complex.ext_iff, Complex.zero_re, Complex.zero_im, mul_eq_zero, hp.ne',
      false_or] at h
    nlinarith [cos_sq_add_sin_sq (2 * π * τ p.2.2), h.1, h.2]
  have hfbox : ∀ s, ∀ p : ℝ × ℝ × ℝ, 0 < R - b * p.2.1 →
      f s (boxMap R b μ τ p) = tilt (Cc s) (sweep R b μ τ (A s) (Cc s) p) := fun s p hp => by
    set θ := 2 * π * τ p.2.2
    set z := Complex.mk (boxMap R b μ τ p).1 (boxMap R b μ τ p).2.1
    have hz : z = ((R - b * p.2.1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rfl
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        rfl
    have hn : ‖z‖ = R - b * p.2.1 := by
      rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_eq_abs, abs_of_pos hp]
    have harg : ((z.arg : ℝ) : Real.Angle) = (θ : Real.Angle) := by
      rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle hp (θ : Real.Angle)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg
    simp only [f]
    rw [show (Complex.mk (boxMap R b μ τ p).1 (boxMap R b μ τ p).2.1).arg =
      θ + (k : ℝ) * (2 * π) by linarith, hshift]
    have hi : inv (boxMap R b μ τ p) θ = p := by
      have hb := hB.pos.ne'
      have hμ := hB.scale_pos.ne'
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [inv, boxMap]
        field_simp
        ring
      · show (R - ‖z‖) / b = p.2.1
        rw [hn]
        field_simp
        ring
      · show g (θ / (2 * π)) = p.2.2
        rw [show θ / (2 * π) = τ p.2.2 by simp only [θ]; field_simp, hgτ]
    rw [hi]
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 y₁ ×ˢ Icc 0 4
  have hcb : ContDiff ℝ ∞ (boxMap R b μ τ) := by
    rw [show boxMap R b μ τ = fun p => sweep R b μ τ 0 0 p from
      funext fun p => (sweep_zero R b μ τ p).symm]
    exact (contDiff_sweep (R := R) (b := b) (μ := μ) hB.contDiff).comp
      (f := fun p : ℝ × ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), p)) (contDiff_const.prodMk contDiff_id)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact (boxMap R b μ τ '' S) := hS.image hcb.continuous
  have hSy : ∀ p ∈ S, p.2.1 ∈ Ico (0 : ℝ) 1 := fun p hp => ⟨hp.2.1.1, hp.2.1.2.trans_lt hy₁⟩
  have hAC : ∀ s, Cc s = 0 ∨ A s = 1 := fun s => by
    rcases le_or_gt (2 * s - 1) 0 with h | h
    · exact Or.inl (smoothTransition.zero_of_nonpos h)
    · exact Or.inr (smoothTransition.one_of_one_le (by linarith))
  have hA' : ∀ s, A s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hC' : ∀ s, Cc s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (boxMap R b μ τ '' S) := by
    rintro s - _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
    rw [hfbox s p (hrad _ (hSy p hp).2.le), hfbox s p' (hrad _ (hSy p' hp').2.le)] at h
    obtain ⟨e₁, e₂, k, e₃⟩ := hB.exists_of_sweep_eq (hA' s) (hC' s) (hAC s) (hSy p hp)
      (hSy p' hp') (tilt_injective (hC' s) h)
    obtain ⟨x, y, z⟩ := p
    obtain ⟨x', y', z'⟩ := p'
    simp only at e₁ e₂ e₃
    subst e₁ e₂ e₃
    exact (((hB.periodic_boxMap x y).int_mul k) z).symm
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ boxMap R b μ τ '' S,
      Bijective (fderiv ℝ (f s) q) := by
    rintro s - _ ⟨p, hp, rfl⟩
    have hdf : DifferentiableAt ℝ (f s) (boxMap R b μ τ p) := by
      have h := (hsmooth.contDiffAt ((isOpen_univ.prod hW).mem_nhds
        ⟨mem_univ s, hbW p (hrad _ (hSy p hp).2.le)⟩)).comp (boxMap R b μ τ p)
        (f := fun q => (s, q)) (contDiffAt_const.prodMk contDiffAt_id)
      exact h.differentiableAt (by simp)
    have he : (fun x => f s (boxMap R b μ τ x)) =ᶠ[𝓝 p]
        fun x => tilt (Cc s) (sweep R b μ τ (A s) (Cc s) x) := by
      filter_upwards [(isOpen_lt continuous_const (g := fun x : ℝ × ℝ × ℝ => R - b * x.2.1)
        (by fun_prop)).mem_nhds (hrad _ (hSy p hp).2.le)] with x hx using hfbox s x hx
    have hinj := hB.injective_fderiv_tilt_sweep (hA' s) (hC' s) (hAC s) (hSy p hp)
    rw [← he.fderiv_eq, show (fun x => f s (boxMap R b μ τ x)) = f s ∘ boxMap R b μ τ from rfl,
      fderiv_comp p hdf (hcb.differentiable (by simp) p)] at hinj
    have hsurj : Surjective (fderiv ℝ (f s) (boxMap R b μ τ p)) :=
      Surjective.of_comp (g := fderiv ℝ (boxMap R b μ τ) p)
        ((LinearMap.injective_iff_surjective
          (f := ((fderiv ℝ (f s) (boxMap R b μ τ p)).comp
            (fderiv ℝ (boxMap R b μ τ) p)).toLinearMap)).1 hinj)
    exact ⟨(LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (f s) (boxMap R b μ τ p)).toLinearMap)).2 hsurj, hsurj⟩
  obtain ⟨Θ, T, hΘ, -, -, -, hT1, -, hev⟩ := exists_supportedFamily_extending hK hW
    (by rintro _ ⟨p, hp, rfl⟩; exact hbW p (hrad _ (hSy p hp).2.le)) hsmooth h0 isOpen_univ
    isOpen_empty (fun _ _ h => h.1.elim) hinj hder fun _ _ _ _ => Or.inl trivial
  refine ⟨Θ, hΘ, fun p hx hy => ?_⟩
  have hpK : boxMap R b μ τ p ∈ boxMap R b μ τ '' S := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    refine ⟨(p.1, p.2.1, toIcoMod h4 0 p.2.2), ⟨hx, hy, (toIcoMod_mem_Ico h4 0 p.2.2).1,
      by linarith [(toIcoMod_mem_Ico h4 0 p.2.2).2]⟩, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    exact (hB.periodic_boxMap p.1 p.2.1).sub_int_mul_eq _
  obtain ⟨U, hU, hKU, hUe⟩ := eventually_nhdsSet_iff_exists.1 hev
  filter_upwards [hcb.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hKU hpK)),
    (isOpen_lt continuous_const (g := fun x : ℝ × ℝ × ℝ => R - b * x.2.1)
      (by fun_prop)).mem_nhds (hrad _ (hy.2.trans hy₁.le))] with x hx' hr
  rw [hUe _ hx' 1, hT1, hfbox 1 x hr,
    show A 1 = 1 from smoothTransition.one_of_one_le (by norm_num),
    show Cc 1 = 1 from smoothTransition.one_of_one_le (by norm_num), tilt_sweep_one]

end IsBox

end DefectTQFT.SurgeryHQFT.OpenBook
