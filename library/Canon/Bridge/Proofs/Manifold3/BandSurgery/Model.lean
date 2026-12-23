/-
The model function of surgery along a band in coordinates.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.TubeCut
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The model of surgery along a band

In coordinates with the height `p 0`, the length `p 1` and the width `p 2` the two planes
`p 1 = 0` and `p 1 = 1` are the zeros of a level that is positive between them. Less a bump about
the axis between them, its zeros are the planes off two half discs, joined by the half tube round
the axis.

## Main results

* `Canon.BandModel.mem_Icc_of_fn_eq_zero`
* `Canon.BandModel.exists_deriv_fn_ne_zero`
* `Canon.BandModel.fn_eq_zero_iff`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.BandModel

/-- Flat at one half and beyond, two at zero, decreasing between. -/
def profile (t : ℝ) : ℝ := 2 * expNegInvGlue (1 / 2 - t) / expNegInvGlue (1 / 2)

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).div_const _

theorem profile_nonneg (t : ℝ) : 0 ≤ profile t :=
  div_nonneg (mul_nonneg zero_le_two (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)

theorem profile_zero : profile 0 = 2 := by
  rw [profile, sub_zero, mul_div_assoc,
    div_self (expNegInvGlue.pos_of_pos one_half_pos).ne', mul_one]

theorem profile_of_le {t : ℝ} (h : 1 / 2 ≤ t) : profile t = 0 := by
  rw [profile, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), mul_zero, zero_div]

theorem profile_pos {t : ℝ} (h : t < 1 / 2) : 0 < profile t :=
  div_pos (mul_pos two_pos (expNegInvGlue.pos_of_pos (sub_pos.2 h)))
    (expNegInvGlue.pos_of_pos one_half_pos)

theorem strictAntiOn_profile : StrictAntiOn profile (Iic (1 / 2)) := fun a _ b hb hab => by
  have := DehnLemma.strictMonoOn_expNegInvGlue (a := 1 / 2 - b) (b := 1 / 2 - a)
    (mem_Ici.2 (sub_nonneg.2 hb)) (mem_Ici.2 (sub_nonneg.2 (hab.le.trans hb))) (by linarith)
  exact (div_lt_div_iff_of_pos_right (expNegInvGlue.pos_of_pos one_half_pos)).2 (by linarith)

theorem deriv_profile_neg {t : ℝ} (h : t < 1 / 2) : deriv profile t < 0 := by
  have hd : HasDerivAt (fun s => expNegInvGlue (1 / 2 - s))
      (deriv expNegInvGlue (1 / 2 - t) * -1) t :=
    ((expNegInvGlue.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_sub _))
  rw [show profile = fun s => 2 * expNegInvGlue (1 / 2 - s) / expNegInvGlue (1 / 2) from rfl,
    ((hd.const_mul 2).div_const _).deriv]
  refine div_neg_of_neg_of_pos ?_ (expNegInvGlue.pos_of_pos one_half_pos)
  linarith [HandlebodyProfile.deriv_expNegInvGlue_pos (sub_pos.2 h)]

/-- The length near the first plane and one less it near the second. -/
def crossLevel (ε x : ℝ) : ℝ :=
  Real.smoothTransition ((1 - ε - x) / (1 - 2 * ε)) * x +
    (1 - Real.smoothTransition ((1 - ε - x) / (1 - 2 * ε))) * (1 - x)

variable {ε x : ℝ}

theorem contDiff_crossLevel : ContDiff ℝ ∞ (crossLevel ε) := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((1 - ε - x) / (1 - 2 * ε)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).mul (contDiff_const.sub contDiff_id))

theorem crossLevel_of_le (hε : ε < 1 / 2) (h : x ≤ ε) : crossLevel ε x = x := by
  rw [crossLevel, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))]
  ring

theorem crossLevel_of_ge (hε : ε < 1 / 2) (h : 1 - ε ≤ x) : crossLevel ε x = 1 - x := by
  rw [crossLevel, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem crossLevel_le_one (h : x ∈ Icc (0 : ℝ) 1) : crossLevel ε x ≤ 1 := by
  unfold crossLevel
  set s := Real.smoothTransition ((1 - ε - x) / (1 - 2 * ε))
  nlinarith [Real.smoothTransition.nonneg ((1 - ε - x) / (1 - 2 * ε)),
    Real.smoothTransition.le_one ((1 - ε - x) / (1 - 2 * ε)), h.1, h.2]

theorem crossLevel_pos (h : x ∈ Ioo (0 : ℝ) 1) : 0 < crossLevel ε x := by
  unfold crossLevel
  set s := Real.smoothTransition ((1 - ε - x) / (1 - 2 * ε)) with hs
  have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have h1 : s ≤ 1 := Real.smoothTransition.le_one _
  nlinarith [mul_nonneg h0 h.1.le, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.2.le),
    mul_pos h.1 (sub_pos.2 h.2)]

theorem crossLevel_neg (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : x ∉ Icc (0 : ℝ) 1) :
    crossLevel ε x < 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rwa [crossLevel_of_le hε (by linarith)]
  · rw [crossLevel_of_ge hε (by linarith)]
    linarith

theorem crossLevel_zero (hε0 : 0 < ε) (hε : ε < 1 / 2) : crossLevel ε 0 = 0 :=
  crossLevel_of_le hε hε0.le

theorem crossLevel_one (hε0 : 0 < ε) (hε : ε < 1 / 2) : crossLevel ε 1 = 0 := by
  rw [crossLevel_of_ge hε (by linarith), sub_self]

/-- One between the planes and zero away from them. -/
def cutoff (ε x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x / ε + 1) * Real.smoothTransition (2 * (1 - x) / ε + 1)

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff ε) :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _).add contDiff_const))

theorem cutoff_nonneg (ε x : ℝ) : 0 ≤ cutoff ε x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoff_of_mem (hε : 0 < ε) (h : x ∈ Icc (0 : ℝ) 1) : cutoff ε x = 1 := by
  have h0 : (0 : ℝ) ≤ 2 * x / ε := div_nonneg (by linarith [h.1]) hε.le
  have h1 : (0 : ℝ) ≤ 2 * (1 - x) / ε := div_nonneg (by linarith [h.2]) hε.le
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem cutoff_of_notMem (hε : 0 < ε) (h : x ∉ Icc (-(ε / 2)) (1 + ε / 2)) : cutoff ε x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · have : 2 * x / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
    rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have : 2 * (1 - x) / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
    rw [cutoff, Real.smoothTransition.zero_of_nonpos
      (x := 2 * (1 - x) / ε + 1) (by linarith), mul_zero]

/-- The square of the distance to the axis. -/
def radiusSq (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 2 ^ 2

theorem radiusSq_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ radiusSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq :=
  (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).pow 2).add
    (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).pow 2)

/-- The surgered level. -/
def fn (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  crossLevel ε (p 1) - cutoff ε (p 1) * profile (radiusSq p)

variable {p : EuclideanSpace ℝ (Fin 3)}

theorem contDiff_fn : ContDiff ℝ ∞ (fn ε) :=
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  (contDiff_crossLevel.comp h1).sub
    ((contDiff_cutoff.comp h1).mul (contDiff_profile.comp contDiff_radiusSq))

/-- Off the core the surgered level is the level. -/
theorem fn_eq_of_notMem_core (hε : 0 < ε)
    (h : p 1 ∉ Icc (-(ε / 2)) (1 + ε / 2) ∨ 1 / 2 ≤ radiusSq p) :
    fn ε p = crossLevel ε (p 1) := by
  rcases h with h | h
  · rw [fn, cutoff_of_notMem hε h, zero_mul, sub_zero]
  · rw [fn, profile_of_le h, mul_zero, sub_zero]

theorem fn_of_mem (hε : 0 < ε) (h : p 1 ∈ Icc (0 : ℝ) 1) :
    fn ε p = crossLevel ε (p 1) - profile (radiusSq p) := by
  rw [fn, cutoff_of_mem hε h, one_mul]

theorem fn_le_crossLevel (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    fn ε p ≤ crossLevel ε (p 1) :=
  sub_le_self _ (mul_nonneg (cutoff_nonneg _ _) (profile_nonneg _))

/-- The zeros lie between the planes. -/
theorem mem_Icc_of_fn_eq_zero (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : fn ε p = 0) :
    p 1 ∈ Icc (0 : ℝ) 1 := by
  by_contra hn
  exact ((fn_le_crossLevel ε p).trans_lt (crossLevel_neg hε0 hε hn)).ne h

/-- The zeros are off the axis. -/
theorem radiusSq_pos_of_fn_eq_zero (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : fn ε p = 0) :
    0 < radiusSq p := by
  refine (radiusSq_nonneg p).lt_of_ne fun h0 => ?_
  have hm := mem_Icc_of_fn_eq_zero hε0 hε h
  rw [fn_of_mem hε0 hm, ← h0, profile_zero] at h
  linarith [crossLevel_le_one (ε := ε) hm]

/-- Zeros at distance at least half squared lie on the planes, the others between them. -/
theorem fn_eq_zero_iff (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    fn ε p = 0 ↔ (p 1 = 0 ∨ p 1 = 1) ∧ 1 / 2 ≤ radiusSq p ∨
      p 1 ∈ Ioo (0 : ℝ) 1 ∧ radiusSq p < 1 / 2 ∧ profile (radiusSq p) = crossLevel ε (p 1) := by
  constructor
  · intro h
    have hm := mem_Icc_of_fn_eq_zero hε0 hε h
    rw [fn_of_mem hε0 hm, sub_eq_zero] at h
    rcases le_or_gt (1 / 2) (radiusSq p) with hr | hr
    · refine .inl ⟨?_, hr⟩
      rw [profile_of_le hr] at h
      by_contra! hn
      exact (crossLevel_pos ⟨hm.1.lt_of_ne' hn.1, hm.2.lt_of_ne hn.2⟩).ne' h
    · refine .inr ⟨?_, hr, h.symm⟩
      have := profile_pos hr
      refine ⟨hm.1.lt_of_ne fun he => ?_, hm.2.lt_of_ne fun he => ?_⟩
      · rw [← he, crossLevel_zero hε0 hε] at h
        linarith
      · rw [he, crossLevel_one hε0 hε] at h
        linarith
  · rintro (⟨h, hr⟩ | ⟨hm, -, hp⟩)
    · rw [fn_eq_of_notMem_core hε0 (.inr hr)]
      rcases h with h | h <;> rw [h]
      exacts [crossLevel_zero hε0 hε, crossLevel_one hε0 hε]
    · rw [fn_of_mem hε0 (Ioo_subset_Icc_self hm), hp, sub_self]

/-- At a zero some direction with unchanged height on the hyperplane changes the level. -/
theorem exists_deriv_fn_ne_zero (hε0 : 0 < ε) (hε : ε < 1 / 2) (h : fn ε p = 0) :
    ∃ w : EuclideanSpace ℝ (Fin 3), (p 0 = 0 → w 0 = 0) ∧ fderiv ℝ (fn ε) p w ≠ 0 := by
  have hd := (contDiff_fn (ε := ε)).differentiable (by simp) p
  have hline : ∀ w : EuclideanSpace ℝ (Fin 3), ∀ d : ℝ,
      HasDerivAt (fun s : ℝ => fn ε (p + s • w)) d 0 → fderiv ℝ (fn ε) p w = d := fun w d hw => by
    have h1 : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    refine (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := fn ε) ?_ h1).unique hw
    simpa using hd.hasFDerivAt
  rcases (fn_eq_zero_iff hε0 hε).1 h with ⟨hx, hr⟩ | ⟨hm, hr, -⟩
  · -- along the length
    refine ⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), fun _ => by simp, ?_⟩
    have hq : ∀ {d : ℝ}, HasDerivAt (crossLevel ε) d (p 1) →
        fderiv ℝ (fn ε) p (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = d := fun {d} hd' => by
      refine hline _ _ ?_
      have e : (fun s : ℝ => fn ε (p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
          fun s => crossLevel ε (p 1 + s) - cutoff ε (p 1 + s) * profile (radiusSq p) := by
        funext s
        simp [fn, radiusSq]
      rw [e, profile_of_le hr]
      simpa using HasDerivAt.comp_const_add (p 1) 0 (by simpa using hd')
    rcases hx with hx | hx
    · rw [hq (d := 1) ((hasDerivAt_id _).congr_of_eventuallyEq
        ((eventually_le_nhds (show p 1 < ε by linarith)).mono fun y hy => crossLevel_of_le hε hy))]
      exact one_ne_zero
    · rw [hq (d := -1) (((hasDerivAt_id _).const_sub 1).congr_of_eventuallyEq
        ((eventually_ge_nhds (show 1 - ε < p 1 by linarith)).mono fun y hy =>
          crossLevel_of_ge hε hy))]
      norm_num
  · -- away from the axis
    refine ⟨!₂[p 0, 0, p 2], fun h0 => by simp [h0], ?_⟩
    have hs : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * radiusSq p) (2 * radiusSq p) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (radiusSq p))
    have hp : HasDerivAt profile (deriv profile (radiusSq p)) ((1 + (0 : ℝ)) ^ 2 * radiusSq p) := by
      simpa using ((contDiff_profile.differentiable (by simp)) (radiusSq p)).hasDerivAt
    have e : (fun s : ℝ => fn ε (p + s • !₂[p 0, 0, p 2])) =
        fun s => crossLevel ε (p 1) - profile ((1 + s) ^ 2 * radiusSq p) := by
      funext s
      have hr' : radiusSq (p + s • !₂[p 0, 0, p 2]) = (1 + s) ^ 2 * radiusSq p := by
        simp [radiusSq]
        ring
      rw [fn, hr', show (p + s • !₂[p 0, 0, p 2]) 1 = p 1 by simp,
        cutoff_of_mem hε0 (Ioo_subset_Icc_self hm), one_mul]
    rw [hline _ (-(deriv profile (radiusSq p) * (2 * radiusSq p)))
      (e ▸ (hp.comp 0 hs).const_sub _)]
    have := mul_neg_of_neg_of_pos (deriv_profile_neg hr)
      (mul_pos two_pos (radiusSq_pos_of_fn_eq_zero hε0 hε h))
    linarith

end Canon.BandModel

end
