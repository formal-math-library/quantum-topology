/-
A radial squeeze of the plane of the standard model of a star chart.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Profile
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The radial squeeze

`Clasper.radialMove η inner` caps the squared distance from the centre just above `(29/10)²`,
and, for `inner`, also keeps it above `1/4 - η`.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The outer threshold of the squared distance from the centre. -/
def radialBound (η : ℝ) : ℝ := 841 / 100 + 11 * η

/-- The squared distance from the centre after the radial squeeze. -/
def radialProfile (η : ℝ) (inner : Bool) (q : ℝ) : ℝ :=
  if inner then capAbove (radialBound η) η q - capAbove (-(1 / 4)) η (-q) - q
  else capAbove (radialBound η) η q

/-- The radial squeeze. -/
def radialMove (η : ℝ) (inner : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Real.sqrt (radialProfile η inner (Complex.normSq p.2) / Complex.normSq p.2) • p.2)

variable {η : ℝ} {inner : Bool}

/-- The profile is the identity between the thresholds. -/
theorem radialProfile_of_mem (hη : 0 < η) {q : ℝ} (h : q ≤ radialBound η)
    (h' : inner = true → 1 / 4 ≤ q) : radialProfile η inner q = q := by
  cases inner
  · simp [radialProfile, capAbove_of_le hη h]
  · have := h' rfl
    rw [radialProfile, if_pos rfl, capAbove_of_le hη h,
      capAbove_of_le hη (by linarith : -q ≤ -(1 / 4))]
    ring

/-- The profile has positive derivative. -/
theorem exists_hasDerivAt_radialProfile (hη : 0 < η) (inner : Bool) (q : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (radialProfile η inner) d q := by
  obtain ⟨d, hd0, hd1, hd⟩ := exists_hasDerivAt_capAbove (a := radialBound η) hη q
  cases inner
  · exact ⟨d, hd0, hd⟩
  · obtain ⟨e, he0, he1, he⟩ := exists_hasDerivAt_capAbove (a := -(1 / 4)) hη (-q)
    refine ⟨d - e * -1 - 1, ?_, (hd.sub (he.comp q (hasDerivAt_neg q))).sub (hasDerivAt_id q)⟩
    rcases le_total q (radialBound η) with h | h
    · rw [hd1 h]
      linarith
    · rw [he1 (by rw [radialBound] at h; linarith)]
      linarith

/-- The profile is strictly increasing. -/
theorem strictMono_radialProfile (hη : 0 < η) (inner : Bool) :
    StrictMono (radialProfile η inner) :=
  strictMono_of_hasDerivAt_pos (f' := fun q => (exists_hasDerivAt_radialProfile hη inner q).choose)
    (fun q => (exists_hasDerivAt_radialProfile hη inner q).choose_spec.2)
    fun q => (exists_hasDerivAt_radialProfile hη inner q).choose_spec.1

/-- The bounds of the profile at a positive argument: above, by the outer threshold plus `η` and
by the larger of the argument and `1/4`; below, by zero and, for `inner`, by `1/4 - η`. -/
theorem radialProfile_bounds (hη : 0 < η) (hη' : η ≤ 1 / 200) (inner : Bool) {q : ℝ}
    (hq : 0 < q) :
    0 < radialProfile η inner q ∧ radialProfile η inner q ≤ radialBound η + η ∧
      (radialProfile η inner q ≤ q ∨ radialProfile η inner q ≤ 1 / 4) ∧
      (inner = true → 1 / 4 - η ≤ radialProfile η inner q) := by
  have hb : 8 < radialBound η := by rw [radialBound]; linarith
  have h1 : capAbove (radialBound η) η q ≤ radialBound η + η := capAbove_le hη
  have h2 : capAbove (radialBound η) η q ≤ q := capAbove_le_self hη
  rcases le_or_gt (1 / 4) q with hq4 | hq4
  · have e : radialProfile η inner q = capAbove (radialBound η) η q := by
      cases inner
      · rfl
      · rw [radialProfile, if_pos rfl, capAbove_of_le hη (by linarith : -q ≤ -(1 / 4))]
        ring
    have h3 : 1 / 4 ≤ capAbove (radialBound η) η q := by
      rcases le_or_gt q (radialBound η) with h | h
      · rwa [capAbove_of_le hη h]
      · linarith [lt_capAbove hη h]
    rw [e]
    exact ⟨by linarith, h1, Or.inl h2, fun _ => by linarith⟩
  · cases inner
    · rw [radialProfile_of_mem hη (by linarith) (by simp)]
      exact ⟨hq, by linarith, Or.inl le_rfl, by simp⟩
    · have e : radialProfile η true q = -capAbove (-(1 / 4)) η (-q) := by
        simp [radialProfile, capAbove_of_le hη (show q ≤ radialBound η by linarith)]
      have h3 : capAbove (-(1 / 4)) η (-q) ≤ -(1 / 4) + η := capAbove_le hη
      have h4 := lt_capAbove (a := -(1 / 4)) hη (show -(1 / 4) < -q by linarith)
      rw [e]
      exact ⟨by linarith, by linarith, Or.inr (by linarith), fun _ => by linarith⟩

/-- The squared distance from the centre after the radial squeeze. -/
theorem normSq_radialMove (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    Complex.normSq (radialMove η inner p).2 = radialProfile η inner (Complex.normSq p.2) := by
  have hq := Complex.normSq_pos.2 hp
  have h := (radialProfile_bounds hη hη' inner hq).1
  rw [radialMove, Complex.real_smul, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt
    (div_pos h hq).le, div_mul_cancel₀ _ hq.ne']

/-- The radial squeeze fixes the points between the thresholds. -/
theorem radialMove_of_mem (hη : 0 < η) {p : ℝ × ℂ} (h : Complex.normSq p.2 ≤ radialBound η)
    (h' : inner = true → 1 / 4 ≤ Complex.normSq p.2) : radialMove η inner p = p := by
  refine Prod.ext rfl ?_
  show Real.sqrt (_ / _) • p.2 = p.2
  rcases eq_or_ne p.2 0 with h0 | h0
  · rw [h0, smul_zero]
  · rw [radialProfile_of_mem hη h h', div_self (Complex.normSq_pos.2 h0).ne', Real.sqrt_one,
      one_smul]

/-- The radial squeeze is injective. -/
theorem radialMove_injective (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    Function.Injective (radialMove η inner) := by
  intro p q h
  have h1 : p.1 = q.1 := by simpa [radialMove] using congrArg (fun z : ℝ × ℂ => z.1) h
  have hne : ∀ {p : ℝ × ℂ}, p.2 ≠ 0 → (radialMove η inner p).2 ≠ 0 := fun {p} hp => by
    rw [← Complex.normSq_pos, normSq_radialMove hη hη' hp]
    exact (radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 hp)).1
  rcases eq_or_ne p.2 0 with hp | hp
  · rcases eq_or_ne q.2 0 with hq | hq
    · exact Prod.ext h1 (hp.trans hq.symm)
    · exact absurd (by rw [← h]; simp [radialMove, hp]) (hne hq)
  · rcases eq_or_ne q.2 0 with hq | hq
    · exact absurd (by rw [h]; simp [radialMove, hq]) (hne hp)
    · have hs : Complex.normSq p.2 = Complex.normSq q.2 := by
        apply (strictMono_radialProfile hη inner).injective
        rw [← normSq_radialMove hη hη' hp, ← normSq_radialMove hη hη' hq, h]
      refine Prod.ext h1 ?_
      have h2 : (radialMove η inner p).2 = (radialMove η inner q).2 := by rw [h]
      simp only [radialMove, hs] at h2
      refine smul_right_injective ℂ (Real.sqrt_pos.2 (div_pos ?_ ?_)).ne' h2
      · exact (radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 hq)).1
      · exact Complex.normSq_pos.2 hq

/-- The radial squeeze is smooth with positive Jacobian away from the axis, and everywhere if
the inner threshold is absent. -/
theorem smoothPosAt_radialMove (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ}
    (hp : inner = true → p.2 ≠ 0) : SmoothPosAt (radialMove η inner) p := by
  rcases eq_or_ne p.2 0 with h0 | h0
  · have hi : inner = false := by
      cases inner
      · rfl
      · exact absurd h0 (hp rfl)
    have hev : id =ᶠ[𝓝 p] radialMove η inner := by
      have hc : Continuous fun q : ℝ × ℂ => Complex.normSq q.2 :=
        Complex.continuous_normSq.comp continuous_snd
      have : Complex.normSq p.2 < radialBound η := by
        rw [h0, map_zero, radialBound]
        linarith
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds this] with q hq
      exact (radialMove_of_mem hη (le_of_lt hq) (by simp [hi])).symm
    refine SmoothPosAt.congr ⟨contDiffAt_id, ?_⟩ hev
    rw [fderiv_id]
    simp [ContinuousLinearMap.det]
  have hq0 := Complex.normSq_pos.2 h0
  obtain ⟨hR0, -⟩ := radialProfile_bounds hη hη' inner hq0
  obtain ⟨R', hR', hR⟩ := exists_hasDerivAt_radialProfile hη inner (Complex.normSq p.2)
  set q₀ := Complex.normSq p.2 with hq₀
  let c : ℝ → ℝ := fun q => Real.sqrt (radialProfile η inner q / q)
  obtain ⟨c', hc⟩ : ∃ c', HasDerivAt c c' q₀ :=
    ⟨_, (hR.div (hasDerivAt_id q₀) hq0.ne').sqrt (div_pos hR0 hq0).ne'⟩
  have hc0 : 0 < c q₀ := Real.sqrt_pos.2 (div_pos hR0 hq0)
  have hkey : c q₀ * c q₀ + 2 * (c q₀ * c' * q₀) = R' := by
    have h1 : HasDerivAt (fun q => c q * c q * q)
        ((c' * c q₀ + c q₀ * c') * q₀ + c q₀ * c q₀ * 1) q₀ :=
      (hc.mul hc).mul (hasDerivAt_id q₀)
    have h2 : HasDerivAt (fun q => c q * c q * q) R' q₀ := by
      refine hR.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hq0] with q hq
      show Real.sqrt _ * Real.sqrt _ * q = _
      rw [Real.mul_self_sqrt (div_pos (radialProfile_bounds hη hη' inner hq).1 hq).le,
        div_mul_cancel₀ _ (ne_of_gt hq)]
    rw [← h1.unique h2]
    ring
  have hs : HasFDerivAt (fun z : ℝ × ℂ => Complex.normSq z.2)
      ((2 * p.2.re) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
        (2 * p.2.im) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := by
    have hre : HasFDerivAt (fun z : ℝ × ℂ => z.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
    have him : HasFDerivAt (fun z : ℝ × ℂ => z.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
    refine (((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => Complex.normSq_apply z.2)).congr_fderiv ?_
    ext v <;> simp
    ring
  have hF : HasFDerivAt (radialMove η inner) _ p :=
    hasFDerivAt_fst.prodMk
      ((HasDerivAt.comp_hasFDerivAt (h₂ := c) (f := fun z : ℝ × ℂ => Complex.normSq z.2) p hc
        hs).smul hasFDerivAt_snd)
  have hcd : ContDiffAt ℝ ∞ (radialMove η inner) p := by
    have hN : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => Complex.normSq z.2) p :=
      ((contDiff_complex_re.comp contDiff_snd).mul (contDiff_complex_re.comp contDiff_snd)).add
        ((contDiff_complex_im.comp contDiff_snd).mul (contDiff_complex_im.comp contDiff_snd))
        |>.contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => Complex.normSq_apply z.2)
    have hP : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => radialProfile η inner (Complex.normSq z.2)) p := by
      cases inner
      · exact contDiffAt_capAbove η contDiffAt_const hN
      · exact ((contDiffAt_capAbove η contDiffAt_const hN).sub
          (contDiffAt_capAbove η contDiffAt_const hN.neg)).sub hN
    exact contDiffAt_fst.prodMk (((hP.div hN hq0.ne').sqrt
      (div_pos hR0 hq0).ne').smul contDiffAt_snd)
  refine ⟨hcd, ?_⟩
  rw [hF.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  have hq : q₀ = p.2.re * p.2.re + p.2.im * p.2.im := Complex.normSq_apply _
  have h3 : 0 < c q₀ * c q₀ + 2 * (c q₀ * c' * q₀) := by rw [hkey]; exact hR'
  rw [← hq₀, hq]
  rw [hq] at h3
  nlinarith [h3]

end Clasper
