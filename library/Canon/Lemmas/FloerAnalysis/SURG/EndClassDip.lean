/-
The dip as a wave of a band with moved angle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FloerAnalysis.SURG.EndClassProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The dip is a wave

The height with a short dip is a positive function times the cosine of a moved angle.  So in the
band with the angle moved and the second coordinate scaled by that function the moved longitude
is the graph of a wave, and it is a small translate of the core with the two lenses of a wave.

## Main definitions

* `FloerAnalysis.Surgery.dipAngle`: the motion of the angle.
* `FloerAnalysis.Surgery.dipScale`: the factor.
* `FloerAnalysis.Surgery.dipBand`: the band.

## Main results

* `FloerAnalysis.Surgery.dipHeight_dipAngle`: the dip as a cosine.
* `FloerAnalysis.Surgery.exists_isBand_dipBand`, `FloerAnalysis.Surgery.dipBand_wave`: the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

/-- **A band with moved angle and scaled height.** -/
theorem isBand_reparam {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {ψ w : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hw : ContDiff ℝ ∞ w)
    (hψper : ∀ s, ψ (s + 2 * π) = ψ s + 2 * π) (hwper : Periodic w (2 * π))
    (hψd : ∀ s, 0 < deriv ψ s) (hw0 : ∀ s, 0 < w s) (hw1 : ∀ s, w s ≤ 1) :
    IsBand fun p : ℝ × ℝ => G (ψ p.1, w p.1 * p.2) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (ψ p.1, w p.1 * p.2)
  have hA : ContDiff ℝ ∞ A :=
    (hψ.comp contDiff_fst).prodMk ((hw.comp contDiff_fst).mul contDiff_snd)
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |(A p).2| < 1 := fun p hp => by
    show |w p.1 * p.2| < 1
    rw [abs_mul, abs_of_pos (hw0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw1 _)).trans_lt hp
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψd
  refine ⟨hG.contMDiff.comp hA.contMDiff, fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (ψ (s + 2 * π), w (s + 2 * π) * t) = _
    rw [hψper, hwper s, hG.periodic]
  · refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_ (hG.isLocalDiffeomorphAt (A p) (hsmall p hp))
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y) ?_
    rw [mfderiv_eq_fderiv]
    set B : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (deriv ψ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (w p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • (deriv w p.1 •
          ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hB : HasFDerivAt A B p :=
      (((hψ.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk
        ((((hw.differentiable (by simp)) p.1).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_fst).mul hasFDerivAt_snd)
    have key : Bijective B :=
      bijective_iff_has_inverse.2 ⟨fun v => (v.1 / deriv ψ p.1,
        (v.2 - p.2 * (deriv w p.1 * (v.1 / deriv ψ p.1))) / w p.1), fun v => by
          have h1 := (hψd p.1).ne'
          have h2 := (hw0 p.1).ne'
          refine Prod.ext ?_ ?_ <;> simp [B] <;> field_simp <;> ring, fun v => by
          have h1 := (hψd p.1).ne'
          have h2 := (hw0 p.1).ne'
          refine Prod.ext ?_ ?_ <;> simp [B] <;> field_simp <;> ring⟩
    rw [hB.fderiv]
    exact key
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    have hk' : ψ p.1 = ψ (q.1 + k * (2 * π)) := by
      have hper : Periodic (fun s => ψ s - s) (2 * π) := fun s => by simp [hψper s]
      have := hper.int_mul k q.1
      simp only [A] at hk this
      linarith
    have hpq := hmono.injective hk'
    refine ⟨?_, k, by linarith⟩
    simp only [A] at h2
    rw [hpq, (hwper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ (hw0 _).ne' h2

/-- The motion of the angle: a hyperbolic motion of the circle. -/
def dipAngle (s : ℝ) : ℝ :=
  s - 2 * Real.arctan (99 / 100 * Real.sin s / (1 + 99 / 100 * Real.cos s))

/-- The denominator of the motion is positive. -/
theorem dipAngle_denom_pos (s : ℝ) : 0 < 1 + 99 / 100 * Real.cos s := by
  linarith [Real.neg_one_le_cos s]

/-- The motion is smooth, commutes with periods and increases. -/
theorem dipAngle_spec : ContDiff ℝ ∞ dipAngle ∧ (∀ s, dipAngle (s + 2 * π) = dipAngle s + 2 * π) ∧
    ∀ s, 0 < deriv dipAngle s := by
  refine ⟨contDiff_id.sub (contDiff_const.mul (Real.contDiff_arctan.comp
    ((contDiff_const.mul Real.contDiff_sin).div (contDiff_const.add
      (contDiff_const.mul Real.contDiff_cos)) fun s => (dipAngle_denom_pos s).ne'))),
    fun s => ?_, fun s => ?_⟩
  · simp only [dipAngle, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  · have hd := dipAngle_denom_pos s
    have h : HasDerivAt dipAngle
        ((1 - (99 / 100) ^ 2) / (1 + 2 * (99 / 100) * Real.cos s + (99 / 100) ^ 2)) s := by
      have hq : HasDerivAt (fun x => 99 / 100 * Real.sin x / (1 + 99 / 100 * Real.cos x))
          ((99 / 100 * Real.cos s * (1 + 99 / 100 * Real.cos s) -
            99 / 100 * Real.sin s * (99 / 100 * -Real.sin s)) /
              (1 + 99 / 100 * Real.cos s) ^ 2) s :=
        ((Real.hasDerivAt_sin s).const_mul _).div
          (((Real.hasDerivAt_cos s).const_mul _).const_add 1) hd.ne'
      refine ((hasDerivAt_id s).sub (hq.arctan.const_mul 2)).congr_deriv ?_
      set q : ℝ := 99 / 100
      set c := Real.cos s
      set n := Real.sin s
      have hs : n ^ 2 = 1 - c ^ 2 := Real.sin_sq s
      have hN : 0 < 1 + 2 * q * c + q ^ 2 := by
        nlinarith [sq_nonneg (q * n), mul_pos hd hd]
      rw [show 1 + (q * n / (1 + q * c)) ^ 2 = (1 + 2 * q * c + q ^ 2) / (1 + q * c) ^ 2 by
          rw [div_pow, mul_pow, hs, eq_div_iff (by positivity), add_mul, one_mul,
            div_mul_cancel₀ _ (by positivity)]
          ring,
        show q * c * (1 + q * c) - q * n * (q * -n) = q * c + q ^ 2 by linear_combination q ^ 2 * hs,
        show q * c + q ^ 2 = q * c + q ^ 2 from rfl]
      field_simp
      ring
    rw [h.deriv]
    refine div_pos (by norm_num) ?_
    nlinarith [Real.neg_one_le_cos s]

/-- The cosine of an angle moved by a hyperbolic motion. -/
theorem cos_sub_two_arctan {q : ℝ} (s : ℝ) (hd : 0 < 1 + q * Real.cos s)
    (hN : 0 < 1 + 2 * q * Real.cos s + q ^ 2) :
    Real.cos (s - 2 * Real.arctan (q * Real.sin s / (1 + q * Real.cos s))) =
      ((1 + q ^ 2) * Real.cos s + 2 * q) / (1 + 2 * q * Real.cos s + q ^ 2) := by
  set c := Real.cos s with hcs
  set n := Real.sin s with hns
  set T := q * n / (1 + q * c) with hT
  have hn : n ^ 2 = 1 - c ^ 2 := Real.sin_sq s
  have hT2 : 1 + T ^ 2 = (1 + 2 * q * c + q ^ 2) / (1 + q * c) ^ 2 := by
    rw [hT, div_pow, mul_pow, hn, eq_div_iff (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ (by positivity)]
    ring
  have hc : Real.cos (2 * Real.arctan T) =
      ((1 + q * c) ^ 2 - q ^ 2 * n ^ 2) / (1 + 2 * q * c + q ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, hT2, one_div_div]
    rw [mul_div_assoc', div_sub_one hN.ne', hn]
    ring
  have hsn : Real.sin (2 * Real.arctan T) = 2 * (q * n * (1 + q * c)) / (1 + 2 * q * c + q ^ 2) := by
    rw [Real.sin_two_mul, mul_assoc, Real.sin_arctan, Real.cos_arctan, ← mul_div_mul_comm, mul_one,
      Real.mul_self_sqrt (by positivity), hT2, hT]
    field_simp
  rw [Real.cos_sub, hc, hsn, ← hcs, ← hns, mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  linear_combination (2 * q * (1 + q * c) - c * q ^ 2) * hn

/-- At the moved angle the wave of the dip is the negative cosine. -/
theorem dipWave_dipAngle (s : ℝ) : dipWave (dipAngle s) = -Real.cos s := by
  have hN : 0 < 1 + 2 * (99 / 100) * Real.cos s + (99 / 100 : ℝ) ^ 2 := by
    linarith [Real.neg_one_le_cos s]
  rw [dipWave, div_eq_iff (dipWave_denom_pos _).ne', dipAngle,
    cos_sub_two_arctan s (dipAngle_denom_pos s) hN]
  have key : ∀ N : ℝ, 0 < N → N = 1 + 2 * (99 / 100) * Real.cos s + (99 / 100 : ℝ) ^ 2 →
      198 / 100 - 19801 / 10000 * (((1 + (99 / 100) ^ 2) * Real.cos s + 2 * (99 / 100)) / N) =
        -Real.cos s *
          (19801 / 10000 - 198 / 100 * (((1 + (99 / 100) ^ 2) * Real.cos s + 2 * (99 / 100)) / N)) :=
    fun N hN0 hNe => by
      field_simp
      rw [hNe]
      ring
  exact key _ hN rfl

/-- The factor between the height and the moved cosine. -/
def dipScale (x : ℝ) : ℝ :=
  1 - dipBump x + dipBump x / dipWave x

/-- Where the bump is not zero the wave is positive. -/
theorem dipWave_pos_of_dipBump {x : ℝ} (h : dipBump x ≠ 0) : 0 < dipWave x := by
  rw [dipWave]
  refine div_pos ?_ (dipWave_denom_pos x)
  by_contra hc
  refine h ?_
  rw [dipBump, Real.smoothStep_of_ge cos_dip_lt.1 (by linarith [cos_dip_lt.2]), sub_self]

/-- The factor is positive. -/
theorem dipScale_pos (x : ℝ) : 0 < dipScale x := by
  obtain ⟨h0, h1⟩ := dipBump_mem_Icc x
  rcases eq_or_ne (dipBump x) 0 with h | h
  · simp [dipScale, h]
  · have := div_pos (lt_of_le_of_ne h0 (Ne.symm h)) (dipWave_pos_of_dipBump h)
    rw [dipScale]
    linarith

/-- The factor is periodic and smooth. -/
theorem dipScale_spec : Periodic dipScale (2 * π) ∧ ContDiff ℝ ∞ dipScale := by
  refine ⟨fun x => by simp only [dipScale, dipBump, dipWave, Real.cos_add_two_pi],
    contDiff_iff_contDiffAt.2 fun x => ?_⟩
  have hw : ContDiff ℝ ∞ dipWave :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).div (contDiff_const.sub
      (contDiff_const.mul Real.contDiff_cos)) fun x => (dipWave_denom_pos x).ne'
  by_cases h : dipWave x = 0
  · refine (contDiff_const (c := (1 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    have hx : Real.cos (1 / 48) < Real.cos x := by
      rw [dipWave, div_eq_zero_iff] at h
      linarith [h.resolve_right (dipWave_denom_pos x).ne', cos_dip_lt.2]
    filter_upwards [Real.continuous_cos.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)] with y hy
    have hb : dipBump y = 0 := by
      rw [dipBump, Real.smoothStep_of_ge cos_dip_lt.1 (le_of_lt hy), sub_self]
    simp [dipScale, hb]
  · exact (contDiff_const.sub contDiff_dipBump).contDiffAt.add
      (contDiff_dipBump.contDiffAt.div hw.contDiffAt h)

/-- The height is the factor times the wave. -/
theorem dipHeight_eq_mul (e θ : ℝ) :
    dipHeight e θ = dipScale (θ + 3 / 8 + e) * dipWave (θ + 3 / 8 + e) := by
  rw [dipHeight, dipScale, add_mul]
  rcases eq_or_ne (dipBump (θ + 3 / 8 + e)) 0 with h | h
  · simp [h]
  · rw [div_mul_cancel₀ _ (dipWave_pos_of_dipBump h).ne']

/-- **The dip is a wave**: at the moved angle it is a positive multiple of the negative cosine. -/
theorem dipHeight_dipAngle (e s : ℝ) :
    dipHeight e (dipAngle s - 3 / 8 - e) = dipScale (dipAngle s) * -Real.cos s := by
  rw [dipHeight_eq_mul, show dipAngle s - 3 / 8 - e + 3 / 8 + e = dipAngle s by ring,
    dipWave_dipAngle]

/-- The band with the moved angle, the height scaled by `c` and the factor. -/
def dipBand {S : Type*} (G : ℝ × ℝ → S) (e c : ℝ) (p : ℝ × ℝ) : S :=
  G (dipAngle p.1 - 3 / 8 - e, c * dipScale (dipAngle p.1) * p.2)

/-- For small `c` the band is a band. -/
theorem exists_isBand_dipBand {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] :
    ∃ c₀ > 0, ∀ (G : ℝ × ℝ → S), IsBand G → ∀ e c : ℝ, 0 < c → c ≤ c₀ →
      IsBand (dipBand G e c) := by
  obtain ⟨hψ, hψper, hψd⟩ := dipAngle_spec
  obtain ⟨hper, hsm⟩ := dipScale_spec
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    hsm.continuous.continuousOn
  have hb : ∀ x, dipScale x ≤ C := fun x => by
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
    rw [he]
    exact hC (mem_image_of_mem _ (Ico_subset_Icc_self hy))
  have hC0 : 0 < C := (dipScale_pos 0).trans_le (hb 0)
  refine ⟨C⁻¹, inv_pos.2 hC0, fun G hG e c hc hcC => isBand_reparam hG
    (ψ := fun s => dipAngle s - 3 / 8 - e) (w := fun s => c * dipScale (dipAngle s))
    ((hψ.sub contDiff_const).sub contDiff_const) (contDiff_const.mul (hsm.comp hψ))
    (fun s => by rw [hψper]; ring) (fun s => by simp only [hψper, hper (dipAngle s)])
    (fun s => by rw [deriv_sub_const_fun, deriv_sub_const]; exact hψd s)
    (fun s => mul_pos hc (dipScale_pos _)) fun s => ?_⟩
  calc c * dipScale (dipAngle s) ≤ C⁻¹ * C :=
        mul_le_mul hcC (hb _) (dipScale_pos _).le (inv_nonneg.2 hC0.le)
    _ = 1 := inv_mul_cancel₀ hC0.ne'

/-- In it the graph of a wave is the graph of the dip. -/
theorem dipBand_wave {S : Type*} (G : ℝ × ℝ → S) (e c η s : ℝ) :
    dipBand G e c (s, Isotopy.wave (0, -η) s) =
      G (dipAngle s - 3 / 8 - e, c * η * dipHeight e (dipAngle s - 3 / 8 - e)) := by
  rw [dipBand, dipHeight_dipAngle]
  simp only [Isotopy.wave]
  congr 2
  ring

end FloerAnalysis.Surgery
