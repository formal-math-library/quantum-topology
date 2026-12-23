/-
Complex frames along a map of the plane that is constant outside a square.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Frames along a boxed map

Along a map of the plane that is one point outside a square the static complex frame, read across
the square, gives complex frames that are standard beside and below a larger square and do not
depend on the height above it.  Turned by a loop they are standard outside it up to whole turns
of the first coordinate.  No compactness of the manifold is used.

## Main results

* `FarFloer.Signs.exists_planeFrame`: the frames.
* `FarFloer.Signs.exists_wideBoxFrame`: the frames turned in the first coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Frames along a map of the plane.**  Along a smooth map of the plane that is `x` outside the
unit square there is a smooth field of complex frames, the standard one at `x` beside and below
the square of twice the size, and independent of the height from two on. -/
theorem exists_planeFrame {v : ℝ × ℝ → X} {x : X}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v)
    (hx : ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x) :
    ∃ Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ p, IsUnit (Φ p) ∧ Commute (Φ p) (Gauge.mulI d)) ∧
      (∀ p z, v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffAt ℝ ∞ (fun p' => chartDeriv z (v p') * Φ p') p) ∧
      (∀ p : ℝ × ℝ, 2 ≤ |p.1| ∨ p.2 ≤ -2 → Φ p = 1) ∧
      ∀ a b, 2 ≤ b → Φ (a, b) = Φ (a, 2) := by
  -- the square read as a strip
  set g : ℝ → ℝ := fun t => 4 / Real.pi * Real.arctan t with hg
  set h : ℝ → ℝ := fun a => Real.tan (Real.pi / 4 * a) with hh
  have hπ := Real.pi_pos
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul Real.contDiff_arctan
  have hg1 : ∀ t, 1 ≤ |t| → 1 ≤ |g t| := fun t ht => by
    have e : g 1 = 1 := by simp [hg, Real.arctan_one]
    have em : g (-1) = -1 := by simp [hg, Real.arctan_neg, Real.arctan_one]
    have hmono : Monotone g := fun _ _ hab =>
      mul_le_mul_of_nonneg_left (Real.arctan_mono hab) (by positivity)
    rcases le_abs.1 ht with ht | ht
    · exact le_abs.2 (Or.inl (e.symm.trans_le (hmono ht)))
    · exact le_abs.2 (Or.inr (by linarith [hmono (show t ≤ -1 by linarith)]))
  have hhin : ∀ a, |a| < 2 → Real.pi / 4 * a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun a ha => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ha
    constructor <;> nlinarith
  have hgh : ∀ a, |a| < 2 → g (h a) = a := fun a ha => by
    simp only [hg, hh]
    rw [Real.arctan_tan (hhin a ha).1 (hhin a ha).2]
    field_simp
  set w : ℝ × ℝ → X := fun q => v (g q.2, 4 * q.1 - 2)
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ w := hv.comp
    (contMDiff_iff_contDiff.2 ((hgs.comp contDiff_snd).prodMk
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)))
  obtain ⟨Θ, R, cm, cp, hR, hR1, hΘ, hΘs⟩ := exists_complexFrame (v := w) (x := x) (y := x)
    (R := 1) hw.contMDiffOn
    (fun q _ hq => hx _ (Or.inl (hg1 _ (le_abs.2 (Or.inr (by linarith))))))
    (fun q _ hq => hx _ (Or.inl (hg1 _ (le_abs.2 (Or.inl hq)))))
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => ((clampHeight p.2 + 2) / 4, h p.1) with hφ
  have hφmem : ∀ p, φ p ∈ HeegaardFloer.strip := fun p => by
    obtain ⟨⟨h1, h2⟩, -⟩ := clampHeight_spec p.2
    exact ⟨⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩,
      mem_univ _⟩
  have hfoot : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ HeegaardFloer.strip := fun t =>
    ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  set F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    Θ (φ p) * Ring.inverse (Θ (0, h p.1)) with hF
  set Φ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => if |p.1| < 2 then F p else 1 with hΦ
  have hFu : ∀ p, IsUnit (F p) ∧ Commute (F p) (Gauge.mulI d) := fun p => by
    obtain ⟨hu, hI, -⟩ := hΘ _ (hφmem p)
    obtain ⟨hu0, hI0, -⟩ := hΘ _ (hfoot (h p.1))
    exact ⟨hu.mul hu0.ringInverse, hI.mul_left (commute_inverse hI0 hu0)⟩
  -- beyond the time at which the frame stands still it is one
  have hone : ∀ p : ℝ × ℝ, g R < |p.1| → Φ p = 1 := fun p hp => by
    by_cases h2 : |p.1| < 2
    · obtain ⟨hu, -, hm, hq⟩ := hΘ _ (hφmem p)
      obtain ⟨hu0, -, hm0, hq0⟩ := hΘ _ (hfoot (h p.1))
      have key : R ≤ |h p.1| := by
        by_contra! hlt
        obtain ⟨h1, h3⟩ := abs_lt.1 hlt
        have e1 : g (h p.1) < g R :=
          mul_lt_mul_of_pos_left (Real.arctan_strictMono h3) (by positivity)
        have e2 : g (-R) < g (h p.1) :=
          mul_lt_mul_of_pos_left (Real.arctan_strictMono h1) (by positivity)
        have e3 : g (-R) = -g R := by simp [hg, Real.arctan_neg]
        rw [hgh _ h2] at e1 e2
        exact hp.not_gt (abs_lt.2 ⟨by linarith, e1⟩)
      rw [hΦ]
      simp only [if_pos h2, hF]
      rcases le_abs.1 key with hk | hk
      · rw [hq hk, ← hq0 hk, Ring.mul_inverse_cancel _ hu0]
      · rw [hm (show (φ p).2 ≤ -R by simp only [hφ]; linarith), ← hm0 (show h p.1 ≤ -R by linarith),
          Ring.mul_inverse_cancel _ hu0]
    · simp only [hΦ, if_neg h2]
  have hgR : g R < 2 := by
    calc g R < 4 / Real.pi * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two R) (by positivity)
      _ = 2 := by field_simp; norm_num
  have hgR1 : 1 ≤ g R := by
    have := mul_le_mul_of_nonneg_left (Real.arctan_mono hR1) (show 0 ≤ 4 / Real.pi by positivity)
    simpa [hg, Real.arctan_one] using this
  refine ⟨Φ, fun p => ?_, fun p z hz => ?_, fun p hp => ?_, fun a b hb => ?_⟩
  · by_cases h2 : |p.1| < 2
    · simp only [hΦ, if_pos h2]
      exact hFu p
    · simp only [hΦ, if_neg h2]
      exact ⟨isUnit_one, Commute.one_left _⟩
  · rcases lt_or_ge |p.1| 2 with h2 | h2
    · have hnear : ∀ᶠ p' in 𝓝 p, |p'.1| < 2 :=
        (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const h2
      have hvw : ∀ p' : ℝ × ℝ, |p'.1| < 2 → w (φ p') = v p' := fun p' h' => by
        obtain ⟨-, h3, h4⟩ := clampHeight_spec p'.2
        show v (g (h p'.1), 4 * ((clampHeight p'.2 + 2) / 4) - 2) = _
        rw [hgh _ h', show 4 * ((clampHeight p'.2 + 2) / 4) - 2 = clampHeight p'.2 by ring]
        rcases le_or_gt |p'.2| 1 with hs | hs
        · rw [clampHeight, blend_of_abs_le (by rw [abs_div, abs_two]; linarith)]
        · rw [hx p' (Or.inr hs.le), hx _ (Or.inr ?_)]
          show 1 ≤ |clampHeight p'.2|
          rcases lt_abs.1 hs with hs | hs
          · exact le_abs.2 (Or.inl (h3 hs.le))
          · exact le_abs.2 (Or.inr (by linarith [h4 (by linarith)]))
      have hhs : ContDiffAt ℝ ∞ h p.1 :=
        (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hhin _ h2)).ne').comp _
          (contDiffAt_const.mul contDiffAt_id)
      have hφs : ContDiffAt ℝ ∞ φ p :=
        (((contDiff_clampHeight.comp contDiff_snd).add contDiff_const).div_const
          4).contDiffAt.prodMk
          (hhs.comp p contDiffAt_fst)
      have h1 : ContDiffAt ℝ ∞ (fun p' => chartDeriv z (w (φ p')) * Θ (φ p')) p :=
        contDiffWithinAt_univ.1 ((hΘs _ (hφmem p) z (by rwa [hvw p h2])).comp p
          hφs.contDiffWithinAt fun p' _ => hφmem p')
      have hfootx : ∀ t, w (0, t) = x := fun t => hx _ (Or.inr (by norm_num))
      have h0 : ContDiffAt ℝ ∞ (fun p' : ℝ × ℝ => Θ (0, h p'.1)) p := by
        have := contDiffWithinAt_univ.1 ((hΘs _ (hfoot (h p.1)) x
          (by rw [hfootx]; exact mem_extChartAt_source x)).comp p
          (f := fun p' : ℝ × ℝ => ((0 : ℝ), h p'.1))
          (contDiffAt_const.prodMk (hhs.comp p contDiffAt_fst)).contDiffWithinAt
          fun p' _ => hfoot _)
        simpa [Function.comp_def, hfootx, chartDeriv_self] using this
      obtain ⟨u, hu⟩ := (hΘ _ (hfoot (h p.1))).1
      have h0i : ContDiffAt ℝ ∞ (fun p' : ℝ × ℝ => Ring.inverse (Θ (0, h p'.1))) p :=
        (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (Θ (0, h p.1))).comp p
          (f := fun p' : ℝ × ℝ => Θ (0, h p'.1)) h0
      refine (h1.mul h0i).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with p' hp'
      simp only [hΦ, if_pos hp', hF, hvw p' hp', mul_assoc]
    · refine (contDiffAt_const (c := chartDeriv (d := d) z x)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_abs.comp continuous_fst).continuousAt (lt_of_lt_of_le hgR h2)] with p' hp'
      rw [hone p' hp', mul_one, hx p' (Or.inl (hgR1.trans hp'.le))]
  · rcases lt_or_ge |p.1| 2 with h2 | h2
    · rcases hp with hp | hp
      · linarith
      have e : φ p = (0, h p.1) := by
        simp only [hφ, clampHeight, blend_of_le (show p.2 / 2 ≤ -1 by linarith)]
        norm_num
      simp only [hΦ, if_pos h2, hF, e, Ring.mul_inverse_cancel _ (hΘ _ (hfoot _)).1]
    · exact hone p (lt_of_lt_of_le hgR h2)
  · simp only [hΦ, hF, hφ, clampHeight]
    rw [blend_of_ge (show (1 : ℝ) ≤ b / 2 by linarith),
      blend_of_ge (show (1 : ℝ) ≤ 2 / 2 by norm_num)]

variable [NeZero d]

/-- **The frames along a boxed map.**  Outside a disc they are the frames rotated from `B` by the
angles `a`, turned `k` times in the first coordinate. -/
theorem exists_wideBoxFrame {v : ℝ × ℝ → X} {x : X}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v)
    (hx : ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B ∧ Commute B (Gauge.mulI d))
    (a : Fin d → ℝ) :
    ∃ (k : ℤ) (Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ q, IsUnit (Ψ q) ∧ Commute (Ψ q) (Gauge.mulI d)) ∧
      (∀ q z, v (scaled q) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffAt ℝ ∞ (fun q' => chartDeriv z (v (scaled q')) * Ψ q') q) ∧
      ∀ q : ℝ × ℝ, 2 ≤ |(scaled q).1| ∨ (scaled q).2 ≤ -2 ∨ 3 ≤ (scaled q).2 →
        Ψ q = B * TR.endRotation a q.1 *
          firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * turnAngle q)) := by
  obtain ⟨Φ, hΦu, hΦs, hΦ1, hΦtop⟩ := exists_planeFrame hv hx
  have hline : ContDiff ℝ ∞ fun t : ℝ => Φ (t, 2) := contDiff_iff_contDiffAt.2 fun t => by
    have hvt : ∀ t : ℝ, v (t, 2) = x := fun t => hx _ (Or.inr (by norm_num))
    have h := (hΦs (t, 2) x (by rw [hvt]; exact mem_extChartAt_source x)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
    simpa [Function.comp_def, hvt, chartDeriv_self] using h
  set L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t => Ring.inverse B * Ring.inverse (Φ (t, 2)) * B
  have hLs : ContDiff ℝ ∞ L := by
    refine (contDiff_const.clm_comp (contDiff_iff_contDiffAt.2 fun t => ?_)).clm_comp contDiff_const
    obtain ⟨u, hu⟩ := (hΦu (t, 2)).1
    exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (Φ (t, 2))).comp t
      hline.contDiffAt
  obtain ⟨m, P, hPs, hPu, hP0, hP1, hPout⟩ := exists_loop_homotopy (T := 2) hLs
    (fun t => (hB.1.ringInverse.mul (hΦu _).1.ringInverse).mul hB.1)
    (fun t => ((commute_inverse hB.2 hB.1).mul_left
      (commute_inverse (hΦu _).2 (hΦu _).1)).mul_left hB.2)
    (fun t ht => by
      show Ring.inverse B * Ring.inverse (Φ (t, 2)) * B = 1
      rw [hΦ1 (t, 2) (Or.inl ht), Ring.inverse_one, mul_one, Ring.inverse_mul_cancel _ hB.1])
    contDiff_phaseStep (fun t ht => blend_of_le (by linarith))
    (fun t ht => blend_of_ge (by linarith))
  set k : ℤ := -m
  have hk : ∀ s : ℝ, firstScale d (Complex.exp (2 * Real.pi * Complex.I * k * s)) =
      TR.endRotation (shiftEnd (-m) (0 : Fin d → ℝ)) s := fun s =>
    (endRotation_shiftEnd_zero k s).symm
  set ζ : ℝ → ℝ := fun b => Real.smoothTransition (b - 2)
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp (2 * Real.pi * Complex.I * k *
    (phaseShare q.2 * (q.1 - phaseStep (scaled q).1) : ℝ))
  set Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    Φ (scaled q) * (B * P (ζ (scaled q).2, (scaled q).1) * TR.endRotation a q.1 *
      firstScale d (E q)) with hΨ
  refine ⟨k, Ψ, fun q => ⟨(hΦu _).1.mul (((hB.1.mul (hPu _).1).mul
    (isUnit_endRotation _ _)).mul (isUnit_firstScale (Complex.exp_ne_zero _))),
    (hΦu _).2.mul_left (((hB.2.mul_left (hPu _).2).mul_left (commute_endRotation _ _)).mul_left
      (commute_firstScale_mulI _))⟩, fun q z hz => ?_, fun q hq => ?_⟩
  · have hrest : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        B * P (ζ (scaled q).2, (scaled q).1) * TR.endRotation a q.1 * firstScale d (E q) := by
      refine ((contDiff_const.clm_comp (hPs.comp (((Real.smoothTransition.contDiff.comp
        ((contDiff_snd.comp contDiff_scaled).sub contDiff_const))).prodMk
          (contDiff_fst.comp contDiff_scaled)))).clm_comp
        ((TR.contDiff_endRotation a).comp contDiff_fst)).clm_comp (contDiff_firstScale ?_)
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)).mul
          (contDiff_fst.sub (contDiff_phaseStep.comp (contDiff_fst.comp contDiff_scaled)))))).cexp
    simpa only [hΨ, Function.comp_apply, mul_assoc] using
      ((hΦs (scaled q) z hz).comp q contDiff_scaled.contDiffAt).mul hrest.contDiffAt
  · set σ := phaseStep (scaled q).1
    have key : Φ (scaled q) * (B * P (ζ (scaled q).2, (scaled q).1)) = B *
        firstScale d (Complex.exp (2 * Real.pi * Complex.I * k *
          ((if 0 < q.2 then σ else 0 : ℝ) : ℂ))) := by
      rcases hq with h | h | h
      · rw [hΦ1 _ (Or.inl h), hPout _ _ h, one_mul, mul_one]
        have : Complex.exp (2 * Real.pi * Complex.I * k * ((if 0 < q.2 then σ else 0 : ℝ) : ℂ)) =
            1 := by
          refine Complex.exp_eq_one_iff.2 ?_
          split_ifs
          · rcases phaseStep_eq_zero_or_one (one_le_two.trans h) with e | e
            · exact ⟨0, by simp [σ, e]⟩
            · exact ⟨k, by simp [σ, e]; ring⟩
          · exact ⟨0, by simp⟩
        rw [this, firstScale_one, mul_one]
      · rw [hΦ1 _ (Or.inr h), show ζ (scaled q).2 = 0 from
          Real.smoothTransition.zero_of_nonpos (by linarith), hP0,
          if_neg (by simp [scaled] at h; linarith)]
        simp [firstScale_one]
      · have htop : Φ (scaled q) = Φ ((scaled q).1, 2) :=
          hΦtop (scaled q).1 (scaled q).2 (by linarith)
        rw [htop, show ζ (scaled q).2 = 1 from
          Real.smoothTransition.one_of_one_le (show 1 ≤ (scaled q).2 - 2 by linarith), hP1,
          endRotation_smul, mul_one,
          if_pos (by simp [scaled] at h; linarith), hk]
        show Φ ((scaled q).1, 2) * (B * (Ring.inverse B * Ring.inverse (Φ ((scaled q).1, 2)) * B *
          _)) = _
        simp only [← mul_assoc]
        rw [mul_assoc (Φ _) B, Ring.mul_inverse_cancel _ hB.1, mul_one,
          Ring.mul_inverse_cancel _ (hΦu _).1, one_mul]
    show Φ (scaled q) * (B * P _ * _ * _) = _
    rw [mul_assoc (B * P _), ← mul_assoc (Φ _), key,
      mul_assoc B (TR.endRotation a q.1), mul_assoc B,
      ← mul_assoc (firstScale d _) (TR.endRotation a q.1),
      (commute_firstScale_endRotation _ a q.1).eq, mul_assoc (TR.endRotation a q.1),
      firstScale_mul, ← Complex.exp_add, turnAngle]
    congr 4
    push_cast
    ring

end FarFloer.Signs
