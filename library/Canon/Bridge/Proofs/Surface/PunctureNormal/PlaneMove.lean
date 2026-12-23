/-
Pushing the difference between a punctured disc and its filling into the puncture.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Bridge.Proofs.Surface.PunctureNormal.Filling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves of the punctured plane that fill a puncture

An orientation-preserving embedding of the punctured unit disc, continuous at the origin, is
made smooth at the origin by composing it with a diffeomorphism of the punctured plane supported
in the disc, and this diffeomorphism is joined to the identity by scaling its support down into
the puncture (the trick of Alexander).

## Main results

* `Canon.exists_punctured_move`: the move.
-/

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Canon

variable {d : ℂ → ℂ} {r : ℝ}

private def shrink (d : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  if Real.smoothTransition t = 1 then z
  else (1 - Real.smoothTransition t) • d ((1 - Real.smoothTransition t)⁻¹ • z)

private theorem shrink_pos {t : ℝ} (h : Real.smoothTransition t ≠ 1) :
    0 < 1 - Real.smoothTransition t :=
  sub_pos.2 (lt_of_le_of_ne (Real.smoothTransition.le_one t) h)

private theorem shrink_comp {e : ℂ → ℂ} (h : ∀ z, e (d z) = z) (t : ℝ) (z : ℂ) :
    shrink e t (shrink d t z) = z := by
  rcases eq_or_ne (Real.smoothTransition t) 1 with hs | hs
  · simp [shrink, hs]
  · simp only [shrink, hs, if_false, smul_smul, inv_mul_cancel₀ (shrink_pos hs).ne', one_smul, h,
      mul_inv_cancel₀ (shrink_pos hs).ne']

private theorem shrink_eq_self (hid : ∀ z, r ≤ ‖z‖ → d z = z) (hr : 0 ≤ r) (t : ℝ) {z : ℂ}
    (hz : (1 - Real.smoothTransition t) * r ≤ ‖z‖) : shrink d t z = z := by
  rcases eq_or_ne (Real.smoothTransition t) 1 with hs | hs
  · simp [shrink, hs]
  · have hpos := shrink_pos hs
    have h : r ≤ ‖(1 - Real.smoothTransition t)⁻¹ • z‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, le_inv_mul_iff₀ hpos]
      exact hz
    simp only [shrink, hs, if_false, hid _ h, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem contDiffOn_shrink (hd : ContDiffOn ℝ ∞ d {0}ᶜ) (hr : 0 < r)
    (hid : ∀ z, r ≤ ‖z‖ → d z = z) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => shrink d q.1 q.2) (univ ×ˢ {0}ᶜ) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  rcases eq_or_ne (Real.smoothTransition t) 1 with hs | hs
  · refine (contDiffAt_snd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : IsOpen {q : ℝ × ℂ | (1 - Real.smoothTransition q.1) * r < ‖q.2‖} :=
      isOpen_lt ((continuous_const.sub (Real.smoothTransition.continuous.comp continuous_fst)).mul
        continuous_const) continuous_snd.norm
    filter_upwards [hopen.mem_nhds (show (1 - Real.smoothTransition t) * r < ‖z‖ by
      rw [hs]; simpa using hz)] with q hq
    exact shrink_eq_self hid hr.le q.1 hq.le
  · have hsm : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => 1 - Real.smoothTransition q.1) (t, z) :=
      contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp _ contDiffAt_fst)
    have harg : ContDiffAt ℝ ∞
        (fun q : ℝ × ℂ => (1 - Real.smoothTransition q.1)⁻¹ • q.2) (t, z) :=
      (hsm.inv (shrink_pos hs).ne').smul contDiffAt_snd
    have hd' : ContDiffAt ℝ ∞ d ((1 - Real.smoothTransition t)⁻¹ • z) :=
      hd.contDiffAt (isOpen_compl_singleton.mem_nhds
        (smul_ne_zero (inv_ne_zero (shrink_pos hs).ne') hz))
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ =>
        (1 - Real.smoothTransition q.1) • d ((1 - Real.smoothTransition q.1)⁻¹ • q.2)) (t, z) :=
      hsm.smul (hd'.comp (t, z) harg)
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(Real.smoothTransition.continuous.comp continuous_fst).continuousAt.eventually_ne
      (show (Real.smoothTransition ∘ Prod.fst) (t, z) ≠ 1 from hs)] with q hq
    exact if_neg hq

/-- **Moves into a puncture.** An embedding `g` of the punctured unit disc which is continuous at
the origin, fixes it and preserves orientation becomes smooth at the origin after composition
with the first stage of a smooth isotopy of the punctured plane supported in the disc and ending
at the identity. -/
theorem exists_punctured_move {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 1 \ {0}))
    (hc : ContinuousAt g 0) (hg0 : g 0 = 0) (hinj : InjOn g (ball 0 1))
    (hpos : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, 0 < (fderiv ℝ g z).det) :
    ∃ (r : ℝ) (u : ℝ → ℂ ≃ₜ ℂ) (q : ℂ → ℂ), 0 < r ∧ r < 1 ∧ (∀ z, u 1 z = z) ∧
      (∀ t, u t 0 = 0) ∧ (∀ t z, r ≤ ‖z‖ → u t z = z) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => u p.1 p.2) (univ ×ˢ {0}ᶜ) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (u p.1).symm p.2) (univ ×ˢ {0}ᶜ) ∧
      ContDiffOn ℝ ∞ q (ball 0 r) ∧ InjOn q (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, Bijective (fderiv ℝ q z)) ∧
      ∀ z ∈ ball (0 : ℂ) r, g (u 0 z) = q z := by
  obtain ⟨r, η, hη, hηr, hr1, q, hq, hqi, hqd, hq0, hqg, hqim⟩ :=
    exists_smooth_filling one_pos hg hc hg0 hinj hpos
  have hr : 0 < r := hη.trans hηr
  set K := closedBall (0 : ℂ) (r + η)
  set W := ball (0 : ℂ) 1 \ {0}
  have hKball : K ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hcK : ContinuousOn g K := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hne
    · exact hc.continuousWithinAt
    · exact ((hg.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hKball hz, hne⟩)).continuousAt).continuousWithinAt
  have hiK : InjOn g K := hinj.mono hKball
  have hBR : ball (0 : ℂ) r ⊆ ball 0 (r + η) := ball_subset_ball (by linarith)
  let d : ℂ → ℂ := fun z => if ‖z‖ < r then invFunOn g K (q z) else z
  have hmem : ∀ {z : ℂ}, ‖z‖ < r → ∃ y ∈ ball (0 : ℂ) r, g y = q z := fun {z} hz =>
    hqim.le (mem_image_of_mem q (mem_ball_zero_iff.2 hz))
  have hinv : ∀ {y : ℂ}, y ∈ K → invFunOn g K (g y) = y := fun hy => hiK.leftInvOn_invFunOn hy
  have hdr : ∀ {z : ℂ}, ‖z‖ < r → ‖d z‖ < r ∧ g (d z) = q z := fun {z} hz => by
    obtain ⟨y, hy, hyz⟩ := hmem hz
    have hyr := mem_ball_zero_iff.1 hy
    have e : d z = y := by
      simp only [d, if_pos hz, ← hyz]
      exact hinv (mem_closedBall_zero_iff.2 (by linarith))
    exact ⟨e ▸ hyr, e ▸ hyz⟩
  have hdout : ∀ {z : ℂ}, r ≤ ‖z‖ → d z = z := fun {z} hz => by simp [d, not_lt.2 hz]
  have hdq : ∀ z ∈ ball (0 : ℂ) (r + η), g (d z) = q z ∧ d z ∈ K := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rcases lt_or_ge ‖z‖ r with h | h
    · exact ⟨(hdr h).2, mem_closedBall_zero_iff.2 (by linarith [(hdr h).1])⟩
    · rw [hdout h]
      exact ⟨(hqg z (by linarith) hz).symm, mem_closedBall_zero_iff.2 hz.le⟩
  have hd0 : d 0 = 0 := by
    refine hiK (hdq 0 (mem_ball_self (by linarith))).2 (mem_closedBall_self (by linarith)) ?_
    rw [(hdq 0 (mem_ball_self (by linarith))).1, hq0, hg0]
  have hbij : Bijective d := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · rcases lt_or_ge ‖a‖ r with ha | ha <;> rcases lt_or_ge ‖b‖ r with hb | hb
      · exact hqi (hBR (mem_ball_zero_iff.2 ha)) (hBR (mem_ball_zero_iff.2 hb))
          (by rw [← (hdr ha).2, ← (hdr hb).2, hab])
      · rw [hdout hb] at hab
        linarith [(hdr ha).1, congrArg norm hab]
      · rw [hdout ha] at hab
        linarith [(hdr hb).1, congrArg norm hab]
      · rwa [hdout ha, hdout hb] at hab
    · rcases lt_or_ge ‖y‖ r with hy | hy
      · obtain ⟨z, hz, hzy⟩ := hqim.symm ▸ mem_image_of_mem g (mem_ball_zero_iff.2 hy)
        have hz' := mem_ball_zero_iff.1 hz
        exact ⟨z, hiK (mem_closedBall_zero_iff.2 (by linarith [(hdr hz').1]))
          (mem_closedBall_zero_iff.2 (by linarith)) ((hdr hz').2.trans hzy)⟩
      · exact ⟨y, hdout hy⟩
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun z => by
    rcases lt_or_ge ‖z‖ (r + η) with h | h
    · have hU := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)
      have hcont : ContinuousOn (invFunOn g K ∘ q) (ball 0 (r + η)) :=
        (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hcK hiK).comp hq.continuousOn
          fun w hw => ⟨_, (hdq w hw).2, (hdq w hw).1⟩
      refine (hcont.continuousAt hU).congr (eventually_of_mem hU fun w hw => ?_)
      show invFunOn g K (q w) = d w
      rw [← (hdq w hw).1, hinv (hdq w hw).2]
    · refine continuousAt_id.congr (eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖z‖ by linarith))
        fun w (hw : r < ‖w‖) => (hdout hw.le).symm)
  -- the inverse is continuous
  let e := Equiv.ofBijective d hbij
  have hec : Continuous e.symm := by
    have h1 : IsClosed {z : ℂ | r ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hmaps : d '' closedBall 0 r = closedBall 0 r := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ⟨e.symm y, ?_,
        e.apply_symm_apply y⟩
      · rw [mem_preimage, mem_closedBall_zero_iff] at *
        rcases hz.lt_or_eq with h | h
        · exact (hdr h).1.le
        · rw [hdout h.ge]; exact hz
      · rw [mem_closedBall_zero_iff] at *
        by_contra hcon
        have hlt : r < ‖e.symm y‖ := not_le.1 hcon
        have : d (e.symm y) = e.symm y := hdout hlt.le
        rw [show d (e.symm y) = y from e.apply_symm_apply y] at this
        rw [← this] at hlt
        linarith
    have h2 : ContinuousOn e.symm (closedBall 0 r) := by
      refine (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hdc.continuousOn
        (hbij.1.injOn (s := closedBall (0 : ℂ) r))).mono hmaps.ge |>.congr fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := hmaps.ge hy
      rw [hbij.1.injOn.leftInvOn_invFunOn hz, show d z = e z from rfl, e.symm_apply_apply]
    have h3 : ContinuousOn e.symm {z : ℂ | r ≤ ‖z‖} := continuousOn_id.congr fun y hy =>
      e.symm_apply_eq.2 (hdout hy).symm
    rw [← continuousOn_univ]
    refine (h2.union_of_isClosed h3 isClosed_closedBall h1).mono fun z _ => ?_
    rcases le_or_gt ‖z‖ r with h | h
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr h.le
  -- smoothness off the origin
  have hWb : ∀ z ∈ W, Bijective (fderiv ℝ g z) := fun z hz =>
    ((fderiv ℝ g z).toLinearMap.equivOfDetNeZero (hpos z hz).ne').bijective
  obtain ⟨hWo, hWi⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv
    (isOpen_ball.sdiff isClosed_singleton) hg (hinj.mono sdiff_subset) hWb
  have hdW : ∀ z ∈ ball (0 : ℂ) (r + η), z ≠ 0 → d z ∈ W := fun z hz h0 =>
    ⟨hKball (hdq z hz).2, fun h => h0 (hbij.1 ((mem_singleton_iff.1 h).trans hd0.symm))⟩
  have hnear : ∀ z ∈ ball (0 : ℂ) (r + η), z ≠ 0 →
      ContDiffAt ℝ ∞ d z ∧ Bijective (fderiv ℝ d z) := fun z hz h0 => by
    have hU := (isOpen_ball.sdiff isClosed_singleton).mem_nhds
      (show z ∈ ball (0 : ℂ) (r + η) \ {0} from ⟨hz, h0⟩)
    have hqat : ContDiffAt ℝ ∞ q z := hq.contDiffAt (isOpen_ball.mem_nhds hz)
    have hiat : ContDiffAt ℝ ∞ (invFunOn g W) (q z) := hWi.contDiffAt
      (hWo.mem_nhds ((hdq z hz).1 ▸ mem_image_of_mem g (hdW z hz h0)))
    have hsm : ContDiffAt ℝ ∞ d z :=
      (hiat.comp z hqat).congr_of_eventuallyEq (eventually_of_mem hU fun w hw => by
        show d w = invFunOn g W (q w)
        rw [← (hdq w hw.1).1, (hinj.mono sdiff_subset).leftInvOn_invFunOn
          (hdW w hw.1 hw.2)])
    refine ⟨hsm, ?_⟩
    have hgd : DifferentiableAt ℝ g (d z) := (hg.contDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hdW z hz h0))).differentiableAt (by simp)
    have e1 : fderiv ℝ q z = (fderiv ℝ g (d z)).comp (fderiv ℝ d z) := by
      rw [← fderiv_comp z hgd (hsm.differentiableAt (by simp))]
      exact (Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem hU fun w hw => (hdq w hw.1).1)).symm
    have h3 := congrArg ContinuousLinearMap.det e1
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h3
    refine ((fderiv ℝ d z).toLinearMap.equivOfDetNeZero fun h => ?_).bijective
    rw [h, mul_zero] at h3
    exact (hqd z hz).ne' h3
  have hfar : ∀ z : ℂ, r < ‖z‖ → ContDiffAt ℝ ∞ d z ∧ Bijective (fderiv ℝ d z) := fun z hz => by
    have he : d =ᶠ[𝓝 z] id := eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
      fun w (hw : r < ‖w‖) => hdout hw.le
    refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, fderiv_id]
    exact bijective_id
  have hall : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ d z ∧ Bijective (fderiv ℝ d z) := fun z hz => by
    rcases lt_or_ge ‖z‖ (r + η) with h | h
    · exact hnear z (mem_ball_zero_iff.2 h) hz
    · exact hfar z (by linarith)
  have hds : ContDiffOn ℝ ∞ d {0}ᶜ := fun z hz => (hall z hz).1.contDiffWithinAt
  obtain ⟨-, hei⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_compl_singleton hds
    hbij.1.injOn fun z hz => (hall z hz).2
  have hes : ContDiffOn ℝ ∞ e.symm {0}ᶜ := by
    have hsub : ({0}ᶜ : Set ℂ) ⊆ d '' {0}ᶜ := fun y hy => ⟨e.symm y, fun h => hy <| by
      show y = 0
      rw [← e.apply_symm_apply y, show e.symm y = 0 from h]
      exact hd0, e.apply_symm_apply y⟩
    refine (hei.mono hsub).congr fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hsub hy
    rw [hbij.1.injOn.leftInvOn_invFunOn hz, show d z = e z from rfl, e.symm_apply_apply]
  have heid : ∀ z, r ≤ ‖z‖ → e.symm z = z := fun z hz => e.symm_apply_eq.2 (hdout hz).symm
  have hcshr : ∀ f : ℂ → ℂ, Continuous f → ∀ t, Continuous (shrink f t) := fun f hf t => by
    rcases eq_or_ne (Real.smoothTransition t) 1 with hs | hs
    · rw [show shrink f t = id from funext fun z => by simp [shrink, hs]]
      exact continuous_id
    · rw [show shrink f t = fun z => (1 - Real.smoothTransition t) •
        f ((1 - Real.smoothTransition t)⁻¹ • z) from funext fun z => by simp [shrink, hs]]
      fun_prop
  let u : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := shrink d t
      invFun := shrink e.symm t
      left_inv := shrink_comp e.symm_apply_apply t
      right_inv := shrink_comp e.apply_symm_apply t
      continuous_toFun := hcshr d hdc t
      continuous_invFun := hcshr e.symm hec t }
  refine ⟨r, u, q, hr, by linarith, fun z => ?_, fun t => ?_, fun t z hz => ?_,
    contDiffOn_shrink hds hr fun z hz => hdout hz, contDiffOn_shrink hes hr heid,
    hq.mono hBR, hqi.mono hBR,
    fun z hz => ((fderiv ℝ q z).toLinearMap.equivOfDetNeZero (hqd z (hBR hz)).ne').bijective,
    fun z hz => ?_⟩
  · show shrink d 1 z = z
    simp [shrink, Real.smoothTransition.one]
  · show shrink d t 0 = 0
    simp [shrink, hd0]
  · refine shrink_eq_self (fun w hw => hdout hw) hr.le t (le_trans ?_ hz)
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  · show g (shrink d 0 z) = q z
    simpa [shrink, Real.smoothTransition.zero] using (hdr (mem_ball_zero_iff.1 hz)).2

end Canon
