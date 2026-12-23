/-
A level crossed transversally by curves on circles after a small motion.
-/
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A transversal level on the rim

In the punctured plane, read as a cylinder by the direction and the logarithm of the norm, let a
set be, in a band of levels, the preimage of finitely many circles under an embedding of an open
set. A small motion with compact support in the band makes the embedding smooth there, and then by
Morse and Sard some level near zero meets the set in finitely many points, near each of which it
is a graph over the levels.

## Main results

* `SkeinStructure.Guts.exists_motion_crossings`: the motion, the level and the graphs.
-/

open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff unitInterval InnerProductSpace

noncomputable section

namespace SkeinStructure.Guts

/-- A closed band of levels in the punctured plane is compact. -/
theorem isCompact_band (c : ℝ) : IsCompact {u : ℂ | u ≠ 0 ∧ |Real.log ‖u‖| ≤ c} := by
  have : {u : ℂ | u ≠ 0 ∧ |Real.log ‖u‖| ≤ c} =
      closedBall 0 (Real.exp c) ∩ {u | Real.exp (-c) ≤ ‖u‖} := by
    ext u
    rw [mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq, mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨hu, h1, h2⟩
      exact ⟨(Real.log_le_iff_le_exp (norm_pos_iff.2 hu)).1 h2,
        (Real.le_log_iff_exp_le (norm_pos_iff.2 hu)).1 h1⟩
    · rintro ⟨h2, h1⟩
      have hu : 0 < ‖u‖ := (Real.exp_pos _).trans_le h1
      exact ⟨norm_pos_iff.1 hu, (Real.le_log_iff_exp_le hu).2 h1,
        (Real.log_le_iff_le_exp hu).2 h2⟩
  rw [this]
  exact (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_norm)

/-- Two different circles meet in finitely many points. -/
private theorem finite_inter_circles {a b : ℂ} {r s : ℝ} (h : ¬ (a = b ∧ r = s)) :
    {w : ℂ | ‖w - a‖ = r ∧ ‖w - b‖ = s}.Finite := by
  rcases eq_or_ne a b with rfl | hab
  · exact (finite_empty).subset fun w hw => h ⟨rfl, hw.1.symm.trans hw.2⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set c : ℝ := (r ^ 2 - s ^ 2 + ‖b - a‖ ^ 2) / 2
  set y : ℝ := √(r ^ 2 * ‖b - a‖ ^ 2 - c ^ 2)
  refine ((Set.toFinite ({(⟨c, y⟩ : ℂ), ⟨c, -y⟩} : Set ℂ)).image
    fun q => a + q / starRingEnd ℂ (b - a)).subset fun w ⟨h1, h2⟩ => ?_
  refine ⟨(w - a) * starRingEnd ℂ (b - a), ?_, by
    dsimp only
    rw [mul_div_cancel_right₀ _ ((map_ne_zero (starRingEnd ℂ)).2 hd), add_sub_cancel]⟩
  have hre : ((w - a) * starRingEnd ℂ (b - a)).re = c := by
    have e1 : ‖w - a‖ ^ 2 = r ^ 2 := by rw [h1]
    have e2 : ‖w - b‖ ^ 2 = s ^ 2 := by rw [h2]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at e1 e2
    simp only [c, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    linarith
  have hsq : ((w - a) * starRingEnd ℂ (b - a)).im ^ 2 = r ^ 2 * ‖b - a‖ ^ 2 - c ^ 2 := by
    have : ‖(w - a) * starRingEnd ℂ (b - a)‖ ^ 2 = r ^ 2 * ‖b - a‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, h1, mul_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at this
    linarith
  have hy : y ^ 2 = ((w - a) * starRingEnd ℂ (b - a)).im ^ 2 := by
    rw [Real.sq_sqrt (hsq ▸ sq_nonneg _), hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy.symm with h' | h'
  · exact .inl (Complex.ext hre h')
  · exact .inr (Complex.ext hre h')

/-- A real function on the plane and the equation of a circle are coordinates at a point of the
circle where the function changes along it. -/
private theorem isRegularAt_pair {M : ℂ → ℝ} {w a : ℂ} (r : ℝ) (hM : ContDiffAt ℝ ∞ M w)
    (hw : w ≠ a) (hne : fderiv ℝ M w (Complex.I * (w - a)) ≠ 0) :
    Canon.IsRegularAt
      (fun v => (M v : ℂ) + ((‖v - a‖ ^ 2 - r ^ 2 : ℝ) : ℂ) * Complex.I) w := by
  have hN : HasFDerivAt (fun v : ℂ => ‖v - a‖ ^ 2 - r ^ 2)
      (2 • (innerSL ℝ (w - a))) w :=
    ((hasStrictFDerivAt_norm_sq (w - a)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const a)).sub_const _
  have hf : ContDiffAt ℝ ∞
      (fun v => (M v : ℂ) + ((‖v - a‖ ^ 2 - r ^ 2 : ℝ) : ℂ) * Complex.I) w :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp w hM).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).sub contDiffAt_const)).mul
          contDiffAt_const)
  have hH : HasFDerivAt (fun v => (M v : ℂ) + ((‖v - a‖ ^ 2 - r ^ 2 : ℝ) : ℂ) * Complex.I) _ w :=
    (Complex.ofRealCLM.hasFDerivAt.comp w (hM.differentiableAt (by simp)).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp w hN).mul_const Complex.I)
  refine .of_injective rfl hf ?_
  rw [hH.fderiv, injective_iff_map_eq_zero]
  intro v hv
  have h1 := congrArg Complex.re hv
  have h2 := congrArg Complex.im hv
  simp [inner, Complex.mul_re] at h1 h2
  set q := w - a with hqd
  have hq : q ≠ 0 := sub_ne_zero.2 hw
  have hre : (v / q).re = 0 := by
    rw [Complex.div_re, ← add_div, show v.re * q.re + v.im * q.im = 0 by
      simp only [hqd, Complex.sub_re, Complex.sub_im] at h2 ⊢
      linarith, zero_div]
  have hv' : v = (v / q).im • (Complex.I * q) := by
    conv_lhs => rw [← div_mul_cancel₀ v hq, ← Complex.re_add_im (v / q), hre]
    simp [mul_assoc]
  rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h1
  rw [hv', h1.resolve_right hne, zero_smul]

/-- **A transversal level.** -/
theorem exists_motion_crossings {Z V : Set ℂ} (hV : IsOpen V) (hV0 : ∀ u ∈ V, u ≠ 0)
    {g : ℂ → ℂ} (hg : ContinuousOn g V) (hi : InjOn g V) {n : ℕ} {a : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ k, 0 < r k) (hZg : ∀ u ∈ V, u ∈ Z ↔ ∃ k, ‖g u - a k‖ = r k) {b : ℝ} (hb : 0 < b)
    (hband : IsCompact (Z ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ 2 * b}))
    (hZV : Z ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ 2 * b} ⊆ V) :
    ∃ τ, Canon.IsPlaneMotion (V ∩ {u | |Real.log ‖u‖| < 2 * b}) τ ∧
      ∃ (t₀ : ℝ) (S : Finset ℂ) (φ : ℂ → ℝ → ℂ), |t₀| < b ∧
        (∀ p ∈ S, φ p 0 = p ∧ ∀ᶠ t in 𝓝 0, ContinuousAt (φ p) t ∧ ‖φ p t‖ = 1) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∀ z : ℂ, ‖z‖ = 1 →
          (τ 1 (z * Real.exp (t₀ + t)) ∈ Z ↔ ∃ p ∈ S, φ p t = z) := by
  classical
  set S₀ := Z ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ 2 * b}
  set W := V ∩ {u | |Real.log ‖u‖| < 2 * b}
  have hW : IsOpen W :=
    (continuousOn_id.norm.log fun u hu => norm_ne_zero_iff.2 (hV0 u hu)).abs.isOpen_inter_preimage
      hV isOpen_Iio
  obtain ⟨C, hC, hSC, hCV⟩ := exists_compact_between hband hV hZV
  have hB := isCompact_band b
  have hCB : C ∩ {u | u ≠ 0 ∧ |Real.log ‖u‖| ≤ b} ⊆ W := fun u hu =>
    ⟨hCV hu.1, hu.2.2.trans_lt (by linarith)⟩
  have hopen : IsOpen (g '' interior C) :=
    Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane Canon.hasPlaneCharts_plane
      isOpen_interior (hg.mono (interior_subset.trans hCV)) (hi.mono (interior_subset.trans hCV))
  obtain ⟨η, hη, hηC⟩ := (hband.image_of_continuousOn (hg.mono hZV)).exists_thickening_subset_open
    hopen (image_mono hSC)
  obtain ⟨τ, hτ, hsmall, O, hO, hOW, hCO, hreg⟩ :=
    Canon.exists_small_motion_regular (K := ∅) hW (hg.mono inter_subset_left)
      (hi.mono inter_subset_left) isOpen_empty (empty_subset W) (fun z hz => hz.elim)
      (by simp) subset_rfl (hC.inter hB) hCB hη
  -- the moved set in the band
  have hτ0 : ∀ u, u ≠ 0 → τ 1 u ≠ 0 := fun u hu => by
    by_cases h : u ∈ W
    · exact hV0 _ (hτ.mapsTo 1 h).1
    · rwa [hτ.apply_of_notMem 1 h]
  have hkey : ∀ u, u ≠ 0 → |Real.log ‖u‖| ≤ b → τ 1 u ∈ Z → τ 1 u ∈ S₀ ∧ u ∈ O := by
    intro u hu hub hZ
    have hS : τ 1 u ∈ S₀ := by
      refine ⟨hZ, hτ0 u hu, ?_⟩
      by_cases h : u ∈ W
      · exact (hτ.mapsTo 1 h).2.le
      · rw [hτ.apply_of_notMem 1 h]
        linarith
    have huV : u ∈ V := by
      by_cases h : u ∈ W
      · exact h.1
      · exact hZV (hτ.apply_of_notMem 1 h ▸ hS)
    have hgu : g u ∈ g '' interior C := hηC (mem_thickening_iff.2
      ⟨g (τ 1 u), mem_image_of_mem g hS, by
      rw [dist_eq_norm, norm_sub_rev]
      exact hsmall u⟩)
    obtain ⟨w, hw, hwu⟩ := hgu
    obtain rfl := hi (hCV (interior_subset hw)) huV hwu
    exact ⟨hS, hCO (.inr ⟨interior_subset hw, hu, hub⟩)⟩
  set G := g ∘ τ 1
  have hτV : ∀ u ∈ O, τ 1 u ∈ V := fun u hu => (hτ.mapsTo 1 (hOW hu)).1
  have hGi : InjOn G O := hi.comp (hτ.bijective 1).1.injOn fun u hu => hτV u hu
  have hGc : ContinuousOn G O := fun u hu => (hreg u hu).continuousAt.continuousWithinAt
  have hGO : IsOpen (G '' O) :=
    Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane Canon.hasPlaneCharts_plane
      hO hGc hGi
  set Gi := Function.invFunOn G O
  have hGiG : ∀ u ∈ O, Gi (G u) = u := hGi.leftInvOn_invFunOn
  have hGireg : ∀ u ∈ O, Canon.IsRegularAt Gi (G u) := fun u hu =>
    (hreg u hu).invFunOn (hO.mem_nhds hu) hGi
  have hZG : ∀ u ∈ O, (τ 1 u ∈ Z ↔ ∃ k, ‖G u - a k‖ = r k) := fun u hu => hZg _ (hτV u hu)
  have hM : ∀ w ∈ G '' O, ContDiffAt ℝ ∞ (fun v => Real.log ‖Gi v‖) w := by
    rintro _ ⟨u, hu, rfl⟩
    have h0 : Gi (G u) ≠ 0 := by
      rw [hGiG u hu]
      exact hV0 u (hOW hu).1
    exact ((hGireg u hu).contDiffAt.norm ℝ h0).log (norm_ne_zero_iff.2 h0)
  -- the levels to avoid
  set e : Fin n → ℝ → ℂ := fun k θ => a k + r k * Complex.exp (θ * Complex.I)
  have he : ∀ k θ, HasDerivAt (e k) (Complex.I * (e k θ - a k)) θ := fun k θ => by
    have h := (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp.const_mul
      (r k : ℂ)).const_add (a k)
    simpa [e, mul_comm, mul_assoc, mul_left_comm] using h
  have hec : ∀ k, ContDiff ℝ ∞ (e k) := fun k => contDiff_const.add (contDiff_const.mul
    (((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞))).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  set f : Fin n → ℝ → ℝ := fun k θ => Real.log ‖Gi (e k θ)‖
  set crit : Fin n → Set ℝ := fun k => f k '' {θ ∈ e k ⁻¹' (G '' O) | fderiv ℝ (f k) θ = 0}
  set meets : Fin n × Fin n → Set ℝ := fun q => (fun w => Real.log ‖Gi w‖) ''
    {w | ¬ (a q.1 = a q.2 ∧ r q.1 = r q.2) ∧ ‖w - a q.1‖ = r q.1 ∧ ‖w - a q.2‖ = r q.2}
  have hnull : volume ((⋃ k, crit k) ∪ ⋃ q, meets q) = 0 := by
    refine measure_union_null (measure_iUnion_null fun k => ?_)
      (measure_iUnion_null fun q => Set.Finite.measure_zero (Set.Finite.image _ ?_) _)
    · exact Canon.volume_image_critical_eq_zero (hGO.preimage (hec k).continuous)
        fun θ hθ => ((hM _ hθ).comp θ (hec k).contDiffAt).contDiffWithinAt
    · by_cases h : a q.1 = a q.2 ∧ r q.1 = r q.2
      · exact finite_empty.subset fun w hw => hw.1 h
      · exact (finite_inter_circles h).subset fun w hw => hw.2
  obtain ⟨t₀, ht₀, ht₀N⟩ : (Ioo (-b) b \ ((⋃ k, crit k) ∪ ⋃ q, meets q)).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hnull, Real.volume_Ioo]
    simp [hb]
  simp only [mem_union, mem_iUnion, not_or, not_exists] at ht₀N
  -- the graph near a crossing
  have hloc : ∀ u, ‖u‖ = Real.exp t₀ → τ 1 u ∈ Z → ∃ (ψ : ℝ → ℂ) (N : Set ℂ), N ∈ 𝓝 u ∧
      ψ t₀ = u ∧ (∀ᶠ t in 𝓝 t₀, ContinuousAt ψ t ∧ ‖ψ t‖ = Real.exp t ∧ τ 1 (ψ t) ∈ Z) ∧
      ∀ v ∈ N, ∀ t, ‖v‖ = Real.exp t → τ 1 v ∈ Z → v = ψ t := by
    intro u hn hZ
    have hu : u ≠ 0 := norm_ne_zero_iff.1 (hn ▸ (Real.exp_pos _).ne')
    have hL : Real.log ‖u‖ = t₀ := by rw [hn, Real.log_exp]
    have huO : u ∈ O := (hkey u hu (hL ▸ (abs_lt.2 ⟨ht₀.1, ht₀.2⟩).le) hZ).2
    obtain ⟨k, hk⟩ := (hZG u huO).1 hZ
    have hwa : G u ≠ a k := fun h => (hr k).ne' (by rw [← hk, h, sub_self, norm_zero])
    set θ := ((G u - a k) / (r k : ℂ)).arg
    have hθ : e k θ = G u := by
      have h := Complex.norm_mul_exp_arg_mul_I ((G u - a k) / (r k : ℂ))
      rw [norm_div, hk, Complex.norm_real, Real.norm_of_nonneg (hr k).le, div_self (hr k).ne',
        Complex.ofReal_one, one_mul] at h
      show a k + r k * Complex.exp (θ * Complex.I) = G u
      rw [h, mul_div_cancel₀ _ (by exact_mod_cast (hr k).ne'), add_sub_cancel]
    have hne : fderiv ℝ (fun v => Real.log ‖Gi v‖) (G u) (Complex.I * (G u - a k)) ≠ 0 := by
      intro h0
      refine ht₀N.1 k ⟨θ, ⟨show e k θ ∈ G '' O from hθ ▸ mem_image_of_mem G huO, ?_⟩, ?_⟩
      · have hd : HasDerivAt (f k) 0 θ := by
          have hF := ((hM _ (mem_image_of_mem G huO)).differentiableAt (by simp)).hasFDerivAt
          rw [← hθ] at hF h0
          have := hF.comp_hasDerivAt θ (he k θ)
          rwa [h0] at this
        rw [hd.hasFDerivAt.fderiv]
        simp
      · simp only [f]
        rw [hθ, hGiG u huO, hL]
    obtain ⟨ψ, hψ, hψu, hleft, hright⟩ :=
      ((isRegularAt_pair (r k) (hM _ (mem_image_of_mem G huO)) hwa hne).comp
        (hreg u huO)).exists_inverse
    set H := (fun v => (Real.log ‖Gi v‖ : ℂ) + ((‖v - a k‖ ^ 2 - r k ^ 2 : ℝ) : ℂ) * Complex.I) ∘ G
    have hH : ∀ v ∈ O, ∀ t : ℝ, (H v = t ↔ ‖v‖ = Real.exp t ∧ ‖G v - a k‖ = r k) := by
      intro v hv t
      have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hV0 v (hOW hv).1)
      simp only [H, comp_apply, hGiG v hv, Complex.ext_iff, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, sub_eq_zero,
        sq_eq_sq₀ (norm_nonneg _) (hr k).le]
      exact and_congr_left' ⟨fun h => by rw [← h, Real.exp_log hv0],
        fun h => by rw [h, Real.log_exp]⟩
    have hHu : H u = t₀ := (hH u huO t₀).2 ⟨hn, hk⟩
    rw [hHu] at hψ hψu hright
    have hN : ∀ᶠ v in 𝓝 u, v ∈ O ∧ ψ (H v) = v ∧
        ∀ l, ‖G v - a l‖ = r l → ‖G v - a k‖ = r k := by
      refine (hO.eventually_mem huO).and (hleft.and (eventually_all.2 fun l => ?_))
      by_cases hl : a l = a k ∧ r l = r k
      · exact Eventually.of_forall fun v h => hl.1 ▸ hl.2 ▸ h
      · have hnl : ‖G u - a l‖ ≠ r l := fun h => ht₀N.2 (l, k) ⟨G u, ⟨hl, h, hk⟩, by
          show Real.log ‖Gi (G u)‖ = t₀
          rw [hGiG u huO, hL]⟩
        filter_upwards [(((hreg u huO).continuousAt.sub continuousAt_const).norm).eventually_ne hnl]
          with v hv h using absurd h hv
    refine ⟨fun t => ψ t, _, hN, hψu, ?_, fun v ⟨hvO, hvψ, hvk⟩ t hvt hvZ => ?_⟩
    · have hcoe : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 t₀) (𝓝 (t₀ : ℂ)) :=
        Complex.continuous_ofReal.continuousAt
      have hψO : ∀ᶠ t : ℝ in 𝓝 t₀, ψ t ∈ O := hcoe.eventually
        (hψ.continuousAt.eventually_mem (hO.mem_nhds (by rwa [hψu])))
      filter_upwards [hψO, hcoe.eventually hright, hcoe.eventually
        ((hψ.contDiffAt.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))]
        with t ht hr' hc
      obtain ⟨h1, h2⟩ := (hH _ ht t).1 hr'
      exact ⟨hc.continuousAt.comp Complex.continuous_ofReal.continuousAt, h1,
        (hZG _ ht).2 ⟨k, h2⟩⟩
    · obtain ⟨l, hl⟩ := (hZG v hvO).1 hvZ
      show v = ψ t
      rw [← (hH v hvO t).2 ⟨hvt, hvk l hl⟩, hvψ]
  choose! ψ N hN hψ0 hψ hψN using hloc
  -- compactness
  set K := {u : ℂ | u ≠ 0 ∧ |Real.log ‖u‖| ≤ b} ∩ τ 1 ⁻¹' S₀
  have hK : IsCompact K := hB.inter_right (hband.isClosed.preimage
    (hτ.continuous.comp (continuous_const.prodMk continuous_id)))
  have hK₀ : IsCompact (K ∩ {u | ‖u‖ = Real.exp t₀}) :=
    hK.inter_right (isClosed_eq continuous_norm continuous_const)
  obtain ⟨F, hFK, hFcov⟩ := hK₀.elim_nhds_subcover (fun u => interior (N u))
    fun u hu => interior_mem_nhds.2 (hN u hu.2 hu.1.2.1)
  have hF : ∀ u ∈ F, ‖u‖ = Real.exp t₀ ∧ τ 1 u ∈ Z := fun u hu =>
    ⟨(hFK u hu).2, (hFK u hu).1.2.1⟩
  have hne0 : (Real.exp t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t₀).ne'
  have hfar : IsClosed (norm '' (K \ ⋃ u ∈ F, interior (N u))) :=
    ((hK.diff (isOpen_biUnion fun u _ => isOpen_interior)).image continuous_norm).isClosed
  have hnot : Real.exp t₀ ∉ norm '' (K \ ⋃ u ∈ F, interior (N u)) := by
    rintro ⟨v, ⟨hvK, hvN⟩, hv⟩
    exact hvN (hFcov ⟨hvK, hv⟩)
  have hadd : Tendsto (fun t => t₀ + t) (𝓝 0) (𝓝 t₀) :=
    (continuous_const.add continuous_id).tendsto' 0 t₀ (by simp)
  refine ⟨τ, hτ, t₀, F.image fun u => u / (Real.exp t₀ : ℂ),
    fun p t => ψ (p * Real.exp t₀) (t₀ + t) / (Real.exp (t₀ + t) : ℂ),
    abs_lt.2 ⟨ht₀.1, ht₀.2⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    simp only [div_mul_cancel₀ _ hne0, add_zero, hψ0 u (hF u hu).1 (hF u hu).2, true_and]
    filter_upwards [hadd.eventually (hψ u (hF u hu).1 (hF u hu).2)] with t ht
    obtain ⟨hc, hn, -⟩ := ht
    refine ⟨(hc.comp (continuous_const.add continuous_id).continuousAt).div
      (by fun_prop) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'), ?_⟩
    rw [norm_div, hn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_self (Real.exp_pos _).ne']
  · filter_upwards [hadd.eventually ((eventually_all_finset F).2 fun u hu =>
        hψ u (hF u hu).1 (hF u hu).2),
      hadd.eventually (Real.continuous_exp.continuousAt.eventually_mem
        (hfar.isOpen_compl.mem_nhds hnot)),
      hadd.eventually (continuous_abs.continuousAt.eventually
        (eventually_lt_nhds (abs_lt.2 ⟨ht₀.1, ht₀.2⟩)))] with t hgr hout habs z hz
    have hn : ‖z * (Real.exp (t₀ + t) : ℂ)‖ = Real.exp (t₀ + t) := by
      rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    constructor
    · intro hZ
      have hv : z * (Real.exp (t₀ + t) : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by
        rw [hn]
        exact (Real.exp_pos _).ne')
      have hvb : |Real.log ‖z * (Real.exp (t₀ + t) : ℂ)‖| ≤ b := by
        rw [hn, Real.log_exp]
        exact habs.le
      have hvK : z * (Real.exp (t₀ + t) : ℂ) ∈ K := ⟨⟨hv, hvb⟩, (hkey _ hv hvb hZ).1⟩
      by_contra hno
      refine hout ⟨_, ⟨hvK, fun hN' => ?_⟩, hn⟩
      obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 hN'
      refine hno ⟨u / Real.exp t₀, Finset.mem_image_of_mem _ hu, ?_⟩
      rw [div_mul_cancel₀ _ hne0,
        ← hψN u (hF u hu).1 (hF u hu).2 _ (interior_subset hvu) _ hn hZ,
        mul_div_cancel_right₀ z (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      rw [div_mul_cancel₀ _ hne0, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
      exact (hgr u hu).2.2

end SkeinStructure.Guts

end
