import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.REG.DecayTransfer
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sections of discs decay with their first derivatives

A disc that converges exponentially at the ends, read in coordinates along the strip that do not
depend on the time at the ends and send the limits to zero, is a section that decays exponentially
with its first derivatives, and so an element of `stripBoundarySpace`.

## Main results

* `FloerAnalysis.GLUB.exists_end_decay`: the decay at one end.
* `FloerAnalysis.GLUB.exists_end_decay_translation`: that of the derivative of the translates.
* `FloerAnalysis.GLUB.hasDecayingJet_of_ends`: both ends and the middle together.
* `FloerAnalysis.GLUB.exists_section_of_hasDecayingJet`: the element of `stripBoundarySpace`.
-/

open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GLUB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map is continuously differentiable on the closed strip and decays exponentially with its
derivative at both ends. -/
def HasDecayingJet (ξ : ℝ × ℝ → V) : Prop :=
  ContDiffOn ℝ 1 ξ (Icc (0 : ℝ) 1 ×ˢ univ) ∧ ∃ C : ℝ, ∃ δ > 0,
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖ξ p‖ ≤ C * Real.exp (-δ * |p.2|) ∧
      ‖fderivWithin ℝ ξ (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C * Real.exp (-δ * |p.2|)

/-- The closed strip has unique derivatives. -/
theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- A smooth `G` with `G (s, 0) = 0` carries a small value with small derivative to a small
value with small derivative. -/
theorem exists_comp_bound [FiniteDimensional ℝ E] {G : ℝ × E → V} {U : Set (ℝ × E)}
    (hU : IsOpen U) {r : ℝ} (hrU : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) r ⊆ U)
    (hG : ContDiffOn ℝ ∞ G U) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = 0) :
    ∃ L : ℝ, ∀ (f : ℝ × ℝ → E) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (e : ℝ),
      UniqueDiffWithinAt ℝ S p → p.1 ∈ Icc (0 : ℝ) 1 → f p ∈ closedBall (0 : E) r →
      DifferentiableWithinAt ℝ f S p → ‖f p‖ ≤ e → ‖fderivWithin ℝ f S p‖ ≤ e →
        ‖G (p.1, f p)‖ ≤ L * e ∧
          ‖fderivWithin ℝ (fun q => G (q.1, f q)) S p‖ ≤ L * e := by
  set K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKc : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU le_rfl
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hrU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((hd.continuousOn_fderiv_of_isOpen hU (by simp)).mono hrU)
  refine ⟨|C₁| + |C₂|, fun f S p e hS hp hfp hdf he hde => ?_⟩
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hq : (p.1, f p) ∈ K := ⟨hp, hfp⟩
  have hz : (p.1, (0 : E)) ∈ K := ⟨hp, mem_closedBall_self (dist_nonneg.trans hfp)⟩
  have hGd : ∀ q ∈ K, DifferentiableAt ℝ G q := fun q hq =>
    (hG.contDiffAt (hU.mem_nhds (hrU hq))).differentiableAt (by simp)
  have hdist : ‖(p.1, f p) - (p.1, (0 : E))‖ ≤ e := by simpa [Prod.norm_def] using he
  have hslice : fderiv ℝ G (p.1, 0) (1, 0) = 0 := by
    have h1 : HasDerivWithinAt (fun s => G (s, (0 : E))) (fderiv ℝ G (p.1, 0) (1, 0)) (Icc 0 1)
        p.1 :=
      ((hGd _ hz).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 (0 : E)))).hasDerivWithinAt
    exact (uniqueDiffOn_Icc zero_lt_one p.1 hp).eq_deriv _ h1
      ((hasDerivWithinAt_const p.1 _ (0 : V)).congr (fun s hs => h0 s hs) (h0 _ hp))
  refine ⟨?_, ?_⟩
  · have h := hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hGd
      (fun q hq => (hC₁ q hq).trans (le_abs_self C₁)) hz hq
    rw [h0 _ hp, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) he0))
  · have hcomp : HasFDerivWithinAt (fun q : ℝ × ℝ => G (q.1, f q))
        ((fderiv ℝ G (p.1, f p)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ f S p))) S p :=
      (hGd _ hq).hasFDerivAt.comp_hasFDerivWithinAt p
        (hasFDerivWithinAt_fst.prodMk hdf.hasFDerivWithinAt)
    rw [hcomp.fderivWithin hS]
    refine opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [comp_apply, prod_apply, coe_fst']
    have hsplit : fderiv ℝ G (p.1, f p) (w.1, fderivWithin ℝ f S p w) =
        w.1 • fderiv ℝ G (p.1, f p) (1, 0) +
          fderiv ℝ G (p.1, f p) (0, fderivWithin ℝ f S p w) := by
      rw [← map_smul, ← map_add]; simp
    rw [hsplit]
    have hs1 : ‖fderiv ℝ G (p.1, f p) (1, 0)‖ ≤ |C₂| * e := by
      have hm := hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ G)
        (fun q hq => (hd.contDiffAt (hU.mem_nhds (hrU hq))).differentiableAt (by simp))
        (fun q hq => (hC₂ q hq).trans (le_abs_self C₂)) hz hq
      have := (fderiv ℝ G (p.1, f p) - fderiv ℝ G (p.1, 0)).le_opNorm ((1 : ℝ), (0 : E))
      rw [sub_apply, hslice, sub_zero] at this
      exact this.trans ((mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])).trans
        (hm.trans (mul_le_mul_of_nonneg_left hdist (abs_nonneg _))))
    have hs2 : ‖fderiv ℝ G (p.1, f p) (0, fderivWithin ℝ f S p w)‖ ≤ |C₁| * (e * ‖w‖) := by
      refine ((fderiv ℝ G (p.1, f p)).le_opNorm _).trans
        (mul_le_mul ((hC₁ _ hq).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))
      simpa [Prod.norm_def] using (fderivWithin ℝ f S p).le_of_opNorm_le hde w
    calc ‖w.1 • fderiv ℝ G (p.1, f p) (1, 0) +
          fderiv ℝ G (p.1, f p) (0, fderivWithin ℝ f S p w)‖
        ≤ ‖w‖ * (|C₂| * e) + |C₁| * (e * ‖w‖) := by
          refine norm_add_le_of_le ?_ hs2
          rw [norm_smul]
          exact mul_le_mul (norm_fst_le w) hs1 (norm_nonneg _) (norm_nonneg _)
      _ = (|C₁| + |C₂|) * e * ‖w‖ := by ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near the end the composite of coordinates `Ψ (s, x')` vanishing at the limit with a map that
converges exponentially is a smooth `G` with `G (s, 0) = 0` after a map `g` into a small ball that
decays with two derivatives. -/
theorem exists_end_chart [FiniteDimensional ℝ E] {f : ℝ × ℝ → X} {y : X}
    (hf : ConvergesExponentially 𝓘(ℝ, E) f y) {Ψ : ℝ × X → V} {W : Set (ℝ × X)} (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hWy : ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ W) (hΨy : ∀ s ∈ Icc (0 : ℝ) 1, Ψ (s, y) = 0) :
    ∃ (R C δ r : ℝ) (g : ℝ × ℝ → E) (G : ℝ × E → V) (U : Set (ℝ × E)), 0 < δ ∧ IsOpen U ∧
      Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) r ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = 0) ∧ ContDiffOn ℝ ∞ g (halfStrip R) ∧
      ∀ p ∈ halfStrip R, (p.1, f p) ∈ W ∧ Ψ (p.1, f p) = G (p.1, g p) ∧
        C * Real.exp (-δ * p.2) ≤ r ∧
        ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n g (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨δ, hδ, R₀, hsrc, hfd, hdec⟩ := hf
  set e := extChartAt 𝓘(ℝ, E) y with he
  set g : ℝ × ℝ → E := fun q => e (f q) - e y
  have hgd : ContDiffOn ℝ ∞ g (halfStrip R₀) := hfd.sub contDiffOn_const
  set G : ℝ × E → V := fun q => Ψ (q.1, e.symm (e y + q.2))
  set U : Set (ℝ × E) := {q | e y + q.2 ∈ e.target ∧ (q.1, e.symm (e y + q.2)) ∈ W}
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, e.symm (e y + q.2))) {q | e y + q.2 ∈ e.target} :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm y).comp
      ((contDiff_const.add contDiff_snd).contMDiff.contMDiffOn) fun q hq => hq)
  have ht : IsOpen {q : ℝ × E | e y + q.2 ∈ e.target} :=
    (isOpen_extChartAt_target y).preimage (by fun_prop)
  have hU : IsOpen U := hsymm.continuousOn.isOpen_inter_preimage ht hW
  have hGU : ContDiffOn ℝ ∞ G U :=
    contMDiffOn_iff_contDiffOn.1 (hΨ.comp (hsymm.mono fun q hq => hq.1) fun q hq => hq.2)
  have hzero : Icc (0 : ℝ) 1 ×ˢ {(0 : E)} ⊆ U := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine ⟨by simpa using e.map_source (mem_extChartAt_source y), ?_⟩
    show (s, e.symm (e y + 0)) ∈ W
    rw [add_zero, e.left_inv (mem_extChartAt_source y)]
    exact hWy s hs
  obtain ⟨a, b, -, hbo, hab, hbU, hab'⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hzero
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hbo.mem_nhds (hbU (mem_singleton (0 : E))))
  have hG0 : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = 0 := fun s hs => by
    simp only [G, add_zero, e.left_inv (mem_extChartAt_source y)]
    exact hΨy s hs
  choose C hC using hdec
  set D := |C 0| + |C 1| + |C 2| with hD
  obtain ⟨R, hR₀, hR⟩ : ∃ R, R₀ ≤ R ∧ ∀ t, R ≤ t → D * Real.exp (-δ * t) ≤ r := by
    have hlim : Tendsto (fun t => D * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul D
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_le_const hr)
    exact ⟨max R₀ R, le_max_left _ _, fun t ht => hR t ((le_max_right _ _).trans ht)⟩
  have hsub : halfStrip R ⊆ halfStrip R₀ := prod_mono Subset.rfl (Ici_subset_Ici.2 hR₀)
  refine ⟨R, D, δ, r, g, G, U, hδ, hU, (prod_mono hab hball).trans hab', hGU, hG0,
    hgd.mono hsub, fun p hp => ?_⟩
  have hb : ∀ n ≤ 2, ‖iteratedFDerivWithin ℝ n g (halfStrip R) p‖ ≤
      D * Real.exp (-δ * p.2) := fun n hn => by
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_halfStrip R) (uniqueDiffOn_halfStrip R₀)
      (hgd.of_le (by exact_mod_cast le_top)) hp]
    refine (hC n p (hsub hp)).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    interval_cases n <;>
      linarith [le_abs_self (C 0), le_abs_self (C 1), le_abs_self (C 2), abs_nonneg (C 0),
        abs_nonneg (C 1), abs_nonneg (C 2)]
  have hgr : g p ∈ closedBall (0 : E) r := by
    have h := hb 0 (by norm_num)
    rw [norm_iteratedFDerivWithin_zero] at h
    exact mem_closedBall_zero_iff.2 (h.trans (hR p.2 hp.2))
  have hUp := (hab' (mk_mem_prod (hab hp.1) (hball hgr))).2
  refine ⟨?_, ?_, hR p.2 hp.2, hb⟩
  · simpa [g, e.left_inv (hsrc (hsub hp))] using hUp
  · simp only [G, g, add_sub_cancel, e.left_inv (hsrc (hsub hp))]

/-- Coordinates `Ψ (s, x')` vanishing at the limit carry exponential convergence with all
derivatives to exponential decay of value and derivative. -/
theorem exists_end_decay [FiniteDimensional ℝ E] {f : ℝ × ℝ → X} {y : X}
    (hf : ConvergesExponentially 𝓘(ℝ, E) f y) {Ψ : ℝ × X → V} {W : Set (ℝ × X)} (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hWy : ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ W) (hΨy : ∀ s ∈ Icc (0 : ℝ) 1, Ψ (s, y) = 0) :
    ∃ R C δ : ℝ, 0 < δ ∧ ∀ p ∈ halfStrip R, (p.1, f p) ∈ W ∧
      ‖Ψ (p.1, f p)‖ ≤ C * Real.exp (-δ * p.2) ∧
      ‖fderivWithin ℝ (fun q => Ψ (q.1, f q)) (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨R, C, δ, r, g, G, U, hδ, hU, hrU, hG, hG0, hg, hp'⟩ := exists_end_chart hf hW hΨ hWy hΨy
  obtain ⟨L, hL⟩ := exists_comp_bound hU hrU hG hG0
  refine ⟨R, L * C, δ, hδ, fun p hp => ?_⟩
  obtain ⟨hpW, hpG, hr, hn⟩ := hp' p hp
  have h0 := hn 0 (by norm_num)
  have h1 := hn 1 (by norm_num)
  rw [norm_iteratedFDerivWithin_zero] at h0
  rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_halfStrip R p hp)] at h1
  obtain ⟨k₀, k₁⟩ := hL g (halfStrip R) p _ (uniqueDiffOn_halfStrip R p hp) hp.1
    (mem_closedBall_zero_iff.2 (h0.trans hr)) (hg.differentiableOn (by simp) p hp) h0 h1
  refine ⟨hpW, ?_, ?_⟩
  · rw [hpG]
    exact k₀.trans_eq (by ring)
  · rw [fderivWithin_congr (fun q hq => (hp' q hq).2.1) hpG]
    exact k₁.trans_eq (by ring)

/-- The coordinates of the translates differentiated in the translation decay likewise, with
their derivative. -/
theorem exists_end_decay_translation [FiniteDimensional ℝ E] {f : ℝ × ℝ → X} {y : X}
    (hf : ConvergesExponentially 𝓘(ℝ, E) f y) {Ψ : ℝ × X → V} {W : Set (ℝ × X)} (hW : IsOpen W)
    (hΨ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ Ψ W)
    (hWy : ∀ s ∈ Icc (0 : ℝ) 1, (s, y) ∈ W) (hΨy : ∀ s ∈ Icc (0 : ℝ) 1, Ψ (s, y) = 0) :
    ∃ R C δ : ℝ, 0 < δ ∧ ∀ p ∈ halfStrip R,
      ‖deriv (fun τ => Ψ (p.1, f (p.1, p.2 + τ))) 0‖ ≤ C * Real.exp (-δ * p.2) ∧
      ‖fderivWithin ℝ (fun q : ℝ × ℝ => deriv (fun τ => Ψ (q.1, f (q.1, q.2 + τ))) 0)
        (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨R, C, δ, r, g, G, U, hδ, hU, hrU, hG, hG0, hg, hp'⟩ := exists_end_chart hf hW hΨ hWy hΨy
  set U₂ : Set (ℝ × E × E) := (fun q => (q.1, q.2.1)) ⁻¹' U
  set G₂ : ℝ × E × E → V := fun q => fderiv ℝ G (q.1, q.2.1) (0, q.2.2)
  have hrU₂ : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E × E) r ⊆ U₂ := fun q hq =>
    hrU ⟨hq.1, mem_closedBall_zero_iff.2 ((norm_fst_le q.2).trans
      (mem_closedBall_zero_iff.1 hq.2))⟩
  have hproj : ContDiff ℝ ∞ fun q : ℝ × E × E => (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hdir : ContDiff ℝ ∞ fun q : ℝ × E × E => ((0 : ℝ), q.2.2) :=
    contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)
  have hG₂ : ContDiffOn ℝ ∞ G₂ U₂ :=
    ((hG.fderiv_of_isOpen hU le_rfl).comp hproj.contDiffOn fun q hq => hq).clm_apply
      hdir.contDiffOn
  obtain ⟨L, hL⟩ := exists_comp_bound (E := E × E) (hU.preimage (by fun_prop)) hrU₂ hG₂
    fun s _ => map_zero (fderiv ℝ G (s, 0))
  set S := halfStrip R
  have hS := uniqueDiffOn_halfStrip R
  set h : ℝ × ℝ → E := fun q => fderivWithin ℝ g S q (0, 1)
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ g S) S := hg.fderivWithin hS le_rfl
  have hslice : ∀ p ∈ halfStrip (R + 1),
      deriv (fun τ => Ψ (p.1, f (p.1, p.2 + τ))) 0 = G₂ (p.1, g p, h p) := fun p hp => by
    have hpt : R + 1 ≤ p.2 := hp.2
    have hpS : p ∈ S := ⟨hp.1, show R ≤ p.2 by linarith⟩
    have hline : HasDerivAt (fun τ : ℝ => (p.1, p.2 + τ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id' 0).const_add p.2)
    have hmaps : ∀ᶠ τ in 𝓝 (0 : ℝ), (p.1, p.2 + τ) ∈ S := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
      exact ⟨hp.1, show R ≤ p.2 + τ by linarith [show -1 < τ from hτ]⟩
    have hp0 : (p.1, p.2 + (0 : ℝ)) = p := by simp
    have hg' : HasDerivAt (fun τ => g (p.1, p.2 + τ)) (h p) 0 := by
      have := ((hg.differentiableOn (by simp) p hpS).hasFDerivWithinAt).comp_hasDerivWithinAt_of_eq
        (f := fun τ : ℝ => (p.1, p.2 + τ)) (0 : ℝ) hline.hasDerivWithinAt
        (s := (fun τ : ℝ => (p.1, p.2 + τ)) ⁻¹' S) (fun τ hτ => hτ) hp0.symm
      exact this.hasDerivAt hmaps
    have hpU : (p.1, g p) ∈ U := by
      obtain ⟨-, -, hr, hn⟩ := hp' p hpS
      have h0 := hn 0 (by norm_num)
      rw [norm_iteratedFDerivWithin_zero] at h0
      exact hrU ⟨hp.1, mem_closedBall_zero_iff.2 (h0.trans hr)⟩
    have hG' : HasDerivAt (fun τ => G (p.1, g (p.1, p.2 + τ))) (G₂ (p.1, g p, h p)) 0 :=
      ((hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 p.1).prodMk hg')
        (by simp)
    exact (hG'.congr_of_eventuallyEq (hmaps.mono fun τ hτ => (hp' _ hτ).2.1)).deriv
  refine ⟨R + 1, L * C, δ, hδ, fun p hp => ?_⟩
  have hpS : p ∈ S := ⟨hp.1, show R ≤ p.2 by linarith [show R + 1 ≤ p.2 from hp.2]⟩
  obtain ⟨-, -, hr, hn⟩ := hp' p hpS
  have h0 := hn 0 (by norm_num)
  have h1 := hn 1 (by norm_num)
  have h2 := hn 2 le_rfl
  rw [norm_iteratedFDerivWithin_zero] at h0
  rw [norm_iteratedFDerivWithin_one _ (hS p hpS)] at h1
  rw [← norm_iteratedFDerivWithin_fderivWithin hS hpS,
    norm_iteratedFDerivWithin_one _ (hS p hpS)] at h2
  have hv : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have he0 : ‖(g p, h p)‖ ≤ C * Real.exp (-δ * p.2) :=
    max_le h0 (((le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans h1)
  have hhd : HasFDerivWithinAt h
      ((fderivWithin ℝ (fderivWithin ℝ g S) S p).flip (0, 1)) S p := by
    simpa using (hd.differentiableOn (by simp) p hpS).hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const ((0 : ℝ), (1 : ℝ)) p S)
  have hgh := (hg.differentiableOn (by simp) p hpS).hasFDerivWithinAt.prodMk hhd
  have he1 : ‖fderivWithin ℝ (fun q => (g q, h q)) S p‖ ≤ C * Real.exp (-δ * p.2) := by
    rw [hgh.fderivWithin (hS p hpS), ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    refine max_le h1 (((le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)).trans ?_)
    rw [opNorm_flip]
    exact h2
  obtain ⟨k₀, k₁⟩ := hL (fun q => (g q, h q)) S p _ (hS p hpS) hp.1
    (mem_closedBall_zero_iff.2 (he0.trans hr)) hgh.differentiableWithinAt he0 he1
  refine ⟨?_, ?_⟩
  · rw [hslice p hp]
    exact k₀.trans_eq (by ring)
  · have hsub : halfStrip (R + 1) ⊆ S := fun q hq =>
      ⟨hq.1, show R ≤ q.2 by linarith [show R + 1 ≤ q.2 from hq.2]⟩
    have hdG : DifferentiableWithinAt ℝ (fun q => G₂ (q.1, g q, h q)) S p := by
      have hpU₂ : (p.1, g p, h p) ∈ U₂ :=
        hrU₂ ⟨hp.1, mem_closedBall_zero_iff.2 (he0.trans hr)⟩
      exact (((hG₂.contDiffAt ((hU.preimage (by fun_prop)).mem_nhds hpU₂)).differentiableAt
        (by simp))).comp_differentiableWithinAt p
          (differentiableWithinAt_fst.prodMk hgh.differentiableWithinAt)
    rw [fderivWithin_congr (fun q hq => hslice q hq) (hslice p hp),
      fderivWithin_subset hsub (uniqueDiffOn_halfStrip _ p hp) hdG]
    exact k₁.trans_eq (by ring)

/-- The reflection `(s, t) ↦ (s, -t)` of the strip. -/
def reflectTime : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem reflectTime_apply (p : ℝ × ℝ) : reflectTime p = (p.1, -p.2) :=
  rfl

/-- A map of class `C^1` on the strip that decays with its derivative at both ends, one end read
after the reflection of the time, has a decaying jet. -/
theorem hasDecayingJet_of_ends {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ (Icc (0 : ℝ) 1 ×ˢ univ)) {R₁ C₁ δ₁ R₂ C₂ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) {ζ₁ ζ₂ : ℝ × ℝ → V} (he₁ : ∀ p ∈ halfStrip R₁, ξ p = ζ₁ p)
    (he₂ : ∀ p ∈ halfStrip R₂, ξ (p.1, -p.2) = ζ₂ p)
    (h₁ : ∀ p ∈ halfStrip R₁, ‖ζ₁ p‖ ≤ C₁ * Real.exp (-δ₁ * p.2) ∧
      ‖fderivWithin ℝ ζ₁ (halfStrip R₁) p‖ ≤ C₁ * Real.exp (-δ₁ * p.2))
    (h₂ : ∀ p ∈ halfStrip R₂, ‖ζ₂ p‖ ≤ C₂ * Real.exp (-δ₂ * p.2) ∧
      ‖fderivWithin ℝ ζ₂ (halfStrip R₂) p‖ ≤ C₂ * Real.exp (-δ₂ * p.2)) :
    HasDecayingJet ξ := by
  set S := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set δ := min δ₁ δ₂
  set R := max (max R₁ R₂) 0 + 1
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hR₁ : R₁ < R := by linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) (0 : ℝ)]
  have hR₂ : R₂ < R := by linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) (0 : ℝ)]
  have hR : 0 < R := by linarith [le_max_right (max R₁ R₂) (0 : ℝ)]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hKS : Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ⊆ S := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hξ.continuousOn.mono hKS)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((hξ.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono hKS)
  set C := (|M₀| + |M₁|) * Real.exp (δ * R) + |C₁| + |C₂|
  refine ⟨hξ, C, δ, hδ, fun p hp => ?_⟩
  have hexp : ∀ {c D t : ℝ}, δ ≤ D → 0 ≤ t → |c| ≤ C →
      c * Real.exp (-D * t) ≤ C * Real.exp (-δ * t) := fun {c D t} hD ht hc =>
    (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.exp_pos _).le).trans
      (mul_le_mul hc (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
        ((abs_nonneg _).trans hc))
  have hC₁ : |C₁| ≤ C := by
    linarith [mul_nonneg (add_nonneg (abs_nonneg M₀) (abs_nonneg M₁)) (Real.exp_pos (δ * R)).le,
      abs_nonneg C₂]
  have hC₂ : |C₂| ≤ C := by
    linarith [mul_nonneg (add_nonneg (abs_nonneg M₀) (abs_nonneg M₁)) (Real.exp_pos (δ * R)).le,
      abs_nonneg C₁]
  rcases lt_or_ge R p.2 with h | h
  · have hp₁ : p ∈ halfStrip R₁ := ⟨hp.1, by show R₁ ≤ p.2; linarith⟩
    have hnhds : halfStrip R₁ ∈ 𝓝[S] p := mem_nhdsWithin.2
      ⟨{q | R₁ < q.2}, isOpen_lt continuous_const continuous_snd, by show R₁ < p.2; linarith,
        fun q hq => ⟨hq.2.1, le_of_lt (show R₁ < q.2 from hq.1)⟩⟩
    have hSm : halfStrip R₁ ⊆ S := prod_mono Subset.rfl (subset_univ _)
    rw [fderivWithin_of_mem_nhdsWithin hnhds (uniqueDiffOn_closedStrip p hp)
        ((hξ.differentiableOn one_ne_zero p hp).mono hSm),
      fderivWithin_congr he₁ (he₁ p hp₁), he₁ p hp₁, abs_of_pos (hR.trans h)]
    have hp0 : 0 ≤ p.2 := by linarith
    exact ⟨(h₁ p hp₁).1.trans (hexp (min_le_left _ _) hp0 hC₁),
      (h₁ p hp₁).2.trans (hexp (min_le_left _ _) hp0 hC₁)⟩
  rcases lt_or_ge p.2 (-R) with h' | h'
  · set q : ℝ × ℝ := (p.1, -p.2) with hq
    have hq₂ : q ∈ halfStrip R₂ := ⟨hp.1, by show R₂ ≤ -p.2; linarith⟩
    have hpq : reflectTime q = p := by simp [hq]
    set T := reflectTime ⁻¹' halfStrip R₂ with hT
    have hTS : T ⊆ S := fun x hx => ⟨hx.1, mem_univ _⟩
    have hpT : p ∈ T := by show (p.1, -p.2) ∈ halfStrip R₂; exact hq₂
    have hnhds : T ∈ 𝓝[S] p := mem_nhdsWithin.2
      ⟨{x | x.2 < -R₂}, isOpen_lt continuous_snd continuous_const,
        by show p.2 < -R₂; linarith,
        fun x hx => ⟨hx.2.1, by show R₂ ≤ -x.2; linarith [show x.2 < -R₂ from hx.1]⟩⟩
    have heq : ∀ x ∈ T, ξ x = ζ₂ (reflectTime x) := fun x hx => by
      have := he₂ _ hx
      simpa using this
    have hU : UniqueDiffWithinAt ℝ T p :=
      (uniqueDiffOn_closedStrip p hp).mono_nhds (nhdsWithin_le_iff.2 hnhds)
    have hd₂ : DifferentiableWithinAt ℝ ζ₂ (halfStrip R₂) q := by
      have h : DifferentiableWithinAt ℝ (ξ ∘ reflectTime) (halfStrip R₂) q :=
        (hξ.differentiableOn one_ne_zero _ (show reflectTime q ∈ S by rw [hpq]; exact hp)).comp q
          reflectTime.differentiableWithinAt fun x hx => ⟨hx.1, mem_univ _⟩
      exact h.congr (fun x hx => (he₂ x hx).symm) (he₂ q hq₂).symm
    have hcomp : HasFDerivWithinAt ξ ((fderivWithin ℝ ζ₂ (halfStrip R₂) q).comp reflectTime)
        T p :=
      ((show DifferentiableWithinAt ℝ ζ₂ (halfStrip R₂) (reflectTime p) from
        hd₂).hasFDerivWithinAt.comp p reflectTime.hasFDerivWithinAt fun x hx => hx).congr
        heq (heq p hpT)
    rw [fderivWithin_of_mem_nhdsWithin hnhds (uniqueDiffOn_closedStrip p hp)
        hcomp.differentiableWithinAt, hcomp.fderivWithin hU, heq p hpT,
      abs_of_neg (by linarith : p.2 < 0)]
    have hp0 : 0 ≤ -p.2 := by linarith
    refine ⟨(h₂ q hq₂).1.trans (hexp (min_le_right _ _) hp0 hC₂), (opNorm_comp_le _ _).trans ?_⟩
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      ((h₂ q hq₂).2.trans (hexp (min_le_right _ _) hp0 hC₂))
    exact opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
  · have hpK : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R := ⟨hp.1, h', h⟩
    have hmid : ∀ m, m ≤ |M₀| + |M₁| → m ≤ C * Real.exp (-δ * |p.2|) := fun m hm => by
      have h1 : |M₀| + |M₁| ≤ (|M₀| + |M₁|) * Real.exp (δ * R) * Real.exp (-δ * |p.2|) := by
        rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
        nlinarith [abs_le.2 (show -R ≤ p.2 ∧ p.2 ≤ R from ⟨h', h⟩), abs_nonneg p.2]
      refine hm.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
      linarith [abs_nonneg C₁, abs_nonneg C₂]
    exact ⟨hmid _ ((hM₀ p hpK).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))),
      hmid _ ((hM₁ p hpK).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))⟩

/-- A map with a decaying jet and edge values in `F₀`, `F₁` is an element of
`stripBoundarySpace`, with its classical derivatives. -/
theorem exists_section_of_hasDecayingJet [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F₀ F₁ : ℝ → Submodule ℝ V} {ξ : ℝ × ℝ → V} (hξ : HasDecayingJet ξ)
    (hb : ∀ t : ℝ, ξ (0, t) ∈ F₀ t ∧ ξ (1, t) ∈ F₁ t) :
    ∃ η : stripBoundarySpace F₀ F₁ p,
      ⇑(η : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
          fun x => (ξ x, fderivWithin ℝ ξ (Icc (0 : ℝ) 1 ×ˢ univ) x (1, 0),
            fderivWithin ℝ ξ (Icc (0 : ℝ) 1 ×ˢ univ) x (0, 1)) := by
  obtain ⟨hd, C, δ, hδ, hC⟩ := hξ
  set S := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set cl : ℝ × ℝ → ℝ × ℝ := fun x => (max 0 (min 1 x.1), x.2)
  have hclc : Continuous cl := by fun_prop
  have hclS : ∀ x, cl x ∈ S := fun x =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  have hclid : ∀ x ∈ S, cl x = x := fun x hx => by
    simp only [cl]
    rw [min_eq_right hx.1.2, max_eq_right hx.1.1]
  set J : ℝ × ℝ → V × V × V := fun x =>
    (ξ x, fderivWithin ℝ ξ S x (1, 0), fderivWithin ℝ ξ S x (0, 1))
  have hJc : ContinuousOn J S := by
    have h := hd.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
    exact hd.continuousOn.prodMk ((h.clm_apply continuousOn_const).prodMk
      (h.clm_apply continuousOn_const))
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hJ : MemLp J p (volume.restrict S) := by
    refine (memLp_strip_of_decay (hJc.comp_continuous hclc hclS) hδ (C := C) (fun x hx => ?_)
      p).ae_eq ((ae_restrict_mem hS).mono fun x hx => by simp [hclid x hx])
    rw [Function.comp_apply, hclid x hx]
    obtain ⟨h1, h2⟩ := hC x hx
    have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderivWithin ℝ ξ S x v‖ ≤ C * Real.exp (-δ * |x.2|) :=
      fun v hv => ((le_opNorm _ v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans h2
    exact max_le h1 (max_le (hv _ (by simp [Prod.norm_def])) (hv _ (by simp [Prod.norm_def])))
  have he := hJ.coeFn_toLp
  have hS0 : interior S = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
  have hweak : ∀ v : ℝ × ℝ,
      HasWeakPartial S v ξ fun x => fderivWithin ℝ ξ S x v := fun v => by
    have h := hasWeakPartial_fderiv (v := v) (hd.mono interior_subset)
    intro w hw hc hs
    obtain ⟨h₁, h₂, he⟩ := h w hw hc hs
    have heq : (fun x => w x • fderiv ℝ ξ x v) = fun x => w x • fderivWithin ℝ ξ S x v := by
      funext x
      by_cases hx : x ∈ tsupport w
      · rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hs hx))]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    exact ⟨heq ▸ h₁, h₂, (by rw [← heq]; exact he)⟩
  refine ⟨⟨hJ.toLp J, ⟨?_, ?_⟩, ?_⟩, he⟩
  · exact (hweak _).congr (he.mono fun x hx => by simp only [hx, J])
      (he.mono fun x hx => by simp only [hx, J])
  · exact (hweak _).congr (he.mono fun x hx => by simp only [hx, J])
      (he.mono fun x hx => by simp only [hx, J])
  · exact ⟨ξ, hd.continuousOn, he.mono fun x hx => by simp only [hx, J], hb⟩

end FloerAnalysis.GLUB
