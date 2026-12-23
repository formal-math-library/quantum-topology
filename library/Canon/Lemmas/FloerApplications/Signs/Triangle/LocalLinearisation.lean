/-
The linearised equation at a point inside a chart along a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The linearised equation inside a chart along a triangle

The identity between the operator of the representative of a section and the linearised equation
at its map is one at a point.  At a point inside the strip a chart family along a triangle, pulled
back by a map of the strip into a small disc that is the identity near the point and constant far
away, is a chart family along a disc, so the identity there is the one for discs.

## Main results

* `FarFloer.Signs.isLinearizedAt_chartRep_of_triangleChart`: the linearised equation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A smooth section with compact support inside the strip is a section of the strip. -/
theorem mem_stripSections_of_support {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h0 : ∀ p ∉ K, η p = 0) : η ∈ stripSections d := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨⟨fun p hp => h0 p fun h => hp ⟨Ioo_subset_Icc_self (hKs h).1, mem_univ _⟩,
    hη.contDiffOn, fun n => ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · have hsupp : HasCompactSupport η := HasCompactSupport.intro hK h0
    have hcont := hη.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := (hsupp.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous hcont
    refine ⟨1, one_pos, |M| * Real.exp |B|, fun q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv TR.uniqueDiffOn_strip
      (hη.contDiffAt.of_le (by exact_mod_cast le_top)) hq]
    by_cases h : iteratedFDeriv ℝ n η q = 0
    · rw [h, norm_zero]
      positivity
    · have hqK : q ∈ K := by
        have := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n) (subset_tsupport _ h)
        exact closure_minimal (fun x (hx : η x ≠ 0) => by_contra fun hx' => hx (h0 x hx'))
          hK.isClosed this
      refine (hM q).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine (le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) (Real.one_le_exp ?_))
      have := hB q hqK
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self B]
  all_goals
    rw [h0 _ fun h => by simpa using (hKs h).1]
    exact fun k => rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The fibre derivative of a chart family pulled back along a smooth map of the strip. -/
theorem fibreDeriv_comp_base {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g q.1, q.2)) :
    GLUB.fibreDeriv (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g a.1, a.2)) q =
      GLUB.fibreDeriv Φ (g q.1, q.2) := by
  have hG : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (g a.1, a.2))
      (((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ))) q :=
    (((hg.differentiable (by simp)) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q hΦ
    hG.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hG.fderiv] at h
  refine ContinuousLinearMap.ext fun w =>
    (ContinuousLinearMap.ext_iff.1 h ((0 : ℝ × ℝ), w)).trans ?_
  show GLUB.flatDeriv (E := Fin d → ℂ) Φ (g q.1, q.2) (fderiv ℝ g q.1 0, w) = _
  rw [map_zero]
  rfl

/-- **The linearised equation inside a chart along a triangle.**  At a point inside the strip
where a smooth section solves the equation of a path in the chart, the representative of the
section is linearised there. -/
theorem isLinearizedAt_chartRep_of_triangleChart
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {f η : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hsmall : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f q‖ < ρ)
    (hη : ContDiffOn ℝ ∞ η (Ioo (0 : ℝ) 1 ×ˢ univ)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (heq : fderiv ℝ f p (1, 0) + GLUB.chartA Φ J (p, f p) (fderiv ℝ f p (0, 1)) +
      GLUB.chartB Φ J (p, f p) = 0) :
    Orientation.IsLinearizedAt (Transverse.chartRep Φ J f) J η p := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen p hp
  let χ : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hcl : closedBall p (ε / 2) ⊆ Ioo (0 : ℝ) 1 ×ˢ univ :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hχ0 : ∀ q ∉ closedBall p (ε / 2), χ q = 0 := fun q hq =>
    χ.zero_of_le_dist (le_of_not_ge fun h => hq (mem_closedBall.2 h))
  set g : ℝ × ℝ → ℝ × ℝ := fun q => p + χ q • (q - p) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hgfar : ∀ q ∉ closedBall p (ε / 2), g q = p := fun q hq => by simp [hg, hχ0 q hq]
  have hgmem : ∀ q, g q ∈ closedBall p (ε / 2) := fun q => by
    by_cases hq : q ∈ closedBall p (ε / 2)
    · rw [mem_closedBall, dist_eq_norm, hg]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      rw [mem_closedBall, dist_eq_norm] at hq
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hq
    · rw [hgfar q hq]
      exact mem_closedBall_self (by positivity)
  have hgin : ∀ q, g q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q => hcl (hgmem q)
  have hgT : ∀ q, g q ∈ FloerAnalysis.triangleStrip := fun q =>
    ⟨⟨Ioo_subset_Icc_self (hgin q).1, mem_univ _⟩,
      fun h0 => (hgin q).1.1.ne' (by simp [show g q = 0 from h0])⟩
  have hgp : ∀ᶠ q in 𝓝 p, g q = q := χ.eventuallyEq_one.mono fun q hq => by simp [hg, hq]
  have hedge : ∀ s : ℝ, (s = 0 ∨ s = 1) → ∀ t, g (s, t) = p := fun s hs t =>
    hgfar _ fun h' => by rcases hs with rfl | rfl <;> simpa using (hcl h').1
  have hfar : ∀ q : ℝ × ℝ, |p.2| + ε < |q.2| → g q = p := fun q hq => hgfar q fun h' => by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h'
    have := abs_sub_abs_le_abs_sub q.2 p.2
    linarith [le_max_right |q.1 - p.1| |q.2 - p.2|]
  -- the chart family along a disc
  set G : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun a => (g a.1, a.2)
  set G' : (ℝ × ℝ) × X → (ℝ × ℝ) × X := fun a => (g a.1, a.2)
  have hGs : ContDiff ℝ ∞ G := (hgs.comp contDiff_fst).prodMk contDiff_snd
  set T : Set X := {z | ∃ w ∈ ball (0 : Fin d → ℂ) ρ, w ∈ realVectors d ∧ Φ (p, w) = z}
  have hV : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V := fun w hw =>
    h.subset_source ⟨by simpa [hgp.self_of_nhds] using hgT p, hw⟩
  have hT : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) ∈ T ↔ w ∈ realVectors d :=
    fun w hw => ⟨fun ⟨w', hw', hr, e⟩ => by
      have e' : w = w' := by
        have e₁ := (h.left_inv _ (hV w hw)).2
        rw [← e] at e₁
        exact e₁.symm.trans (h.left_inv _ (hV w' hw')).2
      exact e' ▸ hr, fun hr => ⟨w, hw, hr, rfl⟩⟩
  have hdisc : TR.IsDiscChart T T (Φ (p, 0)) (Φ (p, 0)) (Φ ∘ G) (Ψ ∘ G') (G ⁻¹' V) (G' ⁻¹' W) ρ
      (|p.2| + ε) :=
    { radius_pos := h.radius_pos
      time_nonneg := by positivity
      isOpen_source := h.isOpen_source.preimage hGs.continuous
      isOpen_target := h.isOpen_target.preimage
        ((hgs.continuous.comp continuous_fst).prodMk continuous_snd)
      subset_source := fun a ha => h.subset_source ⟨hgT a.1, ha.2⟩
      contMDiffOn := h.contMDiffOn.comp hGs.contMDiff.contMDiffOn fun a ha => ha
      isInvertible := fun a ha => by
        rw [Function.comp_def, fibreDeriv_comp_base hgs
          ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha)).mdifferentiableAt (by simp))]
        exact h.isInvertible _ ha
      contMDiffOn_inverse := h.contMDiffOn_inverse.comp
        ((hgs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun a ha => ha
      left_inv := fun a ha => h.left_inv _ ha
      right_inv := fun a ha => h.right_inv _ ha
      static_pos := fun a t ha h₁ h₂ => by
        have e : g (a.1.1, t) = g a.1 := (hfar _ (h₂.trans_le (le_abs_self _))).trans
          (hfar _ (h₁.trans_le (le_abs_self _))).symm
        simp only [mem_preimage, Function.comp_apply, G] at ha ⊢
        rw [e]
        exact ⟨ha, rfl⟩
      static_neg := fun a t ha h₁ h₂ => by
        have hneg : ∀ t' : ℝ, t' < -(|p.2| + ε) → |p.2| + ε < |t'| := fun t' ht' =>
          (lt_neg.2 ht').trans_le (neg_le_abs t')
        have e : g (a.1.1, t) = g a.1 :=
          (hfar (a.1.1, t) (hneg t h₂)).trans (hfar a.1 (hneg a.1.2 h₁)).symm
        simp only [mem_preimage, Function.comp_apply, G] at ha ⊢
        rw [e]
        exact ⟨ha, rfl⟩
      zero_pos := fun q _ hq => by
        show Φ (g q, (0 : Fin d → ℂ)) = _
        rw [hfar q (hq.trans_le (le_abs_self _))]
      zero_neg := fun q _ hq => by
        show Φ (g q, (0 : Fin d → ℂ)) = _
        rw [hfar q ((lt_neg.2 hq).trans_le (neg_le_abs _))]
      edge_zero := fun t w hw => by
        show Φ (g (0, t), w) ∈ T ↔ _
        rw [hedge 0 (.inl rfl) t]
        exact hT w hw
      edge_one := fun t w hw => by
        show Φ (g (1, t), w) ∈ T ↔ _
        rw [hedge 1 (.inr rfl) t]
        exact hT w hw }
  -- the section and the argument along the disc
  set f' : ℝ × ℝ → Fin d → ℂ := f ∘ g
  set η' : ℝ × ℝ → Fin d → ℂ := fun q => χ q • η q
  have hf' : ContDiff ℝ ∞ f' := contDiff_iff_contDiffAt.2 fun q =>
    ((hf.contDiffAt (hopen.mem_nhds (hgin q))).comp q hgs.contDiffAt)
  have hη'0 : ∀ q ∉ closedBall p (ε / 2), η' q = 0 := fun q hq => by simp [η', hχ0 q hq]
  have hη' : ContDiff ℝ ∞ η' := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ closedBall p (ε / 2)
    · exact χ.contDiff.contDiffAt.smul (hη.contDiffAt (hopen.mem_nhds (hcl hq)))
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with q' hq'
      exact hη'0 q' hq'
  have hfe : f' =ᶠ[𝓝 p] f := hgp.mono fun q hq => by simp [f', hq]
  have hηe : η' =ᶠ[𝓝 p] η := χ.eventuallyEq_one.mono fun q hq => by simp [η', hq]
  -- near the point everything agrees
  have hnear : ∀ᶠ q in 𝓝 p, ∀ w, Φ ∘ G =ᶠ[𝓝 (q, w)] Φ :=
    hgp.eventually_nhds.mono fun q hq w =>
      ((continuous_fst.tendsto (q, w)).eventually hq).mono fun a ha => by
        simp only [Function.comp_apply, G, ha]
  have hD : ∀ {q : ℝ × ℝ} {w}, (Φ ∘ G =ᶠ[𝓝 (q, w)] Φ) →
      GLUB.flatDeriv (E := Fin d → ℂ) (Φ ∘ G) (q, w) = GLUB.flatDeriv Φ (q, w) :=
    fun hq => hq.mfderiv_eq
  have hA : ∀ w, GLUB.chartA (Φ ∘ G) J (p, w) = GLUB.chartA Φ J (p, w) := fun w => by
    have e := hnear.self_of_nhds w
    simp only [GLUB.chartA, GLUB.fibreDeriv, hD e, e.eq_of_nhds]
  have hB : ∀ w, GLUB.chartB (Φ ∘ G) J (p, w) = GLUB.chartB Φ J (p, w) := fun w => by
    have e := hnear.self_of_nhds w
    simp only [GLUB.chartB, GLUB.fibreDeriv, GLUB.baseDeriv, hD e, e.eq_of_nhds]
  have key := Transverse.isLinearizedAt_chartRep hdisc hJ hf'.contDiffOn
    (fun q _ => hsmall _ (hgin q))
    (mem_stripSections_of_support hη' (isCompact_closedBall p (ε / 2)) hcl hη'0) hp
    (by rw [hfe.fderiv_eq, hfe.self_of_nhds, hA, hB]; exact heq)
  have hmap : (Transverse.chartRep (Φ ∘ G) J f').map =ᶠ[𝓝 p]
      (Transverse.chartRep Φ J f).map := by
    filter_upwards [hnear, hfe] with q hq hq'
    rw [Transverse.map_chartRep, Transverse.map_chartRep, hq', (hq _).eq_of_nhds]
  have hframe : (Transverse.chartRep (Φ ∘ G) J f').frame =ᶠ[𝓝 p]
      (Transverse.chartRep Φ J f).frame := by
    filter_upwards [hnear, hfe] with q hq hq'
    rw [Transverse.frame_chartRep, Transverse.frame_chartRep, hq', GLUB.fibreDeriv, hD (hq _),
      GLUB.fibreDeriv]
  have hfc : fderiv ℝ (fun q => (Transverse.chartRep (Φ ∘ G) J f').frameInChart
        ((Transverse.chartRep Φ J f).map p) q (η' q)) p =
      fderiv ℝ (fun q => (Transverse.chartRep Φ J f).frameInChart
        ((Transverse.chartRep Φ J f).map p) q (η q)) p := by
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hmap, hframe, hηe] with q h₁ h₂ h₃
    simp only [StripRep.frameInChart, h₂, h₃]
    rw [h₁]
  have hmc : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) ((Transverse.chartRep Φ J f).map p)
        ((Transverse.chartRep (Φ ∘ G) J f').map q)) p =
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) ((Transverse.chartRep Φ J f).map p)
        ((Transverse.chartRep Φ J f).map q)) p :=
    EventuallyEq.fderiv_eq (hmap.mono fun q hq => by simp only [hq])
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hop : (Transverse.chartRep (Φ ∘ G) J f').operator J η' p =
      (Transverse.chartRep Φ J f).operator J η p := by
    rw [Transverse.operator_chartRep _ _ _ _ hps, Transverse.operator_chartRep _ _ _ _ hps,
      (hηe.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hηe.self_of_nhds,
      hηe.self_of_nhds, hA, hfe.self_of_nhds, Transverse.chartPotential, Transverse.chartPotential,
      (hfe.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hfe.self_of_nhds,
      hfe.self_of_nhds, funext hA, funext hB]
  rw [Orientation.IsLinearizedAt] at key ⊢
  rwa [hop, hframe.self_of_nhds, hmap.self_of_nhds, hfc, hmc, hηe.self_of_nhds] at key

end FarFloer.Signs

end
