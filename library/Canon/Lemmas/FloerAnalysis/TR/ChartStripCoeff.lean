/-
The coefficients of a family of paths of structures in a chart along a disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The coefficients of a family of paths in a chart along a disc

In a chart family along the strip of a disc, a family of paths of almost complex structures whose
coefficients are smooth jointly with the parameter gives coefficients of the equation that
satisfy the hypotheses of the strip equation.  On the edges the leading coefficient leaves no
non-zero real vector real, because the tori have straightening coordinates for every path.

## Main results

* `FloerAnalysis.TR.contDiffOn_chartLead_and_chartZero`: joint smoothness.
* `FloerAnalysis.TR.eq_zero_of_chartA_real`: the edges are totally real.
* `FloerAnalysis.TR.isStripCoeff_chart`: the hypotheses of the strip equation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The coefficients of a family of paths in a chart family are smooth jointly in the point, the
parameter and the value when those of the paths are. -/
theorem contDiffOn_chartLead_and_chartZero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {U : Set P}
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (J b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    {S : Set ((ℝ × ℝ) × P × (Fin d → ℂ))}
    (hS : ∀ q ∈ S, q.1.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ U ∧ (q.1, q.2.2) ∈ V) :
    ContDiffOn ℝ ∞ (fun q => chartLead Φ J q.1 q.2) S ∧
      ContDiffOn ℝ ∞ (fun q => chartZero Φ J q.1 q.2) S := by
  suffices h : ∀ q₀ ∈ S, ∃ N : Set ((ℝ × ℝ) × P × (Fin d → ℂ)), IsOpen N ∧ q₀ ∈ N ∧
      ContDiffOn ℝ ∞ (fun q => chartLead Φ J q.1 q.2) (S ∩ N) ∧
        ContDiffOn ℝ ∞ (fun q => chartZero Φ J q.1 q.2) (S ∩ N) by
    constructor <;> refine contDiffOn_of_locally_contDiffOn fun q hq => ?_ <;>
      obtain ⟨N, hN, hqN, h₁, h₂⟩ := h q hq
    exacts [⟨N, hN, hqN, h₁⟩, ⟨N, hN, hqN, h₂⟩]
  intro q₀ hq₀
  set x₀ := Φ (q₀.1, q₀.2.2)
  set O := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) x₀).source
  have hO : IsOpen O := hΦ.continuousOn.isOpen_inter_preimage hV
    (chartAt (Fin d → ℂ) x₀).open_source
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ with hg'
  have hg : ContDiffOn ℝ ∞ g O :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp (hΦ.mono inter_subset_left) fun q hq =>
        hq.2)
  set π : (ℝ × ℝ) × P × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, q.2.2)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  set N := π ⁻¹' O
  have hN : IsOpen N := hO.preimage hπ.continuous
  have hmaps : MapsTo π (S ∩ N) O := fun q hq => hq.2
  have hgc : ContDiffOn ℝ ∞ (fun q => g (π q)) (S ∩ N) := hg.comp hπ.contDiffOn hmaps
  have hd : ContDiffOn ℝ ∞ (fun q => fderiv ℝ g (π q)) (S ∩ N) :=
    (hg.fderiv_of_isOpen hO le_rfl).comp hπ.contDiffOn hmaps
  have hfib : ContDiffOn ℝ ∞ (fun q => (fderiv ℝ g (π q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)))
      (S ∩ N) :=
    hd.clm_comp contDiffOn_const
  have heq : ∀ q ∈ S ∩ N, let g' := fderiv ℝ g (π q)
      (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).IsInvertible ∧
        chartLead Φ J q.1 q.2 = (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse.comp
          ((coefficients (J q.2.1) x₀ (q.1.1, g (π q))).comp (g'.comp 
            (inr ℝ (ℝ × ℝ) (Fin d → ℂ)))) ∧
        chartZero Φ J q.1 q.2 = (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse
          (g' ((1, 0), 0) + coefficients (J q.2.1) x₀ (q.1.1, g (π q)) (g' ((0, 1), 0))) :=
    fun q hq => GLUB.chart_coefficients_eq
      ((hΦ.contMDiffAt (hV.mem_nhds (hmaps hq).1)).mdifferentiableAt (by simp)) (hmaps hq).2
      (hinv _ (hmaps hq).1)
  have hinvd : ContDiffOn ℝ ∞
      (fun q => ((fderiv ℝ g (π q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse) (S ∩ N) :=
    fun q hq =>
    ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
      (heq q hq).1.contDiffAt_map_inverse (hfib q hq)
  have hco : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => coefficients (J q.2.1) x₀ (q.1.1, g (π q))) (S ∩ N) :=
    (hsm x₀).comp ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk hgc))
      fun q hq => ⟨(hS q hq.1).2.1, (hS q hq.1).1,
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source (by rw [extChartAt_source]; exact 
          (hmaps hq).2)⟩
  refine ⟨N, hN, ⟨(hS q₀ hq₀).2.2, mem_chart_source (Fin d → ℂ) _⟩, ?_, ?_⟩
  · exact (hinvd.clm_comp (hco.clm_comp hfib)).congr fun q hq => (heq q hq).2.1
  · exact (hinvd.clm_apply ((hd.clm_apply contDiffOn_const).add
      (hco.clm_apply (hd.clm_apply contDiffOn_const)))).congr fun q hq => (heq q hq).2.2

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Where the torus has straightening coordinates for a path, the leading coefficient in a chart
family in which the torus is the real vectors leaves no non-zero real vector real. -/
theorem eq_zero_of_chartA_real {T : Set X} {p : ℝ × ℝ} {v : Fin d → ℂ} {ρ : ℝ}
    (hp : p.1 ∈ Icc (0 : ℝ) 1)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v))
    (hinv : (GLUB.fibreDeriv Φ (p, v)).IsInvertible) (hv : v ∈ ball (0 : Fin d → ℂ) ρ)
    (hvr : v ∈ realVectors d)
    (hedge : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, u ∈ realVectors d → Φ (p, u) ∈ T)
    {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    (hG : TorusChart.IsStraightening J (Φ (p, v)) T (TorusChart.coordIm d) G)
    {w : Fin d → ℂ} (hw : w ∈ realVectors d)
    (haw : GLUB.chartA Φ J (p, v) w ∈ realVectors d) : w = 0 := by
  set x₀ := Φ (p, v)
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ with hg
  have hq : Φ (p, v) ∈ (chartAt (Fin d → ℂ) x₀).source := mem_chart_source (Fin d → ℂ) _
  obtain ⟨hfi, ha, -⟩ := GLUB.chart_coefficients_eq (J := J) hΦ hq hinv
  set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (fderiv ℝ g (p, v)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
      with hL
  have hgd : DifferentiableAt ℝ g (p, v) := by
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hq).comp (p, v) hΦ)
  have h0 : g (p, v) = G 0 := hG.apply_zero.symm
  have hmem : g (p, v) ∈ G.target := h0 ▸ G.map_source hG.mem
  have hsymm : DifferentiableAt ℝ G.symm (g (p, v)) :=
    (hG.contDiffOn_symm.contDiffAt (G.open_target.mem_nhds hmem)).differentiableAt (by simp)
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ G.symm (g (p, v)) with hM
  have key : ∀ u : (Fin d → ℂ), u ∈ realVectors d → TorusChart.coordIm d (M (L u)) = 0 := by
    intro u hu
    set c : ℝ → (ℝ × ℝ) × (Fin d → ℂ) := fun r => (p, v + r • u)
    have hc : HasDerivAt c (0, u) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v)
    have hc0 : c 0 = (p, v) := by simp [c]
    have hgc : HasDerivAt (g ∘ c) (fderiv ℝ g (p, v) (0, u)) 0 :=
      hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
    have hd : HasDerivAt (fun r => TorusChart.coordIm d (G.symm (g (c r))))
        (TorusChart.coordIm d (M (L u))) 0 :=
      (TorusChart.coordIm d).hasFDerivAt.comp_hasDerivAt 0
        (hsymm.hasFDerivAt.comp_hasDerivAt_of_eq 0 hgc (by simp [hc0]))
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin d → ℝ)).congr_of_eventuallyEq ?_)
    have hc' : ContinuousAt c 0 := hc.continuousAt
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), v + r • u ∈ ball (0 : (Fin d → ℂ)) ρ := by
      have : Continuous fun r : ℝ => v + r • u := by fun_prop
      exact this.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hv))
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (c r) ∈ (chartAt (Fin d → ℂ) x₀).source :=
      (hΦ.continuousAt.comp_of_eq hc' hc0).preimage_mem_nhds
        ((chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (by simpa [hc0] using hq))
    have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), g (c r) ∈ G.target :=
      hgc.continuousAt.preimage_mem_nhds (G.open_target.mem_nhds (by simpa [hc0] using hmem))
    filter_upwards [h1, h2, h3] with r hr₁ hr₂ hr₃
    have hT : Φ (c r) ∈ T := hedge _ hr₁ fun k => by simp [hvr k, hu k]
    refine (hG.mem_iff _ (G.map_target hr₃)).1 ?_
    rw [G.right_inv hr₃, hg, Function.comp_apply,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).left_inv (by rwa [extChartAt_source])]
    exact hT
  obtain ⟨C, hC⟩ := hG.injective_bound
  have hz := hC p.1 hp 0 hG.mem (M (L w))
  have hA : TorusChart.changeCoords (coefficients J x₀) G (p.1, 0) (M (L w)) =
      M (L (GLUB.chartA Φ J (p, v) w)) := by
    rw [ha]
    simp only [TorusChart.changeCoords, comp_apply, ← h0, ← hM]
    have hMi : fderiv ℝ G 0 (M (L w)) = L w := by
      rw [hM, h0]
      exact TorusChart.fderiv_apply_fderiv_symm hG.contDiffOn hG.contDiffOn_symm hG.mem _
    rw [hMi]
    exact congrArg M (hfi.self_apply_inverse _).symm
  rw [key w hw, hA, key _ haw] at hz
  have hMw : M (L w) = 0 := by simpa using hz
  have hLw : L w = 0 := by
    have := TorusChart.fderiv_apply_fderiv_symm hG.contDiffOn hG.contDiffOn_symm hG.mem (L w)
    rw [← h0, ← hM, hMw, map_zero] at this
    exact this.symm
  exact hfi.bijective.1 (hLw.trans (map_zero L).symm)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Tα Tβ : Set X} {x y : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A family of paths of almost complex structures in a chart along a disc gives coefficients
of the strip equation. -/
theorem isStripCoeff_chart (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {U : Set P} (hU : IsOpen U)
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hJ : ∀ c ∈ U, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J c))
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (J b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hβ : ∀ c ∈ U, ∀ z ∈ Tβ, ∃ G,
      TorusChart.IsStraightening (J c) z Tβ (TorusChart.coordIm d) G)
    (hα : ∀ c ∈ U, ∀ z ∈ Tα, ∃ G,
      TorusChart.IsStraightening (J c) z Tα (TorusChart.coordIm d) G) :
    IsStripCoeff U ρ (R + 1) (chartLead Φ J) (chartZero Φ J) := by
  have hmd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
    fun q hq => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hsub : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ ball (0 : Fin d → ℂ) ρ, (q, v) ∈ V :=
    fun q hq v hv => h.subset_source ⟨⟨hq, mem_univ _⟩, hv⟩
  have hsmooth := contDiffOn_chartLead_and_chartZero (S := strip ×ˢ U ×ˢ ball 0 ρ)
    h.isOpen_source h.contMDiffOn h.isInvertible J hsm fun q hq =>
      ⟨hq.1.1, hq.2.1, hsub q.1 hq.1.1 _ hq.2.2⟩
  have hclamp : ∀ (c : P) (q : ℝ × ℝ) (v : Fin d → ℂ), (q, v) ∈ V →
      GLUB.chartA Φ (J c) (q, v) = GLUB.chartA Φ (J c) (GLUB.clampTime (R + 1) q, v) ∧
        GLUB.chartB Φ (J c) (q, v) = GLUB.chartB Φ (J c) (GLUB.clampTime (R + 1) q, v) :=
    fun c q v hqv => GLUB.chart_coefficients_eq_clamp_of_ends h.time_nonneg h.isOpen_source
      h.contMDiffOn h.static_pos h.static_neg hqv
  have hR := h.time_nonneg
  refine {
    isOpen := hU
    radius_pos := h.radius_pos
    contDiffOn_lead := hsmooth.1
    contDiffOn_zero := hsmooth.2
    static_pos := fun s hs t ht z hz => ?_
    static_neg := fun s hs t ht z hz => ?_
    end_zero := fun q hq hqR c _ => ?_
    sq_lead := fun q hq z hz w => ?_
    totallyReal := fun q hq he z hz hzr w hw haw => ?_ }
  · have h1 := hclamp z.1 (s, t) z.2 (hsub (s, t) hs _ hz.2)
    have hc : GLUB.clampTime (R + 1) (s, t) = (s, R + 1) := by
      simp only [GLUB.clampTime, min_eq_left ht]
      rw [max_eq_right (by linarith)]
    rw [hc] at h1
    exact h1
  · have h1 := hclamp z.1 (s, t) z.2 (hsub (s, t) hs _ hz.2)
    have hc : GLUB.clampTime (R + 1) (s, t) = (s, -(R + 1)) := by
      simp only [GLUB.clampTime, min_eq_right (show t ≤ R + 1 by linarith)]
      rw [max_eq_left ht]
    rw [hc] at h1
    exact h1
  · have hV0 : (q, (0 : Fin d → ℂ)) ∈ V := hsub q hq.1 0 (mem_ball_self h.radius_pos)
    have hnear : ∀ᶠ q' in 𝓝 q, (q', (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (h.isOpen_source.mem_nhds hV0)
    rcases lt_or_ge R q.2 with hlt | hge
    · refine GLUB.chartB_eq_zero (y := y) (hmd _ hV0) ?_
      filter_upwards [hnear, (isOpen_lt continuous_const continuous_snd).mem_nhds hlt]
        with q' h₁ h₂ using h.zero_pos q' h₁ h₂
    · refine GLUB.chartB_eq_zero (y := x) (hmd _ hV0) ?_
      have hlt : q.2 < -R := by
        by_contra hn
        have := abs_le.2 ⟨not_lt.1 hn, hge⟩
        linarith
      filter_upwards [hnear, (isOpen_lt continuous_snd continuous_const).mem_nhds hlt]
        with q' h₁ h₂ using h.zero_neg q' h₁ h₂
  · have hinv := h.isInvertible _ (hsub q hq.1 _ hz.2)
    show GLUB.chartA Φ (J z.1) (q, z.2) (GLUB.chartA Φ (J z.1) (q, z.2) w) = -w
    simp only [GLUB.chartA, comp_apply, hinv.self_apply_inverse]
    rw [show GLUB.flatPath (J z.1) q.1 (Φ (q, z.2)) (GLUB.flatPath (J z.1) q.1 (Φ (q, z.2))
        (GLUB.fibreDeriv Φ (q, z.2) w)) = -GLUB.fibreDeriv Φ (q, z.2) w from
      (hJ z.1 hz.1).1 q.1 hq.1 _ _, map_neg, hinv.inverse_apply_self]
  · have hqV := hsub q hq.1 _ hz.2
    obtain ⟨s, t⟩ := q
    rcases he with he | he <;> obtain rfl : s = _ := he
    · obtain ⟨G, hG⟩ := hβ z.1 hz.1 _ ((h.edge_zero t z.2 hz.2).2 hzr)
      exact eq_zero_of_chartA_real hq.1 (hmd _ hqV) (h.isInvertible _ hqV) hz.2 hzr
        (fun u hu hur => (h.edge_zero t u hu).2 hur) hG hw haw
    · obtain ⟨G, hG⟩ := hα z.1 hz.1 _ ((h.edge_one t z.2 hz.2).2 hzr)
      exact eq_zero_of_chartA_real hq.1 (hmd _ hqV) (h.isInvertible _ hqV) hz.2 hzr
        (fun u hu hur => (h.edge_one t u hu).2 hur) hG hw haw

end FloerAnalysis.TR
