/-
The operators of continuous families of representatives depend continuously on the parameter.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.UniformEnds

/-!
# Continuity of the operators of a family

Along a continuous family of representatives over a class and a family of paths of almost complex
structures with jointly continuous coefficients, the structure read in the frame and the
potential vary continuously, uniformly on the strip, so the operators form a norm continuous
family.

## Main results

* `FloerAnalysis.Orientation.exists_uniform_end_lead`: their ends.
* `FloerAnalysis.Orientation.isSupContinuous_lead`: the structures read in the frames.
* `FloerAnalysis.Orientation.continuousOn_linOperator_family`: norm continuity.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {r : ℝ → StripRep d X}
  {P : Type*} [TopologicalSpace P] {K : Set P} {g : P → ℝ}
  {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A continuous family of almost complex paths has jointly continuous coefficients. -/
theorem continuousOn_coefficients_of_continuousOn (hJ : ContinuousOn J K)
    (hac : ∀ τ ∈ K, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J τ)) (z : X) :
    ContinuousOn (fun a : P × (ℝ × (Fin d → ℂ)) => coefficients (J a.1) z a.2)
      (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)) := by
  have hP : Continuous fun i : K => J i := hJ.domRestrict
  have h := continuousOn_chartCoeff_pathFamily hP (fun i => hac i i.2)
    (IsManifold.chart_mem_maximalAtlas z) 0
  simp only [chartCoeff_chartAt, pathInChart_eq_coefficients] at h
  rintro ⟨τ, q⟩ ⟨hτ, hq⟩
  have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) z).target := by simpa using hq
  have hi : Topology.IsInducing
      (Prod.map ((↑) : K → P) (id : ℝ × (Fin d → ℂ) → ℝ × (Fin d → ℂ))) :=
    Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
  have hmap : map (Prod.map ((↑) : K → P) id)
      (𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) z).target)] ((⟨τ, hτ⟩ : K), q)) =
      𝓝[K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) z).target)] (τ, q) := by
    rw [hi.map_nhdsWithin_eq]
    simp [Set.prodMap_image_prod]
  show Tendsto _ (𝓝[K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)] (τ, q)) _
  rw [show (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target = (chartAt (Fin d → ℂ) z).target by simp,
    ← hmap, tendsto_map'_iff]
  exact h ((⟨τ, hτ⟩ : K), q) ⟨mem_univ _, hq'⟩

variable (hg : ContinuousOn g K) (hgm : MapsTo g K (Icc 0 1))
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r x y)
include hg hgm hr hc

omit hr in
/-- The potentials of a continuous family vary continuously, uniformly on the strip. -/
theorem isSupContinuous_potential : IsSupContinuous (fun τ => (r (g τ)).potential) K := by
  refine IsSupContinuous.comp (isSupContinuous_of_uniform_ends (f := fun τ => (r τ).potential)
    (K := Icc (0 : ℝ) 1) hc.2.1 fun σ ε hε => ?_) hg hgm
  obtain ⟨z, hu⟩ : ∃ z, StripRep.HasUniformEnd r z σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨y, hc.2.2.2⟩, ⟨x, hc.2.2.1⟩]
  obtain ⟨R, hR⟩ := hu ε hε
  exact ⟨R, fun τ hτ s hs t t' ht ht' => (hR τ hτ s hs t t' ht ht').2.2.2.le⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hg hgm hr hc in
/-- The expression of the structure read in the frame is continuous where the frame is
invertible. -/
private theorem continuousWithinAt_conjugate {z : X}
    (hJ : ContinuousOn (fun a : P × (ℝ × (Fin d → ℂ)) => coefficients (J a.1) z a.2)
      (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
    {a : P × ℝ} (ha : a ∈ K ×ˢ Icc (0 : ℝ) 1) {w : Fin d → ℂ}
    (hw : w ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) {F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : IsUnit F) :
    ContinuousWithinAt
      (fun b : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
        Ring.inverse b.2.2 * coefficients (J b.1.1) z (b.1.2, b.2.1) * b.2.2)
      ((K ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) (a, w, F) := by
  obtain ⟨u, rfl⟩ := hF
  refine (((u.continuousAt_ringInverse.comp
    (f := fun b : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) => b.2.2)
    (x := (a, w, (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
    (by fun_prop)).continuousWithinAt).clm_comp ?_).clm_comp (by fun_prop)
  refine (hJ (a.1, a.2, w) ⟨ha.1, ha.2, hw⟩).comp_of_preimage_mem_nhdsWithin
    (f := fun b : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
      (b.1.1, b.1.2, b.2.1)) (x := (a, w, (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
    (by fun_prop : Continuous fun b : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
      (b.1.1, b.1.2, b.2.1)).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((show Continuous fun b : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
      b.2.1 by fun_prop).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_target z).mem_nhds hw))] with b hb hb'
  exact ⟨hb.1.1, hb.1.2, hb'⟩

variable (hJ : ∀ z : X, ContinuousOn
  (fun a : P × (ℝ × (Fin d → ℂ)) => coefficients (J a.1) z a.2)
    (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
include hJ

/-- The structures read in the frames are continuous in all variables. -/
theorem continuousOn_lead_family :
    ContinuousOn (fun a : P × (ℝ × ℝ) => lead (r (g a.1)) (J a.1) a.2) (K ×ˢ strip) := by
  rintro ⟨τ, p⟩ ⟨hτ, hp⟩
  set z := (r (g τ)).map p
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set G : P × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a => (g a.1, a.2)
  have hG : ContinuousWithinAt G (K ×ˢ strip) (τ, p) :=
    ((hg τ hτ).comp continuous_fst.continuousWithinAt fun _ ha => ha.1).prodMk
      continuous_snd.continuousWithinAt
  have hGm : MapsTo G (K ×ˢ strip) (Icc 0 1 ×ˢ strip) := fun a ha => ⟨hgm ha.1, ha.2⟩
  have hz : z ∈ e.source := mem_extChartAt_source z
  have hmap : ContinuousWithinAt (fun a => (r (G a).1).map (G a).2) (K ×ˢ strip) (τ, p) :=
    ContinuousWithinAt.comp (g := fun b : ℝ × (ℝ × ℝ) => (r b.1).map b.2)
      (continuousOn_map_family hc _ (hGm ⟨hτ, hp⟩)) hG hGm
  have hfr : ContinuousWithinAt (fun a => (r (G a).1).frameInChart z (G a).2)
      (K ×ˢ strip) (τ, p) :=
    ContinuousWithinAt.comp (g := fun b : ℝ × (ℝ × ℝ) => (r b.1).frameInChart z b.2)
      (continuousWithinAt_frameInChart_family hc (hGm ⟨hτ, hp⟩) hz) hG hGm
  have hin : ∀ a ∈ K ×ˢ strip, (a.1, a.2.1) ∈ K ×ˢ Icc (0 : ℝ) 1 := fun a ha => ⟨ha.1, ha.2.1⟩
  have hcomp : ContinuousWithinAt (fun a : P × (ℝ × ℝ) =>
      Ring.inverse ((r (G a).1).frameInChart z (G a).2) *
        coefficients (J a.1) z (a.2.1, e ((r (G a).1).map (G a).2)) *
        (r (G a).1).frameInChart z (G a).2) (K ×ˢ strip) (τ, p) :=
    (continuousWithinAt_conjugate (hJ z) (a := (τ, p.1)) ⟨hτ, hp.1⟩ (e.map_source hz)
      (frameInChart_inverse ((hr (g τ) (hgm hτ)).2.1 p hp) hz)).comp (x := (τ, p))
      (f := fun a : P × (ℝ × ℝ) => ((a.1, a.2.1), e ((r (G a).1).map (G a).2),
        (r (G a).1).frameInChart z (G a).2))
      (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousWithinAt).prodMk
        ((ContinuousAt.comp_continuousWithinAt (f := fun a => (r (G a).1).map (G a).2)
          (x := (τ, p)) (continuousAt_extChartAt z) hmap).prodMk hfr))
      fun a ha => ⟨hin a ha, mem_univ _⟩
  refine hcomp.congr_of_eventuallyEq ?_ (lead_eq_chart (hr (g τ) (hgm hτ)) hp hz)
  filter_upwards [self_mem_nhdsWithin,
    hmap.preimage_mem_nhdsWithin ((isOpen_extChartAt_source z).mem_nhds hz)] with a ha ha'
  exact lead_eq_chart (hr _ (hgm ha.1)) ha.2 ha'

/-- At each end the structures read in the frames are uniformly nearly constant in time. -/
theorem exists_uniform_end_lead (hK : IsCompact K) (σ : ℤˣ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ τ ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      ‖lead (r (g τ)) (J τ) (s, t) - lead (r (g τ)) (J τ) (s, t')‖ ≤ ε := by
  obtain ⟨z, hu, he⟩ : ∃ z, StripRep.HasUniformEnd r z σ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨y, hc.2.2.2, fun τ hτ => (hr τ hτ).2.2.2.2.2.2⟩,
      ⟨x, hc.2.2.1, fun τ hτ => (hr τ hτ).2.2.2.2.2.1⟩]
  obtain ⟨l, hl, hlu, hlR⟩ := exists_frame_end hc hu he
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set Φ : (P × ℝ) × ((Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) →
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun b => Ring.inverse b.2.2 * coefficients (J b.1.1) z (b.1.2, b.2.1) * b.2.2
  have hcen : ContinuousOn (fun a : P × ℝ => (e z, l (g a.1, a.2))) (K ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk
      (hl.comp ((hg.comp continuous_fst.continuousOn fun a ha => ha.1).prodMk
      continuous_snd.continuousOn) fun a ha => ⟨hgm ha.1, ha.2⟩)
  obtain ⟨δ, hδ, hΦ⟩ := exists_dist_lt_of_continuousWithinAt (hK.prod isCompact_Icc) hcen (f := Φ)
    (fun a ha => continuousWithinAt_conjugate (hJ z) ha (mem_extChartAt_target z)
      (hlu _ ⟨hgm ha.1, ha.2⟩)) (half_pos hε)
  obtain ⟨R, hR⟩ := hlR δ hδ
  have key : ∀ τ ∈ K, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      dist (lead (r (g τ)) (J τ) p) (Φ ((τ, p.1), e z, l (g τ, p.1))) < ε / 2 := by
    intro τ hτ p hp hpR
    obtain ⟨h₀, h₁, h₂⟩ := hR (g τ) (hgm hτ) p hp hpR
    rw [lead_eq_chart (hr _ (hgm hτ)) hp h₀]
    exact hΦ (τ, p.1) ⟨hτ, hp.1⟩ (e ((r (g τ)).map p), (r (g τ)).frameInChart z p)
      (max_le h₁ h₂)
  refine ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
  have k₁ := key τ hτ (s, t) ⟨hs, mem_univ _⟩ ht
  have k₂ := key τ hτ (s, t') ⟨hs, mem_univ _⟩ ht'
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans ((add_le_add k₁.le k₂.le).trans_eq (add_halves ε))

/-- **The structures read in the frames** vary continuously, uniformly on the strip. -/
theorem isSupContinuous_lead (hK : IsCompact K) :
    IsSupContinuous (fun τ => lead (r (g τ)) (J τ)) K :=
  isSupContinuous_of_uniform_ends (continuousOn_lead_family hg hgm hr hc hJ) fun σ _ hε =>
    exists_uniform_end_lead hg hgm hr hc hJ hK σ hε

/-- **Norm continuity.** -/
theorem continuousOn_linOperator_family (hK : IsCompact K) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hac : ∀ τ ∈ K, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J τ)) :
    ContinuousOn (fun τ =>
      (TR.linOperator (lead (r (g τ)) (J τ)) (r (g τ)).potential :
        TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume)) K := by
  have hb := fun τ hτ => hasUniformDerivBounds_coefficients (hr _ (hgm hτ)) (hac τ hτ)
  refine continuousOn_linOperator_of_isSupContinuous
    (fun τ hτ => ((hb τ hτ).1.1 ()).continuousOn) (fun τ hτ => ((hb τ hτ).2.1 ()).continuousOn)
    (fun τ hτ => ?_) (isSupContinuous_lead hg hgm hr hc hJ hK)
    (isSupContinuous_potential hg hgm hc)
  obtain ⟨C₁, hC₁⟩ := (hb τ hτ).1.2 0 le_top
  obtain ⟨C₂, hC₂⟩ := (hb τ hτ).2.2 0 le_top
  refine ⟨max C₁ C₂, fun q hq => ⟨?_, ?_⟩⟩
  · simpa using (hC₁ () q hq).trans (le_max_left _ _)
  · simpa using (hC₂ () q hq).trans (le_max_right _ _)

end Manifold

end FloerAnalysis.Orientation
