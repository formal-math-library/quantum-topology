/-
Families of fields on the strip that settle down at the ends uniformly in the parameter.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator

/-!
# Families that settle down uniformly at the ends

A family of fields on the strip that is continuous in all variables and settles down at both ends
uniformly in the parameter varies continuously, uniformly on the strip.  For a continuous family
of representatives the frames read in the chart at an end tend to their limits uniformly in the
parameter, so the limits are continuous in the parameter and in `s`.

## Main results

* `FloerAnalysis.Orientation.isSupContinuous_of_uniform_ends`: uniform continuity.
* `FloerAnalysis.Orientation.exists_frame_end`: the limits of the frames of a family.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

/-- A family that is continuous in all variables and settles down at both ends uniformly in the
parameter is continuous uniformly on the strip. -/
theorem isSupContinuous_of_uniform_ends {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {f : P → ℝ × ℝ → F} {K : Set P}
    (hf : ContinuousOn (fun a : P × (ℝ × ℝ) => f a.1 a.2) (K ×ˢ strip))
    (hend : ∀ σ : ℤˣ, ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f τ (s, t) - f τ (s, t')‖ ≤ ε) :
    IsSupContinuous f K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨R₁, hR₁⟩ := hend 1 (ε / 4) (by linarith)
  obtain ⟨R₂, hR₂⟩ := hend (-1) (ε / 4) (by linarith)
  set R := |R₁| + |R₂| with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R₁ ≤ R := (le_abs_self R₁).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hR2 : R₂ ≤ R := (le_abs_self R₂).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hc : ContinuousOn (Function.uncurry f) (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)) :=
    hf.mono (prod_mono Subset.rfl (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨v, hv, hv'⟩ := (isCompact_Icc.prod isCompact_Icc).mem_uniformity_of_prod hc hτ₀
    (Metric.dist_mem_uniformity (show (0 : ℝ) < ε / 4 by linarith))
  filter_upwards [hv, self_mem_nhdsWithin] with τ hτ hτK p hp
  obtain ⟨s, t⟩ := p
  have hs : s ∈ Icc (0 : ℝ) 1 := hp.1
  have hin : ∀ t' ∈ Icc (-R) R, ‖f τ (s, t') - f τ₀ (s, t')‖ ≤ ε / 4 := fun t' ht' =>
    (dist_eq_norm (f τ (s, t')) (f τ₀ (s, t'))) ▸ (le_of_lt (hv' τ hτ (s, t') ⟨hs, ht'⟩))
  by_cases ht : t ∈ Icc (-R) R
  · exact (hin t ht).trans (by linarith)
  obtain ⟨t', ht', h₁, h₂⟩ : ∃ t' ∈ Icc (-R) R, ‖f τ (s, t) - f τ (s, t')‖ ≤ ε / 4 ∧
      ‖f τ₀ (s, t) - f τ₀ (s, t')‖ ≤ ε / 4 := by
    rcases not_and_or.1 ht with h | h
    · have h1 : R₂ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t := by simp; linarith
      have h2 : R₂ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * -R := by simp; linarith
      exact ⟨-R, ⟨le_rfl, by linarith⟩, hR₂ τ hτK s hs t (-R) h1 h2,
        hR₂ τ₀ hτ₀ s hs t (-R) h1 h2⟩
    · have h1 : R₁ ≤ (((1 : ℤˣ) : ℤ) : ℝ) * t := by simp; linarith
      have h2 : R₁ ≤ (((1 : ℤˣ) : ℤ) : ℝ) * R := by simp; linarith
      exact ⟨R, ⟨by linarith, le_rfl⟩, hR₁ τ hτK s hs t R h1 h2,
        hR₁ τ₀ hτ₀ s hs t R h1 h2⟩
  have h₃ := hin t' ht'
  rw [← dist_eq_norm] at h₁ h₂ h₃ ⊢
  have e₁ := dist_triangle (f τ (s, t)) (f τ (s, t')) (f τ₀ (s, t))
  have e₂ := dist_triangle_right (f τ (s, t')) (f τ₀ (s, t)) (f τ₀ (s, t'))
  linarith

/-- On a compact set a function of two variables is continuous at a continuous graph uniformly. -/
theorem exists_dist_lt_of_continuousWithinAt {α β F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β] [PseudoMetricSpace F] {Q : Set α} (hQ : IsCompact Q) {c : α → β}
    (hc : ContinuousOn c Q) {f : α × β → F}
    (hf : ∀ a ∈ Q, ContinuousWithinAt f (Q ×ˢ univ) (a, c a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ Q, ∀ b, ‖b - c a‖ ≤ δ → dist (f (a, b)) (f (a, c a)) < ε := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have hcc : Continuous fun a : Q => c a := hc.domRestrict
  have hmap : Continuous fun z : Q × β => ((z.1 : α), c z.1 + z.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hcc.comp continuous_fst).add continuous_snd)
  have key : ∀ a ∈ (univ : Set Q), ∀ᶠ z : β × Q in 𝓝 ((0 : β), a),
      dist (f ((z.2 : α), c z.2 + z.1)) (f ((z.2 : α), c z.2)) < ε := by
    intro a _
    have h1 : ∀ (g : β × Q → Q × β), Continuous g → g (0, a) = (a, 0) →
        Tendsto (fun z => f ((g z).1, c (g z).1 + (g z).2)) (𝓝 (0, a))
          (𝓝 (f (a, c a))) := by
      intro g hg hga
      refine (hf a a.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := ((hmap.comp hg).tendsto (0, a))
        simpa [Function.comp_def, hga] using this
      · exact Eventually.of_forall fun z => ⟨(g z).1.2, mem_univ _⟩
    have ha := h1 (fun z => (z.2, z.1)) (by fun_prop) rfl
    have hb := h1 (fun z => (z.2, 0)) (by fun_prop) rfl
    simp only [add_zero] at hb
    have := ha.dist hb
    rw [dist_self] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (e : β) (a : Q) => dist (f ((a : α), c a + e)) (f ((a : α), c a)) < ε) key)
  refine ⟨δ / 2, half_pos hδ, fun a ha b hb => ?_⟩
  have := hball (y := b - c a) (by rw [dist_zero_right]; linarith) ⟨a, ha⟩ (mem_univ _)
  simpa using this

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : ℝ → StripRep d X} {x y : X}

/-- The maps of a continuous family are continuous in all variables. -/
theorem continuousOn_map_family (hc : StripRep.IsContinuousFamily r x y) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (r a.1).map a.2) (Icc 0 1 ×ˢ strip) :=
  ((FiberBundle.continuous_proj (Fin d → ℂ)
    (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_continuousOn hc.1).comp
      (f := fun a : ℝ × (ℝ × ℝ) => (a.1, a.2, (0 : Fin d → ℂ))) (by fun_prop)
      fun _ ha => ⟨ha.1, ha.2, mem_univ _⟩

/-- The frames of a continuous family, read in a chart, are continuous in all variables. -/
theorem continuousWithinAt_frameInChart_family (hc : StripRep.IsContinuousFamily r x y)
    {z : X} {a : ℝ × (ℝ × ℝ)} (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ strip)
    (hz : (r a.1).map a.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContinuousWithinAt (fun b : ℝ × (ℝ × ℝ) => (r b.1).frameInChart z b.2)
      (Icc 0 1 ×ˢ strip) a := by
  set S := (Icc (0 : ℝ) 1 ×ˢ strip) ∩
    (fun b : ℝ × (ℝ × ℝ) => (r b.1).map b.2) ⁻¹' (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source with hS
  have hon : ContinuousOn (fun b : ℝ × (ℝ × ℝ) => (r b.1).frameInChart z b.2) S := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h1 : ContinuousOn (fun b : ℝ × (ℝ × ℝ) =>
        (⟨(r b.1).map b.2, (r b.1).frame b.2 v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S :=
      hc.1.comp (f := fun b : ℝ × (ℝ × ℝ) => (b.1, b.2, v)) (by fun_prop)
        fun _ hb => ⟨hb.1.1, hb.1.2, mem_univ _⟩
    have h2 := continuous_snd.comp_continuousOn
      (((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousOn).comp h1
        fun b hb => by
          rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
          simpa [extChartAt_source] using hb.2)
    exact h2.congr fun b hb => (trivializationAt_snd_eq hb.2 _).symm
  refine (hon a ⟨ha, hz⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ?_)
  exact (continuousOn_map_family hc a ha).preimage_mem_nhdsWithin
    ((isOpen_extChartAt_source z).mem_nhds hz)

/-- **Limits of the frames of a family.**  At an end the maps tend to the end point and the frames,
read in the chart there, to a continuous field of invertible maps, uniformly in the parameter. -/
theorem exists_frame_end (hc : StripRep.IsContinuousFamily r x y) {z : X} {σ : ℤˣ}
    (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) :
    ∃ l : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn l (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsUnit (l a)) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        (r τ).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map p) - extChartAt 𝓘(ℝ, Fin d → ℂ) z z‖ ≤ ε ∧
        ‖(r τ).frameInChart z p - l (τ, p.1)‖ ≤ ε := by
  choose! l l' hinv _ _ hmap hfr _ using he
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hdef
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have huni : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      (r τ).map p ∈ e.source ∧ ‖e ((r τ).map p) - e z‖ ≤ ε ∧
        ‖(r τ).frameInChart z p - l τ p.1‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨R, fun τ hτ p hp hpR => ?_⟩
    obtain ⟨R₁, hR₁⟩ := exists_norm_sub_le_of_convergesAtEnd (hmap τ hτ) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := exists_norm_sub_le_of_convergesAtEnd (hfr τ hτ) (half_pos hε)
    set T := max R (max R₁ R₂)
    set t' := ((σ : ℤ) : ℝ) * T
    have hT : ((σ : ℤ) : ℝ) * t' = T := by rw [← mul_assoc, hσ, one_mul]
    obtain ⟨h₀, h₁, h₂, -⟩ := hR τ hτ p.1 hp.1 p.2 t' hpR (hT ▸ le_max_left _ _)
    have hp' : (p.1, t') ∈ strip := ⟨hp.1, mem_univ _⟩
    have h₃ := hR₁ (p.1, t') hp' (hT ▸ (le_max_left _ _).trans (le_max_right _ _))
    have h₄ := hR₂ (p.1, t') hp' (hT ▸ (le_max_right _ _).trans (le_max_right _ _))
    exact ⟨h₀, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add h₁.le h₃).trans_eq (add_halves ε)),
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add h₂.le h₄).trans_eq (add_halves ε))⟩
  refine ⟨fun a => l a.1 a.2, ?_, fun a ha => ?_, huni⟩
  · set F : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun T a =>
      (r a.1).frameInChart z (a.2, ((σ : ℤ) : ℝ) * T)
    have hT : ∀ {R T : ℝ}, R ≤ T → R ≤ ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T) := fun h => by
      rwa [← mul_assoc, hσ, one_mul]
    have hlim : TendstoUniformlyOn F (fun a => l a.1 a.2) atTop (Icc 0 1 ×ˢ Icc 0 1) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      obtain ⟨R, hR⟩ := huni (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop R] with T hTR a ha
      rw [dist_comm, dist_eq_norm]
      exact ((hR a.1 ha.1 _ ⟨ha.2, mem_univ _⟩ (hT hTR)).2.2).trans_lt (by linarith)
    obtain ⟨R, hR⟩ := huni 1 one_pos
    refine hlim.continuousOn (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop R] with T hTR
    intro a ha
    exact (continuousWithinAt_frameInChart_family hc (a := (a.1, a.2, ((σ : ℤ) : ℝ) * T))
      ⟨ha.1, ha.2, mem_univ _⟩ (hR a.1 ha.1 _ ⟨ha.2, mem_univ _⟩ (hT hTR)).1).comp
        (f := fun b : ℝ × ℝ => (b.1, b.2, ((σ : ℤ) : ℝ) * T))
        (by fun_prop : Continuous fun b : ℝ × ℝ =>
          (b.1, b.2, ((σ : ℤ) : ℝ) * T)).continuousWithinAt
        fun b hb => ⟨hb.1, hb.2, mem_univ _⟩
  · exact ⟨⟨l a.1 a.2, l' a.1 a.2, (hinv a.1 ha.1 a.2 ha.2).1, (hinv a.1 ha.1 a.2 ha.2).2⟩, rfl⟩

end FloerAnalysis.Orientation
