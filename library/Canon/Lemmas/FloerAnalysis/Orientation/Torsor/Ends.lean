/-
The conditions at the ends of representatives, from limits.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill

/-!
# Ends from limits

The end of a representative is given by the limits of its map, frame and potential, and a family
whose members are uniformly near such limits settles uniformly.

## Main results

* `FloerAnalysis.Orientation.hasEnd_of_endLimits`: an end from three limits.
* `FloerAnalysis.Orientation.hasEnd_of_eq_late`: equal late values give the same end.
* `FloerAnalysis.Orientation.isContinuousFamily_const`: the constant family.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **An end from limits.** -/
theorem hasEnd_of_endLimits {r : StripRep d X} {z : X} {σ : ℤˣ} {R : ℝ}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hR : ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    (hm : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hf : EndLimit (r.frameInChart z) l σ)
    (hp : EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ) :
    r.HasEnd z σ :=
  ⟨l, fun s => Ring.inverse (l s), fun s hs => ⟨Ring.mul_inverse_cancel _ (hl s hs),
      Ring.inverse_mul_cancel _ (hl s hs)⟩,
    hf.contDiffOn_limit, ⟨R, hR⟩, hm.convergesAtEnd, hf.convergesAtEnd, hp.convergesAtEnd⟩

/-- A representative with the late values of one over a class has its end. -/
theorem hasEnd_of_eq_late {r r' : StripRep d X} (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) {R : ℝ}
    (h : ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r'.map p = r.map p ∧ r'.frame p = r.frame p ∧ r'.potential p = r.potential p) :
    r'.HasEnd z σ := by
  obtain ⟨R₀, l, hR, hl, hm, hf, hp⟩ := exists_rep_end hr he
  refine hasEnd_of_endLimits (R := max R R₀) (fun p hp hpR => ?_) hl
    (hm.congr (T₀ := R) fun p hp hpR => by rw [(h p hp hpR).1])
    (hf.congr (T₀ := R) fun p hp hpR => ?_)
    (hp.congr (T₀ := R) fun p hp hpR => (h p hp hpR).2.2)
  · rw [(h p hp ((le_max_left _ _).trans hpR)).1]
    exact hR p hp ((le_max_right _ _).trans hpR)
  · rw [frameInChart_eq, frameInChart_eq, (h p hp hpR).1, (h p hp hpR).2.1]

/-- The late values of a representative are near the point of the end. -/
theorem exists_mem_of_hasEnd {r : StripRep d X} (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) {U : Set X} (hU : U ∈ 𝓝 z) :
    ∃ R : ℝ, ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ U := by
  obtain ⟨R₀, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hc
  have hO : c '' (U ∩ c.source) ∈ 𝓝 (c z) := by
    have h := (chartAt (Fin d → ℂ) z).image_mem_nhds (mem_chart_source _ z)
      (inter_mem hU ((chartAt (Fin d → ℂ) z).open_source.mem_nhds (mem_chart_source _ z)))
    rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨T, hT⟩ := hm.exists_norm_sub_le (half_pos hρ)
  refine ⟨max T R₀, fun p hps hpR => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hρO (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (hT p hps ((le_max_left _ _).trans hpR)) (half_lt_self hρ))
  exact c.injOn hw.2 (hR p hps ((le_max_right _ _).trans hpR)) hwe ▸ hw.1

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A family that is late uniformly near limits that depend on `s` alone settles uniformly. -/
theorem hasUniformEnd_of_near {r : ℝ → StripRep d X} {z : X} {σ : ℤˣ} {a : Fin d → ℂ}
    {l m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → (r τ).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
        ‖extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r τ).map p) - a‖ ≤ ε ∧
        ‖(r τ).frameInChart z p - l p.1‖ ≤ ε ∧ ‖(r τ).potential p - m p.1‖ ≤ ε) :
    StripRep.HasUniformEnd r z σ := by
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε / 3) (by positivity)
  refine ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR τ hτ (s, t) ⟨hs, mem_univ _⟩ ht
  obtain ⟨-, h2', h3', h4'⟩ := hR τ hτ (s, t') ⟨hs, mem_univ _⟩ ht'
  exact ⟨h1, (norm_sub_le_norm_sub_add_norm_sub _ a _).trans_lt (by
      rw [norm_sub_rev a]; linarith),
    (norm_sub_le_norm_sub_add_norm_sub _ (l s) _).trans_lt (by
      rw [norm_sub_rev (l s)]; linarith),
    (norm_sub_le_norm_sub_add_norm_sub _ (m s) _).trans_lt (by
      rw [norm_sub_rev (m s)]; linarith)⟩

/-- A family with the late values of one representative settles uniformly. -/
theorem hasUniformEnd_of_eq_late {r₀ : StripRep d X} (hr : r₀.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r₀.HasEnd z σ) {r : ℝ → StripRep d X} {R₁ : ℝ}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, R₁ ≤ ((σ : ℤ) : ℝ) * p.2 →
      (r τ).map p = r₀.map p ∧ (r τ).frame p = r₀.frame p ∧ (r τ).potential p = r₀.potential p) :
    StripRep.HasUniformEnd r z σ := by
  obtain ⟨R₀, l, hR, -, hm, hf, hp⟩ := exists_rep_end hr he
  refine hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z) (l := l)
    (m := fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) fun ε hε => ?_
  obtain ⟨T, hT⟩ := hm.exists_norm_sub_le hε
  obtain ⟨T', hT'⟩ := hf.exists_norm_sub_le hε
  obtain ⟨T'', hT''⟩ := hp.exists_norm_sub_le hε
  refine ⟨max (max R₁ R₀) (max T (max T' T'')), fun τ hτ p hps hpR => ?_⟩
  simp only [max_le_iff] at hpR
  obtain ⟨e1, e2, e3⟩ := h τ hτ p hps hpR.1.1
  rw [frameInChart_eq, e1, e2, e3, ← frameInChart_eq]
  exact ⟨hR p hps hpR.1.2, hT p hps hpR.2.1, hT' p hps hpR.2.2.1, hT'' p hps hpR.2.2.2⟩

/-- **The constant family** of a representative over a class is continuous. -/
theorem isContinuousFamily_const {r : StripRep d X} (hr : r.IsOver φ) :
    StripRep.IsContinuousFamily (fun _ => r) x y :=
  ⟨hr.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
    hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
    hasUniformEnd_of_eq_late hr hr.2.2.2.2.2.1 (R₁ := 0) fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    hasUniformEnd_of_eq_late hr hr.2.2.2.2.2.2 (R₁ := 0) fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩

end FloerAnalysis.Orientation
