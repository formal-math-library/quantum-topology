/-
Families of fields on the triangle that settle uniformly at the three ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndWeight
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.UniformEnds

/-!
# Families that settle uniformly at the ends of the triangle

The values late at an end of a family of fields are functions of the time of that end, the
parameter and the place across.  If the family settles uniformly and each member has a limit, they
tend to it uniformly, so they may be composed with functions continuous at the limit.  A family
that is continuous in all variables and settles at the three ends is continuous uniformly on the
triangle.

## Main results

* `FarFloer.Signs.tendstoUniformlyOn_of_settling`: uniform limits.
* `FarFloer.Signs.exists_settling_of_tendstoUniformlyOn`: uniform settling.
* `FarFloer.Signs.tendstoUniformlyOn_comp_graph`: composition at the limit.
* `FarFloer.Signs.exists_settling_comp`: composition with a continuous map.
* `FarFloer.Signs.eventually_forall_triangle_norm_sub_le`: uniform continuity on the triangle.
* `FarFloer.Signs.continuousOn_frameInChart_comp`: the frames of a family in a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {Z F : Type*} [NormedAddCommGroup F] {f : Z → ℝ × ℝ → F} {S : Set Z} {σ : ℤˣ}

/-- A family settling uniformly at an end whose members have limits there tends to them
uniformly. -/
theorem tendstoUniformlyOn_of_settling
    (hc : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    {l : Z × ℝ → F} (hl : ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun T => f z (s, ((σ : ℤ) : ℝ) * T)) atTop (𝓝 (l (z, s)))) :
    TendstoUniformlyOn (fun T (a : Z × ℝ) => f a.1 (a.2, ((σ : ℤ) : ℝ) * T)) l atTop
      (S ×ˢ Icc 0 1) := by
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (fun u hu => ?_)
    fun a ha => hl a.1 ha.1 a.2 ha.2
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨R, hR⟩ := hc ε hε
  filter_upwards [(eventually_ge_atTop R).prod_mk (eventually_ge_atTop R)] with T hT a ha
  have hσ : ∀ T' : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * T') = T' := fun T' => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  exact hεu ((dist_eq_norm _ _).trans_lt
    (hR a.1 ha.1 a.2 ha.2 _ _ (by rw [hσ]; exact hT.1) (by rw [hσ]; exact hT.2)))

/-- A family that tends to limits uniformly settles uniformly. -/
theorem exists_settling_of_tendstoUniformlyOn {l : Z × ℝ → F}
    (h : TendstoUniformlyOn (fun T (a : Z × ℝ) => f a.1 (a.2, ((σ : ℤ) : ℝ) * T)) l atTop
      (S ×ˢ Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε))
  refine ⟨R, fun z hz s hs t t' ht ht' => ?_⟩
  have hσ : ∀ t : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * t) = t := fun t => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h₁ := hR _ ht (z, s) ⟨hz, hs⟩
  have h₂ := hR _ ht' (z, s) ⟨hz, hs⟩
  simp only [hσ] at h₁ h₂
  rw [← dist_eq_norm]
  calc dist (f z (s, t)) (f z (s, t')) ≤ _ := dist_triangle_left _ _ (l (z, s))
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := add_halves ε

/-- A field that is late near a function of the place across tends to it along every line
across. -/
theorem tendsto_of_norm_sub_le {g : ℝ × ℝ → F} {l : ℝ → F}
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 → ‖g q - l q.1‖ ≤ ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T => g (s, ((σ : ℤ) : ℝ) * T)) atTop (𝓝 (l s)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
  refine ⟨R, fun T hT => ?_⟩
  rw [dist_eq_norm]
  refine (hR (s, ((σ : ℤ) : ℝ) * T) ⟨hs, mem_univ _⟩ ?_).trans_lt (half_lt_self hε)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using hT

/-- Uniform limits may be composed with a function that is continuous at the limit. -/
theorem tendstoUniformlyOn_comp_graph {ι α β G : Type*} [TopologicalSpace α]
    [NormedAddCommGroup β] [PseudoMetricSpace G] {p : Filter ι} {u : ι → α → β} {l : α → β}
    {Q : Set α} (hQ : IsCompact Q) (hl : ContinuousOn l Q) (h : TendstoUniformlyOn u l p Q)
    {Φ : α × β → G} (hΦ : ∀ a ∈ Q, ContinuousWithinAt Φ (Q ×ˢ univ) (a, l a)) :
    TendstoUniformlyOn (fun i a => Φ (a, u i a)) (fun a => Φ (a, l a)) p Q := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := exists_dist_lt_of_continuousWithinAt hQ hl hΦ hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with i hi a ha
  rw [dist_comm]
  exact hd a ha _ (by rw [← dist_eq_norm, dist_comm]; exact (hi a ha).le)

/-- Fields that settle uniformly at an end and are continuous across are bounded there. -/
theorem exists_bound_of_settling [TopologicalSpace Z] (hS : IsCompact S)
    (hf : ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t →
      ContinuousOn (fun a : Z × ℝ => f a.1 (a.2, t)) (S ×ˢ Icc 0 1))
    (hs : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε) :
    ∃ M R : ℝ, ∀ z ∈ S, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 → ‖f z q‖ ≤ M := by
  obtain ⟨R, hR⟩ := hs 1 one_pos
  set T := ((σ : ℤ) : ℝ) * max R 1
  have hT : ((σ : ℤ) : ℝ) * T = max R 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [T]
  obtain ⟨M, hM⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf T (hT ▸ le_max_right _ _))
  refine ⟨1 + M, max R 1, fun z hz q hq hqT => ?_⟩
  have h₁ := hR z hz q.1 hq.1 q.2 T ((le_max_left _ _).trans hqT) (hT ▸ le_max_left _ _)
  have h₂ := hM (z, q.1) ⟨hz, hq.1⟩
  linarith [norm_le_norm_add_norm_sub' (f z q) (f z (q.1, T))]

/-- Two families that settle uniformly at an end settle there as a pair. -/
theorem exists_settling_prodMk {G : Type*} [NormedAddCommGroup G] {g : Z → ℝ × ℝ → G}
    (hs : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    (hg : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖g z (s, t) - g z (s, t')‖ < ε) :
    ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖(f z (s, t), g z (s, t)) - (f z (s, t'), g z (s, t'))‖ < ε := fun ε hε => by
  obtain ⟨R, hR⟩ := hs ε hε
  obtain ⟨R', hR'⟩ := hg ε hε
  exact ⟨max R R', fun z hz s hs t t' ht ht' => max_lt
    (hR z hz s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht'))
    (hR' z hz s hs t t' ((le_max_right _ _).trans ht) ((le_max_right _ _).trans ht'))⟩

/-- A family that settles uniformly at an end and is continuous across settles there after a
continuous map. -/
theorem exists_settling_comp [TopologicalSpace Z] [ProperSpace F] {G : Type*}
    [NormedAddCommGroup G] (hS : IsCompact S)
    (hf : ∀ t : ℝ, 1 ≤ ((σ : ℤ) : ℝ) * t →
      ContinuousOn (fun a : Z × ℝ => f a.1 (a.2, t)) (S ×ˢ Icc 0 1))
    (hs : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    {Φ : F → G} (hΦ : Continuous Φ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
        ‖Φ (f z (s, t)) - Φ (f z (s, t'))‖ < ε := fun ε hε => by
  obtain ⟨M, R₁, hM⟩ := exists_bound_of_settling hS hf hs
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : F) M).uniformContinuousOn_of_continuous hΦ.continuousOn) ε hε
  obtain ⟨R, hR⟩ := hs δ hδ
  refine ⟨max R R₁, fun z hz s hs t t' ht ht' => ?_⟩
  rw [← dist_eq_norm]
  exact hΦδ _ (mem_closedBall_zero_iff.2 (hM z hz _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht)))
    _ (mem_closedBall_zero_iff.2 (hM z hz _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht')))
    ((dist_eq_norm _ _).trans_lt
      (hR z hz s hs t t' ((le_max_left _ _).trans ht) ((le_max_left _ _).trans ht')))

/-- **Uniform continuity on the triangle.**  A family that is continuous in all variables and
settles uniformly at the three ends is continuous uniformly on the triangle. -/
theorem eventually_forall_triangle_norm_sub_le [TopologicalSpace Z]
    (hf : ContinuousOn (fun a : Z × (ℝ × ℝ) => f a.1 a.2) (S ×ˢ triangleStrip))
    (hs : ∀ σ : ℤˣ, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' → ‖f z (s, t) - f z (s, t')‖ < ε)
    (hc : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ,
      R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t → R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t' →
        ‖f z (cornerPoint (s, t)) - f z (cornerPoint (s, t'))‖ < ε)
    {z₀ : Z} (hz₀ : z₀ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[S] z₀, ∀ p ∈ triangleStrip, ‖f z p - f z₀ p‖ ≤ ε := by
  obtain ⟨R₁, hR₁⟩ := hs 1 (ε / 4) (by linarith)
  obtain ⟨R₂, hR₂⟩ := hs (-1) (ε / 4) (by linarith)
  obtain ⟨R₃, hR₃⟩ := hc (ε / 4) (by linarith)
  set R := max 1 (max R₁ (max R₂ R₃)) with hR
  have hR0 : 1 ≤ R := le_max_left _ _
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR2 : R₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR3 : R₃ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨C, hC, hCs, hcases⟩ := triangle_cases R
  set E : Set (ℝ × ℝ) := C ∪ ((Icc (0 : ℝ) 1 ×ˢ ({R, -R} : Set ℝ)) ∪
    cornerPoint '' (Icc (0 : ℝ) 1 ×ˢ ({-R} : Set ℝ)))
  have hEc : IsCompact E := hC.union ((isCompact_Icc.prod (toFinite _).isCompact).union
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      (contDiffOn_cornerPoint.continuousOn.mono fun a ha => by
        show a.2 < 0
        rw [mem_singleton_iff.1 ha.2]
        linarith)))
  have hEs : E ⊆ triangleStrip := by
    refine union_subset hCs (union_subset (fun a ha => ⟨⟨ha.1, mem_univ _⟩, fun h => ?_⟩) ?_)
    · have h0 : a.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      rcases ha.2 with h' | h' <;> simp only [mem_singleton_iff, h0] at h' <;> linarith
    · rintro _ ⟨a, ha, rfl⟩
      exact (cornerPoint_mem (show a ∈ strip from ⟨ha.1, mem_univ _⟩)
        (show a.2 < 0 by rw [mem_singleton_iff.1 ha.2]; linarith)).1
  have hcc : ContinuousOn (Function.uncurry f) (S ×ˢ E) :=
    hf.mono (prod_mono Subset.rfl hEs)
  obtain ⟨v, hv, hv'⟩ := hEc.mem_uniformity_of_prod hcc hz₀
    (Metric.dist_mem_uniformity (show (0 : ℝ) < ε / 4 by linarith))
  filter_upwards [hv, self_mem_nhdsWithin] with z hz hzS p hp
  have hin : ∀ a ∈ E, dist (f z a) (f z₀ a) ≤ ε / 4 := fun a ha => le_of_lt (hv' z hz a ha)
  have key : ∀ a ∈ E, ‖f z p - f z a‖ < ε / 4 → ‖f z₀ p - f z₀ a‖ < ε / 4 →
      ‖f z p - f z₀ p‖ ≤ ε := fun a ha h₁ h₂ => by
    rw [← dist_eq_norm] at h₁ h₂ ⊢
    linarith [dist_triangle (f z p) (f z a) (f z₀ p), hin a ha,
      dist_triangle_right (f z a) (f z₀ p) (f z₀ a)]
  rcases hcases p hp with h | h | ⟨q, hq, -, hqR, rfl⟩
  · rw [← dist_eq_norm]
    linarith [hin p (Or.inl h)]
  · obtain ⟨s, t⟩ := p
    rcases le_abs.1 h with h | h
    · have h1 : R₁ ≤ (((1 : ℤˣ) : ℤ) : ℝ) * t := by simp; linarith
      have h2 : R₁ ≤ (((1 : ℤˣ) : ℤ) : ℝ) * R := by simp; linarith
      exact key (s, R) (Or.inr (Or.inl ⟨hp.1.1, Or.inl rfl⟩))
        (hR₁ z hzS s hp.1.1 t R h1 h2) (hR₁ z₀ hz₀ s hp.1.1 t R h1 h2)
    · have h1 : R₂ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t := by simp; linarith
      have h2 : R₂ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * -R := by simp; linarith
      exact key (s, -R) (Or.inr (Or.inl ⟨hp.1.1, Or.inr rfl⟩))
        (hR₂ z hzS s hp.1.1 t (-R) h1 h2) (hR₂ z₀ hz₀ s hp.1.1 t (-R) h1 h2)
  · obtain ⟨s, t⟩ := q
    have h1 : R₃ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t := by simp; linarith
    have h2 : R₃ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * -R := by simp; linarith
    exact key (cornerPoint (s, -R)) (Or.inr (Or.inr (mem_image_of_mem _ ⟨hq.1, rfl⟩)))
      (hR₃ z hzS s hq.1 t (-R) h1 h2) (hR₃ z₀ hz₀ s hq.1 t (-R) h1 h2)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The frames of a family, continuous as maps into the tangent bundle, are continuous in a
chart. -/
theorem continuousOn_frameInChart_comp [TopologicalSpace Z] {r : Z → StripRep d X}
    {q : Z → ℝ × ℝ} {z : X}
    (h : ∀ w, ContinuousOn (fun a => (⟨(r a).map (q a), (r a).frame (q a) w⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S)
    (hz : ∀ a ∈ S, (r a).map (q a) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContinuousOn (fun a => (r a).frameInChart z (q a)) S := by
  refine continuousOn_clm_apply.2 fun w => ?_
  refine (continuous_snd.comp_continuousOn
    (((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousOn).comp (h w)
      fun a ha => ?_)).congr fun a ha => (trivializationAt_snd_eq (hz a ha) _).symm
  rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
  simpa [extChartAt_source] using hz a ha

end FarFloer.Signs
