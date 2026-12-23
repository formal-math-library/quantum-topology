/-
A rectangle of a nearby height and its section moved in the band.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation

/-!
# Rectangles read through the band

The translation in the band maps the open strip onto itself, so a rectangle is determined by its
values at the moved points.  Hence a rectangle has at most one section at a given translation, a
section at a given translation reads at most one rectangle, and rectangles whose translations and
sections are near those of a given one are uniformly near it.

## Main results

* `FloerAnalysis.exists_bandPoint_eq`: the translation is onto the open strip.
* `FloerAnalysis.eq_of_isBandSection`: the section is unique.
* `FloerAnalysis.eq_of_isBandSection_rectangle`: the rectangle is unique.
* `FloerAnalysis.eventually_dist_stripForm_bandPoint_le`: dependence on the translation.
* `FloerAnalysis.eventually_forall_band_dist_le`: near translations and sections read near
  rectangles.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {h δ : ℝ}

/-- The weight of the band takes its values between zero and one. -/
theorem bandWeight_mem_Icc (h t : ℝ) : rectangleBandWeight h t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ha, ha'⟩ := profile_mem_Icc (2 * h) (3 * h) t
  obtain ⟨hb, hb'⟩ := profile_mem_Icc (h / 4) (h / 2) t
  exact ⟨mul_nonneg ha (sub_nonneg.2 hb'), mul_le_one₀ ha' (sub_nonneg.2 hb') (by linarith)⟩

/-- The translation is onto the open strip. -/
theorem exists_bandPoint_eq (hh : 0 < h) (δ : ℝ) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    ∃ q₀ ∈ openStrip, bandPoint h δ q₀ = q := by
  set f : ℝ → ℝ := fun t => t + δ * rectangleBandWeight h t
  have hf : Continuous f := continuous_id.add (continuous_const.mul contDiff_bandWeight.continuous)
  have hfix : ∀ t, t ≤ h / 4 ∨ 3 * h ≤ t → f t = t := fun t ht => by
    simp [f, bandWeight_eq_zero hh ht]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
    (show min q.2 0 ≤ max q.2 (4 * h) from (min_le_left _ _).trans (le_max_left _ _))
    hf.continuousOn (show q.2 ∈ Icc (f (min q.2 0)) (f (max q.2 (4 * h))) by
      rw [hfix _ (Or.inl ((min_le_right _ _).trans (by linarith))),
        hfix _ (Or.inr (le_trans (by linarith) (le_max_right _ _)))]
      exact ⟨min_le_left _ _, le_max_left _ _⟩)
  exact ⟨(q.1, t), ⟨hq.1, mem_univ _⟩, Prod.ext rfl ht⟩

/-- The translation keeps the open strip. -/
theorem bandPoint_mem_openStrip {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    bandPoint h δ q ∈ openStrip :=
  ⟨hq.1, mem_univ _⟩

/-- Two maps of the disc that are `ε`-close at the moved points are `ε`-close. -/
theorem dist_le_of_forall_bandPoint {X : Type*} [PseudoMetricSpace X] (hh : 0 < h) {ε : ℝ}
    (hε : 0 ≤ ε) {u w : C(closedBall (0 : ℂ) 1, X)}
    (hd : ∀ q ∈ openStrip,
      dist (stripForm w (bandPoint h δ q)) (stripForm u (bandPoint h δ q)) ≤ ε) :
    dist w u ≤ ε := by
  refine (ContinuousMap.dist_le hε).2 fun z => ?_
  have hcl : IsClosed {z : closedBall (0 : ℂ) 1 | dist (w z) (u z) ≤ ε} :=
    isClosed_le (w.continuous.dist u.continuous) continuous_const
  refine hcl.closure_subset_iff.2
    (show {a : closedBall (0 : ℂ) 1 | (a : ℂ) ∈ ball (0 : ℂ) 1} ⊆ _ from
      fun a (ha : (a : ℂ) ∈ ball (0 : ℂ) 1) => ?_) (closure_subtype.2 ?_)
  · rw [mem_ball_zero_iff] at ha
    set q : ℝ × ℝ := ((stripInv a).re, (stripInv a).im) with hqdef
    obtain ⟨q₀, hq₀, e⟩ := exists_bandPoint_eq hh δ (q := q)
      ⟨⟨re_stripInv_pos ha, re_stripInv_lt_one ha⟩, mem_univ _⟩
    have key : ∀ f : C(closedBall (0 : ℂ) 1, X), stripForm f q = f a := fun f => by
      rw [stripForm, hqdef, Complex.re_add_im, stripMap_stripInv ha, diskExtension, dif_pos a.2]
    simpa [e, key] using hd q₀ hq₀
  · have himage : Subtype.val '' {a : closedBall (0 : ℂ) 1 | (a : ℂ) ∈ ball (0 : ℂ) 1} =
        ball (0 : ℂ) 1 :=
      Subset.antisymm (image_subset_iff.2 fun _ ha => ha)
        fun c hc => ⟨⟨c, ball_subset_closedBall hc⟩, hc, rfl⟩
    rw [himage, closure_ball (0 : ℂ) one_ne_zero]
    exact z.2

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced ({0, h} : Finset ℝ)}
  {u w : C(closedBall (0 : ℂ) 1, X)}

/-- A section is read off from its rectangle at the moved points. -/
theorem IsRectangleChart.inverse_bandPoint
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : IsBandSection h Φ ρ δ ξ u) {q : ℝ × ℝ} (hq : q ∈ rectangleStrip h) :
    (q, stripForm u (bandPoint h δ q)) ∈ W ∧ Ψ (q, stripForm u (bandPoint h δ q)) = ξ q := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  rw [hξ.2 q hq]
  exact H.left_inv (q, ξ q)
    (H.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q hq).trans_lt hr)⟩)

/-- At a given translation a rectangle has at most one section in a chart family. -/
theorem eq_of_isBandSection (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {ξ η : Punctured.PuncturedSections d hC p}
    (hξ : IsBandSection h Φ ρ δ (Punctured.rep ξ) u)
    (hη : IsBandSection h Φ ρ δ (Punctured.rep η) u) : ξ = η := by
  refine sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae hp hp' ?_)
  filter_upwards [Punctured.ae_mem_puncturedStrip ({0, h} : Finset ℝ)] with q hq
  rw [← rectangleStrip_eq] at hq
  rw [map_sub, Pi.sub_apply, ← (H.inverse_bandPoint hξ hq).2, ← (H.inverse_bandPoint hη hq).2,
    sub_self, Pi.zero_apply]

omit [ChartedSpace (Fin d → ℂ) X] in
/-- At a given translation a section reads at most one rectangle. -/
theorem eq_of_isBandSection_rectangle (hh : 0 < h) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hu : IsBandSection h Φ ρ δ ξ u) (hw : IsBandSection h Φ ρ δ ξ w) : w = u :=
  dist_le_zero.1 (dist_le_of_forall_bandPoint hh le_rfl fun q hq => by
    have hq' := openStrip_subset_rectangleStrip h hq
    rw [hu.2 q hq', hw.2 q hq', dist_self])

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The values at the moved points depend on the translation uniformly continuously. -/
theorem eventually_dist_stripForm_bandPoint_le (hh : 0 < h) (u : C(closedBall (0 : ℂ) 1, X))
    (hδ : |δ| < bandRadius h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ' in 𝓝 δ, ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 →
      dist (stripForm u (bandPoint h δ q)) (stripForm u (bandPoint h δ' q)) ≤ ε := by
  set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-h) (5 * h)
  obtain ⟨κ, hκ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((StripDisc.continuousOn_stripForm u).mono (fun q (hq : q ∈ B) => ⟨hq.1, mem_univ _⟩)))
    ε hε
  filter_upwards [Ioo_mem_nhds (abs_lt.1 hδ).1 (abs_lt.1 hδ).2, ball_mem_nhds δ hκ]
    with δ' hδ' hδκ q hq
  by_cases hb : rectangleBandWeight h q.2 = 0
  · simp only [bandPoint, hb, mul_zero, add_zero, dist_self]; exact hε.le
  have hband : q.2 ∈ Icc (h / 4) (3 * h) := by
    by_contra hc
    rw [mem_Icc, not_and_or, not_le, not_le] at hc
    exact hb (bandWeight_eq_zero hh (hc.imp le_of_lt le_of_lt))
  obtain ⟨hw0, hw1⟩ := bandWeight_mem_Icc h q.2
  have hmem : ∀ a, |a| < bandRadius h → bandPoint h a q ∈ B := fun a ha => by
    have h3 : |a * rectangleBandWeight h q.2| ≤ h / 4 := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw1).trans (ha.le.trans (bandRadius_le h))
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨hq,
      show -h ≤ q.2 + a * rectangleBandWeight h q.2 by linarith [hband.1],
      show q.2 + a * rectangleBandWeight h q.2 ≤ 5 * h by linarith [hband.2]⟩
  refine (huc _ (hmem δ hδ) _ (hmem δ' (abs_lt.2 hδ')) ?_).le
  simp only [bandPoint, Prod.dist_eq, dist_self, Real.dist_eq,
    show q.2 + δ * rectangleBandWeight h q.2 - (q.2 + δ' * rectangleBandWeight h q.2) =
      (δ - δ') * rectangleBandWeight h q.2 by ring, abs_mul, abs_of_nonneg hw0]
  refine max_lt hκ ((mul_le_of_le_one_right (abs_nonneg _) hw1).trans_lt ?_)
  rwa [abs_sub_comm, ← Real.dist_eq]

/-- Rectangles whose translations and sections are near those of `u` are uniformly near `u`. -/
theorem eventually_forall_band_dist_le (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : |δ| < bandRadius h)
    {ξ : Punctured.PuncturedSections d hC p} (hξ : IsBandSection h Φ ρ δ (Punctured.rep ξ) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ζ in 𝓝 (δ, ξ), ∀ w, IsBandSection h Φ ρ ζ.1 (Punctured.rep ζ.2) w → dist w u ≤ ε := by
  have hh := H.height_pos
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  obtain ⟨m, hm, hclose⟩ := H.exists_dist_chart_le hr₁ρ (half_pos hε)
  obtain ⟨K, hK, hbound⟩ := Punctured.exists_norm_rep_le (d := d) (C := {0, h})
    (hC := hC) (p := p) hp hp'
  have ht : Tendsto (fun η : Punctured.PuncturedSections d hC p => K * ‖η - ξ‖)
      (𝓝 ξ) (𝓝 0) :=
    ((continuous_id.sub continuous_const).norm.const_mul K).tendsto' ξ 0 (by simp)
  filter_upwards [(ht.eventually (eventually_lt_nhds (lt_min hm (sub_pos.2 hr₁)))).prod_inr_nhds δ,
    continuous_fst.continuousAt (x := (δ, ξ)) (Ioo_mem_nhds (abs_lt.1 hδ).1 (abs_lt.1 hδ).2),
    (eventually_dist_stripForm_bandPoint_le hh u hδ (half_pos hε)).prod_inl_nhds ξ]
    with ζ hη hζ hmove w hw
  refine dist_le_of_forall_bandPoint hh hε.le (δ := ζ.1) fun q hq => ?_
  have hq' := openStrip_subset_rectangleStrip h hq
  have hd : ‖Punctured.rep ζ.2 q - Punctured.rep ξ q‖ < min m (r₁ - r) := by
    have h1 := hbound (ζ.2 - ξ) q
    rw [map_sub, Pi.sub_apply] at h1
    exact h1.trans_lt hη
  have h1 : dist (stripForm w (bandPoint h ζ.1 q)) (stripForm u (bandPoint h δ q)) ≤ ε / 2 := by
    rw [hw.2 q hq', hξ.2 q hq']
    refine hclose q hq' _ ?_ _ (mem_closedBall_zero_iff.2 ((hle q hq').trans hr₁.le)) ?_
    · rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_add_norm_sub' (Punctured.rep ζ.2 q) (Punctured.rep ξ q), hle q hq',
        min_le_right m (r₁ - r)]
    · rw [dist_eq_norm]
      exact hd.trans_le (min_le_left _ _)
  have h2 := hmove q ⟨hq.1.1.le, hq.1.2.le⟩
  linarith [dist_triangle (stripForm w (bandPoint h ζ.1 q)) (stripForm u (bandPoint h δ q))
    (stripForm u (bandPoint h ζ.1 q))]

end FloerAnalysis
