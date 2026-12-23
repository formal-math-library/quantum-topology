/-
A triangle and its section in a chart family.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# A triangle and its section

In a chart family a triangle has at most one section and a section reads at most one Whitney
triangle with given vertices, and triangles whose sections converge in the Sobolev norm converge
uniformly.

## Main results

* `FloerAnalysis.eq_of_isTriangleSection`: the section is unique.
* `FloerAnalysis.mem_puncturedDomain_of_isTriangleSection`: sections lie in the domain.
* `FloerAnalysis.IsWhitneyTriangle.dist_le_of_stripForm`: two triangles close on the strip.
* `FloerAnalysis.eq_of_isTriangleSection_triangle`: the triangle is unique.
* `FloerAnalysis.eventually_forall_triangle_dist_le`: near sections read near triangles.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- The punctured strip covers the disc without its three vertices. -/
theorem exists_mem_triangleStrip {z : ℂ} (hz : z ∈ puncturedTriangle) :
    ∃ q ∈ triangleStrip, stripMap (q.1 + q.2 * Complex.I) = z := by
  simp only [puncturedTriangle, Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff,
    mem_singleton_iff, not_or] at hz
  obtain ⟨hb, hn, hm, hp⟩ := hz
  refine ⟨((stripInv z).re, (stripInv z).im), ⟨⟨re_stripInv_mem hb hn hp, mem_univ _⟩, fun h => ?_⟩,
    by rw [Complex.re_add_im, stripMap_stripInv_of_ne hb hn hp]⟩
  have h0 : stripInv z = 0 := by
    simp only [mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    exact Complex.ext h.1 h.2
  rw [← stripMap_stripInv_of_ne hb hn hp, h0, stripMap_zero_eq] at hm
  exact hm rfl

variable {d : ℕ} {X : Type*} [MetricSpace X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- Whitney triangles with the same vertices that are `ε`-close on the punctured strip are
`ε`-close. -/
theorem IsWhitneyTriangle.dist_le_of_stripForm {u w : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (hw : IsWhitneyTriangle Tα Tβ Tγ x y v w) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ q ∈ triangleStrip, dist (stripForm w q) (stripForm u q) ≤ ε) :
    dist w u ≤ ε := by
  refine (ContinuousMap.dist_le hε).2 fun z => ?_
  by_cases hz : (z : ℂ) ∈ puncturedTriangle
  · obtain ⟨q, hq, hqz⟩ := exists_mem_triangleStrip hz
    have key : ∀ f : C(closedBall (0 : ℂ) 1, X), stripForm f q = f z := fun f => by
      rw [stripForm, hqz, diskExtension, dif_pos z.2]
    simpa [key] using h q hq
  · simp only [puncturedTriangle, Set.mem_sdiff, z.2, true_and, not_not, mem_insert_iff,
      mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · rw [hw.1 z hz, hu.1 z hz, dist_self]; exact hε
    · rw [hw.2.1 z hz, hu.2.1 z hz, dist_self]; exact hε
    · rw [hw.2.2.1 z hz, hu.2.2.1 z hz, dist_self]; exact hε

variable [ChartedSpace (Fin d → ℂ) X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u w : C(closedBall (0 : ℂ) 1, X)}

/-- A triangle has at most one section in a chart family. -/
theorem eq_of_isTriangleSection (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {ξ η : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hη : IsTriangleSection Φ ρ (Punctured.rep η) u) : ξ = η := by
  refine sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae hp hp' ?_)
  filter_upwards [Punctured.ae_mem_puncturedStrip ({0} : Finset ℝ)] with q hq
  rw [puncturedStrip_zero] at hq
  rw [map_sub, Pi.sub_apply, ← (h.inverse_stripForm hξ hq).2, ← (h.inverse_stripForm hη hq).2,
    sub_self, Pi.zero_apply]

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The sections of triangles lie in the domain of the equation. -/
theorem mem_puncturedDomain_of_isTriangleSection [TopologicalSpace X] {P : Type*} {U : Set P}
    (hρ : 0 < ρ) {c : P} (hc : c ∈ U) {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    {u : C(closedBall (0 : ℂ) 1, X)} (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    (c, ξ) ∈ Punctured.puncturedDomain U ρ := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  refine ⟨hc, max r 0, max_lt hr hρ, fun q => ?_⟩
  by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
  · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
  · rw [Punctured.rep_of_notMem ξ hq, norm_zero]
    exact le_max_right _ _

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A section reads at most one Whitney triangle with given vertices. -/
theorem eq_of_isTriangleSection_triangle {ξ : ℝ × ℝ → Fin d → ℂ}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) (hw : IsWhitneyTriangle Tα Tβ Tγ x y v w)
    (hξu : IsTriangleSection Φ ρ ξ u) (hξw : IsTriangleSection Φ ρ ξ w) : w = u :=
  dist_le_zero.1 (hu.dist_le_of_stripForm hw le_rfl fun q hq => by
    rw [hξu.2 q hq, hξw.2 q hq, dist_self])

/-- Triangles whose sections are near the section of `u` in the Sobolev norm are near `u`. -/
theorem eventually_forall_triangle_dist_le (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝 ξ, ∀ w, IsWhitneyTriangle Tα Tβ Tγ x y v w →
      IsTriangleSection Φ ρ (Punctured.rep η) w → dist w u ≤ ε := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  obtain ⟨r₁, hr₁, hr₁ρ⟩ := exists_between hr
  obtain ⟨δ, hδ, hclose⟩ := h.exists_dist_chart_le hr₁ρ hε
  obtain ⟨K, hK, hbound⟩ := Punctured.exists_norm_rep_le (d := d) (C := {0})
    (hC := isSpaced_zero) (p := p) hp hp'
  have ht : Tendsto (fun η : Punctured.PuncturedSections d isSpaced_zero p => K * ‖η - ξ‖)
      (𝓝 ξ) (𝓝 0) :=
    ((continuous_id.sub continuous_const).norm.const_mul K).tendsto' ξ 0 (by simp)
  filter_upwards [ht.eventually (eventually_lt_nhds (lt_min hδ (sub_pos.2 hr₁)))] with η hη w hw hwη
  refine hu.dist_le_of_stripForm hw hε.le fun q hq => ?_
  have hd : ‖Punctured.rep η q - Punctured.rep ξ q‖ < min δ (r₁ - r) := by
    have h1 := hbound (η - ξ) q
    rw [map_sub, Pi.sub_apply] at h1
    exact h1.trans_lt hη
  rw [hwη.2 q hq, hξ.2 q hq]
  refine hclose q hq _ ?_ _ (mem_closedBall_zero_iff.2 ((hle q hq).trans hr₁.le)) ?_
  · rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' (Punctured.rep η q) (Punctured.rep ξ q), hle q hq,
      min_le_right δ (r₁ - r)]
  · rw [dist_eq_norm]
    exact hd.trans_le (min_le_left _ _)

end FloerAnalysis
