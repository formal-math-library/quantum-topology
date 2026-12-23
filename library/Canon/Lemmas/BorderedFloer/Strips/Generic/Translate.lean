/-
Translates of simple curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction

/-!
# Translates of simple curves

A simple curve moved along the strip is one, with the translated tautological map.  Only a curve
whose surface projection takes all its values in one generator has a tautological map that a
translation fixes; so the translates of any other curve are pairwise different.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.translate`: a translate is a simple curve.
* `BorderedFloer.Strips.IsTautological.translate`: its tautological map.
* `BorderedFloer.Strips.IsSimpleCurve.eq_zero_of_translate_eq`: only trivial curves are fixed.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **A translate of a simple curve is a simple curve.** -/
theorem IsSimpleCurve.translate (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (r : ℝ) :
    IsSimpleCurve H J x y ρs Pm Pp E u fun q => v q + r * Complex.I where
  source := h.source
  punctures := h.punctures
  continuous := ⟨h.continuous.1, h.continuous.2.add continuousOn_const⟩
  holomorphic e he := by
    obtain ⟨h1, h2, h3⟩ := h.holomorphic e he
    exact ⟨h1, h2.add_const _, fun z hz => by simpa [Function.comp_def] using h3 z hz⟩
  strip q hq := by simpa using h.strip q hq
  boundary q hq := by simpa using h.boundary q hq
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := ⟨fun q hq => by simpa using tendsto_atBot_add_const_right _ r (h.tendsto.1 q hq),
    fun q hq => by simpa using tendsto_atTop_add_const_right _ r (h.tendsto.2 q hq)⟩
  asymptotic := h.asymptotic
  branchedCover := by
    obtain ⟨hc, B, hB, hn⟩ := h.branchedCover
    refine ⟨hc, (fun z => z - r * Complex.I) ⁻¹' B,
      hB.preimage (sub_left_injective.injOn), fun z hz hzB => ?_⟩
    rw [← hn (z - r * Complex.I) (by simpa using hz) hzB]
    simp only [eq_sub_iff_add_eq]
  monotone t := by
    have hshift : ∀ (a : ℂ) q, v q + r * Complex.I = a + t * Complex.I ↔
        v q = a + ((t - r : ℝ) : ℂ) * Complex.I := fun a q => by
      constructor <;> intro e <;> push_cast at e ⊢ <;> linear_combination e
    obtain ⟨hb, ha, harc⟩ := h.monotone (t - r)
    have e0 : ∀ q, v q + r * Complex.I = t * Complex.I ↔ v q = ((t - r : ℝ) : ℂ) * Complex.I :=
      fun q => by simpa using hshift 0 q
    simp only [e0, hshift 1]
    exact ⟨hb, ha, harc⟩
  avoids := h.avoids
  simple := h.simple.subset fun q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, add_right_cancel hq.2.2.2.2⟩
  chords := by
    obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    refine ⟨fun i => t i + r, lab, ht.add_const r, hlab, fun q => ⟨?_, (hq q).2⟩⟩
    rw [(hq q).1]
    push_cast
    ring

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The tautological map of a translate. -/
theorem IsTautological.translate (hw : IsTautological H Pm Pp u v w) (τ : ℝ) :
    IsTautological H Pm Pp u (fun q => v q + (-τ : ℝ) * Complex.I)
      (FloerAnalysis.translate τ w) := by
  obtain ⟨B, hB, hfib⟩ := hw
  refine ⟨(fun p : ℝ × ℝ => (p.1, p.2 + τ)) ⁻¹' B, hB.preimage fun a _ b _ e =>
    Prod.ext (congrArg Prod.fst e :) (add_right_cancel (congrArg Prod.snd e :)), fun p hp hp1 => ?_⟩
  obtain ⟨s, hs, hsw⟩ := hfib (p.1, p.2 + τ) hp hp1
  refine ⟨s, fun q => ?_, ?_⟩
  · rw [hs]
    push_cast
    exact and_congr_right fun _ =>
      ⟨fun e => by rw [e]; ring, fun e => by linear_combination e⟩
  · rwa [NICE.stripForm_translate τ w ⟨Ioo_subset_Icc_self hp1, mem_univ _⟩]

/-- If the tautological map of a simple curve is constant, all values of the surface projection
are in the generator at `-∞`. -/
theorem IsSimpleCurve.mem_of_tautological_const (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hc : ∀ z z', w z = w z') (q : X) : u q ∈ x.1 := by
  have := h.source.1
  have := h.source.2
  obtain ⟨w', hw', hpts, -, ⟨-, hx⟩, -, hy⟩ := h.exists_isTautological
  obtain rfl := hw.unique hw'
  have hext : ∀ z z' : ℂ, z ∈ closedBall (0 : ℂ) 1 → z' ∈ closedBall (0 : ℂ) 1 →
      diskExtension w z = diskExtension w z' := fun z z' hz hz' => by
    rw [diskExtension, dif_pos hz, diskExtension, dif_pos hz']
    exact hc _ _
  by_cases hq : q ∈ Pm ∪ Pp
  · rcases hq with hq | hq
    · exact h.asymptotic.1.2.subset ⟨q, hq, rfl⟩
    · refine (hx _).1 ?_
      rw [hext (-Complex.I) Complex.I (by simp) (by simp)]
      exact (hy _).2 (h.asymptotic.2.2.subset ⟨q, hq, rfl⟩)
  · have hre := h.strip q hq
    refine (hx _).1 ?_
    rw [hext (-Complex.I) _ (by simp) (StripDisc.stripMap_mem_closedBall (w := v q) hre)]
    have hp := (hpts ((v q).re, (v q).im) hre (u q)).2 ⟨q, hq, (Complex.re_add_im _).symm, rfl⟩
    rw [stripForm] at hp
    rwa [Complex.re_add_im] at hp

/-- **Only trivial curves are fixed by a translation.** -/
theorem IsSimpleCurve.eq_zero_of_translate_eq (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hne : ∃ q, u q ∉ x.1) {τ : ℝ}
    (hτ : FloerAnalysis.translate τ w = w) : τ = 0 := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  refine eq_zero_of_comp_diskShift_eq ?_ hτ
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := hne
  exact hq (h.mem_of_tautological_const hw hc q)

end BorderedFloer.Strips
