/-
Translations of curves of a bordered diagram in the direction of the real line.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Basic
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Mathlib.Topology.Separation.Connected

/-!
# Translations of curves

Adding `i r` to the projection to the strip carries curves to curves with the same asymptotics and
domain, so the real line acts on `BorderedFloer.AnalyticBorderedDiagram.curves`.  A curve fixed by
a translation other than the identity is trivial: its projection to the surface has values in
`x ∩ y` and it has no puncture at east infinity, so the action is free on all other curves.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.translate`.
* `BorderedFloer.AnalyticBorderedDiagram.image_translate_mem_curves`.
* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.trivial_of_translate_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The translation of `Σ × ℂ` by `r` in the direction of the real line of the strip. -/
def translatePoint (H : AnalyticBorderedDiagram Z) (r : ℝ) (w : H.Surface × ℂ) : H.Surface × ℂ :=
  (w.1, w.2 + r * Complex.I)

/-- Translations add. -/
theorem translatePoint_add (r s : ℝ) (w : H.Surface × ℂ) :
    H.translatePoint r (H.translatePoint s w) = H.translatePoint (s + r) w :=
  Prod.ext rfl (show w.2 + s * Complex.I + r * Complex.I = w.2 + ((s + r : ℝ) : ℂ) * Complex.I by
    push_cast; ring)

namespace IsEmbeddedCurve

/-- A translate of a curve is a curve. -/
theorem translate (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (r : ℝ) :
    H.IsEmbeddedCurve J x y ρs Pm Pp E u fun q => v q + r * Complex.I where
  source := h.source
  punctures := h.punctures
  continuous := ⟨h.continuous.1, h.continuous.2.add continuousOn_const⟩
  holomorphic e he := by
    obtain ⟨h1, h2, h3⟩ := h.holomorphic e he
    refine ⟨h1, h2.add_const _, fun z hz => ?_⟩
    have := h3 z hz
    simpa [Function.comp_def, deriv_add_const] using this
  strip q hq := by simpa using h.strip q hq
  boundary q hq := by simpa using h.boundary q hq
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := ⟨fun q hq => by simpa using tendsto_atBot_add_const_right _ r (h.tendsto.1 q hq),
    fun q hq => by simpa using tendsto_atTop_add_const_right _ r (h.tendsto.2 q hq)⟩
  asymptotic := h.asymptotic
  branchedCover := by
    obtain ⟨hc, B, hB, hn⟩ := h.branchedCover
    refine ⟨hc, (· + r * Complex.I) '' B, hB.image _, fun w hw hwB => ?_⟩
    rw [← hn (w - r * Complex.I) (by simpa using hw)
      fun hm => hwB ⟨_, hm, sub_add_cancel _ _⟩]
    simp only [eq_sub_iff_add_eq]
  monotone t := by
    obtain ⟨hb, ha, harc⟩ := h.monotone (t - r)
    have e0 : ∀ q, v q + r * Complex.I = t * Complex.I ↔ v q = ((t - r : ℝ) : ℂ) * Complex.I :=
      fun q => by push_cast; rw [sub_mul, eq_sub_iff_add_eq]
    have e1 : ∀ q, v q + r * Complex.I = 1 + t * Complex.I ↔
        v q = 1 + ((t - r : ℝ) : ℂ) * Complex.I :=
      fun q => by push_cast; rw [sub_mul, ← add_sub_assoc, eq_sub_iff_add_eq]
    simp only [e0, e1]
    exact ⟨hb, ha, harc⟩
  avoids := h.avoids
  embedded a ha b hb hab := h.embedded ha hb
    (Prod.ext (congrArg Prod.fst hab :) (add_right_cancel (congrArg Prod.snd hab :)))
  nonempty_chords := h.nonempty_chords
  chords := by
    obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    refine ⟨fun i => t i + r, lab, ht.add_const r, hlab, fun q => ⟨?_, (hq q).2⟩⟩
    rw [(hq q).1]
    push_cast
    ring

/-- At a point that is no puncture, a curve fixed by a translation by `r ≠ 0` has the same
projection to the surface as at a puncture at `-∞`, or at `+∞`, according to the sign of `r`. -/
theorem mem_of_image_translate_subset (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {r : ℝ}
    (hr : r ≠ 0) (hC : H.translatePoint r '' ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) ⊆
      (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) :
    (r < 0 → u q ∈ x.1) ∧ (0 < r → u q ∈ y.1) := by
  have := h.source.1
  have := h.source.2
  set F := fun q => (u q, v q)
  have hn : ∀ n : ℕ, H.translatePoint (n * r) (F q) ∈ F '' (Pm ∪ Pp ∪ E)ᶜ := by
    intro n
    induction n with
    | zero => exact ⟨q, hq, by simp [translatePoint, F]⟩
    | succ n ih =>
      have := hC (mem_image_of_mem (H.translatePoint r) ih)
      rwa [translatePoint_add, show (n : ℝ) * r + r = ((n + 1 : ℕ) : ℝ) * r by push_cast; ring]
        at this
  choose a haP ha using hn
  have hu : ∀ n, u (a n) = u q := fun n => congrArg Prod.fst (ha n)
  have him : ∀ n, (v (a n)).im = (v q).im + n * r := fun n => by
    simpa [translatePoint, F] using congrArg Complex.im (congrArg Prod.snd (ha n))
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map a atTop)
  obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 (hz : MapClusterPt z atTop a)
  have huz : u z = u q := tendsto_nhds_unique_of_eventuallyEq
    ((h.continuous.1.tendsto z).comp hUz) tendsto_const_nhds (Eventually.of_forall hu)
  have hnr : Tendsto (fun n : ℕ => (n : ℝ) * r) (U : Filter ℕ) (if 0 < r then atTop else atBot) := by
    refine Tendsto.mono_left ?_ hU
    split
    · exact Tendsto.atTop_mul_const ‹_› tendsto_natCast_atTop_atTop
    · exact Tendsto.atTop_mul_const_of_neg (lt_of_le_of_ne (not_lt.1 ‹_›) hr)
        tendsto_natCast_atTop_atTop
  have hzP : z ∈ Pm ∪ Pp := by
    by_contra hzP
    have hl : Tendsto (fun n => (v (a n)).im) (U : Filter ℕ) (𝓝 (v z).im) :=
      (Complex.continuous_im.tendsto _).comp (((h.continuous.2 z hzP).continuousAt
        ((h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds hzP)).tendsto.comp
          hUz)
    rw [funext him] at hl
    rcases lt_or_gt_of_ne hr with h' | h'
    · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_add_const_left _ _
        (by simpa [h'.not_gt] using hnr)) _ hl
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_add_const_left _ _
        (by simpa [h'] using hnr)) _ hl
  have hUz' : Tendsto a (U : Filter ℕ) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2 ⟨hUz,
    Eventually.of_forall fun n (e : a n = z) => haP n (e ▸ Or.inl hzP)⟩
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rcases hzP with hzP | hzP
    · exact huz ▸ h.asymptotic.1.2 ▸ mem_image_of_mem u hzP
    · have h1 := (h.tendsto.2 z hzP).comp hUz'
      rw [show (fun p => (v p).im) ∘ a = _ from funext him] at h1
      exact absurd h1 ((tendsto_atBot_add_const_left _ _
        (by simpa [h'.not_gt] using hnr)).not_tendsto disjoint_atBot_atTop)
  · rcases hzP with hzP | hzP
    · have h1 := (h.tendsto.1 z hzP).comp hUz'
      rw [show (fun p => (v p).im) ∘ a = _ from funext him] at h1
      exact absurd h1 ((tendsto_atTop_add_const_left _ _
        (by simpa [h'] using hnr)).not_tendsto disjoint_atBot_atTop.symm)
    · exact huz ▸ h.asymptotic.2.2 ▸ mem_image_of_mem u hzP

/-- **A curve fixed by a translation is trivial.**  Then its projection to the surface is constant
on each component, with values in `x = y`, it has no puncture at east infinity and all its sets
of chords are empty. -/
theorem trivial_of_translate_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {r : ℝ} (hr : r ≠ 0)
    (hC : H.translatePoint r '' ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) =
      (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) :
    x.1 = y.1 ∧ range u ⊆ x.1 ∧ E = ∅ ∧ (∀ ρ ∈ ρs, ρ = ∅) ∧
      ∀ q, ∀ p ∈ connectedComponent q, u p = u q := by
  have hC' : H.translatePoint (-r) '' ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) ⊆
      (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ := by
    conv_lhs => rw [← hC]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [translatePoint_add, add_neg_cancel]
    simpa [translatePoint] using hw
  have hxy : ∀ q ∉ Pm ∪ Pp ∪ E, u q ∈ x.1 ∩ y.1 := fun q hq => by
    obtain ⟨h1, h2⟩ := h.mem_of_image_translate_subset hr hC.le hq
    obtain ⟨h1', h2'⟩ := h.mem_of_image_translate_subset (neg_ne_zero.2 hr) hC' hq
    rcases lt_or_gt_of_ne hr with h' | h'
    · exact ⟨h1 h', h2' (by linarith)⟩
    · exact ⟨h1' (by linarith), h2 h'⟩
  have hfin : (x.1 ∩ y.1).Finite := (CurvePunctures.finite_generator x).inter_of_left _
  have hrange : ∀ q, u q ∈ x.1 ∩ y.1 := fun q =>
    hfin.isClosed.closure_subset_iff.2 (image_subset_iff.2 hxy)
      (image_closure_subset_closure_image h.continuous.1
        (mem_image_of_mem u (h.dense_compl_punctures.closure_eq ▸ mem_univ q)))
  have hconst : ∀ q, ∀ p ∈ connectedComponent q, u p = u q := fun q p hp => by
    by_contra hne
    exact ((isPreconnected_connectedComponent.image u h.continuous.1.continuousOn
      ).infinite_of_nontrivial ⟨_, mem_image_of_mem u hp, _,
        mem_image_of_mem u mem_connectedComponent, hne⟩)
      (hfin.subset (image_subset_iff.2 fun p _ => hrange p))
  have hE : E = ∅ := eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨p, hp, hpm⟩ := h.branchedCover.1 q
    exact Set.disjoint_left.1 h.punctures.2.2.2 (Or.inl hpm)
      ((h.eq_puncture_iff p).1 ((hconst q p hp).trans ((h.eq_puncture_iff q).2 hq)))
  refine ⟨Subset.antisymm ?_ ?_, range_subset_iff.2 fun q => (hrange q).1, hE, fun ρ hρ => ?_,
    hconst⟩
  · rw [← h.asymptotic.1.2]
    exact image_subset_iff.2 fun q _ => (hrange q).2
  · rw [← h.asymptotic.2.2]
    exact image_subset_iff.2 fun q _ => (hrange q).1
  · obtain ⟨t, lab, -, hlab, -⟩ := h.chords
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨q, -, -⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ {l | l.2 ∈ ρs[(l.1 : ℕ)]}
      from hc)
    exact (hE ▸ q.2 : (q : X) ∈ (∅ : Set X))

end IsEmbeddedCurve

/-- Translations act on the curves of a class. -/
theorem image_translate_mem_curves {n : H.Surface → ℤ} {C : Set (H.Surface × ℂ)}
    (hC : C ∈ H.curves J x y n ρs) (r : ℝ) : H.translatePoint r '' C ∈ H.curves J x y n ρs := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, h, hI, rfl⟩ := hC
  exact ⟨X, _, _, Pm, Pp, E, u, _, h.translate r, hI, (image_image _ _ _)⟩

end BorderedFloer.AnalyticBorderedDiagram

end
