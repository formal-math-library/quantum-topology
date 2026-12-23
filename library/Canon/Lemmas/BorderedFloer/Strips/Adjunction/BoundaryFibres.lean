/-
The fibres of a simple curve over the boundary of the strip.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# Fibres over the boundary

Over the arcs of the disc the tautological map of a simple curve takes its values on the α-curves,
or on the β-circles.  Over a point of an edge the sheets have different values but for those at the
puncture, and an angular field vanishes at none of these but the puncture.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.points_mem`: the values over the two arcs.
* `BorderedFloer.Strips.IsSimpleCurve.eq_of_edge`: the sheets over a point of an edge.
* `BorderedFloer.Strips.IsAngularField.ne_zero`: the field along the curves.
-/

open scoped Manifold Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Off the puncture an angular field has no zero on the curves. -/
theorem IsAngularField.ne_zero {V : H.Surface → ℂ} (hV : IsAngularField H V) {a : H.Surface}
    (ha : a ∈ H.alphaSet ∪ H.betaSet) (hne : a ≠ H.puncture) : V a ≠ 0 := fun h0 => by
  rcases ha with ha | ha
  · obtain ⟨i, s, rfl⟩ := exists_alphaCurve H ha hne
    rcases i with i | i
    · exact hV.cross_alpha i s (by rw [show V (H.alpha i s) = 0 from h0, mul_zero, Complex.zero_im])
    · refine hV.cross_arc i s (fun h => hne ?_)
        (by rw [show V (H.arc i s) = 0 from h0, mul_zero, Complex.zero_im])
      rw [h]
      exact (H.arc_spec.1 i).2.1
  · obtain ⟨j, s, rfl⟩ : ∃ j s, H.beta j s = a := by
      simpa [AnalyticBorderedDiagram.betaSet] using ha
    exact hV.cross_beta j s (by rw [h0, mul_zero, Complex.zero_im])

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

namespace IsSimpleCurve

/-- The sheets over the edges lie on the boundary. -/
theorem mem_boundary_of_edge (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X}
    (hq : (v q).re = 0 ∨ (v q).re = 1) : q ∈ (𝓡∂ 2).boundary X := by
  have := h.source.1
  have := h.source.2
  by_contra hb
  have hre := h.isStripMap.re_mem_Ioo hb
  rcases hq with e | e <;> rw [e] at hre
  · exact lt_irrefl _ hre.1
  · exact lt_irrefl _ hre.2

/-- The punctures at east infinity lie over the edge `re = 1`. -/
theorem re_east (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ E) : (v q).re = 1 := by
  obtain ⟨t, lab, -, -, hl⟩ := h.chords
  rw [(hl ⟨q, hq⟩).1]
  simp

/-- Over the right edge a sheet lies on the α-curves. -/
theorem mem_alphaSet (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp)
    (hre : (v q).re = 1) : u q ∈ H.alphaSet := by
  by_cases hE : q ∈ E
  · rw [(h.eq_puncture_iff q).2 hE]
    exact Or.inl (Or.inl rfl)
  · rcases h.boundary q ⟨h.mem_boundary_of_edge (Or.inr hre), fun hh => hh.elim hq hE⟩ with
      h1 | h1
    · exact h1.2
    · linarith [h1.1]

/-- Over the left edge a sheet lies on the β-circles. -/
theorem mem_betaSet (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X} (hq : q ∉ Pm ∪ Pp)
    (hre : (v q).re = 0) : u q ∈ H.betaSet := by
  rcases h.boundary q ⟨h.mem_boundary_of_edge (Or.inl hre),
      fun hh => hh.elim hq fun hE => by linarith [h.re_east hE]⟩ with h1 | h1
  · linarith [h1.1]
  · exact h1.2

/-- **Sheets over a point of an edge.**  Off the punctures their values differ. -/
theorem eq_of_edge (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q q' : X} (hq : q ∉ Pm ∪ Pp)
    (hq' : q' ∉ Pm ∪ Pp) (hre : (v q).re = 0 ∨ (v q).re = 1) (hv : v q = v q') (hu : u q = u q')
    (hne : u q ≠ H.puncture) : q = q' := by
  have hE : q ∉ E := fun hE => hne ((h.eq_puncture_iff q).2 hE)
  have hE' : q' ∉ E := fun hE' => hne (hu ▸ (h.eq_puncture_iff q').2 hE')
  have hn : ∀ {r : X}, r ∉ Pm ∪ Pp → r ∉ E → r ∉ Pm ∪ Pp ∪ E := fun h1 h2 hh => hh.elim h1 h2
  rcases hre with hre | hre
  · have heq : v q = ((v q).im : ℝ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨j, hj⟩ : ∃ j, u q ∈ range (H.beta j) := by
      simpa [AnalyticBorderedDiagram.betaSet] using h.mem_betaSet hq hre
    exact ((h.monotone (v q).im).1 j).unique ⟨hq, heq, hj⟩ ⟨hq', hv ▸ heq, hu ▸ hj⟩
  · have heq : v q = 1 + ((v q).im : ℝ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨i, hi⟩ := exists_alphaCurve H (h.mem_alphaSet hq hre) hne
    rcases i with i | i
    · exact ((h.monotone (v q).im).2.1 i).unique ⟨hq, heq, hi⟩ ⟨hq', hv ▸ heq, hu ▸ hi⟩
    · exact (h.monotone (v q).im).2.2 i ⟨hn hq hE, heq, hi⟩ ⟨hn hq' hE', hv ▸ heq, hu ▸ hi⟩

/-- The points of the two ends of the tautological map are those of the two generators. -/
theorem points_end (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) :
    ((SymmetricProductSpace.points (diskExtension w (-Complex.I))).Nodup ∧
      ∀ a, a ∈ SymmetricProductSpace.points (diskExtension w (-Complex.I)) ↔ a ∈ x.1) ∧
    ((SymmetricProductSpace.points (diskExtension w Complex.I)).Nodup ∧
      ∀ a, a ∈ SymmetricProductSpace.points (diskExtension w Complex.I) ↔ a ∈ y.1) := by
  obtain ⟨w', hw', -, -, hx, hy⟩ := h.exists_isTautological
  rw [hw.unique hw']
  exact ⟨hx, hy⟩

/-- Off the two ends the points of the tautological map are the values of the sheets. -/
theorem exists_fibre (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≠ 0) :
    ∃ (c : ℂ) (s : Finset X), ((0 < z.re ∧ c.re = 1) ∨ (z.re < 0 ∧ c.re = 0)) ∧ stripMap c = z ∧
      (∀ q, q ∈ s ↔ q ∉ Pm ∪ Pp ∧ v q = c) ∧
      SymmetricProductSpace.points (diskExtension w z) = s.val.map u := by
  obtain ⟨w', hw', -, hedge, -, -⟩ := h.exists_isTautological
  have e : stripMap (stripInv z) = z :=
    StripDisc.stripMap_stripInv (fun e => hre (by simp [e])) fun e => hre (by simp [e])
  have hside : (0 < z.re ∧ (stripInv z).re = 1) ∨ (z.re < 0 ∧ (stripInv z).re = 0) :=
    hre.lt_or_gt.symm.imp (fun hp => ⟨hp, re_stripInv_eq_one hz hp⟩)
      fun hn => ⟨hn, re_stripInv_eq_zero hz hn⟩
  obtain ⟨s, hs, hsw⟩ := hedge ((stripInv z).re, (stripInv z).im)
    (hside.symm.imp And.right And.right)
  refine ⟨stripInv z, s, hside, e, fun q => by rw [hs, Complex.re_add_im], ?_⟩
  rw [hw.unique hw', ← hsw, stripForm]
  simp only [Complex.re_add_im, e]

/-- **The values over the two arcs.** -/
theorem points_mem (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → ∀ a ∈ SymmetricProductSpace.points (diskExtension w z), a ∈ H.alphaSet) ∧
      (z.re ≤ 0 → ∀ a ∈ SymmetricProductSpace.points (diskExtension w z), a ∈ H.betaSet) := by
  rcases eq_or_ne z.re 0 with hre | hre
  · have him : z.im = 1 ∨ z.im = -1 := by
      have : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; ring
      rw [hz, hre] at this
      exact mul_self_eq_one_iff.1 (by linarith)
    have key : ∀ a ∈ SymmetricProductSpace.points (diskExtension w z),
        a ∈ H.alphaSet ∧ a ∈ H.betaSet := fun a ha => by
      rcases him with hi | hi
      · rw [show z = Complex.I from Complex.ext (by simpa using hre) (by simpa using hi)] at ha
        exact ⟨(y.2.1 (((h.points_end hw).2.2 a).1 ha)).1.1,
          (y.2.1 (((h.points_end hw).2.2 a).1 ha)).2⟩
      · rw [show z = -Complex.I from Complex.ext (by simpa using hre) (by simpa using hi)] at ha
        exact ⟨(x.2.1 (((h.points_end hw).1.2 a).1 ha)).1.1,
          (x.2.1 (((h.points_end hw).1.2 a).1 ha)).2⟩
    exact ⟨fun _ a ha => (key a ha).1, fun _ a ha => (key a ha).2⟩
  obtain ⟨c, s, hside, -, hs, hsw⟩ := h.exists_fibre hw hz hre
  rw [hsw]
  refine ⟨fun hp a ha => ?_, fun hn a ha => ?_⟩ <;>
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha <;>
    obtain ⟨hq1, hq2⟩ := (hs q).1 hq
  · rcases hside with hc | hc
    · exact h.mem_alphaSet hq1 (by rw [hq2]; exact hc.2)
    · exact absurd hp hc.1.not_ge
  · rcases hside with hc | hc
    · exact absurd hn hc.1.not_ge
    · exact h.mem_betaSet hq1 (by rw [hq2]; exact hc.2)

end IsSimpleCurve

end BorderedFloer.Strips
