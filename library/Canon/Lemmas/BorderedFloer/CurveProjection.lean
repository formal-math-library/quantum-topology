/-
The projection of an embedded curve of a bordered diagram to the strip.
-/
import Canon.Lemmas.BorderedFloer.WeakCurve

/-!
# The projection of an embedded curve to the strip

An embedded curve is weakly boundary monotone, so its second projection is a branched cover of the
strip with as many sheets as the genus: there are `g` punctures at each end, `g` points over each
point of the two lines, at most `g` over every point, and over `1 + i t` the points on the α-arcs
and the punctures at east infinity are together `k`.

## Main results

* `BorderedFloer.Strips.IsCurveData.isWeakCurve`,
  `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.isWeakCurve`.
* `BorderedFloer.CurveProjection.isStripMap`.
* `BorderedFloer.CurveProjection.ncard_punctures`.
* `BorderedFloer.CurveProjection.ncard_fibre_line`.
* `BorderedFloer.CurveProjection.ncard_arc_add_east`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.CurveProjection

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A generator has as many points as there are β-circles. -/
theorem ncard_generator (x : H.Generator) : x.1.ncard = H.genus := by
  choose f hf hu using fun j => x.2.2.1 j
  have hx : x.1 = range f := by
    refine subset_antisymm (fun a ha => ?_) ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
      exact ⟨j, (hu j a ⟨ha, hj⟩).symm⟩
    · rintro _ ⟨j, rfl⟩
      exact (hf j).1
  rw [hx, ← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_fin]
  intro i _ j _ hij
  by_contra hne
  exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hf i).2 (hij ▸ (hf j).2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- A curve between two generators is weakly boundary monotone. -/
theorem _root_.BorderedFloer.Strips.IsCurveData.isWeakCurve
    (h : Strips.IsCurveData H J x y ρs Pm Pp E u v) : IsWeakCurve H J Pm Pp E u v where
  source := h.source
  punctures := h.punctures
  continuous := h.continuous
  holomorphic := h.holomorphic
  strip := h.strip
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := h.tendsto
  branchedCover := by
    have := h.source.2
    exact ⟨StripCover.IsStripMap.exists_ne_of_meets (h.punctures.1.subset subset_union_left)
      h.tendsto.1 h.branchedCover.1, h.branchedCover.2⟩
  monotone t := (h.monotone t).2.1

/-- An embedded curve is weakly boundary monotone. -/
theorem _root_.BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.isWeakCurve
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) : IsWeakCurve H J Pm Pp E u v :=
  (Strips.isSimpleCurve_of_isCurve h).toIsCurveData.isWeakCurve

/-- A puncture at east infinity lies over the line at `1`. -/
theorem re_east (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ E) :
    (v q).re = 1 :=
  h.isWeakCurve.re_east hq

/-- The second projection is a map to the strip in the sense of `StripCover`. -/
theorem isStripMap (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    StripCover.IsStripMap v Pm Pp :=
  h.isWeakCurve.isStripMap

/-- There are `g` punctures at each end, and the projection takes each value at most `g` times. -/
theorem ncard_punctures (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    Pm.ncard = H.genus ∧ Pp.ncard = H.genus ∧ ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≤ H.genus :=
  h.isWeakCurve.ncard_punctures.imp_right (And.imp_right And.left)

/-- Over each point of the two lines there are exactly `g` points. -/
theorem ncard_fibre_line (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {w : ℂ}
    (hw : w.re = 0 ∨ w.re = 1) : {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus :=
  h.isWeakCurve.ncard_punctures.2.2.2 w hw

/-- Over each point of the line at `1` the points on the α-arcs and the punctures at east infinity
are together `k`. -/
theorem ncard_arc_add_east (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (t : ℝ) :
    {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)}.ncard +
      {q | q ∈ E ∧ v q = 1 + t * Complex.I}.ncard = k :=
  h.isWeakCurve.ncard_arc_add_east t

end BorderedFloer.CurveProjection
