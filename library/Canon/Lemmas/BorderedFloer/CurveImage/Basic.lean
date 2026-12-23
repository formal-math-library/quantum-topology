/-
Interior and boundary of the source of a curve of a bordered diagram, read from its height.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.Topology.FinitePunctureExtension

/-!
# The source of a curve, seen through the projection to the strip

The projection of a curve to the strip is constant near no point of the source, so it maps the
interior into the open strip and the rest of the source, punctures aside, onto its edges.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.not_eventually_const`.
* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.mem_interior_iff`.
* `BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve.hasConnectedPunctures`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- The projection to the strip is holomorphic in the interior. -/
theorem differentiableOn_inside (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      DifferentiableOn ℂ (v ∘ insideParam e) (insideTarget e) :=
  fun e he => (h.holomorphic e he).2.1

/-- An interior point is no puncture. -/
theorem notMem_of_mem_interior (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ (𝓡∂ 2).interior X) : q ∉ Pm ∪ Pp ∪ E := fun hP =>
  Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hq (h.punctures.2.1 hP)

/-- The projection to the strip takes one value at the interior points near no point. -/
theorem not_eventually_const (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (q : X) (c : ℂ) :
    ¬ ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 2).interior X → v r = c := by
  intro hq
  have := h.source.2
  obtain ⟨p, hpc, hp⟩ := h.branchedCover.1 q
  have hp' : ∀ᶠ r in 𝓝 p, r ∈ (𝓡∂ 2).interior X → v r = c :=
    (isClopen_setOf_eventually_const h.differentiableOn_inside c).connectedComponent_subset hq hpc
  have hlt : ∀ᶠ r in 𝓝[≠] p, (v r).im < c.im := (h.tendsto.1 p hp).eventually_lt_atBot c.im
  obtain ⟨r, hri, hr, hr'⟩ := ((frequently_mem_interior p).and_eventually
    (hlt.and (hp'.filter_mono nhdsWithin_le_nhds))).exists
  exact lt_irrefl c.im (by rwa [hr' hri] at hr)

/-- The projection to the strip is open at interior points. -/
theorem nhds_le_map_nhds_strip (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ (𝓡∂ 2).interior X) : 𝓝 (v q) ≤ map v (𝓝 q) := by
  have := h.source.2
  exact BorderedRiemannSurface.nhds_le_map_nhds h.differentiableOn_inside hq fun hc =>
    h.not_eventually_const q (v q) (hc.mono fun r hr _ => hr)

/-- The interior lies over the open strip. -/
theorem re_mem_Ioo (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ (𝓡∂ 2).interior X) :
    (v q).re ∈ Ioo (0 : ℝ) 1 := by
  have := h.source.2
  have hm : {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (v q) := h.nhds_le_map_nhds_strip hq (mem_map.2
    (mem_of_superset (isOpen_interior.mem_nhds hq) fun r hr =>
      h.strip r fun hP => h.notMem_of_mem_interior hr (Or.inl hP)))
  rw [← interior_Icc, mem_interior_iff_mem_nhds]
  exact mem_of_superset (Complex.isOpenMap_re.image_mem_nhds hm) (image_subset_iff.2 fun w hw => hw)

/-- A point other than a puncture is inside exactly if its height is off the edges. -/
theorem mem_interior_iff (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∉ Pm ∪ Pp ∪ E) :
    q ∈ (𝓡∂ 2).interior X ↔ (v q).re ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨h.re_mem_Ioo, fun hv => ?_⟩
  rw [← (𝓡∂ 2).compl_boundary]
  intro hb
  rcases h.boundary q ⟨hb, hq⟩ with ⟨e, -⟩ | ⟨e, -⟩
  · exact absurd hv.2 (by rw [e]; exact lt_irrefl _)
  · exact absurd hv.1 (by rw [e]; exact lt_irrefl _)

/-- The punctures have connected punctured neighbourhoods. -/
theorem hasConnectedPunctures (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    TopologicalSpace.HasConnectedPunctures (Pm ∪ Pp ∪ E) := by
  have := h.source.2
  intro p _
  refine ⟨Filter.frequently_true_iff_neBot _ |>.1 ((frequently_mem_interior p).mono fun _ _ => trivial), fun N hN => ?_⟩
  obtain ⟨U, hUN, hUo, hpU, hU, -⟩ := exists_halfDisc hN
  exact ⟨U, hUN, hUo, hpU, hU⟩

/-- The punctures are nowhere dense. -/
theorem dense_compl_punctures (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    Dense (Pm ∪ Pp ∪ E)ᶜ := fun q => by
  have := h.source.2
  rw [mem_closure_iff_frequently]
  exact (frequently_mem_interior q).filter_mono nhdsWithin_le_nhds |>.mono fun r hr =>
    h.notMem_of_mem_interior hr

end BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve

end
