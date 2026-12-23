/-
The points of a ribbon graph in a bordism are the closure of those inside the bordism.
-/
import Canon.Lemmas.DGGPR.LawsHold.SupportClosed

/-!
# The points of a graph as a closure

A ribbon ends at every marked point of the two ends of a bordism, so the marked points are limits of
points of the graph inside the bordism, and the set of all points of the graph is the closure of the
set of those inside.

## Main results

* `DGGPR.CobordismGraph.closure_eq_support`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The marked point of a product end is a limit of images of points of the drawing. -/
theorem IsProductEnd.mem_closure {F : ClosedOrientedManifold 2} {X : Type*} [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c) {A B : Boundary C}
    (D : Diagram A B) {top : Bool} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (ha : a ∈ (if top then B else A).pts) (h : IsProductEnd c N φ top a p) :
    c (halfLineMk 0, p.pt) ∈ closure (φ '' (D.support ∩ openCube)) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, -, hk, hlim, hg, -, hq⟩ := h
  obtain ⟨η, hη, -, -, hseg⟩ := D.exists_nearFace top
  have hd : Tendsto (fun u => depth top (a.1.1, a.1.2, k u)) (𝓝[>] 0)
      (𝓝 (depth top (a.1.1, a.1.2, level top))) :=
    ((continuous_depth top).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim))
  rw [show depth top (a.1.1, a.1.2, level top) = 0 by simp [depth]] at hd
  have hc0 : Tendsto (fun u => c (halfLineMk u, p.pt)) (𝓝[>] 0) (𝓝 (c (halfLineMk 0, p.pt))) :=
    ((hc.comp (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc0 ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, hd.eventually_lt_const hη.1] with u hu hu'
  have hpos : 0 < depth top (a.1.1, a.1.2, k u) := by
    have := hk u hu
    cases top <;> simp [depth, outward, level] <;> linarith [this.1, this.2]
  obtain ⟨ρ, s, hs, e⟩ := hseg a ha _ ⟨hpos, hu'⟩
  refine ⟨D.strand ρ s, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩),
    D.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => ?_⟩, ?_⟩
  · cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
  · have e' : level top - outward top * depth top (a.1.1, a.1.2, k u) = k u := by
      cases top <;> simp [depth, outward, level]
    rw [e, e', (hq a.1 haU u hu).2, hg]

/-- **The points of a graph** are the closure of those inside the bordism: a ribbon ends at every
marked point. -/
theorem CobordismGraph.closure_eq_support {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W) :
    closure (⋃ h, T.chart h '' (T.diagram.support ∩ openCube)) = T.support := by
  refine (closure_minimal (fun x hx => Or.inl (Or.inl hx)) T.isClosed_support).antisymm ?_
  rintro x ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact subset_closure hx
  · obtain ⟨a, ha, h, he⟩ := T.marks_bottom p hp
    exact closure_mono (subset_iUnion _ h) (he.mem_closure
      W.isLocalDiffeomorph_inCollar.contMDiff.continuous T.diagram (top := false) ha)
  · obtain ⟨a, ha, h, he⟩ := T.marks_top p hp
    exact closure_mono (subset_iUnion (fun h => T.chart h '' (T.diagram.support ∩ openCube)) h)
      (he.mem_closure W.isLocalDiffeomorph_outCollar.contMDiff.continuous T.diagram (top := true) ha)

end DGGPR

end
