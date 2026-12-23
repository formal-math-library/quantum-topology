/-
The curves parallel to the boundary segments of a realisation.
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionCurves
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelExists
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink

/-!
# Segment curves

A boundary segment of a marked surface is no curve diagram, as the unmarked points of a diagram
lie in the interior. In a collection of curves it is replaced by a parallel curve: a connected
irreducible curve that is homotopic to the segment, with ends fixed and interior off the marked
points. In a model these are exactly the links on the boundary edge of the segment.

## Main definitions

* `MarkedSurface.Realisation.IsSegmentCurve R s C`: the curve `C` is parallel to the segment `s`.

## Main results

* `MarkedSurface.TriangulatedModel.isEdgeLink_of_isSegmentCurve`;
* `MarkedSurface.Realisation.exists_isSegmentCurve`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.CurveDiagram

variable {X : Canon.MarkedSurface} {D : CurveDiagram X}

/-- An injective parametrisation of the points of a crossingless arc off the marked points is arc
homotopic to the arc in one of its two directions. -/
theorem exists_isArcHomotopic_curve (hD : D.IsCrossingless) {j : Fin D.numCurves}
    (hj : D.isArc j = true) {σ : ℝ → X.carrier} (hσc : ContinuousOn σ (Icc 0 1))
    (hσi : InjOn σ (Ioo 0 1)) (he : σ '' Ioo 0 1 = D.curve j '' Ioo 0 1) :
    ∃ b : Bool, IsArcHomotopic σ fun t => D.curve j (bif b then 1 - t else t) := by
  have hdom : paramDomain (D.isArc j) = Icc (0 : ℝ) 1 := by rw [hj]; rfl
  have hinn : innerDomain (D.isArc j) = Ioo (0 : ℝ) 1 := by rw [hj]; rfl
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      (𝓡∂ 2).IsInteriorPoint (D.curve j t) ∧ D.curve j t ∉ X.marked :=
    fun t ht => D.isTransverse.2.2.2.2.1 j t (hinn ▸ ht)
  let a : Canon.IdealArc X :=
    { toFun := D.curve j
      continuousOn := (hdom ▸ D.isTransverse.2.1 j).continuousOn
      zero_mem := (D.isTransverse.2.2.2.1 j hj false).1
      one_mem := (D.isTransverse.2.2.2.1 j hj true).1
      injOn := fun s hs t ht hst => by
        obtain ⟨-, k, hk⟩ := hD j j s (hinn ▸ hs) t (hinn ▸ ht) hst
        have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
        have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
        rw [Int.cast_lt] at h1 h2
        obtain rfl : k = 0 := by omega
        simpa using hk.symm
      notMem_marked := fun t ht => (hpt t ht).2
      contMDiffOn := (hdom ▸ D.isTransverse.2.1 j).mono Ioo_subset_Icc_self
      immersion := fun t ht h0 => by
        refine D.isTransverse.2.2.1 j t (hdom ▸ Ioo_subset_Icc_self ht) ?_
        rw [curveVelocityWithin, hdom, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        exact h0
      interior_or_boundary := .inl fun t ht => (hpt t ht).1 }
  exact a.exists_isArcHomotopic hσc hσi he

end Canon.MarkedSurface.CurveDiagram

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

namespace Realisation

variable (R : Realisation o T)

/-- The curve `C` is *parallel to the boundary segment* `s`: it is a connected irreducible
diagram, and some path through it, injective between its ends at marked points, is deformed, with
ends fixed and interior off the marked points, into such a path through the segment. -/
def IsSegmentCurve (s : Fin R.segmentCount) (C : Set S) : Prop :=
  IsIrreducible (↑M) C ∧ IsConnected (C \ ↑M) ∧ ∃ H : ℝ × ℝ → S,
    ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ H (0, 0) ∈ M ∧ H (0, 1) ∈ M ∧
    (∀ u ∈ Icc (0 : ℝ) 1, H (u, 0) = H (0, 0) ∧ H (u, 1) = H (0, 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (u, t) ∉ M) ∧
    InjOn (fun t => H (0, t)) (Ioo 0 1) ∧ (fun t => H (0, t)) '' Icc 0 1 = C ∧
    InjOn (fun t => H (1, t)) (Ioo 0 1) ∧
    (fun t => H (1, t)) '' Icc 0 1 =
      closure (Subtype.val '' R.triangulation.edgeSet (Sum.inr s))

variable {R}

namespace IsSegmentCurve

variable {s : Fin R.segmentCount} {C C' : Set S}

/-- A parallel curve contains marked points. -/
theorem inter_marked_nonempty (h : R.IsSegmentCurve s C) : (C ∩ ↑M).Nonempty := by
  obtain ⟨-, -, H, -, h0, -, -, -, -, hC, -⟩ := h
  exact ⟨H (0, 0), hC ▸ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, h0⟩

/-- An isotopic image of a parallel curve is parallel to the same segment. -/
theorem of_ambientIsotopic (h : R.IsSegmentCurve s C) (hiso : AmbientIsotopic (↑M) C C') :
    R.IsSegmentCurve s C' := by
  obtain ⟨hirr, hconn, H, hc, h0, h1, hends, hm, hi0, hC, hi1, hseg⟩ := h
  obtain ⟨g, hg, hg0, hfix, hgC⟩ := id hiso
  refine ⟨hiso.isIrreducible hirr, ?_, fun q => g (projIcc 0 1 zero_le_one (1 - q.1)) (H q),
    hg.comp_continuousOn (((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)).continuousOn
      |>.prodMk hc), ?_, ?_, fun u hu => ?_, fun u hu t ht hmem => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hgC, ← (image_congr (hfix 1)).trans (image_id' (↑M : Set S)),
      ← image_sdiff (g 1).injective]
    exact hconn.image _ (g 1).continuous.continuousOn
  · simpa [hfix _ _ h0] using h0
  · simpa [hfix _ _ h1] using h1
  · simp [hends u hu, hfix _ _ h0, hfix _ _ h1]
  · exact hm u hu t ht ((g _).injective (hfix _ _ hmem) ▸ hmem)
  · intro a ha b hb e
    exact hi0 ha hb ((g _).injective e)
  · rw [← hgC, ← hC, image_image]
    exact image_congr fun t _ => by simp
  · intro a ha b hb e
    exact hi1 ha hb ((g _).injective e)
  · rw [← hseg]
    exact image_congr fun t _ => by simp [hg0]

end IsSegmentCurve

end Realisation

namespace TriangulatedModel

variable {R : Realisation o T} (m : TriangulatedModel R) {s : Fin R.segmentCount}

/-- A crossingless arc of a model parallel to a segment is a link on the edge over it. -/
theorem isEdgeLink_of_isSegmentCurve {D : Canon.MarkedSurface.CurveDiagram m.X}
    (hn : D.numCurves = 1) (hD : D.IsCrossingless) (h : R.IsSegmentCurve s (m.h '' D.image)) :
    m.U.IsEdgeLink (m.edgeEquiv (Sum.inr s)) hD.flatLink := by
  obtain ⟨-, -, H, hc, h0, h1, hends, hm, hi0, hC, hi1, hseg⟩ := h
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  let G : ℝ × ℝ → m.X.carrier := fun q => m.h.symm (H q)
  have hGm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, G (u, t) ∉ m.X.marked :=
    fun u hu t ht hM => hm u hu t ht (by simpa [G] using (hmem _).1 hM)
  have hinner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ A : Set S, (fun t => H (u, t)) '' Icc 0 1 = A →
      m.h '' ((fun t => G (u, t)) '' Ioo 0 1) = A \ ↑M := fun u hu A hA => by
    subst hA
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [G, Homeomorph.apply_symm_apply]
      exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, hm u hu t ht⟩
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
      · exact absurd ((hends u hu).1.symm ▸ h0 : H (u, 0) ∈ M) hx
      · exact absurd ((hends u hu).2.symm ▸ h1 : H (u, 1) ∈ M) hx
      · exact ⟨_, ⟨t, h', rfl⟩, m.h.apply_symm_apply _⟩
  have harc : ∀ j, D.isArc j = true := fun j => by
    by_contra hf
    rw [Bool.not_eq_true, ← Canon.MarkedSurface.CurveDiagram.component_inter_marked_eq_empty_iff,
      show D.component j = D.image from Subset.antisymm (subset_iUnion _ j)
        (iUnion_subset fun k => by rw [show k = j from Fin.ext (by omega)])] at hf
    have hx : H (0, 0) ∈ m.h '' D.image := hC ▸ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hx
    exact notMem_empty x (hf.subset ⟨hx, (hmem x).2 (hxe ▸ h0)⟩)
  have hu₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hGc : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => G (u, t)) (Icc 0 1) := fun u hu =>
    m.h.symm.continuous.comp_continuousOn (hc.comp (by fun_prop) fun t ht => ⟨hu, ht⟩)
  obtain ⟨b, hb⟩ := (m.U.edge (m.edgeEquiv (Sum.inr s))).exists_isArcHomotopic (hGc 1 hu₁)
    (fun a ha c hc e => hi1 ha hc (m.h.symm.injective e)) (by
      refine m.h.injective.image_injective ?_
      rw [hinner 1 hu₁ _ hseg, m.image_inner]
      ext x
      constructor
      · rintro ⟨hx, hxM⟩
        refine ⟨⟨x, hxM⟩, ?_, rfl⟩
        rw [← (R.triangulation.isClosed_edgeSet _).closure_eq]
        exact closure_subtype.2 hx
      · rintro ⟨y, hy, rfl⟩
        exact ⟨subset_closure (mem_image_of_mem _ hy), y.2⟩)
  refine m.U.isEdgeLink_of_isArcHomotopic hn hD (fun j => ⟨harc j, fun _ => rfl⟩)
    fun (j : Fin D.numCurves) => ?_
  obtain ⟨b', hb'⟩ := D.exists_isArcHomotopic_curve hD (harc j) (σ := fun t => G (0, t)) (hGc 0 hu₀)
    (fun a ha c hc e => hi0 ha hc (m.h.symm.injective e)) (by
      refine m.h.injective.image_injective ?_
      rw [hinner 0 hu₀ _ hC, ← m.image_marked, ← image_sdiff m.h.injective]
      refine congrArg (m.h '' ·) (Subset.antisymm ?_ ?_)
      · rintro x ⟨hx, hxM⟩
        obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain rfl : k = j := Fin.ext (by omega)
        rw [show Canon.MarkedSurface.paramDomain (D.isArc k) = Icc (0 : ℝ) 1 by
          rw [harc k]; rfl] at ht
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
        · exact absurd (D.isTransverse.2.2.2.1 k (harc k) false).1 hxM
        · exact absurd (D.isTransverse.2.2.2.1 k (harc k) true).1 hxM
        · exact ⟨t, h', rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨mem_iUnion.2 ⟨j, t, by rw [harc j]; exact Ioo_subset_Icc_self ht, rfl⟩,
          (D.isTransverse.2.2.2.2.1 j t (by rw [harc j]; exact ht)).2⟩)
  have hmid : Canon.MarkedSurface.IsArcHomotopic (fun t => G (0, t)) fun t => G (1, t) :=
    ⟨G, m.h.symm.continuous.comp_continuousOn hc, fun _ _ => rfl, fun _ _ => rfl,
      fun u hu => by simp only [G, hends u hu, and_self], hGm⟩
  cases b'
  · exact ⟨b, hb'.symm.trans (hmid.trans hb)⟩
  · refine ⟨!b, (hb'.reverse.symm.congr_left fun t _ => by simp; rfl).trans
      (((hmid.trans hb).reverse).congr_right fun t _ => by cases b <;> simp)⟩

/-- A link of a model on the edge over a segment is parallel to the segment. -/
theorem isSegmentCurve_of_isEdgeLink {L : Canon.MarkedSurface.Link m.X}
    (hL : m.U.IsEdgeLink (m.edgeEquiv (Sum.inr s)) L) :
    R.IsSegmentCurve s (m.h '' L.toCurveDiagram.image) := by
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  have hn : L.numCurves = 1 := hL.1.1
  let j : Fin L.numCurves := ⟨0, by omega⟩
  have harc : L.isArc j = true := (hL.1.2.2 j).1
  have himg : L.toCurveDiagram.component j = L.toCurveDiagram.image :=
    Subset.antisymm (subset_iUnion _ j)
      (iUnion_subset fun k => by rw [show k = j from Fin.ext (by simp only [j]; omega)])
  refine ⟨?_, ?_, ?_⟩
  · rw [← m.image_marked, ← himg]
    exact (hL.1.2.1.isIrreducible_component j).image m.h
  · rw [← m.image_marked, ← image_sdiff m.h.injective, ← himg]
    exact (L.toCurveDiagram.isConnected_component_diff j).image _ m.h.continuous.continuousOn
  obtain ⟨b, H, hc, h₀, h₁, hends, hm⟩ := hL.2 j
  set E := (m.U.edge (m.edgeEquiv (Sum.inr s))) with hE
  have hflip : (fun t : ℝ => bif b then 1 - t else t) '' Icc 0 1 = Icc 0 1 ∧
      MapsTo (fun t : ℝ => bif b then 1 - t else t) (Ioo 0 1) (Ioo 0 1) := by
    cases b
    · simp [MapsTo]
    · refine ⟨?_, fun t ht => ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩⟩
      simp
  refine ⟨fun q => m.h (H q), m.h.continuous.comp_continuousOn hc, ?_, ?_, fun u hu => ?_,
    fun u hu t ht hM => hm u hu t ht ((hmem _).2 hM), ?_, ?_, ?_, ?_⟩
  · rw [← hmem, h₀ 0 (left_mem_Icc.2 zero_le_one)]
    exact (L.isTransverse.2.2.2.1 j harc false).1
  · rw [← hmem, h₀ 1 (right_mem_Icc.2 zero_le_one)]
    exact (L.isTransverse.2.2.2.1 j harc true).1
  · simp [hends u hu, hends 0 (left_mem_Icc.2 zero_le_one)]
  · intro a ha c hc e
    have e' := m.h.injective e
    rw [h₀ a (Ioo_subset_Icc_self ha), h₀ c (Ioo_subset_Icc_self hc)] at e'
    obtain ⟨-, k, hk⟩ := hL.1.2.1.1 j j a (by rw [harc]; exact ha) c (by rw [harc]; exact hc) e'
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hc.2, ha.1]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hc.1, ha.2]
    rw [Int.cast_lt] at h1 h2
    rw [show k = 0 by omega] at hk
    simpa using hk.symm
  · rw [← image_image m.h, image_congr h₀, ← himg, Canon.MarkedSurface.CurveDiagram.component]
    rw [show Canon.MarkedSurface.paramDomain (L.isArc j) = Icc (0 : ℝ) 1 by rw [harc]; rfl]
  · intro a ha c hc e
    have e' := m.h.injective e
    rw [h₁ a (Ioo_subset_Icc_self ha), h₁ c (Ioo_subset_Icc_self hc)] at e'
    have := E.injOn (hflip.2 ha) (hflip.2 hc) e'
    cases b <;> simpa using this
  · rw [← image_image m.h, image_congr h₁, ← image_image E, hflip.1]
    exact Canon.IdealTriangulation.image_edge_eq_closure (m.image_inner (Sum.inr s))

end TriangulatedModel

namespace Realisation

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [Finite ι]
  (R : Realisation o T)

/-- Every boundary segment has a parallel curve. -/
theorem exists_isSegmentCurve (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (s : Fin R.segmentCount) :
    ∃ C, R.IsSegmentCurve s C := by
  obtain ⟨m, -, -, -, -⟩ := exists_triangulatedModel_of_groups R hb (k := 0) (n := Fin.elim0)
    (fun a => a.elim0) (fun a => a.elim0) fun a => a.elim0
  have hB : m.X.BoundaryMarked := fun x hx => by
    have := hb _ ((Finset.mem_coe.1 (m.image_marked ▸ mem_image_of_mem m.h hx)) : m.h x ∈ M)
    rwa [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
      m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at this
  obtain ⟨L, hL⟩ := m.U.exists_isEdgeLink hB (m.edgeEquiv (Sum.inr s))
  exact ⟨_, m.isSegmentCurve_of_isEdgeLink hL⟩

end Realisation

end MarkedSurface

end
