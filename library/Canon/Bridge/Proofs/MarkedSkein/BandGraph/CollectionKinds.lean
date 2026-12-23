/-
The kinds of the curves of collections with boundary segments.
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionPosition
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.Core
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.SegmentPosition
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ClassicalColourTrace

/-!
# The kinds of curves

An arc, an essential loop and a curve parallel to a boundary segment are told apart: the links on
different edges of a triangulation have different values of the trace, and every arc is an edge
of some triangulation. A collection with boundary segments has curves of its kinds that meet in
marked points only.

## Main results

* `MarkedSurface.Realisation.IsCurveOf.unique`: a curve is of one kind.
* `MarkedSurface.Realisation.exists_curves_of_kindsOf`: curves for a collection with segments.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Canon.MarkedSurface Canon.Skein Canon.TriangleGluing Canon.BasedQuantumTorus

/-- A link is on one edge only. -/
theorem IsEdgeLink.edge_unique {X : Canon.MarkedSurface} (hX : X.BoundaryMarked)
    {T : IdealTriangulation X} {e e' : Fin T.numEdges} {L : Canon.MarkedSurface.Link X} (h : T.IsEdgeLink e L)
    (h' : T.IsEdgeLink e' L) : e = e' := by
  obtain ⟨B, -⟩ := exists_shiftBoxes_disjoint hX isClosed_empty (empty_disjoint _)
  obtain ⟨μ, -, hedge, -⟩ := B.exists_classicalColourTrace T
  refine (T.gluing.edgeVector_linearIndependent (T.not_transGen_nextCorner hX)).injective
    ((basis (1 : ℤˣ)⁻¹ T.gluing.skewAdjacency).injective ?_)
  rw [basis_apply, basis_apply]
  exact MulOpposite.op_injective ((hedge e L h).symm.trans (hedge e' L h'))

end Canon.IdealTriangulation

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

namespace TriangulatedModel

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The marked points of a model are on its boundary. -/
theorem boundaryMarked {R : Realisation o T} (m : TriangulatedModel R)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) : m.X.BoundaryMarked := fun x hx => by
  have := hb _ (Finset.mem_coe.1 (m.image_marked.subset (mem_image_of_mem m.h hx)))
  rwa [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
    m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at this

end TriangulatedModel

namespace Realisation

variable [Finite ι] {R : Realisation o T}

/-- A curve is parallel to one segment only. -/
theorem IsSegmentCurve.segment_unique (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    {s s' : Fin R.segmentCount} {C : Set S} (h : R.IsSegmentCurve s C)
    (h' : R.IsSegmentCurve s' C) : s = s' := by
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R hb (k := 1)
    (n := fun _ => 1) (fun _ _ => C) (fun _ _ => ⟨h.1, h.2.1⟩)
    fun _ i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨D, hn, hD, hDi⟩ := hD 0 0
  have e := (m.isEdgeLink_of_isSegmentCurve hn hD (hDi ▸ h.of_ambientIsotopic (hiso 0 0))).edge_unique
    (m.boundaryMarked hb)
    (m.isEdgeLink_of_isSegmentCurve hn hD (hDi ▸ h'.of_ambientIsotopic (hiso 0 0)))
  exact Sum.inr_injective (m.edgeEquiv.injective e)

/-- A curve parallel to a segment represents neither an arc nor an essential loop. -/
theorem IsSegmentCurve.not_isRepresentative [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {s : Fin R.segmentCount} {C : Set S} (h : R.IsSegmentCurve s C) (a : CurveClass (𝓡∂ 2) M) :
    ¬ a.IsRepresentative C := by
  classical
  intro ha
  rcases a with γ | ℓ
  swap
  · obtain ⟨hC, -⟩ := ha
    exact h.inter_marked_nonempty.ne_empty hC.inter_marked_eq_empty
  obtain ⟨n, T', R', rep, hrep, -, hedge⟩ := exists_representatives_on_edges hS hb hM
    (A := {Sum.inl γ}) (by simp)
  obtain ⟨i, hi⟩ := hedge γ (Finset.mem_singleton_self _)
  have hrepγ := hrep _ (Finset.mem_singleton_self (Sum.inl γ : CurveClass (𝓡∂ 2) M))
  obtain ⟨s', hs'⟩ := R.exists_segment_edgeSet_eq hb R' s
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R' hb (k := 1)
    (n := fun _ => 1) (fun _ _ => C) (fun _ _ => ⟨h.1, h.2.1⟩)
    fun _ i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨D, hn, hD, hDi⟩ := hD 0 0
  have h₁ := m.isEdgeLink_of_isSegmentCurve hn hD (hDi ▸ (h.congr hs').of_ambientIsotopic (hiso 0 0))
  have h₂ : m.U.IsEdgeLink (m.edgeEquiv (Sum.inl i)) hD.flatLink := by
    refine m.U.isEdgeLink_flatLink_of_ambientIsotopic m.image_marked hn (fun j => (h₁.1.2.2 j).1)
      hD ?_
    rw [hDi, Canon.IdealTriangulation.image_edge_eq_closure (m.image_inner (Sum.inl i)), ← hi]
    exact (CurveClass.IsRepresentative.of_ambientIsotopic ha (hiso 0 0)).ambientIsotopic hrepγ
  exact Sum.inl_ne_inr (m.edgeEquiv.injective (h₂.edge_unique (m.boundaryMarked hb) h₁))

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] [Finite ι] in
/-- A curve of a kind is a connected irreducible diagram. -/
theorem IsCurveOf.isIrreducible [T2Space S] {k : R.CurveKind} {C : Set S} (h : R.IsCurveOf k C)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) :
    IsIrreducible (↑M : Set S) C ∧ IsConnected (C \ ↑M) := by
  rcases k with a | s
  exacts [CurveClass.IsRepresentative.isIrreducible h hb, ⟨h.1, h.2.1⟩]

/-- Every kind has a curve. -/
theorem exists_isCurveOf (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (k : R.CurveKind) :
    ∃ C, R.IsCurveOf k C := by
  rcases k with (γ | ℓ) | s
  · obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep γ
    exact ⟨C, hC, rfl⟩
  · obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep ℓ
    exact ⟨C, hC, rfl⟩
  · exact R.exists_isSegmentCurve hb s

/-- **A curve is of one kind.** -/
theorem IsCurveOf.unique [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {k k' : R.CurveKind} {C : Set S} (h : R.IsCurveOf k C) (h' : R.IsCurveOf k' C) : k = k' := by
  rcases k with a | s <;> rcases k' with a' | s'
  · exact congrArg Sum.inl (CurveClass.IsRepresentative.unique h h')
  · exact absurd h (IsSegmentCurve.not_isRepresentative hS hb hM h' a)
  · exact absurd h' (IsSegmentCurve.not_isRepresentative hS hb hM h a')
  · exact congrArg Sum.inr (IsSegmentCurve.segment_unique hb h h')

/-- **Curves of a collection with segments.** -/
theorem exists_curves_of_kindsOf [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    (q : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ)) :
    ∃ C : R.CurveKind → Set S, (∀ k ∈ (R.kindsOf q).support, R.IsCurveOf k (C k)) ∧
      ((R.kindsOf q).support : Set R.CurveKind).Pairwise fun k k' =>
        C k ∩ C k' ⊆ (↑M : Set S) := by
  classical
  obtain ⟨n, T', R', rep, hrep, hd, hedge⟩ :=
    exists_representatives_on_edges hS hb hM (A := q.1.1.support) q.1.2
  choose σ hσ using R.exists_segment_edgeSet_eq hb R'
  obtain ⟨m, -, -, -, -⟩ := exists_triangulatedModel_of_groups R' hb (k := 0) (n := Fin.elim0)
    (fun a => a.elim0) (fun a => a.elim0) fun a => a.elim0
  let loops : Set S := ⋃ a ∈ q.1.1.support.filter (fun a => a.isRight = true), rep a
  have hloop : ∀ a ∈ q.1.1.support, a.isRight = true →
      IsCompact (rep a) ∧ Disjoint (rep a) ((𝓡∂ 2).boundary S) := by
    intro a ha hr
    obtain ⟨ℓ, rfl⟩ := Sum.isRight_iff.1 hr
    obtain ⟨⟨f, -, hf, hoff, -⟩, -⟩ := hrep _ ha
    exact hf ▸ ⟨isCompact_range f.continuous, disjoint_left.2 fun _ ⟨z, hz⟩ => hz ▸ (hoff z).2⟩
  obtain ⟨Cs, hCs, hCd, hCK⟩ := m.exists_segmentCurves hb (K := loops)
    (Finset.isCompact_biUnion _ fun a ha =>
      (hloop a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).1)
    (disjoint_iUnion₂_left.2 fun a ha =>
      (hloop a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2)
  have hσi : Function.Injective σ := fun s t e => by
    by_contra hne
    obtain ⟨f, k, hfk⟩ := R.triangulation.side_surjective (Sum.inr s)
    obtain ⟨x, hx⟩ : (R.triangulation.edgeSet (Sum.inr s)).Nonempty := by
      rw [← hfk, Surface.IdealTriangulation.edgeSet_side]
      exact (Surface.isConnected_side k).nonempty.image _
    exact disjoint_left.1 (R.triangulation.edgeSet_disjoint fun h => hne (Sum.inr_injective h)) hx
      (hσ t ▸ e ▸ (hσ s).symm ▸ hx)
  have hsupp : ∀ {a : CurveClass (𝓡∂ 2) M}, (Sum.inl a : R.CurveKind) ∈ (R.kindsOf q).support →
      a ∈ q.1.1.support := fun h => by
    simpa [Realisation.kindsOf] using h
  have hsc : ∀ {a}, a ∈ q.1.1.support → ∀ s, rep a ∩ Cs (σ s) ⊆ (↑M : Set S) := by
    intro a ha s
    rcases a with γ | ℓ
    · obtain ⟨i, hi⟩ := hedge γ ha
      rw [hi, inter_comm]
      exact (hCK _).2 i
    · intro x hx
      exact absurd hx.1 (disjoint_left.1 ((hCK _).1.mono_right
        (subset_biUnion_of_mem (u := rep) (x := Sum.inr ℓ)
          (by simpa using Finset.mem_filter.2 ⟨ha, rfl⟩))) hx.2)
  refine ⟨Sum.elim rep fun s => Cs (σ s), ?_, ?_⟩
  · rintro (a | s) hk
    · exact hrep a (hsupp hk)
    · exact (hCs (σ s)).congr (hσ s).symm
  · rintro (a | s) hk (a' | s') hk' hne
    · exact hd (hsupp hk) (hsupp hk') fun h => hne (congrArg Sum.inl h)
    · exact hsc (hsupp hk) s'
    · exact inter_comm (rep a') (Cs (σ s)) ▸ hsc (hsupp hk') s
    · exact hCd fun h => hne (congrArg Sum.inr (hσi h))

end Realisation

end MarkedSurface

end
