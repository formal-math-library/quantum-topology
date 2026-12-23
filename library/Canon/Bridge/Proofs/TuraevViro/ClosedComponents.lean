/-
Closed components of exteriors of tubes, read on triangulations.
-/
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Bridge.Proofs.TuraevViro.Boundary
import Canon.TuraevViro.InvariantOdd
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed components of exteriors of tubes

The components of an exterior of tubes of a compact space that miss the boundary tori are the
components of the space free of the tubes, so the components without boundary of a triangulation
of a homeomorphic space are as many.

## Main results

* `TuraevViro.GluedTetrahedra.truncationTriangles_eq_manifoldBoundary`
* `TuraevViro.GluedTetrahedra.numClosedComponents_eq_card_free`
-/

noncomputable section

open Set Topology

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- In a 3-manifold the truncation triangles of a triangulation make up the boundary. -/
theorem truncationTriangles_eq_manifoldBoundary (T : GluedTetrahedra M)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) :
    T.truncationTriangles = Canon.manifoldBoundary 3 M := by
  rw [← T.toOtherGluing.image_truncationTriangles_eq_manifoldBoundary
    (T.otherSpaceHomeomorph.symm.trans T.homeo) hM]
  ext x
  constructor
  · rintro ⟨t, p, a, ha, hpa, rfl⟩
    exact ⟨Quot.mk _ (T.otherPieces ⟨t, p⟩), ⟨_, rfl, a, ha, hpa⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl, a, ha, hqa⟩, rfl⟩
    obtain ⟨⟨t, p⟩, rfl⟩ := T.otherPieces.surjective q
    exact ⟨t, p, a, ha, hqa, rfl⟩

/-- A point of a compact Hausdorff space whose component misses a closed set has a clopen
neighbourhood which misses it. -/
private theorem exists_isClopen_disjoint {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {y : Y} {B : Set Y} (hB : IsClosed B)
    (h : Disjoint (connectedComponent y) B) : ∃ Q, IsClopen Q ∧ y ∈ Q ∧ Disjoint Q B := by
  have : Nonempty {Q : Set Y // IsClopen Q ∧ y ∈ Q} := ⟨⟨univ, isClopen_univ, mem_univ y⟩⟩
  rw [connectedComponent_eq_iInter_isClopen, disjoint_iff_inter_eq_empty, inter_comm] at h
  obtain ⟨Q, hQ⟩ := hB.isCompact.elim_directed_family_closed
    (fun Q : {Q : Set Y // IsClopen Q ∧ y ∈ Q} => Q.1) (fun Q => Q.2.1.isClosed) h
    fun P Q => ⟨⟨P.1 ∩ Q.1, P.2.1.inter Q.2.1, P.2.2, Q.2.2⟩, inter_subset_left,
      inter_subset_right⟩
  exact ⟨Q.1, Q.2.1, Q.2.2, (disjoint_iff_inter_eq_empty.2 hQ).symm⟩

/-- **Closed components of an exterior.**  A triangulation of a space homeomorphic to the exterior
of the open unit tubes of some tubes in a compact Hausdorff space has as many components without
boundary as that space has components free of these tubes. -/
theorem numClosedComponents_eq_card_free {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {κ : Type} [Finite κ] {t : κ → Circle × ℂ → X}
    (ht : ∀ i, IsOpenEmbedding (t i)) (S : Set κ)
    (hE : Canon.IsTopologicalManifoldWithBoundary 3 ↥(⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ)
    (hb : Canon.manifoldBoundary 3 ↥(⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ =
      {x | ∃ i ∈ S, ∃ p, ‖p.2‖ = 1 ∧ t i p = x.1})
    (e : M ≃ₜ ↥(⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ) (T : GluedTetrahedra M) :
    T.numClosedComponents = Nat.card
      {C : ConnectedComponents X // ∀ i ∈ S, ∀ z, ConnectedComponents.mk (t i z) ≠ C} := by
  classical
  set E : Set X := (⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ
  set B : Set E := {x | ∃ i ∈ S, ∃ p, ‖p.2‖ = 1 ∧ t i p = x.1}
  have hEc : IsClosed E :=
    (isOpen_biUnion fun i _ => (ht i).isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl
  have : CompactSpace E := isCompact_iff_compactSpace.1 hEc.isCompact
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M := hE.of_homeomorph e.symm
  have htri : ∀ m, m ∈ T.truncationTriangles ↔ e m ∈ B := fun m => by
    rw [T.truncationTriangles_eq_manifoldBoundary hM, ← hb, ← Canon.image_manifoldBoundary e,
      e.injective.mem_set_image]
  have hBc : IsClosed B := hb ▸ Canon.isClosed_manifoldBoundary
  -- points of an exterior off the tori
  have hopen : ∀ x : E, x ∉ B → x.1 ∈ interior E := by
    intro x hx
    refine mem_interior.2 ⟨(⋃ i ∈ S, t i '' {p | ‖p.2‖ ≤ 1})ᶜ, ?_, ?_, ?_⟩
    · exact compl_subset_compl.2 (iUnion₂_mono fun i _ =>
        image_mono fun p (hp : ‖p.2‖ < 1) => show ‖p.2‖ ≤ 1 from hp.le)
    · refine (S.toFinite.isClosed_biUnion fun i _ => (IsCompact.image ?_
        (ht i).continuous).isClosed).isOpen_compl
      rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 by ext p; simp]
      exact isCompact_univ.prod (isCompact_closedBall _ _)
    · intro hmem
      obtain ⟨i, hi, p, hp, hpx⟩ := mem_iUnion₂.1 hmem
      rcases lt_or_eq_of_le (show ‖p.2‖ ≤ 1 from hp) with hlt | heq
      · exact x.2 (mem_iUnion₂.2 ⟨i, hi, p, hlt, hpx⟩)
      · exact hx ⟨i, hi, p, heq, hpx⟩
  -- a component without boundary is one of the space
  have hcomp : ∀ x : E, Disjoint (connectedComponent x) B →
      connectedComponent x.1 = Subtype.val '' connectedComponent x := by
    intro x hx
    obtain ⟨Q, hQ, hxQ, hQB⟩ := exists_isClopen_disjoint hBc hx
    have hQ' : IsClopen (Subtype.val '' Q : Set X) := by
      refine ⟨hEc.isClosedEmbedding_subtypeVal.isClosedMap _ hQ.isClosed, ?_⟩
      obtain ⟨W, hW, hWQ⟩ := isOpen_induced_iff.1 hQ.isOpen
      have hQW : Subtype.val '' Q = W ∩ interior E := by
        ext y
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(hWQ.symm ▸ hq : q ∈ Subtype.val ⁻¹' W),
            hopen q (disjoint_left.1 hQB hq)⟩
        · rintro ⟨hyW, hy⟩
          exact ⟨⟨y, interior_subset hy⟩, hWQ ▸ hyW, rfl⟩
      rw [hQW]
      exact hW.inter isOpen_interior
    have hsub : connectedComponent x.1 ⊆ E := fun y hy => by
      obtain ⟨q, -, rfl⟩ := hQ'.connectedComponent_subset ⟨x, hxQ, rfl⟩ hy
      exact q.2
    refine Subset.antisymm (fun y hy => ⟨⟨y, hsub hy⟩, ?_, rfl⟩) ?_
    · refine IsPreconnected.subset_connectedComponent ?_ mem_connectedComponent
        (s := (Subtype.val ⁻¹' connectedComponent x.1 : Set E)) hy
      exact IsPreconnected.preimage_of_isClosedMap isPreconnected_connectedComponent
        Subtype.val_injective hEc.isClosedEmbedding_subtypeVal.isClosedMap
        (by rwa [Subtype.range_coe])
    · exact (isPreconnected_connectedComponent.image _
        continuous_subtype_val.continuousOn).subset_connectedComponent
          ⟨x, mem_connectedComponent, rfl⟩
  have htube : ∀ i, IsPreconnected (range (t i)) := fun i =>
    have : PreconnectedSpace Circle :=
      (Function.Surjective.connectedSpace Circle.exp_surjective
        Circle.exp.continuous).toPreconnectedSpace
    isPreconnected_range (ht i).continuous
  let F : {C : ConnectedComponents M //
      ∀ x : M, ConnectedComponents.mk x = C → x ∉ T.truncationTriangles} → ConnectedComponents X :=
    fun C => (continuous_subtype_val.comp e.continuous).connectedComponentsMap C.1
  have hfree : ∀ m, (∀ x : M, ConnectedComponents.mk x = ConnectedComponents.mk m →
      x ∉ T.truncationTriangles) → Disjoint (connectedComponent (e m)) B := fun m hm => by
    refine disjoint_left.2 fun y hy hyB => hm (e.symm y) ?_ ((htri _).2 (by simpa using hyB))
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have := e.symm.continuous.image_connectedComponent_subset (e m) (mem_image_of_mem _ hy)
    simpa using this
  have hbij : Function.Bijective fun C => (⟨F C, fun i hi z hz => by
      obtain ⟨m, hm⟩ := ConnectedComponents.surjective_coe C.1
      have hFC : F C = ConnectedComponents.mk (e m).1 := by simp only [F, ← hm]; rfl
      rw [hFC, ConnectedComponents.coe_eq_coe'] at hz
      have hall := (htube i).subset_connectedComponent (x := t i z) ⟨z, rfl⟩
        (show t i (1, 0) ∈ range (t i) from ⟨_, rfl⟩)
      rw [← connectedComponent_eq hz, hcomp _ (hfree m fun x hx => C.2 x (hx.trans hm))] at hall
      obtain ⟨q, -, hq⟩ := hall
      exact q.2 (mem_iUnion₂.2 ⟨i, hi, (1, 0), by simp, hq.symm⟩)⟩ :
      {C : ConnectedComponents X // ∀ i ∈ S, ∀ z, ConnectedComponents.mk (t i z) ≠ C}) := by
    refine ⟨?_, ?_⟩
    · intro C C' hCC
      obtain ⟨m, hm⟩ := ConnectedComponents.surjective_coe C.1
      obtain ⟨m', hm'⟩ := ConnectedComponents.surjective_coe C'.1
      have hF : ConnectedComponents.mk (e m).1 = ConnectedComponents.mk (e m').1 := by
        have := congrArg Subtype.val hCC
        simp only [F, ← hm, ← hm'] at this
        exact this
      have hmem := ConnectedComponents.coe_eq_coe'.1 hF
      rw [hcomp _ (hfree m' fun x hx => C'.2 x (hx.trans hm'))] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      obtain rfl : q = e m := Subtype.ext hqe
      refine Subtype.ext (hm.symm.trans (Eq.trans (ConnectedComponents.coe_eq_coe'.2 ?_) hm'))
      simpa using e.symm.continuous.image_connectedComponent_subset (e m') (mem_image_of_mem _ hq)
    · rintro ⟨C, hC⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      have hxE : connectedComponent x ⊆ E := fun y hy hy' => by
        obtain ⟨i, hi, p, -, rfl⟩ := mem_iUnion₂.1 hy'
        exact hC i hi p (ConnectedComponents.coe_eq_coe'.2 hy)
      refine ⟨⟨ConnectedComponents.mk (e.symm ⟨x, hxE mem_connectedComponent⟩), fun m hm hmT => ?_⟩,
        Subtype.ext ?_⟩
      · obtain ⟨i, hi, p, -, hp⟩ := (htri m).1 hmT
        refine hC i hi p (ConnectedComponents.coe_eq_coe'.2 ?_)
        have := (continuous_subtype_val.comp e.continuous).image_connectedComponent_subset
          (e.symm ⟨x, hxE mem_connectedComponent⟩)
          (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 hm))
        simpa [hp] using this
      · show ConnectedComponents.mk (e (e.symm _)).1 = _
        rw [e.apply_symm_apply]
  exact Nat.card_eq_of_bijective _ hbij

end TuraevViro.GluedTetrahedra

end
