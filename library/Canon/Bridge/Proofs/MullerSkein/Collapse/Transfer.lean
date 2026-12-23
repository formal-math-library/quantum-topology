/-
Edge links of two triangulations of a marked surface that differ by an isotopy.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleInverse
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# Edge links of isotopic triangulations

When the faces of one triangulation of a marked surface are those of another moved by a
continuous family of maps which fixes the marked points and keeps their complement, from the
identity, the two triangulations have the same edge links.

## Main results

* `Surface.IdealTriangulation.exists_isArcHomotopic_edge`: the side of a face runs along an edge;
* `Surface.IdealTriangulation.isEdgeLink_of_motion`: the transfer of edge links.
-/

noncomputable section

open Set
open scoped Manifold

namespace Surface.IdealTriangulation

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {F E : Type*} {T : IdealTriangulation M.punctured F E}

/-- A side of a face of the other part of the library runs along its edge in one of the two directions. -/
theorem exists_isArcHomotopic_edge {T' : Canon.IdealTriangulation M} (G : Fin T'.numFaces)
    (k : Fin 3) :
    ∃ b : Bool, IsArcHomotopic (fun t => T'.face G (Canon.sidePath k t))
      fun t => (T'.edge (T'.side G k)).toFun (bif b then 1 - t else t) :=
  (T'.edge (T'.side G k)).exists_isArcHomotopic
    ((T'.face_continuousOn G).comp (Canon.continuous_sidePath k).continuousOn
      fun _ ht => Canon.sidePath_mem_stdTriangle k ht)
    ((T'.face_side G k).injOn.comp (Canon.sidePath_injective k).injOn
      fun _ ht => Canon.sidePath_image k ▸ mem_image_of_mem _ ht)
    (by rw [← image_image (T'.face G), Canon.sidePath_image]; exact (T'.face_side G k).image_eq)

/-- Triangulations of which one is the other moved by a family of maps from the identity, fixed
at the marked points and keeping their complement, have the same edge links. -/
theorem isEdgeLink_of_motion {T₁ : IdealTriangulation M.punctured F E}
    (hside : T.side = T₁.side) {G : ℝ → M.carrier → M.carrier}
    (hG : Continuous fun q : ℝ × M.carrier => G q.1 q.2) (hG0 : ∀ y, G 0 y = y)
    (hGfix : ∀ u, ∀ p ∈ M.marked, G u p = p) (hGmk : ∀ u, ∀ y ∉ M.marked, G u y ∉ M.marked)
    (hmap : ∀ f x, (T₁.faceMap f x : M.carrier) = G 1 (T.faceMap f x))
    {T' T₁' : Canon.IdealTriangulation M} (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
    (hs : ∀ f k, eE (T'.side f k) = T.side (eF f) k)
    (hf : ∀ f, T'.face f = T.markedFace (eF f))
    (eE₁ : Fin T₁'.numEdges ≃ E) (eF₁ : Fin T₁'.numFaces ≃ F)
    (hs₁ : ∀ f k, eE₁ (T₁'.side f k) = T₁.side (eF₁ f) k)
    (hf₁ : ∀ f, T₁'.face f = T₁.markedFace (eF₁ f)) {e : E} {L : Link M}
    (hL : T₁'.IsEdgeLink (eE₁.symm e) L) : T'.IsEdgeLink (eE.symm e) L := by
  obtain ⟨f, k, hfk⟩ := T.side_surjective e
  set A := eF.symm f
  set A₁ := eF₁.symm f
  have hi : eE.symm e = T'.side A k := by
    rw [Equiv.symm_apply_eq, hs, eF.apply_symm_apply, hfk]
  have hi₁ : eE₁.symm e = T₁'.side A₁ k := by
    rw [Equiv.symm_apply_eq, hs₁, eF₁.apply_symm_apply, ← hside, hfk]
  have hG1 : Continuous (G 1) := hG.comp (continuous_const.prodMk continuous_id)
  -- the faces differ by the last map
  have hface : EqOn (T₁'.face A₁) (G 1 ∘ T'.face A) Canon.stdTriangle := by
    refine EqOn.of_subset_closure (fun z hz => ?_) (T₁'.face_continuousOn A₁)
      (hG1.comp_continuousOn (T'.face_continuousOn A))
      Canon.stdTriangleInterior_subset Canon.stdTriangle_subset_closure_interior
    have hm : planeToTriangle z ∈ idealTriangle :=
      planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hz)
    simp only [Function.comp_apply, hf, hf₁, A, A₁, Equiv.apply_symm_apply,
      T.markedFace_of_mem f hm, T₁.markedFace_of_mem f hm, hmap]
  -- the sides are homotopic
  set σ : ℝ → M.carrier := fun t => T'.face A (Canon.sidePath k t)
  set σ₁ : ℝ → M.carrier := fun t => T₁'.face A₁ (Canon.sidePath k t)
  have hσc : ContinuousOn σ (Icc 0 1) := (T'.face_continuousOn A).comp
    (Canon.continuous_sidePath k).continuousOn fun _ ht => Canon.sidePath_mem_stdTriangle k ht
  have hend : ∀ t, t = 0 ∨ t = 1 → σ t ∈ M.marked := fun t ht => by
    obtain ⟨j, hj⟩ : ∃ j, Canon.sidePath k t = Canon.stdTriangleVertex j := by
      rcases ht with rfl | rfl
      · exact ⟨k, by simp [Canon.sidePath]⟩
      · exact ⟨k + 1, by simp [Canon.sidePath]⟩
    simp only [σ, hj, hf, A, T.markedFace_vertex]
    exact T.markedCorner_mem _
  have hσσ₁ : IsArcHomotopic σ σ₁ := by
    refine ⟨fun q => G q.1 (σ q.2), hG.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (hσc.comp continuous_snd.continuousOn fun q hq => hq.2)), fun t _ => hG0 _,
      fun t ht => (hface (Canon.sidePath_mem_stdTriangle k ht)).symm,
      fun u _ => ⟨hGfix u _ (hend 0 (.inl rfl)), hGfix u _ (hend 1 (.inr rfl))⟩,
      fun u _ t ht => hGmk u _ fun hm => ?_⟩
    obtain ⟨w, hw, ew⟩ := (T'.face_side A k).mapsTo
      (Canon.sidePath_image k ▸ mem_image_of_mem _ ht)
    exact (T'.edge (T'.side A k)).notMem_marked w hw (ew ▸ hm)
  obtain ⟨c, hc⟩ := exists_isArcHomotopic_edge (T' := T₁') A₁ k
  obtain ⟨d, hd⟩ := exists_isArcHomotopic_edge (T' := T') A k
  rw [hi₁] at hL
  rw [hi]
  refine ⟨hL.1, fun j => ?_⟩
  obtain ⟨b, hb : IsArcHomotopic (L.curve j) fun t =>
    (T₁'.edge (T₁'.side A₁ k)).toFun (bif b then 1 - t else t)⟩ := hL.2 j
  have h₁ : IsArcHomotopic (fun t => (T₁'.edge (T₁'.side A₁ k)).toFun (bif c then 1 - t else t))
      fun t => (T'.edge (T'.side A k)).toFun (bif d then 1 - t else t) :=
    (hc.symm.trans hσσ₁.symm).trans hd
  rcases eq_or_ne b c with rfl | hne
  · exact ⟨d, hb.trans h₁⟩
  · refine ⟨!d, hb.trans ((h₁.reverse.congr_left fun t _ => ?_).congr_right fun t _ => ?_)⟩
    · cases b <;> cases c <;> simp at hne ⊢
    · cases d <;> simp

end Surface.IdealTriangulation
