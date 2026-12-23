/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles

/-!
# What a collar shares with the squeezed book

Away from its inner end a collar meets neither the squeezed book nor another collar.  The middles
of its tetrahedra on the inner end are vertices and middles of the squeezed book, and two vertices
are its own.

## Main results

* `FieldTheoryResults.CutExterior.Layout.sigma_eq_of_notMem_collarInner`: the collars are apart there.
* `FieldTheoryResults.CutExterior.Layout.mem_cutVertices_iff`, `mem_cutEdgeCentres_iff`,
  `mem_cutFaceCentres_iff`: the common middles are those on the inner end.
* `FieldTheoryResults.CutExterior.Layout.card_vertexPoints_filter_collarInner`: the two vertices of its own.
-/

open Set Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT.OpenBook
  DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem
open scoped Classical

noncomputable section

namespace FieldTheoryResults.PinchCollar.Segment

variable {n : ℕ} (s : Segment n) (w : List (Fin (n - 1) × Bool))

/-- A vertex of the collar lies over a vertex of a triangle. -/
theorem exists_doubleTri_vertex (t : Fin ((s.doublePattern w).collarSystem id).card) (i : Fin 4) :
    ∃ d p, (((s.doublePattern w).collarSystem id).cell t (stdSimplex.vertex i)).1.1 =
      s.doubleTri w d (stdSimplex.vertex p) := by
  rcases s.exists_cornerNumber_eq w t with ⟨h, v, rfl⟩ | ⟨j, b, e, rfl⟩
  · exact ⟨s.halfCell h, _, (congrArg Prod.fst (s.cell_halfCorner w h v _)).trans
      (congrArg (s.doubleTri w _) (stdSimplex.map_vertex _ i))⟩
  · exact ⟨((j, .inl b), e), _, (congrArg Prod.fst (s.cell_slitCorner w j b e _)).trans
      (congrArg (s.doubleTri w _) (stdSimplex.map_vertex _ i))⟩

/-- A named edge is off the inner end. -/
theorem edgePoint_height_ne_zero (x : s.EdgeName) : (s.edgePoint w x).1.2 ≠ 0 := by
  have h : (s.edgePoint w x).1.2 = _ := congrArg Prod.fst (s.weights_edgePoint w x)
  rw [h]
  rcases x with v | ⟨h, u⟩ | ⟨g, u⟩ <;> first | (cases u <;> simp) | simp

/-- A named face is off the inner end. -/
theorem facePoint_height_ne_zero (x : s.FaceName) : (s.facePoint w x).1.2 ≠ 0 := by
  have h : (s.facePoint w x).1.2 = _ := congrArg Prod.fst (s.weights_facePoint w x)
  rw [h]
  rcases x with d | h | ⟨h, u⟩ | ⟨g, u⟩ <;> first | (cases u <;> simp) | simp

end FieldTheoryResults.PinchCollar.Segment

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- The inner end of the collar of a coupon. -/
abbrev collarInner (c : Fin L.coupons) : Set ((L.segment c).doublePattern w).Space :=
  {v | v.1.2 = 0}

/-- **Away from the inner ends the collars are apart.** -/
theorem sigma_eq_of_notMem_collarInner {c c' : Fin L.coupons}
    {v : ((L.segment c).doublePattern w).Space} {v' : ((L.segment c').doublePattern w).Space}
    (hv : v ∉ L.collarInner c) (h : L.collar c v = L.collar c' v') :
    (⟨c, v⟩ : Σ c, ((L.segment c).doublePattern w).Space) = ⟨c', v'⟩ := by
  rcases eq_or_ne c' c with rfl | hc
  · rcases (L.segment c').eq_or_pinched (fun y hy => L.mem_rects_iff c' y hy) h with e | ⟨hp, -⟩
    · rw [e]
    · exact absurd hp.1 hv
  · exact absurd ((L.segment c).pinched_of_apart (fun y hy => L.mem_rects_iff c y hy)
      (fun y hy => L.mem_rects_iff c' y hy) (L.apart c c' (Ne.symm hc)) h).1.1 hv

/-- The side of an inner copy is the side of its free face of the squeezed book. -/
theorem collar_innerSide (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) (l : Fin 3) :
    L.collar c ((L.segment c).innerSide w d l) =
      L.cutIncl (L.cutPart.sideCentre (L.seamFace c d) l) := by
  refine (L.cutIncl_seamFace c d _).symm.trans (congrArg L.cutIncl ?_)
  unfold Orbifold.faceMapping sideCentre edgeCentre
  refine congrArg _ ?_
  rw [← map_edgeMiddle, ← map_edgeMiddle, edgeMiddle]
  exact congrArg
    (fun g => stdSimplex.map (L.seamFace c d).2.succAbove (stdSimplex.map l.succAbove g))
    ((stdSimplex.map_id_apply _).symm.trans (congrArg
      (fun g => stdSimplex.map g stdSimplex.barycenter) (funext fun a => by fin_cases a <;> rfl)))

/-- The middle of an inner copy is that of its free face of the squeezed book. -/
theorem collar_innerMiddle (c : Fin L.coupons) (d : (L.segment c).Cell × Bool) :
    L.collar c ((L.segment c).innerMiddle w d) =
      L.cutIncl (L.cutPart.faceCentre (L.seamFace c d).1 (L.seamFace c d).2) :=
  (L.cutIncl_seamFace c d _).symm

/-- What a collar has in the squeezed book is on its inner end. -/
theorem mem_collarInner_of_mem_image {c : Fin L.coupons}
    {v : ((L.segment c).doublePattern w).Space} {S : Finset L.squeezedSet}
    (h : L.collar c v ∈ S.image L.cutIncl) : v ∈ L.collarInner c := by
  obtain ⟨x, -, e⟩ := Finset.mem_image.1 h
  exact (L.collar_mem_squeezedSet_iff c v).1 (e ▸ x.2)

/-- **The common vertices are those on the inner end.** -/
theorem mem_cutVertices_iff (c : Fin L.coupons) {v : ((L.segment c).doublePattern w).Space}
    (hv : v ∈ (L.collarOf c).vertexPoints) :
    L.collar c v ∈ L.cutPart.vertexPoints.image L.cutIncl ↔ v ∈ L.collarInner c := by
  refine ⟨L.mem_collarInner_of_mem_image, fun h0 => ?_⟩
  obtain ⟨t, i, rfl⟩ := (L.collarOf c).mem_vertexPoints.1 hv
  obtain ⟨d, p, hp⟩ := (L.segment c).exists_doubleTri_vertex w t i
  have e : (L.collarOf c).cell t (stdSimplex.vertex i) =
      ((L.segment c).doublePattern w).inner ((L.segment c).doubleTri w d (stdSimplex.vertex p)) :=
    Subtype.ext (Prod.ext hp h0)
  rw [e, ← L.cutIncl_seamFace c d]
  refine Finset.mem_image_of_mem _ (L.cutPart.mem_vertexPoints.2 ⟨(L.seamFace c d).1,
    (L.seamFace c d).2.succAbove p, ?_⟩)
  exact congrArg _ (stdSimplex.map_vertex _ p).symm

/-- **The common middles of edges are those on the inner end.** -/
theorem mem_cutEdgeCentres_iff (c : Fin L.coupons) {v : ((L.segment c).doublePattern w).Space}
    (hv : v ∈ (L.collarOf c).edgeCentres) :
    L.collar c v ∈ L.cutPart.edgeCentres.image L.cutIncl ↔ v ∈ L.collarInner c := by
  refine ⟨L.mem_collarInner_of_mem_image, fun h0 => ?_⟩
  rcases ((L.segment c).mem_edgeCentres_iff w v).1 hv with ⟨x, rfl⟩ | ⟨d, l, rfl⟩
  · exact absurd h0 ((L.segment c).edgePoint_height_ne_zero w x)
  · rw [L.collar_innerSide c d l]
    exact Finset.mem_image_of_mem _ (L.cutPart.sideCentre_mem _ l)

/-- **The common middles of faces are those on the inner end.** -/
theorem mem_cutFaceCentres_iff (c : Fin L.coupons) {v : ((L.segment c).doublePattern w).Space}
    (hv : v ∈ (L.collarOf c).faceCentres) :
    L.collar c v ∈ L.cutPart.faceCentres.image L.cutIncl ↔ v ∈ L.collarInner c := by
  refine ⟨L.mem_collarInner_of_mem_image, fun h0 => ?_⟩
  rcases ((L.segment c).mem_faceCentres_iff w v).1 hv with ⟨x, rfl⟩ | ⟨d, rfl⟩
  · exact absurd h0 ((L.segment c).facePoint_height_ne_zero w x)
  · rw [L.collar_innerMiddle c d]
    exact Finset.mem_image_of_mem _ (L.cutPart.mem_faceCentres.2 ⟨_, _, rfl⟩)

/-- **A collar has two vertices of its own.** -/
theorem card_vertexPoints_filter_collarInner (c : Fin L.coupons) :
    ((L.collarOf c).vertexPoints.filter fun v => v ∉ L.collarInner c).card = 2 := by
  refine Eq.trans ?_ ((L.segment c).card_vertexPoints_notMem_inner w)
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  refine congrArg Set.ncard (Set.ext fun v => and_congr_right fun _ => not_congr ⟨fun h =>
    ⟨v.1.1, Subtype.ext (Prod.ext rfl (Eq.symm h))⟩, ?_⟩)
  rintro ⟨z, rfl⟩
  rfl

end FieldTheoryResults.CutExterior.Layout

end
