/-
The frame that a refinement inherits.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Fans
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Induced

/-!
# The frame of a refinement

A piece is first at the end toward which its edge is first.  Its germs list their triangles as the
germs of the edge do: as the first end, in reverse at the other end, except that the last piece of an
edge takes the listing of the second end at the vertex.

## Main definitions

* `Geometry.SimplicialComplex.IsSurfaceRefinement.subdividedFrame`
-/

open Set Canon HandleCalculus.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E}

/-- The ends of the edge around a piece, in its direction. -/
def carrierEnds (T' T : SimplicialComplex ℝ E) (x y : E) : E × E :=
  Classical.epsilon fun e => IsPiece T' T x y e.1 e.2

/-- The ends of a piece are found. -/
theorem IsPiece.carrierEnds_eq {x y u v : E} (h : IsPiece T' T x y u v) :
    carrierEnds T' T x y = (u, v) :=
  have e := IsPiece.ends_eq (Classical.epsilon_spec
    (p := fun e : E × E => IsPiece T' T x y e.1 e.2) ⟨(u, v), h⟩) h
  Prod.ext e.1 e.2

variable (F : T.GermFrame)

open Classical in
/-- The listing of the triangles of an edge at the germ of a piece `x y` along it. -/
def germListing (T' : SimplicialComplex ℝ E) (x y : E) : Fin 3 → E :=
  if x = (carrierEnds T' T x y).1 ∨ F.isFirst (carrierEnds T' T x y).1 (carrierEnds T' T x y).2 then
    F.side (carrierEnds T' T x y).1 (carrierEnds T' T x y).2
  else fun i => F.side (carrierEnds T' T x y).2 (carrierEnds T' T x y).1 i.rev

open Classical in
/-- The germs at a vertex of valence two of a refinement, from the first end of its edge. -/
def pieceNumbering (T' : SimplicialComplex ℝ E) (w : E) (i : Fin 2) : E :=
  if ({w} : Finset E) ∈ T.faces then nextPoint T' T w (F.pairNumbering w i) w
  else
    let e := Classical.epsilon fun e : E × E => T.IsSingularEdge e.1 e.2 ∧ F.isFirst e.1 e.2 ∧
      w ∈ convexHull ℝ ({e.1, e.2} : Set E) ∧ w ≠ e.1 ∧ w ≠ e.2
    ![nextPoint T' T e.1 e.2 w, nextPoint T' T e.2 e.1 w] i

/-- At a vertex the listing is that of the frame. -/
theorem germListing_vertex {w x v : E} (hp : IsPiece T' T w x w v) :
    germListing F T' w x = F.side w v := by
  simp [germListing, hp.carrierEnds_eq]

/-- Toward the first end the listing is that of the first end. -/
theorem germListing_first {x y u v : E} (hp : IsPiece T' T x y u v) (hF : F.isFirst u v) :
    germListing F T' x y = F.side u v := by
  simp [germListing, hp.carrierEnds_eq, hF]

/-- Inside an edge, toward the second end, the listing of the first end is reversed. -/
theorem germListing_second {x y u v : E} (hp : IsPiece T' T x y u v) (hxu : x ≠ u)
    (hF : ¬F.isFirst u v) : germListing F T' x y = fun i => F.side v u i.rev := by
  simp [germListing, hp.carrierEnds_eq, hxu, hF]

/-- A listing lists the triangles of the edge. -/
theorem germListing_spec {x y u v : E} (hp : IsPiece T' T x y u v) (hs : T.IsSingularEdge u v) :
    Function.Injective (germListing F T' x y) ∧
      ∀ z, T.IsOrderedFace ![u, v, z] ↔ z ∈ Set.range (germListing F T' x y) := by
  by_cases hc : x = u ∨ F.isFirst u v
  · have e : germListing F T' x y = F.side u v := by simp [germListing, hp.carrierEnds_eq, hc]
    rw [e]
    exact F.side_spec u v hs
  · rw [not_or] at hc
    rw [germListing_second F hp hc.1 hc.2]
    refine ⟨(F.side_spec v u hs.symm).1.comp Fin.rev_injective, fun z => ?_⟩
    have e : Set.range (fun i : Fin 3 => F.side v u i.rev) = Set.range (F.side v u) :=
      Function.Surjective.range_comp Fin.rev_surjective (F.side v u)
    rw [e, ← (F.side_spec v u hs.symm).2 z]
    simp only [isOrderedFace_triple, Finset.insert_comm v u]
    tauto

namespace IsSurfaceRefinement

variable (h : IsSurfaceRefinement T' T)

include h

omit F in
/-- The triangle over a piece inside a given one, as a set. -/
theorem triangle_apex {x y u v z : E} (hp : IsPiece T' T x y u v)
    (ht : T.IsOrderedFace ![u, v, z]) :
    ({x, y, apex T' x y u v z} : Finset E) ∈ T'.faces ∧
      ({x, y, apex T' x y u v z} : Finset E).card = 3 ∧
        (({x, y, apex T' x y u v z} : Finset E) : Set E) ⊆
          convexHull ℝ (({u, v, z} : Finset E) : Set E) := by
  obtain ⟨hf, hm⟩ := h.apex_spec hp ht
  obtain ⟨g₁, g₂, g₃, hfR⟩ := isOrderedFace_triple.1 hf
  refine ⟨hfR, card_triple g₁ g₂ g₃, ?_⟩
  rw [range_triple] at hm
  intro a ha
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha ⊢
  rcases ha with rfl | rfl | rfl
  exacts [hm 0, hm 1, hm 2]

/-- The numbering at a point inside a singular edge. -/
theorem pieceNumbering_inner {w : E} (hw : (T'.branches w).Nonempty)
    (hwT : ({w} : Finset E) ∉ T.faces) :
    ∃ u v, T.IsSingularEdge u v ∧ F.isFirst u v ∧ w ≠ u ∧ w ≠ v ∧
      IsPiece T' T w (nextPoint T' T u v w) u v ∧ IsPiece T' T w (nextPoint T' T v u w) v u ∧
        pieceNumbering F T' w = ![nextPoint T' T u v w, nextPoint T' T v u w] ∧
          T'.branches w = {nextPoint T' T u v w, nextPoint T' T v u w} := by
  have hex : ∃ e : E × E, T.IsSingularEdge e.1 e.2 ∧ F.isFirst e.1 e.2 ∧
      w ∈ convexHull ℝ ({e.1, e.2} : Set E) ∧ w ≠ e.1 ∧ w ≠ e.2 := by
    obtain hv | ⟨u, v, huv, hwe, hwu, hwv, -⟩ := h.singleton_mem_or_inner hw
    · exact absurd hv hwT
    by_cases hF : F.isFirst u v
    · exact ⟨(u, v), huv, hF, hwe, hwu, hwv⟩
    · refine ⟨(v, u), huv.symm, ?_, Set.pair_comm u v ▸ hwe, hwv, hwu⟩
      by_contra hF'
      exact hF ((F.isFirst_spec u v huv).2 hF')
  obtain ⟨huv, hF, hwe, hwu, hwv⟩ := Classical.epsilon_spec hex
  obtain ⟨x, hx⟩ := hw
  obtain ⟨a, b, -, hp⟩ := h.isSingularEdge_iff_piece.1 hx
  have hw' := T'.down_closed hp.mem_faces (by simp) (Finset.singleton_nonempty w)
  refine ⟨_, _, huv, hF, hwu, hwv, h.nextPoint_spec huv.pair_mem hw' hwe hwv,
    h.nextPoint_spec huv.symm.pair_mem hw' (Set.pair_comm _ _ ▸ hwe) hwu, ?_,
    (h.branches_inner huv hw' hwe hwu hwv).1⟩
  funext i
  simp only [pieceNumbering, if_neg hwT]

/-- **The frame that a refinement inherits.** -/
def subdividedFrame : T'.GermFrame where
  side x y i := apex T' x y (carrierEnds T' T x y).1 (carrierEnds T' T x y).2 (germListing F T' x y i)
  isFirst x y := F.isFirst (carrierEnds T' T x y).1 (carrierEnds T' T x y).2
  pairNumbering := pieceNumbering F T'
  quadNumbering w i := nextPoint T' T w (F.quadNumbering w i) w
  side_spec x y hxy := by
    obtain ⟨u, v, huv, hp⟩ := h.isSingularEdge_iff_piece.1 hxy
    obtain ⟨hinj, hiff⟩ := germListing_spec F hp huv
    simp only [hp.carrierEnds_eq]
    refine ⟨fun i j e => hinj (h.apex_inj hp ((hiff _).2 ⟨i, rfl⟩) ((hiff _).2 ⟨j, rfl⟩) e),
      fun a => ⟨fun ha => ?_, ?_⟩⟩
    · obtain ⟨z, hz, rfl⟩ := h.exists_apex_eq hp ha
      obtain ⟨i, rfl⟩ := (hiff z).1 hz
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (h.apex_spec hp ((hiff _).2 ⟨i, rfl⟩)).1
  isFirst_spec x y hxy := by
    obtain ⟨u, v, huv, hp⟩ := h.isSingularEdge_iff_piece.1 hxy
    simp only [hp.carrierEnds_eq, hp.symm.carrierEnds_eq]
    exact F.isFirst_spec u v huv
  pair_spec w hw := by
    have hne : (T'.branches w).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    by_cases hwT : ({w} : Finset E) ∈ T.faces
    · have hw' : (T.branches w).ncard = 2 := h.ncard_branches_vertex hwT ▸ hw
      obtain ⟨hr, hc⟩ := F.pair_spec w hw'
      have e : ∀ i, pieceNumbering F T' w i = nextPoint T' T w (F.pairNumbering w i) w := fun i =>
        if_pos hwT
      refine ⟨?_, fun j => ?_⟩
      · rw [(h.branches_vertex hwT).1, ← hr, ← Set.range_comp]
        exact congrArg Set.range (funext e)
      have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i => hr.subset ⟨i, rfl⟩
      have hp : ∀ i, IsPiece T' T w (pieceNumbering F T' w i) w (F.pairNumbering w i) := fun i =>
        e i ▸ h.nextPoint_spec (hs i).pair_mem (h.singleton_mem hwT)
          (subset_convexHull ℝ _ (by simp)) (hs i).1
      simp only [(hp 0).carrierEnds_eq, (hp 1).carrierEnds_eq, germListing_vertex F (hp 0),
        germListing_vertex F (hp 1)]
      obtain ⟨a₁, a₂, a₃⟩ := h.triangle_apex (hp 0) (F.isOrderedFace_side (hs 0) j)
      obtain ⟨b₁, b₂, b₃⟩ := h.triangle_apex (hp 1) (F.isOrderedFace_side (hs 1) j.rev)
      obtain ⟨g₁, g₂, g₃, gf⟩ := isOrderedFace_triple.1 (F.isOrderedFace_side (hs 0) j)
      exact h.sameCorner_lift hwT (hc j) gf (card_triple g₁ g₂ g₃) (by simp) a₁ a₂ (by simp) a₃
        b₁ b₂ (by simp) b₃
    · obtain ⟨u, v, huv, hF, -, hwv, hp, hp', e, hb⟩ := h.pieceNumbering_inner F hne hwT
      refine ⟨by rw [e, hb]; simp [Set.pair_comm], fun j => ?_⟩
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, hp.carrierEnds_eq,
        hp'.carrierEnds_eq, germListing_first F hp hF,
        germListing_second F hp' hwv ((F.isFirst_spec u v huv).1 hF), Fin.rev_rev]
      have hz := F.isOrderedFace_side huv j
      obtain ⟨g₁, g₂, g₃, gf⟩ := isOrderedFace_triple.1 hz
      have hz' : T.IsOrderedFace ![v, u, F.side u v j] :=
        isOrderedFace_triple.2 ⟨g₁.symm, g₃, g₂, Finset.insert_comm u v _ ▸ gf⟩
      obtain ⟨a₁, a₂, a₃⟩ := h.triangle_apex hp hz
      obtain ⟨b₁, b₂, b₃⟩ := h.triangle_apex hp' hz'
      refine h.sameCorner_fan hz hp.left_mem a₁ a₂ (by simp) ?_ b₁ b₂ (by simp) ?_
      · rw [range_triple]
        simpa using a₃
      · rw [range_triple, Set.insert_comm]
        simpa using b₃
  quad_spec w hw := by
    have hwT : ({w} : Finset E) ∈ T.faces := by
      obtain hv | ⟨u, v, huv, hwe, hwu, hwv, hw'⟩ :=
        h.singleton_mem_or_inner (Set.nonempty_of_ncard_ne_zero (by omega : (T'.branches w).ncard ≠ 0))
      · exact hv
      · obtain ⟨e, hne⟩ := h.branches_inner huv hw' hwe hwu hwv
        rw [e, Set.ncard_pair hne] at hw
        omega
    obtain ⟨hr, hc⟩ := F.quad_spec w (h.ncard_branches_vertex hwT ▸ hw)
    refine ⟨?_, fun p q i j hpi hqj => ?_⟩
    · rw [(h.branches_vertex hwT).1, ← hr, ← Set.range_comp]
      rfl
    have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i => hr.subset ⟨i, rfl⟩
    have hp : ∀ i, IsPiece T' T w (nextPoint T' T w (F.quadNumbering w i) w) w
        (F.quadNumbering w i) := fun i =>
      h.nextPoint_spec (hs i).pair_mem (h.singleton_mem hwT) (subset_convexHull ℝ _ (by simp))
        (hs i).1
    simp only [(hp p).carrierEnds_eq, (hp q).carrierEnds_eq, germListing_vertex F (hp p),
      germListing_vertex F (hp q)]
    obtain ⟨a₁, a₂, a₃⟩ := h.triangle_apex (hp p) (F.isOrderedFace_side (hs p) i)
    obtain ⟨b₁, b₂, b₃⟩ := h.triangle_apex (hp q) (F.isOrderedFace_side (hs q) j)
    obtain ⟨g₁, g₂, g₃, gf⟩ := isOrderedFace_triple.1 (F.isOrderedFace_side (hs p) i)
    exact h.sameCorner_lift hwT (hc p q i j hpi hqj) gf (card_triple g₁ g₂ g₃) (by simp) a₁ a₂
      (by simp) a₃ b₁ b₂ (by simp) b₃

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end
