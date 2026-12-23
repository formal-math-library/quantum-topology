/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMap
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.StrandSpots

/-!
# The segments of a normal diagram in the triangles

In the coordinates of the triangle of a spot the segment of the spot is an arc from the side of the
spot to that of the spot at its other end. These arcs cover the shadow and meet only at their ends,
where the spots are glued.

## Main definitions

* `Canon.IdealTriangulation.SpotSegments`

## Main results

* `Canon.IdealTriangulation.IsNormalWithColour.nonempty_spotSegments`
* `Canon.MarkedSurface.exists_shiftBoxes_avoiding`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface}

/-- Boxes at the marked points can be chosen away from a closed set without marked points. -/
theorem MarkedSurface.exists_shiftBoxes_avoiding (hS : S.BoundaryMarked) {A : Set S.carrier}
    (hA : IsClosed A) (hm : ∀ p ∈ S.marked, p ∉ A) :
    ∃ B : ShiftBoxes S, ∀ x ∈ A, B.slide x = x := by
  obtain ⟨U, hU, hd⟩ := S.marked.finite_toSet.t2_separation
  choose B hB using fun p : S.marked => exists_boundaryBox (hS p.2)
    ((hU p.1).2.inter hA.isOpen_compl) ⟨(hU p.1).1, hm p.1 p.2⟩
  have hdisj : Pairwise fun p q => Disjoint (B p).nbhd (B q).nbhd := fun p q hne =>
    (hd p.2 q.2 fun e => hne (Subtype.ext e)).mono ((hB p).trans inter_subset_left)
      ((hB q).trans inter_subset_left)
  refine ⟨⟨B, hdisj, fun p q hq hqp => ?_⟩, fun x hx => ?_⟩
  · by_contra hne
    exact Set.disjoint_left.1 (hdisj (i := ⟨q, hq⟩) (j := p) fun e => hne (congrArg Subtype.val e))
      (B ⟨q, hq⟩).mem_nbhd hqp
  · exact ShiftBoxes.slide_eq_self _ fun p hp => absurd hx ((hB p) hp).2

/-- The segments of a colouring in the coordinates of the triangles: for each spot an arc in the
triangle of its side, from that side to the side of the spot at its other end. Their images cover
the shadow; two of them meet only at glued ends. -/
structure IdealTriangulation.SpotSegments (T : IdealTriangulation S)
    (c : Fin T.numFaces × Fin 3 → ℕ) (hc : T.gluing.IsCornerData fun k => (c k : ℤ))
    (X : Set S.carrier) where
  /-- The point under a spot. -/
  point : Spot c → S.carrier
  /-- The arc of a spot. -/
  arc : Spot c → ℝ → EuclideanPlane
  face_otherEnd : ∀ q, (otherEnd c q).1.1 = q.1.1
  side_ne : ∀ q, (otherEnd c q).1.2 ≠ q.1.2
  isFaceArc : ∀ q, IsFaceArc (arc q)
  arc_zero_mem : ∀ q, arc q 0 ∈ stdTriangleSide q.1.2
  arc_one_mem : ∀ q, arc q 1 ∈ stdTriangleSide (otherEnd c q).1.2
  face_arc_zero : ∀ q, T.face q.1.1 (arc q 0) = point q
  face_arc_one : ∀ q, T.face q.1.1 (arc q 1) = point (otherEnd c q)
  point_glueSpot : ∀ q, point (glueSpot hc q) = point q
  eq_or_eq_glueSpot : ∀ {q r}, point r = point q → r = q ∨ r = glueSpot hc q
  image_otherEnd : ∀ q, arc (otherEnd c q) '' Icc 0 1 = arc q '' Icc 0 1
  cover : X = ⋃ q, (fun s => T.face q.1.1 (arc q s)) '' Icc 0 1
  eq_of_apply_eq : ∀ {q r : Spot c} {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    T.face q.1.1 (arc q s) = T.face r.1.1 (arc r t) → (r = q ∧ t = s) ∨ r = otherEnd c q

namespace IdealTriangulation

variable {T : IdealTriangulation S} {α : Skein.Tangle S.punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

/-- A normal diagram with a colouring has segments for the spots. -/
theorem IsNormalWithColour.nonempty_spotSegments (h : T.IsNormalWithColour α c) :
    Nonempty (T.SpotSegments c h.isCornerData α.surfaceShadow) := by
  classical
  obtain ⟨G, Tp, π, β, htri, hG, hn⟩ := h.exists_isNormal
  obtain ⟨K, ψ, E, hK⟩ := SurfaceGluing.exists_pieces_over_faces htri hG
  obtain ⟨K', E', place, h₁, h₂, h₃, h₄, h₅, -, h₇⟩ := hn.exists_sidePlaces htri hG h
  -- the pieces and edges of the places are those of the lifts
  obtain ⟨v₀, hv₀⟩ : stdTriangleInterior.Nonempty :=
    ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      norm_num [stdTriangleInterior]⟩
  have hopen : ∀ f, (G.proj (K f) (ψ f v₀) : S.carrier) ∈ T.openFace f := fun f =>
    ⟨v₀, hv₀, ((hK f).2.1 v₀ (stdTriangleInterior_subset_truncatedTriangle hv₀)).symm⟩
  have hoff : ∀ {f} {x : S.carrier}, x ∈ T.openFace f → x ∉ T.skeleton := fun {f} {x} hx =>
    (T.disjoint_openFace_skeleton f).notMem_of_mem_left hx
  have hsame : ∀ {f g} {x : S.carrier}, x ∈ T.openFace f → x ∈ T.openFace g → f = g := by
    rintro f g _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact (T.eq_of_face_eq_interior (stdTriangleInterior_subset hz) hw e.symm).1
  obtain rfl : K' = K := Equiv.ext fun f => by
    obtain ⟨x, hx⟩ := h₅ f
    obtain ⟨g, hg⟩ := SurfaceGluing.exists_face_over htri hG (K' f)
    have hfg : f = g := hsame hx (hg x (hoff hx))
    obtain ⟨f', hf'⟩ := K.surjective (K' f)
    have key : ∀ k (hk : k = K' f) (y : (G.piece k).punctured),
        (G.proj k y : S.carrier) ∉ T.skeleton → (G.proj k y : S.carrier) ∈ T.openFace g := by
      rintro k rfl y hy
      exact hg y hy
    rw [show f' = f from hfg ▸ hsame (hopen f') (key _ hf' _ (hoff (hopen f')))] at hf'
    exact hf'.symm
  obtain rfl : E' = E := by
    funext f
    obtain ⟨-, f₀, -⟩ := (SurfaceGluing.exists_edge_or_offCut (Tp := Tp) (K' f) (ψ f v₀)).resolve_left
      fun ⟨e, he⟩ => hoff (hopen f)
        (.inr (mem_iUnion.2 ⟨_, SurfaceGluing.proj_mem_inner hG he⟩))
    obtain ⟨d, hd⟩ := h₂ f f₀
    obtain ⟨d', hd'⟩ := (hK f).2.2.2 f₀
    refine Equiv.ext fun m => ?_
    have hshift : ∀ m, E' f m = E f (m + (d - d')) := fun m => by
      rw [hd, hd', add_assoc, sub_add_cancel]
    by_cases hδ : d - d' = 0
    · rw [hshift, hδ, add_zero]
    exfalso
    have hside : ∀ m, T.side f (m + (d - d')) = T.side f m := fun m => by
      rw [← h₁ f m, hshift, ((hK f).2.2.1 _).1]
    have hall : ∀ m, T.side f m = T.side f 0 := by
      have h0 := hside 0
      have h2 := hside (d - d')
      rw [zero_add] at h0
      intro m
      have hm : ∀ δ m : Fin 3, δ ≠ 0 → m = 0 ∨ m = δ ∨ m = δ + δ := by decide
      rcases hm _ m hδ with rfl | rfl | rfl
      exacts [rfl, h0, h2.trans h0]
    have hle : ({p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = T.side f 0}).ncard ≤ 2 := by
      rcases (T.edge (T.side f 0)).isInterior_or_isBoundary with hi | hb
      exacts [(T.ncard_interior _ hi).le, (T.ncard_boundary _ hb).trans_le one_le_two]
    have h3 : (range fun m : Fin 3 => (f, m)).ncard = 3 := by
      rw [← image_univ, ncard_image_of_injective _ (Prod.mk_right_injective f), ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have := ncard_le_ncard (s := range fun m : Fin 3 => (f, m))
      (t := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = T.side f 0})
      (by rintro _ ⟨m, rfl⟩; exact hall m) (toFinite _)
    omega
  let P : SurfaceGluing.SideCoordinates G T Tp π β c :=
    ⟨K', E', place, h₁, h₂, fun k d hkd p q e => congrArg Prod.fst
      (h₃ k (nextSide d) (Ne.symm hkd.2) hkd.1.symm p q e), h₄, h₇⟩
  -- the lifted arcs
  choose u hu hud hucov huend using fun f =>
    hn.exists_liftedFaceArcs htri hG (hK f).1 (hK f).2.1 (hK f).2.2.1
  have hend : ∀ q : Spot c, ∃ p : (β (K' q.1.1)).End,
      P.spotEnd q = ⟨K' q.1.1, p⟩ ∧ u q.1.1 p.1 (endTime p.2) ∈ stdTriangleSide q.1.2 ∧
      T.face q.1.1 (u q.1.1 p.1 (endTime p.2)) = (P.spotPoint q : S.carrier) := fun q => by
    refine ⟨_, rfl, ?_⟩
    set p := (place q.1 ⟨sideCount c q.1 - 1 - q.2, by
      have := q.2.2; simp only [sideCount]; omega⟩) with hp
    obtain ⟨m, s, hs, hm, hus, hpt⟩ := huend q.1.1 p.1.1 p.1.2
    obtain rfl : q.1.2 = m := (E' q.1.1).injective (p.2.symm.trans hm)
    exact ⟨hus ▸ (sidePath_image _).subset (mem_image_of_mem _ hs), by rw [hus]; exact hpt⟩
  choose e he hemem hept using hend
  have hflip : ∀ q, (otherEnd c q).1.1 = q.1.1 ∧
      (⟨K' (otherEnd c q).1.1, e (otherEnd c q)⟩ : Σ k, (β k).End) =
        ⟨K' q.1.1, ((e q).1, !(e q).2)⟩ := fun q => by
    have h' := (he (otherEnd c q)).symm.trans ((P.spotEnd_otherEnd q).trans (congrArg SurfaceGluing.flipEnd (he q)))
    exact ⟨K'.injective (congrArg Sigma.fst h'), h'⟩
  let w : Spot c → ℝ → EuclideanPlane := fun q =>
    bif (e q).2 then fun t => u q.1.1 (e q).1 (1 - t) else u q.1.1 (e q).1
  have hwarc : ∀ q, IsFaceArc (w q) := fun q => by
    simp only [w]
    cases (e q).2
    exacts [hu _ _, (hu _ _).reverse]
  have hw0 : ∀ q, w q 0 = u q.1.1 (e q).1 (endTime (e q).2) := fun q => by
    simp only [w]
    cases (e q).2 <;> simp [endTime]
  -- transport along the other end
  have key : ∀ q, ∀ (f : Fin T.numFaces), f = q.1.1 → ∀ (p : (β (K' f)).End),
      (⟨K' f, p⟩ : Σ k, (β k).End) = ⟨K' q.1.1, ((e q).1, !(e q).2)⟩ →
      u f p.1 (endTime p.2) = w q 1 := by
    rintro q _ rfl p hp
    obtain rfl := eq_of_heq (Sigma.mk.inj hp).2
    simp only [w]
    cases (e q).2 <;> simp [endTime]
  have hw1 : ∀ q, w q 1 = u (otherEnd c q).1.1 (e (otherEnd c q)).1
      (endTime (e (otherEnd c q)).2) := fun q => (key q _ (hflip q).1 _ (hflip q).2).symm
  have himg : ∀ q, w q '' Icc 0 1 = u q.1.1 (e q).1 '' Icc 0 1 := fun q => by
    simp only [w]
    cases (e q).2
    · rfl
    · rw [cond_true, ← image_image (g := u q.1.1 (e q).1) (f := fun t : ℝ => 1 - t)]
      simp
  refine ⟨{
    point := fun q => P.spotPoint q
    arc := w
    face_otherEnd := fun q => (hflip q).1
    side_ne := fun q hq => ?_
    isFaceArc := hwarc
    arc_zero_mem := fun q => (hw0 q) ▸ hemem q
    arc_one_mem := fun q => (hw1 q) ▸ hemem _
    face_arc_zero := fun q => by rw [hw0 q, hept q]
    face_arc_one := fun q => by
      refine Eq.trans ?_ (hept (otherEnd c q))
      rw [hw1 q]
      exact congrArg (fun g => T.face g (u (otherEnd c q).1.1 (e (otherEnd c q)).1
        (endTime (e (otherEnd c q)).2))) (hflip q).1.symm
    point_glueSpot := fun q => congrArg Subtype.val (P.spotPoint_glueSpot _ q)
    eq_or_eq_glueSpot := fun {q r} e =>
      P.eq_or_eq_glueSpot_of_spotPoint_eq hG h.isCornerData hn htri (Subtype.ext e)
    image_otherEnd := fun q => by
      rw [himg, himg]
      have hq := hflip q
      have key' : ∀ (f : Fin T.numFaces), f = q.1.1 → ∀ p : (β (K' f)).End,
          (⟨K' f, p⟩ : Σ k, (β k).End) = ⟨K' q.1.1, ((e q).1, !(e q).2)⟩ →
          u f p.1 '' Icc 0 1 = u q.1.1 (e q).1 '' Icc 0 1 := by
        rintro _ rfl p hp
        obtain rfl := eq_of_heq (Sigma.mk.inj hp).2
        rfl
      exact key' _ hq.1 _ hq.2
    cover := ?_
    eq_of_apply_eq := ?_ }⟩
  · obtain ⟨k, l, hkl, hk, hl⟩ := (hwarc q).exists_sides
    have huniq : ∀ {z : EuclideanPlane} {k l : Fin 3}, z ∈ stdTriangleSide k →
        z ∈ stdTriangleSide l → k = l := fun hk hl => by_contra fun hne =>
      (disjoint_stdTriangleSide hne).notMem_of_mem_left hk hl
    exact hkl ((huniq hk (hw0 q ▸ hemem q)).trans
      (hq.symm.trans (huniq (hw1 q ▸ hemem (otherEnd c q)) hl)))
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun q => ?_)
    · obtain ⟨z, hz, f, rfl⟩ : ∃ z ∈ stdTriangle, ∃ f, T.face f z = x := by
        rcases T.cover x with hm | ⟨i, hi⟩ | ⟨f, z, hz, hzx⟩
        · exact absurd hm (α.surfaceShadow_notMem_marked hx)
        · obtain ⟨⟨f, k⟩, hfk⟩ := nonempty_of_ncard_ne_zero
            (s := {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}) (by
              rcases (T.edge i).isInterior_or_isBoundary with hi' | hb
              · rw [T.ncard_interior _ hi']; norm_num
              · rw [T.ncard_boundary _ hb]; norm_num)
          obtain ⟨z, hz, hzx⟩ := (T.face_side f k).surjOn (by rwa [show T.side f k = i from hfk])
          exact ⟨z, stdTriangleSide_subset k hz, f, hzx⟩
        · exact ⟨z, stdTriangleInterior_subset hz, f, hzx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hucov f).subset ⟨hz, hx⟩)
      obtain ⟨q, hq⟩ := P.spotEnd_surjective ⟨K' f, (i, false)⟩
      rw [he q] at hq
      obtain rfl : q.1.1 = f := K'.injective (congrArg Sigma.fst hq)
      have : (e q).1 = i := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hq).2)
      rw [← this, ← himg] at hi
      obtain ⟨s, hs, hsz⟩ := hi
      exact mem_iUnion.2 ⟨q, s, hs, congrArg _ hsz⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ((hucov q.1.1).superset (mem_iUnion.2 ⟨_, himg q ▸ mem_image_of_mem _ hs⟩)).2
  · intro q r s t hs ht heq
    have hsint := (hwarc q).mapsTo hs
    obtain ⟨hf, hz⟩ := T.eq_of_face_eq_interior ((hwarc r).mapsTo_stdTriangle ht) hsint heq.symm
    obtain ⟨⟨g, n⟩, j⟩ := r
    obtain rfl : g = q.1.1 := hf
    have hi : (e ⟨(q.1.1, n), j⟩).1 = (e q).1 := by
      by_contra hne
      exact (hud q.1.1 hne).notMem_of_mem_left
        (himg ⟨(q.1.1, n), j⟩ ▸ mem_image_of_mem _ ht)
        (by
          show _ ∈ u q.1.1 (e q).1 '' Icc 0 1
          rw [← himg, hz]
          exact mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    rcases Bool.eq_or_eq_not (e ⟨(q.1.1, n), j⟩).2 (e q).2 with hb | hb
    · obtain hr : (⟨(q.1.1, n), j⟩ : Spot c) = q := P.spotEnd_injective (by
        rw [he, he, show e ⟨(q.1.1, n), j⟩ = e q from Prod.ext hi hb])
      refine .inl ⟨hr, ?_⟩
      rw [hr] at hz
      exact (hwarc q).injOn ht (Ioo_subset_Icc_self hs) hz
    · refine .inr (P.spotEnd_injective ?_)
      rw [he, P.spotEnd_otherEnd, he, show e ⟨(q.1.1, n), j⟩ = ((e q).1, !(e q).2) from
        Prod.ext hi hb]
      rfl

end IdealTriangulation

end Canon

end
