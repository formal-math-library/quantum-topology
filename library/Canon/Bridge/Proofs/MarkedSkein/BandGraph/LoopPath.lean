/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionCurves
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopSegments
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelExists
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.StrandPath
import Canon.Lemmas.MarkedSurface.BandGraph.LiftedLoop
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.BandGraph.Loop

/-!
# The closed path of a loop of a model

A loop of a triangulated model, moved to normal position, runs through the triangles of the
realisation along the strand of its colouring. So the strand path of the colouring is followed by
the loop, and every essential loop follows some closed path of triangles.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.ambientIsotopic_motion`: the moved loop is ambient isotopic.
* `MarkedSurface.TriangulatedModel.exists_strandPath`: the path of a loop of a model.
* `MarkedSurface.exists_followsLoop`: every essential loop follows a closed path.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein TriangleGluing

/-- A crossingless diagram of loops that no slide moves is ambient isotopic to its image at the
end of a motion of the surface without its marked points. -/
theorem MarkedSurface.ShiftBoxes.ambientIsotopic_motion {S : MarkedSurface} (B : ShiftBoxes S)
    {D : CurveDiagram S} (hD : D.IsCrossingless) (hloop : ∀ i, D.isArc i = false)
    (hslide : ∀ x ∈ D.image, B.slide x = x)
    (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) :
    _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier) D.image
      (Subtype.val '' (Φ 1 '' B.slidImage D)) := by
  let F : Fin D.numCurves → ℝ → ℝ → S.carrier := fun i s t =>
    (Φ s (B.slidePunctured D i t) : S.carrier)
  have hdom : ∀ i t, t ∈ paramDomain (D.isArc i) := fun i t => by simp [hloop i, paramDomain]
  have hinn : ∀ i t, t ∈ innerDomain (D.isArc i) := fun i t => by simp [hloop i, innerDomain]
  have hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => F i p.1 p.2) (univ ×ˢ paramDomain (D.isArc i)) := fun i =>
    contMDiff_subtype_val.comp_contMDiffOn (hΦ.comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk
        ((B.contMDiffOn_slidePunctured D i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)))
  have hT : ∀ s, IsTransverseMulticurve S D.isArc fun i => F i s := fun s => by
    have hp := (B.isProperCurveFamily_slidePunctured hD).map (Φ s)
    have hmeet : ∀ i j, ∀ u ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
        F i s u = F j s t → i = j ∧ ∃ k : ℤ, t = u + k := fun i j u _ t _ e => by
      obtain ⟨h1, h2, -⟩ := hp.meet i j u (hdom i u) t (hdom j t) (Subtype.ext e)
      exact ⟨h1, h2⟩
    refine ⟨fun i hi t => congrArg Subtype.val (hp.periodic i hi t),
      fun i => contMDiff_subtype_val.comp_contMDiffOn (hp.contMDiffOn i),
      hp.velocity_ne_zero, fun i hi => absurd hi (by simp [hloop i]),
      fun i t ht => ⟨(𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (hp.isInteriorPoint i t ht),
        (Φ s (B.slidePunctured D i t)).2⟩,
      fun i j u hu t ht e hne => absurd (hmeet i j u hu t ht e) hne,
      fun i j k r hr u hu t ht e _ => .inl (hmeet i j r hr u hu e),
      fun i j hi => absurd hi (by simp [hloop i])⟩
  have h := ambientIsotopic_stage hsmooth hT 0 1
  have e0 : familyStage D.isArc F 0 = D.image := iUnion_congr fun i => image_congr fun t _ => by
    show (Φ 0 (B.slidePunctured D i t) : S.carrier) = D.curve i t
    rw [h0]
    show B.slideCurve D i t = _
    rw [B.slideCurve_inner D (hinn i t),
      hslide _ (mem_iUnion.2 ⟨i, t, hdom i t, rfl⟩)]
  have e1 : familyStage D.isArc F 1 = Subtype.val '' (Φ 1 '' B.slidImage D) := by
    simp only [familyStage, slidImage, image_iUnion, image_image]
    rfl
  rwa [e0, e1] at h

namespace IdealTriangulation.SpotSegments

variable {S : MarkedSurface} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}
  {hc : T.gluing.IsCornerData fun k => (c k : ℤ)} {X : Set S.carrier}
  (P : T.SpotSegments c hc X)

/-- The segment of a spot on the surface. -/
def segment (q : Spot c) (s : ℝ) : S.carrier := T.face q.1.1 (P.arc q s)

/-- The segment is continuous. -/
theorem continuousOn_segment (q : Spot c) : ContinuousOn (P.segment q) (Icc 0 1) :=
  (T.face_continuousOn q.1.1).comp (P.isFaceArc q).continuousOn
    (P.isFaceArc q).mapsTo_stdTriangle

variable {d : ℕ} {q : Fin (d + 1) → Spot c}

/-- Consecutive segments of a walk join up. -/
theorem segment_succ_zero (hq : IsStrandWalk hc q) (j : Fin d) :
    P.segment (q j.succ) 0 = P.segment (q j.castSucc) 1 := by
  rw [segment, segment, P.face_arc_zero, P.face_arc_one, hq.step j]
  exact P.point_glueSpot _

/-- A walk repeats a spot only at its two ends. -/
theorem eq_of_apply_eq_walk (hq : IsStrandWalk hc q) {i j : Fin d}
    (h : q i.castSucc = q j.castSucc) : i = j :=
  congrArg Prod.fst (hq.bijective.1 (a₁ := (i, false)) (a₂ := (j, false)) h)

/-- The other end of a spot of a walk is no spot of the walk. -/
theorem otherEnd_ne_walk (hq : IsStrandWalk hc q) (i j : Fin d) :
    otherEnd c (q i.castSucc) ≠ q j.castSucc := fun h =>
  absurd (congrArg Prod.snd (hq.bijective.1 (a₁ := (i, true)) (a₂ := (j, false)) h)) (by simp)

/-- Going once round a walk the segments meet no point twice. -/
theorem segment_injective (hq : IsStrandWalk hc q) {i j : Fin d} {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : P.segment (q i.castSucc) s = P.segment (q j.castSucc) t) : i = j ∧ s = t := by
  have main : ∀ {i j : Fin d} {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      P.segment (q i.castSucc) s = P.segment (q j.castSucc) t → i = j ∧ s = t := by
    intro i j s t hs ht h
    rcases P.eq_of_apply_eq hs ht h with ⟨e, e'⟩ | e
    · exact ⟨(eq_of_apply_eq_walk hq e).symm, e'.symm⟩
    · exact absurd e.symm (otherEnd_ne_walk hq i j)
  rcases hs.1.eq_or_lt with rfl | hs0
  · rcases ht.1.eq_or_lt with rfl | ht0
    · refine ⟨?_, rfl⟩
      rw [segment, segment, P.face_arc_zero, P.face_arc_zero] at h
      rcases P.eq_or_eq_glueSpot h.symm with e | e
      · exact (eq_of_apply_eq_walk hq e).symm
      -- the glued spot is the other end of the one before
      obtain ⟨k, hk⟩ : ∃ k : Fin d, q k.succ = q i.castSucc := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
        · refine ⟨⟨d - 1, by have := hq.pos; omega⟩, ?_⟩
          rw [show (⟨d - 1, _⟩ : Fin d).succ = Fin.last d from
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := hq.pos; omega),
            show i.castSucc = 0 from Fin.ext (by simpa using h0)]
          exact hq.closed
        · exact ⟨⟨(i : ℕ) - 1, by omega⟩, congrArg q (Fin.ext (by simp; omega))⟩
      rw [← hk, hq.step k, strandStep, involutive_glueSpot hc _] at e
      exact absurd e.symm (otherEnd_ne_walk hq k j)
    · obtain ⟨h1, h2⟩ := main ⟨ht0, ht.2⟩ (left_mem_Icc.2 zero_le_one) h.symm
      exact absurd h2 ht0.ne'
  · exact main ⟨hs0, hs.2⟩ ⟨ht.1, ht.2.le⟩ h

/-- The segments of a walk cover. -/
theorem eq_iUnion_segment (hq : IsStrandWalk hc q) :
    X = ⋃ j : Fin d, P.segment (q j.castSucc) '' Icc 0 1 := by
  refine P.cover.trans (Subset.antisymm (iUnion_subset fun r => ?_)
    (iUnion_subset fun j => subset_iUnion_of_subset (q j.castSucc) Subset.rfl))
  obtain ⟨⟨j, _ | _⟩, rfl⟩ := hq.bijective.2 r
  · exact subset_iUnion_of_subset j Subset.rfl
  · refine subset_iUnion_of_subset j ?_
    simp only [cond_true]
    rw [P.face_otherEnd, ← image_image (T.face (q j.castSucc).1.1),
      P.image_otherEnd, image_image]
    rfl

end IdealTriangulation.SpotSegments

end Canon

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

variable [T2Space S] [CompactSpace S] [ConnectedSpace S]

omit [CompactSpace S] [ConnectedSpace S] in
open Canon Canon.TriangleGluing in
/-- **The path of a loop of a model.** A loop of a triangulated model that represents an essential
loop has a colouring whose strand path is followed by that essential loop. -/
theorem TriangulatedModel.exists_strandPath {R : Realisation o T} (m : TriangulatedModel R)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {ℓ : EssentialLoop (𝓡∂ 2) M}
    {D : Canon.MarkedSurface.CurveDiagram m.X} (h1 : D.numCurves = 1) (hD : D.IsCrossingless)
    (hℓ : ℓ.IsRepresentative (m.h '' D.image)) :
    ∃ (B : Canon.MarkedSurface.ShiftBoxes m.X) (c : Fin m.U.numFaces × Fin 3 → ℕ)
      (hc : B.HasNormalColour m.U D c) (d : ℕ) (p : CrossingPath R.triangulation.side d),
      IsStrandPath hc.isCornerData m.faceEquiv p ∧ p.RunsAround ℓ := by
  classical
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  have hbm : m.X.BoundaryMarked := fun x hx => by
    have := hb _ ((hmem x).1 hx)
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
      m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at this
    exact this
  obtain ⟨hLc, -⟩ := id hℓ
  obtain ⟨hirr, -, hLM⟩ := hLc.isIrreducible hb
  have hpre : m.h.symm '' (M : Set S) = (m.X.marked : Set m.X.carrier) := by
    rw [← m.image_marked, ← image_comp, m.h.symm_comp_self, image_id]
  have hI : D.IsIrreducible := by
    refine Canon.MarkedSurface.CurveDiagram.isIrreducible_of_image h1 hD ?_
    have := hirr.image m.h.symm
    rwa [hpre, ← image_comp, m.h.symm_comp_self, image_id] at this
  have hDM : ∀ x ∈ D.image, x ∉ m.X.marked := fun x hx hm =>
    eq_empty_iff_forall_notMem.1 hLM (m.h x) ⟨mem_image_of_mem _ hx, (hmem x).1 hm⟩
  have hloop : ∀ i, D.isArc i = false := fun i => by
    refine (Canon.MarkedSurface.CurveDiagram.component_inter_marked_eq_empty_iff i).1 ?_
    exact eq_empty_iff_forall_notMem.2 fun x hx => hDM x (mem_iUnion.2 ⟨i, hx.1⟩) hx.2
  have hclosed : IsClosed D.image := by
    have := hirr.1.isCompact.image m.h.symm.continuous
    rw [← image_comp, m.h.symm_comp_self, image_id] at this
    exact this.isClosed
  obtain ⟨B, hB⟩ :=
    Canon.MarkedSurface.exists_shiftBoxes_avoiding hbm hclosed fun p hp hpD => hDM p hpD hp
  -- normal position
  obtain ⟨Φ, hΦ, hN⟩ := B.exists_isNormalShadow_slideMotion m.U.isIdealTriangle_faceGluing
    m.U.isCompatible_faceGluing hI
  have hiso := B.ambientIsotopic_motion hD hloop hB Φ hΦ.1 hΦ.2.1
  obtain ⟨K, hK⟩ := Canon.MarkedSurface.exists_shiftField B hD.flatLink
  obtain ⟨α, β, hi, hp, hn, himg⟩ :=
    hN ((B.shiftTangle hD.flatLink _ hK.isShiftHeight.toIsLinkHeight).map (Φ 1)) (fun _ => rfl)
      ((B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD
        hK.isShiftHeight.toIsLinkHeight).map (Φ 1))
      (by
        rw [Canon.Skein.StatedTangle.fst_image_map,
          B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight]
        rfl)
  obtain ⟨c, hnc⟩ :=
    hn.exists_isNormalWithColour m.U.isIdealTriangle_faceGluing m.U.isCompatible_faceGluing
  have hc : B.HasNormalColour m.U D c := ⟨hD, _, hK.isShiftHeight, α,
    .trans _ _ _ (Canon.Skein.StatedTangle.isIsotopic_map_family hΦ.1 hΦ.2.1 _) hi, hp, hnc⟩
  obtain ⟨P⟩ := hnc.nonempty_spotSegments
  obtain ⟨d, q, hq⟩ := hc.exists_isStrandWalk h1 hloop
  have hrep : ℓ.IsRepresentative (m.h '' α.toTangle.surfaceShadow) := by
    refine hℓ.of_ambientIsotopic ?_
    have := hiso.image m.h
    rwa [m.image_marked, ← himg, image_image Subtype.val] at this
  -- the path
  set φ := m.faceEquiv
  have hinl : ∀ r : Canon.TriangleGluing.Spot c,
      ∃ i, R.triangulation.side (φ.symm r.1.1) r.1.2 = Sum.inl i := fun r => by
    cases he : R.triangulation.side (φ.symm r.1.1) r.1.2 with
    | inl i => exact ⟨i, rfl⟩
    | inr b =>
      refine absurd ?_ (hq.interior r)
      have hs := m.side_eq (φ.symm r.1.1) r.1.2
      rw [φ.apply_symm_apply, he] at hs
      refine m.U.ncard_boundary _ ?_
      show (m.U.edge (m.U.side r.1.1 r.1.2)).IsBoundary
      rw [hs]
      exact (m.isBoundary_edge_iff (Sum.inr b)).2 rfl
  choose lab hlab using hinl
  have hexit : ∀ j : Fin d, R.triangulation.side (φ.symm (q j.castSucc).1.1)
      (otherEnd c (q j.castSucc)).1.2 = Sum.inl (lab (otherEnd c (q j.castSucc))) := fun j => by
    rw [← hlab, P.face_otherEnd]
  have hentry : ∀ j : Fin d, R.triangulation.side (φ.symm (q j.succ).1.1) (q j.succ).1.2 =
      Sum.inl (lab (otherEnd c (q j.castSucc))) := fun j => by
    rw [← hlab, ← m.edgeEquiv.injective.eq_iff, ← m.side_eq, ← m.side_eq, φ.apply_symm_apply,
      φ.apply_symm_apply, hq.step j, strandStep, glueSpot_fst]
    exact side_glueSide (G := m.U.gluing) _
  have hne : ∀ j : Fin d, (φ.symm (q j.castSucc).1.1, (otherEnd c (q j.castSucc)).1.2) ≠
      (φ.symm (q j.succ).1.1, (q j.succ).1.2) := fun j h => hq.interior (otherEnd c (q j.castSucc))
    (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have e : (otherEnd c (q j.castSucc)).1 = (q j.succ).1 :=
        Prod.ext ((P.face_otherEnd _).trans (φ.symm.injective h1)) h2
      rw [hq.step j, strandStep, glueSpot_fst] at e
      exact glueSide_eq_self_iff.1 e.symm)
  let p : CrossingPath R.triangulation.side d :=
    { exists_triangulation := R.triangulation.exists_side_eq
      face := fun j => φ.symm (q j).1.1
      exit := fun j => (otherEnd c (q j.castSucc)).1.2
      entry := fun j => (q j.succ).1.2
      label := fun j => lab (otherEnd c (q j.castSucc))
      side_exit := hexit
      side_entry := hentry
      exit_ne_entry := hne
      entry_ne_exit := fun j j' hj h => by
        have e : q j.succ = q j'.castSucc := congrArg q (Fin.ext (by simp; omega))
        exact P.side_ne (q j'.castSucc) (h.symm.trans (by rw [e])) }
  refine ⟨B, c, hc, d, p, ⟨q, hq, fun j => ⟨?_, ?_⟩⟩,
    CrossingPath.runsAround_of_curve ⟨⟨hq.pos, ?_, ?_⟩, ?_⟩⟩
  · exact Prod.ext ((φ.apply_symm_apply _).trans (P.face_otherEnd _).symm) rfl
  · exact Prod.ext (φ.apply_symm_apply _) rfl
  · show φ.symm (q 0).1.1 = φ.symm (q (Fin.last d)).1.1
    rw [hq.closed]
  · intro j j' hj hj' h
    have e : q j.succ = q j'.castSucc := by
      rw [show j.succ = Fin.last d from Fin.ext (by simp; omega),
        show j'.castSucc = 0 from Fin.ext (by simpa using hj'), hq.closed]
    exact P.side_ne (q j'.castSucc) (h.symm.trans (congrArg (fun r => r.1.2) e))
  -- the parametrisation
  choose ρ hρc hρid hρint hρface using fun g => m.exists_faceTurn g
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hq.pos
  have hseg : ∀ j : Fin d, P.segment (q j.succ) 0 = P.segment (q j.castSucc) 1 :=
    P.segment_succ_zero hq
  let x : ℝ → ℝ := fun s => s * d + 1 / 2
  let k : ℝ → Fin (d + 1) := fun s => ⟨min ⌊x s⌋₊ d, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let g₀ : ℝ → m.X.carrier := fun s => P.segment (q (k s)) (x s - (k s : ℕ))
  let t : Fin (d + 2) → ℝ := fun i => max 0 (min 1 (((i : ℕ) - 1 / 2) / d))
  let hh : Fin (d + 1) → ℝ → Fin 3 → ℝ := fun j s =>
    Surface.planeToTriangle (ρ (p.face j) (P.arc (q j) (x s - (j : ℕ))))
  have htval : ∀ i : Fin (d + 2), 1 ≤ (i : ℕ) → (i : ℕ) ≤ d →
      t i = ((i : ℕ) - 1 / 2) / d ∧ t i ∈ Ioo (0 : ℝ) 1 := fun i h1 h2 => by
    have h1' : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast h1
    have h2' : ((i : ℕ) : ℝ) ≤ d := by exact_mod_cast h2
    have hpos : 0 < (((i : ℕ) : ℝ) - 1 / 2) / d := div_pos (by linarith) hd
    have hlt : (((i : ℕ) : ℝ) - 1 / 2) / d < 1 := (div_lt_one hd).2 (by linarith)
    have : t i = ((i : ℕ) - 1 / 2) / d := by
      simp only [t]
      rw [min_eq_right hlt.le, max_eq_right hpos.le]
    exact ⟨this, this ▸ ⟨hpos, hlt⟩⟩
  have ht0 : t 0 = 0 := by
    simp only [t, Fin.val_zero, Nat.cast_zero]
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd.le))
  have ht1 : t (Fin.last (d + 1)) = 1 := by
    simp only [t, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [min_eq_left ((le_div_iff₀ hd).2 (by linarith)), max_eq_right zero_le_one]
  -- on a piece
  have hpiece : ∀ (j : Fin (d + 1)) (s : ℝ), s ∈ Icc (t j.castSucc) (t j.succ) →
      x s - (j : ℕ) ∈ Icc (0 : ℝ) 1 ∧ ((j : ℕ) = 0 → 1 / 2 ≤ x s) ∧
      ((j : ℕ) = d → x s ≤ d + 1 / 2) ∧
      (s ∈ Ioo (t j.castSucc) (t j.succ) → x s - (j : ℕ) ∈ Ioo (0 : ℝ) 1) := by
    intro j s hs
    have hl : (j : ℕ) = 0 ∧ t j.castSucc = 0 ∨
        1 ≤ (j : ℕ) ∧ t j.castSucc = ((j : ℕ) - 1 / 2) / d := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
      · exact .inl ⟨h, (congrArg t (Fin.ext (by simpa using h))).trans ht0⟩
      · exact .inr ⟨h, (htval j.castSucc (by simp; omega) (by simp; omega)).1⟩
    have hr : (j : ℕ) = d ∧ t j.succ = 1 ∨
        (j : ℕ) < d ∧ t j.succ = ((j : ℕ) + 1 / 2) / d := by
      rcases Nat.lt_or_ge (j : ℕ) d with h | h
      · refine .inr ⟨h, ?_⟩
        rw [(htval j.succ (by simp) (by simp; omega)).1]
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      · have : (j : ℕ) = d := by omega
        exact .inl ⟨this, (congrArg t (Fin.ext (by simp [this]))).trans ht1⟩
    have key : ∀ {u v : ℝ}, u / d ≤ v ↔ u ≤ v * d := fun {u v} => div_le_iff₀ hd
    have key' : ∀ {u v : ℝ}, u / d < v ↔ u < v * d := fun {u v} => div_lt_iff₀ hd
    have e0 : (j : ℕ) = 0 → ((j : ℕ) : ℝ) = 0 := fun h => by simp [h]
    have ed : (j : ℕ) = d → ((j : ℕ) : ℝ) = d := fun h => by simp [h]
    rcases hl with ⟨hj, hl⟩ | ⟨hj, hl⟩ <;> rcases hr with ⟨hj', hr⟩ | ⟨hj', hr⟩ <;>
      rw [hl, hr] at hs ⊢ <;>
      simp only [mem_Icc, mem_Ioo, x, key, key', le_div_iff₀ hd, lt_div_iff₀ hd] at hs ⊢
    · exact absurd (hj ▸ hj') hq.pos.ne
    · rw [e0 hj] at hs ⊢
      refine ⟨⟨by nlinarith [hs.1], by linarith [hs.2]⟩, fun _ => by nlinarith [hs.1],
        fun h => absurd h hj'.ne, fun h => ⟨by nlinarith [h.1], by linarith [h.2]⟩⟩
    · rw [ed hj'] at hs ⊢
      refine ⟨⟨by linarith [hs.1], by nlinarith [hs.2]⟩, fun h => absurd h (by omega),
        fun _ => by nlinarith [hs.2], fun h => ⟨by linarith [h.1], by nlinarith [h.2]⟩⟩
    · exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, fun h => absurd h (by omega),
        fun h => absurd h hj'.ne, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hg : ∀ (j : Fin (d + 1)) (s : ℝ), s ∈ Icc (t j.castSucc) (t j.succ) →
      g₀ s = P.segment (q j) (x s - (j : ℕ)) := by
    intro j s hs
    obtain ⟨⟨h0, h1'⟩, -, hlast, -⟩ := hpiece j s hs
    have hxs : 0 ≤ x s := le_trans (Nat.cast_nonneg _) (by linarith)
    rcases h1'.eq_or_lt with he | hlt
    · have hjd : (j : ℕ) < d := by
        by_contra hge
        have hjd : (j : ℕ) = d := by omega
        have := hlast hjd
        rw [hjd] at he
        linarith
      have hx : x s = ((j : ℕ) + 1 : ℕ) := by push_cast; linarith
      have hk : k s = (⟨j, hjd⟩ : Fin d).succ := Fin.ext (by
        simp only [k, hx, Nat.floor_natCast, Fin.val_succ]
        omega)
      show P.segment (q (k s)) (x s - ((k s : Fin (d + 1)) : ℕ)) = _
      rw [he, hk, show x s - (((⟨j, hjd⟩ : Fin d).succ : Fin (d + 1)) : ℕ) = 0 by
        rw [hx]; simp, hseg]
      exact congrArg (fun i => P.segment (q i) 1) (Fin.ext rfl)
    · have hk : k s = j := Fin.ext (by
        have : ⌊x s⌋₊ = (j : ℕ) := (Nat.floor_eq_iff hxs).2 ⟨by linarith, by linarith⟩
        simp only [k, this]
        omega)
      show P.segment (q (k s)) (x s - ((k s : Fin (d + 1)) : ℕ)) = _
      rw [hk]
  have hk01 : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (t (k s).castSucc) (t (k s).succ) ∧
      x s - ((k s : Fin (d + 1)) : ℕ) < 1 := fun s hs => by
    have hx0 : 1 / 2 ≤ x s := by simp only [x]; nlinarith [hs.1]
    have hx1 : x s ≤ d + 1 / 2 := by simp only [x]; nlinarith [hs.2]
    have hf1 := Nat.floor_le (show 0 ≤ x s by linarith)
    have hf2 := Nat.lt_floor_add_one (x s)
    have hfd : ⌊x s⌋₊ ≤ d := Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).2 (by
      push_cast; linarith))
    have hkv : ((k s : Fin (d + 1)) : ℕ) = ⌊x s⌋₊ := min_eq_left hfd
    refine ⟨⟨?_, ?_⟩, by rw [hkv]; linarith⟩
    · rcases Nat.eq_zero_or_pos ⌊x s⌋₊ with h | h
      · rw [show (k s).castSucc = 0 from Fin.ext (by simpa [hkv] using h), ht0]
        exact hs.1
      · rw [(htval (k s).castSucc (by rw [Fin.val_castSucc, hkv]; omega)
          (by rw [Fin.val_castSucc, hkv]; exact hfd)).1,
          div_le_iff₀ hd]
        simp only [Fin.val_castSucc, hkv]
        simp only [x] at hf1
        linarith
    · rcases hfd.eq_or_lt with h | h
      · rw [show (k s).succ = Fin.last (d + 1) from Fin.ext (by simp [hkv, h]), ht1]
        exact hs.2
      · rw [(htval (k s).succ (by simp) (by simp [hkv]; omega)).1, le_div_iff₀ hd]
        simp only [Fin.val_succ, hkv, Nat.cast_add, Nat.cast_one]
        simp only [x] at hf2
        linarith
  have hIcc : ∀ j : Fin (d + 1), Icc (t j.castSucc) (t j.succ) ⊆ Icc (0 : ℝ) 1 := fun j s hs =>
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (max_le zero_le_one (min_le_left _ _))⟩
  have hcont : ∀ j : Fin (d + 1), ContinuousOn (fun s => x s - (j : ℕ))
      (Icc (t j.castSucc) (t j.succ)) := fun j => by simp only [x]; fun_prop
  have hgc : ContinuousOn g₀ (Icc 0 1) := by
    rw [show Icc (0 : ℝ) 1 = ⋃ j : Fin (d + 1), Icc (t j.castSucc) (t j.succ) from
      Subset.antisymm (fun s hs => mem_iUnion.2 ⟨k s, (hk01 s hs).1⟩) (iUnion_subset hIcc)]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc) fun j => ?_
    exact ((P.continuousOn_segment (q j)).comp (hcont j) fun s hs => (hpiece j s hs).1).congr
      (hg j)
  have hstd : ∀ (j : Fin (d + 1)) (s : ℝ), s ∈ Icc (t j.castSucc) (t j.succ) →
      P.arc (q j) (x s - (j : ℕ)) ∈ Canon.stdTriangle := fun j s hs =>
    (P.isFaceArc (q j)).mapsTo_stdTriangle (hpiece j s hs).1
  have hrho : ∀ (j : Fin (d + 1)) {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → ∀ i,
      0 < Surface.planeToTriangle (ρ (p.face j) (P.arc (q j) u)) i := fun j u hu =>
    Surface.mem_stdTriangleInterior_iff.1 (hρint _ ((P.isFaceArc (q j)).mapsTo hu))
  have hside : ∀ (f : Fin R.faceCount) (z : Canon.EuclideanPlane) (n : Fin 3),
      z ∈ Canon.stdTriangleSide n → CrossingPath.OnSide n (Surface.planeToTriangle (ρ f z)) := by
    intro f z n hz
    rw [hρid f (Canon.stdTriangleSide_subset_boundary n hz)]
    obtain ⟨u, hu, rfl⟩ := (Surface.image_planeSide n).superset hz
    rw [id, Surface.planeToTriangle_planeSide]
    fin_cases n <;> simp [CrossingPath.OnSide, Surface.sideAt, hu.1, sub_pos.2 hu.2]
  refine ⟨fun s => m.h (g₀ s), t, hh, ⟨?_, ?_, ht0, ht1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact m.h.continuous.comp_continuousOn hgc
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [show i.castSucc = 0 from Fin.ext (by simpa using h), ht0]
      exact (htval i.succ (by simp) (by simp; have := hq.pos; omega)).2.1
    · rw [(htval i.castSucc (by simp; omega) (by simp; omega)).1]
      rcases (Nat.le_of_lt_succ i.2).eq_or_lt with h' | h'
      · rw [show i.succ = Fin.last (d + 1) from Fin.ext (by simp [h']), ht1, div_lt_one hd]
        simp only [Fin.val_castSucc, h']
        linarith
      · rw [(htval i.succ (by simp) (by simp; omega)).1]
        refine div_lt_div_of_pos_right ?_ hd
        simp
  · intro j
    exact Surface.continuous_planeToTriangle.comp_continuousOn ((hρc _).comp
      ((P.isFaceArc (q j)).continuousOn.comp (hcont j) fun s hs => (hpiece j s hs).1) (hstd j))
  · intro j s hs
    have hu := (hpiece j s (Ioo_subset_Icc_self hs)).2.2.2 hs
    have hz := Surface.planeToTriangle_mem_of_pos (hrho j hu)
    refine ⟨hz, hrho j hu, ?_⟩
    show _ = m.h (g₀ s)
    rw [← hρface (p.face j) _ (hstd j s (Ioo_subset_Icc_self hs)) hz,
      hg j s (Ioo_subset_Icc_self hs)]
    show m.h (m.U.face (φ (φ.symm (q j).1.1)) _) = _
    rw [φ.apply_symm_apply]
    rfl
  · intro j
    have ht' : t j.castSucc.succ = ((j : ℕ) + 1 / 2) / d := by
      rw [(htval j.castSucc.succ (by simp) (by simp)).1]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hx : x (((j : ℕ) + 1 / 2) / d) = (j : ℕ) + 1 := by
      simp only [x, div_mul_cancel₀ _ hd.ne']
      ring
    refine ⟨?_, ?_⟩
    · simp only [hh, ht', hx, Fin.val_castSucc, add_sub_cancel_left]
      exact hside _ _ _ (P.arc_one_mem _)
    · rw [show t j.succ.castSucc = t j.castSucc.succ from congrArg t (Fin.ext (by simp)), ht']
      simp only [hh, hx, Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_self]
      exact hside _ _ _ (P.arc_zero_mem _)
  · convert hrep
    rw [← image_image m.h g₀, P.eq_iUnion_segment hq]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun s hs => ?_) (iUnion_subset fun j => ?_)
    · obtain ⟨hs', -⟩ := hk01 s hs
      rw [mem_preimage, hg _ s hs']
      obtain ⟨j, hj⟩ : ∃ j : Fin d, q j.castSucc = q (k s) := by
        rcases Nat.lt_or_ge ((k s : Fin (d + 1)) : ℕ) d with h | h
        · exact ⟨⟨_, h⟩, congrArg q (Fin.ext rfl)⟩
        · refine ⟨⟨0, hq.pos⟩, ?_⟩
          rw [show k s = Fin.last d from Fin.ext (by simp; omega), hq.closed]
          exact congrArg q (Fin.ext rfl)
      rw [← hj]
      exact mem_iUnion.2 ⟨j, mem_image_of_mem _ (hpiece _ s hs').1⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨i, hi, s, hs, hsu⟩ : ∃ i : Fin (d + 1), q i = q j.castSucc ∧
          ∃ s ∈ Icc (t i.castSucc) (t i.succ), x s - (i : ℕ) = u := by
        by_cases h : (j : ℕ) = 0 ∧ u < 1 / 2
        · refine ⟨Fin.last d, by rw [hq.closed]; exact congrArg q (Fin.ext (by simp [h.1])),
            (d + u - 1 / 2) / d, ⟨?_, ?_⟩, ?_⟩
          · rw [(htval (Fin.last d).castSucc (by simp; exact hq.pos) (by simp)).1]
            simp only [Fin.val_castSucc, Fin.val_last]
            exact div_le_div_of_nonneg_right (by linarith [hu.1]) hd.le
          · rw [Fin.succ_last, ht1, div_le_one hd]
            linarith [h.2]
          · simp only [x, div_mul_cancel₀ _ hd.ne', Fin.val_last]
            ring
        · refine ⟨j.castSucc, rfl, ((j : ℕ) + u - 1 / 2) / d, ⟨?_, ?_⟩, ?_⟩
          · rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
            · rw [show j.castSucc.castSucc = 0 from Fin.ext (by simpa using h0), ht0]
              refine div_nonneg ?_ hd.le
              have := le_of_not_gt fun h' => h ⟨h0, h'⟩
              rw [h0]
              push_cast
              linarith
            · rw [(htval j.castSucc.castSucc (by simp; omega) (by simp)).1]
              refine div_le_div_of_nonneg_right ?_ hd.le
              simp only [Fin.val_castSucc]
              linarith [hu.1]
          · rw [(htval j.castSucc.succ (by simp) (by simp)).1]
            refine div_le_div_of_nonneg_right ?_ hd.le
            simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            linarith [hu.2]
          · simp only [x, div_mul_cancel₀ _ hd.ne', Fin.val_castSucc]
            ring
      exact ⟨s, hIcc i hs, by rw [hg i s hs, hi, hsu]⟩
  · intro s hs s' hs' he
    have hloc : ∀ s ∈ Ico (0 : ℝ) 1, ∃ j : Fin d, ∃ u ∈ Ico (0 : ℝ) 1,
        g₀ s = P.segment (q j.castSucc) u ∧
        x s = if (j : ℕ) = 0 ∧ u < 1 / 2 then (d : ℝ) + u else (j : ℕ) + u := by
      intro s hs
      obtain ⟨hsk, hlt⟩ := hk01 s ⟨hs.1, hs.2.le⟩
      obtain ⟨hu, hfirst, -, -⟩ := hpiece _ s hsk
      rcases Nat.lt_or_ge ((k s : Fin (d + 1)) : ℕ) d with h | h
      · refine ⟨⟨_, h⟩, _, ⟨hu.1, hlt⟩, hg _ s hsk, ?_⟩
        rw [if_neg]
        · simp
        · rintro ⟨h0, h1⟩
          have := hfirst h0
          rw [show ((⟨_, h⟩ : Fin d) : ℕ) = ((k s : Fin (d + 1)) : ℕ) from rfl] at h0
          rw [h0] at h1
          push_cast at h1
          linarith
      · have hkd : ((k s : Fin (d + 1)) : ℕ) = d := by omega
        refine ⟨⟨0, hq.pos⟩, x s - (d : ℕ), ⟨by rw [← hkd]; exact hu.1, by rw [← hkd]; exact hlt⟩,
          ?_, ?_⟩
        · rw [hg _ s hsk, hkd, show k s = Fin.last d from Fin.ext hkd, hq.closed]
          exact congrArg (fun i => P.segment (q i) _) (Fin.ext rfl)
        · rw [if_pos]
          · ring
          · refine ⟨rfl, ?_⟩
            have : s * d < d := by nlinarith [hs.2]
            simp only [x]
            linarith
    obtain ⟨j, u, hu, hju, hxs⟩ := hloc s hs
    obtain ⟨j', u', hu', hju', hxs'⟩ := hloc s' hs'
    obtain ⟨rfl, rfl⟩ := P.segment_injective hq hu hu' (hju ▸ hju' ▸ m.h.injective he)
    have hxx := hxs.trans hxs'.symm
    simp only [x] at hxx
    exact mul_right_cancel₀ hd.ne' (by linarith)
  · show m.h (g₀ 0) = m.h (g₀ 1)
    rw [hg 0 0 ⟨by rw [Fin.castSucc_zero, ht0],
        (htval (Fin.succ 0) (by simp) (by simp; exact hq.pos)).2.1.le⟩,
      hg (Fin.last d) 1 ⟨by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact absurd h hq.pos.ne'
        · exact (htval (Fin.last d).castSucc (by simp; omega) (by simp)).2.2.le,
        by rw [Fin.succ_last, ht1]⟩, hq.closed]
    simp [x]
  · simp only [hh, p, hq.closed]
    simp [x]
  · exact hrho 0 (by simp only [x]; norm_num)

/-- **Every essential loop runs around some closed path of triangles.** -/
theorem exists_followsLoop [Finite ι] (R : Realisation o T)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (ℓ : EssentialLoop (𝓡∂ 2) M) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.RunsAround ℓ := by
  obtain ⟨⟨L, hL⟩, rfl⟩ := Quot.exists_rep ℓ
  obtain ⟨hirr, hconn, -⟩ := hL.isIrreducible hb
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R hb (k := 1)
    (n := fun _ => 1) (fun _ _ => L) (fun _ _ => ⟨hirr, hconn⟩)
    (fun _ i j h => absurd (Subsingleton.elim i j) h)
  obtain ⟨D, h1, hD, hDL⟩ := hD 0 0
  have hrep : EssentialLoop.IsRepresentative (Quot.mk _ ⟨L, hL⟩) (m.h '' D.image) :=
    hDL ▸ EssentialLoop.IsRepresentative.of_ambientIsotopic ⟨hL, rfl⟩ (hiso 0 0)
  obtain ⟨-, -, -, d, p, -, hp⟩ := m.exists_strandPath hb h1 hD hrep
  exact ⟨d, p, hp⟩

end MarkedSurface

end
