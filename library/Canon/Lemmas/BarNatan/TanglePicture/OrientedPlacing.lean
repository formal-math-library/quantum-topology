/-
Placing oriented tangle diagrams into the holes of an oriented planar arc diagram is placing their
pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Oriented
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TanglePicture.OrientedClasses
import Canon.Lemmas.BarNatan.TanglePicture.Placing

/-!
# Oriented tangle diagrams in the holes of an oriented planar arc diagram

Oriented tangle diagrams are placed into the holes of an oriented planar arc diagram.  In the plane
this is done with pictures, `BarNatan.OrientedArcPicture.IsFilling`.  The records
`BarNatan.OrientedPlanarArcCode.composite` are those of the diagrams obtained in this way.

## Main definitions

* `BarNatan.OrientedArcPicture.IsFilling`: an oriented tangle diagram is the result of placing
  oriented tangle diagrams into the holes of a picture.

## Main results

* `BarNatan.OrientedPlanarArcCode.composite_iso_iff`: the diagrams with the record
  `BarNatan.OrientedPlanarArcCode.composite` are those obtained by placing pictures.
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The oriented tangle diagram `F` is the result of placing the oriented tangle diagrams `Q i` into
the holes of the picture `P` of an oriented planar arc diagram: it is so without the directions, the
closed arcs of `P` and the strands of the `Q i` keep their directions, and a closed strand made up
of arcs of `P` and of strands of the `Q i` is directed as these are.  Where an arc of `P` leaves a
hole, the points after it on the boundary of the hole are on its left; they lie inside the closed
strand if and only if this runs counterclockwise. -/
structure OrientedArcPicture.IsFilling (P : OrientedArcPicture (Fin d) ss s)
    (Q : ∀ i, OrientedTanglePicture (ss i)) (F : OrientedTanglePicture s) : Prop where
  isFilling : P.toArcPicture.IsFilling (fun i => (Q i).toTanglePicture) F.toTanglePicture
  eventually_starts_iff : ∀ i, ∀ p ∈ (Q i).crossings, ∀ᶠ w in 𝓝 p,
    P.coord i w ∈ F.starts ↔ w ∈ (Q i).starts
  closed_arcs : ∀ A ∈ P.arcs, A ∈ F.counterclockwise ↔ A ∈ P.counterclockwise
  closed_pieces : ∀ i, ∀ A ∈ (Q i).pieces,
    P.coord i '' A ∈ F.counterclockwise ↔ A ∈ (Q i).counterclockwise
  closed_curves : ∀ i p, ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true → ∀ A ∈ F.pieces,
    IsJordanCurve A → P.mark (Sum.inr ⟨i, p⟩) ∈ A → (A ∈ F.counterclockwise ↔
      ∀ᶠ θ in 𝓝[>] P.angle (Sum.inr ⟨i, p⟩), P.point (some i) θ ∈ inside A)

/-- The directed closed arcs of a drawing are the directed closed strands. -/
theorem TangleDiagram.Drawing.eq_counterclockwise {T : TangleDiagram s.length} {P : T.Drawing}
    {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ} (h : P.IsNumbering T.outside L R)
    {D : OrientedTanglePicture s} (hD : P.picture = D.toTanglePicture) {C : Set (Set ℂ)}
    (hC : C ⊆ {A ∈ P.arcs | IsJordanCurve A}) (hl : ∀ l, L l ∈ C ↔ L l ∈ D.counterclockwise) :
    C = D.counterclockwise := by
  refine Subset.antisymm (fun A hA => ?_) fun A hA => ?_
  · obtain ⟨l, -, rfl⟩ := h.closed_arcs.surjOn (hC hA)
    exact (hl l).1 hA
  · obtain ⟨h1, h2⟩ := D.counterclockwise_subset hA
    rw [← hD] at h1
    obtain ⟨l, rfl⟩ := exists_loop h h1 h2
    exact (hl l).2 hA

variable {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}
  {U : OrientedTangleDiagram s}

/-- The result of placing records into the holes of a record is drawn by placing drawings. -/
theorem OrientedPlanarArcCode.IsActOriented.exists_isFilling (h : D.IsActOriented T U) :
    ∃ (P : OrientedArcPicture (Fin d) ss s) (Q : ∀ i, OrientedTanglePicture (ss i))
      (F : OrientedTanglePicture s), P.IsFilling Q F ∧ P.IsRecord D ∧ (∀ i, (T i).Draws (Q i)) ∧
        U.Draws F ∧ ∀ A ∈ F.pieces, IsJordanCurve A → A ∈ P.arcs ∨
          (∃ i, ∃ B ∈ (Q i).pieces, P.coord i '' B = A) ∨
            ∃ i p, ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
              P.mark (Sum.inr ⟨i, p⟩) ∈ A := by
  obtain ⟨f, ⟨hw, J, g, hl⟩, rfl⟩ := h
  obtain ⟨P₀, Q₀, S, hPC, ⟨L, R, hd⟩, hR⟩ := PlanarArcCode.IsSubst.exists_isPlacing
    (T := fun i => (T i).toTangleDiagram) (D := D.toPlanarArcCode) (f := f.toPlanarArcCode)
    ⟨hw, J, g⟩
  choose L' R' he using fun i => (Q₀ i).isRecord
  obtain ⟨L₁, R₁, hf, hJ, hJ'⟩ := hR.exists_isNumbering hd he hw g
  obtain ⟨P, rfl, hP⟩ := OrientedArcPicture.exists_picture_of_isNumbering (c := D) hd
  choose E hE hEl using fun i =>
    OrientedArcPicture.exists_picture_of_isNumbering (c := (T i).outside) (he i)
  obtain ⟨F', hF', hFl'⟩ := OrientedArcPicture.exists_picture_of_isNumbering (c := f) hf
  have hpl : P.IsPlacing E finSigmaFinEquiv F' := by
    have hR' : P.toArcPicture.IsPlacing (fun i => (E i).toArcPicture) finSigmaFinEquiv
        F'.toArcPicture := by
      rw [hF', funext hE]
      exact hR
    exact (OrientedArcPicture.isPlacing_iff_isLeftGluing (e := fun i => (T i).outside) hR' hd hP
      (fun i => hE i ▸ he i) hEl (hF' ▸ hf) hFl' hJ fun i r => by rw [hE]; exact hJ' i r).2 hl
  choose Q hQ hQs hQl using fun i => OrientedTangleDiagram.exists_picture_of_isNumbering (he i)
  obtain ⟨F, hF, hFs, hFl⟩ := OrientedTangleDiagram.exists_picture_of_isNumbering
    (T := .ofOutside _ (fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp
      (finSigmaFinEquiv.symm c).2 p) f _) (P := S) hf
  have hc (i) (w : ℂ) : P.inHole i (Q₀ i).toHoledDisc w = P.coord i w :=
    P.inHole_eq_coord i (Q₀ i).isCollared.start_none w
  have hS (i : Fin d) (j : (T i).Crossing) (w : ℂ) :
      S.coord (finSigmaFinEquiv ⟨i, j⟩) w = P.coord i ((Q₀ i).coord j w) := by
    have := hR.coord_eq (finSigmaFinEquiv ⟨i, j⟩) w
    rw [Equiv.symm_apply_apply, hc] at this
    exact this
  have hFc : F'.counterclockwise = F.counterclockwise :=
    TangleDiagram.Drawing.eq_counterclockwise hf hF (hF' ▸ F'.counterclockwise_subset) fun l =>
      (hFl' l).symm.trans (hFl l)
  have hQc (i) : (E i).counterclockwise = (Q i).counterclockwise :=
    TangleDiagram.Drawing.eq_counterclockwise (he i) (hQ i) (hE i ▸ (E i).counterclockwise_subset)
      fun l => (hEl i l).symm.trans (hQl i l)
  refine ⟨P, Q, F, ⟨?_, fun i p hp => ?_, fun A hA => ?_, fun i A hA => ?_, fun i p hp A hA => ?_⟩,
    ⟨L, R, hd, hP⟩, fun i => ⟨Q₀ i, hQ i, hQs i, L' i, R' i, he i, hQl i⟩,
    ⟨S, hF, hFs, L₁, R₁, hf, hFl⟩, ?_⟩
  · rw [← hF, ← funext hQ]
    exact hR.isFilling hPC
  · rw [← hQ] at hp
    obtain ⟨j, rfl⟩ : p ∈ range (Q₀ i).centre := hp
    have h0 : (Q₀ i).coordHomeo j 0 = (Q₀ i).centre j := by
      rw [HoledDisc.coordHomeo_apply, HoledDisc.coord, mul_zero, add_zero]
    rw [← h0, ← ((Q₀ i).coordHomeo j).map_nhds_eq, eventually_map]
    filter_upwards [TangleDiagram.Drawing.eventually_coord_mem_starts_iff (hQ i) j,
      TangleDiagram.Drawing.eventually_coord_mem_starts_iff hF (finSigmaFinEquiv ⟨i, j⟩)]
      with w h1 h2
    rw [HoledDisc.coordHomeo_apply, ← hS, h1]
    refine h2.trans (exists_congr fun q => and_congr_left fun _ => (hFs _).symm.trans
      (Iff.trans (iff_of_eq (congrArg (· = true) ?_)) (hQs i _)))
    let x : Σ i, Fin (T i).numCrossings := ⟨i, j⟩
    exact congrArg (fun x : Σ i, Fin (T i).numCrossings => (T x.1).start (.inr ⟨x.2, q⟩))
      (finSigmaFinEquiv.symm_apply_apply x)
  · rw [← hFc]
    exact hpl.closed_arcs A hA
  · by_cases hJ : IsJordanCurve A
    · rw [← hQ] at hA
      obtain ⟨l, rfl⟩ := TangleDiagram.Drawing.exists_loop (he i) hA hJ
      have h2 := hpl.closed_arcs_hole i (L' i l)
        (by rw [hE]; exact ((he i).closed_arcs.mapsTo (mem_univ l)).1)
      rwa [hFc, hQc, hE, image_congr fun w _ => hc i w] at h2
    · refine iff_of_false (fun h => hJ ?_) fun h => hJ ((Q i).counterclockwise_subset h).2
      exact (P.coordHomeo i).toEquiv.symm_image_image A ▸
        (F.counterclockwise_subset h).2.image (P.coordHomeo i).symm
  · intro hJ hm
    rw [← hF] at hA
    obtain ⟨l, rfl⟩ := TangleDiagram.Drawing.exists_loop hf hA hJ
    rw [← hFc]
    exact hpl.closed_curves i p hp _ (by rw [hF']; exact (hf.closed_arcs.mapsTo (mem_univ l)).1) hJ
      hm
  · intro A hA hJ
    rw [← hF] at hA
    obtain ⟨l, rfl⟩ := TangleDiagram.Drawing.exists_loop hf hA hJ
    rcases hR.loop_cases hd he hf l with ⟨m, hm⟩ | ⟨i, m, hm⟩ | ⟨i, p, hp, hm⟩
    · exact .inl (hm ▸ (hd.closed_arcs.mapsTo (mem_univ m)).1)
    · refine .inr (.inl ⟨i, L' i m, ?_, ?_⟩)
      · obtain ⟨h1, h2⟩ := (he i).closed_arcs.mapsTo (mem_univ m)
        rw [← hQ]
        exact TangleDiagram.Drawing.mem_pieces_iff.2 ⟨_, h1,
          HoledDisc.spread_eq (ArcPicture.subset_inner_of_isJordanCurve h1 h2)⟩
      · rw [hm]
        exact (image_congr fun w _ => hc i w).symm
    · obtain ⟨j, q, hr, hst⟩ :=
        OrientedPlanarArcCode.exists_isStart_of_closed D (fun i => (T i).outside) hp
      refine .inr (.inr ⟨j, q, hst, ?_⟩)
      exact ((ArcPicture.seamCurve_eq hr).trans hm.symm).subset
        (ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt _))

/-- **Isotopic oriented diagrams in the holes of pictures with one record** make up isotopic
diagrams. -/
theorem OrientedArcPicture.IsFilling.isotopic {P P' : OrientedArcPicture (Fin d) ss s}
    {Q Q' : ∀ i, OrientedTanglePicture (ss i)} {F F' : OrientedTanglePicture s}
    (h : P.IsFilling Q F) (h' : P'.IsFilling Q' F') (hP : P.IsRecord D) (hP' : P'.IsRecord D)
    (hQ : ∀ i, (Q i).Isotopic (Q' i)) (hF : ∀ A ∈ F.pieces, IsJordanCurve A → A ∈ P.arcs ∨
      (∃ i, ∃ B ∈ (Q i).pieces, P.coord i '' B = A) ∨
        ∃ i p, ArcDiagram.isStart ss s (Sum.inr ⟨i, p⟩) = true ∧ P.mark (Sum.inr ⟨i, p⟩) ∈ A) :
    F.Isotopic F' := by
  obtain ⟨L, R, hN, hl⟩ := hP
  obtain ⟨L', R', hN', hl'⟩ := hP'
  choose ψ hψ hs hc using hQ
  obtain ⟨f, hf, hfF, hfc, hfL⟩ :=
    ArcPicture.IsFilling.exists_isIsotopic hN hN' h.isFilling h'.isFilling hψ
  have key : ∀ A ∈ F.pieces, IsJordanCurve A →
      (f '' A ∈ F'.counterclockwise ↔ A ∈ F.counterclockwise) := fun A hA hJ => by
    rcases hF A hA hJ with hAP | ⟨i, B, hB, rfl⟩ | ⟨i, p, hst, hm⟩
    · obtain ⟨l, -, rfl⟩ := hN.closed_arcs.surjOn ⟨hAP, hJ⟩
      rw [hfL, h.closed_arcs _ hAP, h'.closed_arcs _ (hN'.closed_arcs.mapsTo (mem_univ l)).1, ← hl,
        ← hl', hN.subset_inside_iff hN']
    · have h1 : f '' (P.coord i '' B) = P'.coord i '' (ψ i '' B) := by
        rw [image_image, image_image]
        refine image_congr fun w hw => hfc i w (mem_closedBall_zero_iff.1 ((Q i).curve_subset ?_))
        obtain ⟨z, -, rfl⟩ := hB
        exact (connectedComponentIn_subset _ _ hw).1
      rw [h1, h'.closed_pieces i _ ((hψ i).image_mem_pieces_iff.2 hB), h.closed_pieces i B hB,
        ← hc i, (ψ i).injective.image_injective.mem_set_image]
    · obtain ⟨g, -, hgm, hgf⟩ := hf.exists_angle_map (some i)
      have h1 : 𝓝[>] P'.angle (.inr ⟨i, p⟩) = map g (𝓝[>] P.angle (.inr ⟨i, p⟩)) := by
        rw [show P'.angle (.inr ⟨i, p⟩) = g (P.angle (.inr ⟨i, p⟩)) from (hgm p).symm,
          ← g.image_Ioi]
        exact (g.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _).symm
      rw [h.closed_curves i p hst A hA hJ hm, h'.closed_curves i p hst (f '' A)
        (hfF.image_mem_pieces_iff.2 hA) (hJ.image f) (hf.map_mark _ ▸ mem_image_of_mem f hm), h1,
        eventually_map]
      refine eventually_congr (.of_forall fun θ => ?_)
      rw [← hgf, inside_image, f.injective.mem_set_image]
  refine ⟨f, hfF, ?_, Subset.antisymm ?_ fun B hB => ?_⟩
  · rw [h.isFilling.crossings_eq]
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    rw [← P.coordHomeo_apply, ← (P.coordHomeo i).map_nhds_eq, eventually_map]
    filter_upwards [h.eventually_starts_iff i q hq, hs i q hq,
      (ψ i).continuous.continuousAt.eventually (h'.eventually_starts_iff i _
        ((hψ i).2.2.2.2.1 ▸ mem_image_of_mem _ hq)),
      isOpen_ball.mem_nhds ((Q i).crossings_subset hq)] with w h1 h2 h3 h4
    rw [P.coordHomeo_apply, hfc i w (mem_ball_zero_iff.1 h4).le, h3, h2, h1]
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨h1, h2⟩ := F.counterclockwise_subset hA
    exact (key A h1 h2).2 hA
  · obtain ⟨h1, h2⟩ := F'.counterclockwise_subset hB
    obtain ⟨A, rfl⟩ : ∃ A, f '' A = B := ⟨_, image_preimage_eq B f.surjective⟩
    have h3 : IsJordanCurve A := f.toEquiv.symm_image_image A ▸ h2.image f.symm
    exact mem_image_of_mem _ ((key A (hfF.image_mem_pieces_iff.1 h1) h3).1 hB)

/-- A record is one of the results of placing oriented tangle diagrams into the holes of an oriented
planar arc diagram if and only if it draws, up to isotopy, a result of placing pictures of them into
the holes of a picture. -/
theorem OrientedPlanarArcCode.IsActOriented.iso_iff {V : OrientedTangleDiagram s}
    (hV : D.IsActOriented T V) : V.Iso U ↔ ∃ (P : OrientedArcPicture (Fin d) ss s)
      (Q : ∀ i, OrientedTanglePicture (ss i)) (F : OrientedTanglePicture s), P.IsFilling Q F ∧
        P.IsRecord D ∧ (∀ i, ∃ E, (T i).Draws E ∧ E.Isotopic (Q i)) ∧
          ∃ E, U.Draws E ∧ E.Isotopic F := by
  obtain ⟨P₀, Q₀, F₀, h₀, hD₀, hT₀, hV₀, hF⟩ := hV.exists_isFilling
  constructor
  · intro hU
    obtain ⟨E, hE⟩ := U.exists_draws
    exact ⟨P₀, Q₀, F₀, h₀, hD₀, fun i => ⟨Q₀ i, hT₀ i, .refl _⟩, E, hE, (hV₀.isotopic hE hU).symm⟩
  · rintro ⟨P, Q, F, h, hD, hT, E, hU, hE⟩
    refine hV₀.iso hU ((h₀.isotopic h hD₀ hD (fun i => ?_) hF).trans hE.symm)
    obtain ⟨E, h1, h2⟩ := hT i
    exact ((hT₀ i).isotopic h1 (.refl _)).trans h2

/-- **Placing oriented tangle diagrams into the holes of an oriented planar arc diagram is placing
their pictures into the holes of its picture.** -/
theorem OrientedPlanarArcCode.composite_iso_iff {m : ℕ} {J : D.PieceRegion T → Fin m}
    (hJ : D.IsRegionGluing T J) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    (D.composite T J ν hJ).Iso U ↔ ∃ (P : OrientedArcPicture (Fin d) ss s)
      (Q : ∀ i, OrientedTanglePicture (ss i)) (F : OrientedTanglePicture s), P.IsFilling Q F ∧
        P.IsRecord D ∧ (∀ i, ∃ E, (T i).Draws E ∧ E.Isotopic (Q i)) ∧
          ∃ E, U.Draws E ∧ E.Isotopic F :=
  (isActOriented_composite hJ ν).iso_iff

end BarNatan
