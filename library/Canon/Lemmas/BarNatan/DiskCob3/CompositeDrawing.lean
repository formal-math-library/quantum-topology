/-
Drawings of composite tangle diagrams and the curves of their smoothings.
-/
import Canon.BarNatan.TangleMovieEntry
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Oriented
import Canon.Lemmas.BarNatan.DiskCob3.NumberedDrawing
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Drawings of composite tangle diagrams

Drawings of tangle diagrams, placed into the holes of a drawing of a planar arc diagram, give a
drawing of the composite tangle diagram.  In every state the composite has the same curves as the
pieces, and `BarNatan.OrientedPlanarArcCode.SameClosedCurve` matches equal curves.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.IsDrawnIn Q P W`: the drawing `W` of a composite is put together
  from drawings `P i` of the pieces, placed into the holes of `Q`.
* `BarNatan.OrientedPlanarArcCode.exists_isDrawnIn`: such drawings exist.
* `BarNatan.OrientedPlanarArcCode.IsDrawnIn.smoothingIn_eq`: the smoothings of the composite are
  those of the pieces, placed into the holes.
* `BarNatan.OrientedPlanarArcCode.IsDrawnIn.curveIn_eq`: the closed curves that `SameClosedCurve`
  matches are equal.
-/

open CategoryTheory Set Jordan

noncomputable section

namespace BarNatan

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} {D : OrientedPlanarArcCode (Fin d) ss s}
  {T : ∀ i, OrientedTangleDiagram (ss i)} {m : ℕ} {J : D.PieceRegion T → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T} {hJ : D.IsRegionGluing T J}

/-! ### The record of a composite -/

variable (J ν hJ) in
/-- The two sides of a closed curve through the seams. -/
theorem sides_composite_seam (γ : D.SeamLoop T) {i : Fin d} {p : Fin (ss i).length}
    (hp : ⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧ = γ.1) :
    (D.composite T J ν hJ).sides ((D.loopKind T ν).symm (Sum.inr γ)) =
      s(J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))),
        J (Sum.inl (D.toPlanarArcCode.region
          (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) := by
  obtain ⟨_, hc⟩ := γ
  subst hp
  refine (compositeSides_symm hJ ν _).trans ((congrArg (fun q : Fin m × Fin m => s(q.1, q.2))
    ((D.arcSides_eq_crossing T J (Sum.inl (Sum.inr ⟨i, p⟩))).trans (crossing_hole J i p))).trans ?_)
  dsimp only
  split
  · rfl
  · exact Sym2.eq_swap

/-- A closed curve through the seams passes through a marked point of a hole. -/
theorem exists_mk_eq_seam (γ : D.SeamLoop T) :
    ∃ (i : Fin d) (p : Fin (ss i).length), ⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧ = γ.1 ∧
      PlanarArcCode.OnSubstLoop D.toPlanarArcCode.toArcDiagram
        (fun i => (T i).toTangleDiagram.outside.toArcDiagram) i p := by
  obtain ⟨c, hc⟩ := γ
  obtain ⟨w, rfl⟩ := Quotient.exists_rep c
  obtain ⟨i, p, hr, -⟩ := exists_isStart_of_closed D (fun i => (T i).outside)
    fun x hx => hc x (Quotient.sound (Setoid.symm' _ hx))
  exact ⟨i, p, Quotient.sound hr, fun x hx =>
    hc x (Quotient.sound (Setoid.trans' _ (Setoid.symm' _ hx) hr))⟩

/-- The regions of a composite diagram are glued from those of the pieces. -/
theorem isGluing_composite : PlanarArcCode.IsGluing D.toPlanarArcCode
    (fun i => (T i).toTangleDiagram.outside) finSigmaFinEquiv
    (D.composite T J ν hJ).toTangleDiagram.outside J := by
  refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, fun q => rfl, fun c p => rfl, rfl, fun c => rfl,
    fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨k, rfl⟩ := (D.loopKind T ν).symm.surjective l
    rcases k with (l₀ | ⟨i, l₀⟩) | γ
    · exact .inl ⟨l₀, (compositeSides_symm hJ ν (Sum.inl (Sum.inl l₀))).symm⟩
    · exact .inr (.inl ⟨i, l₀, (compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩))).symm⟩)
    · obtain ⟨i, p, h, hp⟩ := exists_mk_eq_seam γ
      exact .inr (.inr ⟨i, p, hp, (sides_composite_seam J ν hJ γ h).symm⟩)
  · rintro (⟨l₀, rfl⟩ | ⟨i, l₀, rfl⟩ | ⟨i, p, hp, rfl⟩)
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inl l₀))⟩
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩))⟩
    · exact ⟨_, sides_composite_seam J ν hJ
        ⟨_, fun x hx => hp x (Setoid.symm' _ (Quotient.exact hx))⟩ rfl⟩

/-! ### Drawings of a composite -/

/-- The drawing `W` of a composite tangle diagram is put together from the drawing `Q` of the planar
arc diagram and the drawings `P i` of the pieces. -/
structure IsDrawnIn (Q : D.toPlanarArcCode.Drawing)
    (P : ∀ i, (T i).NumberedDrawing)
    (W : (D.composite T J ν hJ).NumberedDrawing) : Prop where
  isPlacing : Q.toArcPicture.IsPlacing (fun i => (P i).toArcPicture) finSigmaFinEquiv W.toArcPicture
  face_subset : ∀ r, Q.face r ⊆ W.face (J (Sum.inl r))
  image_face_subset : ∀ i r,
    Q.inHole i (P i).toHoledDisc '' (P i).face r ⊆ W.face (J (Sum.inr ⟨i, r⟩))

variable (J ν hJ) in
/-- **Drawings of a planar arc diagram and of the pieces give a drawing of the composite.** -/
theorem exists_isDrawnIn (Q : D.toPlanarArcCode.Drawing)
    (P : ∀ i, (T i).NumberedDrawing) :
    ∃ W : (D.composite T J ν hJ).NumberedDrawing, IsDrawnIn Q P W := by
  obtain ⟨F, hF⟩ := ArcPicture.exists_isPlacing_of_angle_eq (D := Q.toArcPicture)
    (E := fun i => (P i).toArcPicture) finSigmaFinEquiv fun i p =>
      ((P i).isCollared.angle_eq none p).trans (Q.isCollared.angle_eq (some i) p).symm
  obtain ⟨L, R, h, h1, h2⟩ := hF.exists_isNumbering Q.isNumbering (fun i => (P i).isNumbering) rfl
    (isGluing_composite (J := J) (ν := ν) (hJ := hJ))
  exact ⟨⟨⟨F, hF.isCollared Q.isCollared fun i => (P i).isCollared, _, rfl, L, R, h⟩, L, R, h⟩,
    hF, h1, h2⟩

variable {Q : D.toPlanarArcCode.Drawing} {P : ∀ i, (T i).NumberedDrawing}
  {W : (D.composite T J ν hJ).NumberedDrawing}

/-- Closed arcs of a composite with the same sides are equal. -/
theorem loop_eq_of_sides {l l'} (h : (D.composite T J ν hJ).sides l =
    (D.composite T J ν hJ).toTangleDiagram.outside.sides l') : W.loop l = W.loop l' :=
  congrArg W.loop (PlanarArcCode.sides_injective (D.composite T J ν hJ).toTangleDiagram.outside h)

namespace IsDrawnIn

section Curves

variable (h : IsDrawnIn Q P W)
include h

/-- The closed arcs of the planar arc diagram. -/
theorem loop_arc (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    W.loop ((D.loopKind T ν).symm (Sum.inl (Sum.inl l))) = Q.loop l := by
  obtain ⟨l', h1, h2⟩ := h.isPlacing.exists_loop Q.isNumbering (fun i => (P i).isNumbering)
    W.isNumbering h.face_subset l
  rw [← h1]
  exact loop_eq_of_sides ((compositeSides_symm hJ ν (Sum.inl (Sum.inl l))).trans h2.symm)

/-- The closed arcs of the pieces. -/
theorem loop_piece (i : Fin d) (l : Fin (T i).arcs.loops) :
    W.loop ((D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩))) =
      Q.inHole i (P i).toHoledDisc '' (P i).loop l := by
  obtain ⟨l', h1, h2⟩ := h.isPlacing.exists_loop_hole Q.isNumbering (fun i => (P i).isNumbering)
    W.isNumbering h.image_face_subset i l
  rw [← h1]
  exact loop_eq_of_sides ((compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l⟩))).trans h2.symm)

/-- The closed curves made of arcs of the diagram and of the pieces. -/
theorem loop_seam (γ : D.SeamLoop T) {z} (hz : ⟦z⟧ = γ.1) :
    W.loop ((D.loopKind T ν).symm (Sum.inr γ)) =
      ArcPicture.seamCurve D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) Q.toArcPicture
        (fun i => (P i).toArcPicture) z := by
  obtain ⟨i, p, h0, hp⟩ := exists_mk_eq_seam γ
  obtain ⟨l', h1, h2⟩ := h.isPlacing.exists_loop_seam Q.isNumbering (fun i => (P i).isNumbering)
    W.isNumbering h.face_subset hp
  refine (loop_eq_of_sides ((sides_composite_seam J ν hJ γ h0).trans h2.symm)).trans
    (h1.trans (ArcPicture.seamCurve_eq (Quotient.exact (h0.trans hz.symm))))

/-- **The smoothings of a composite** are those of the pieces, placed into the holes. -/
theorem smoothingIn_eq (a : (D.composite T J ν hJ).State) :
    (D.composite T J ν hJ).smoothingIn W a =
      Q.cobOp.obj fun i => (T i).smoothingIn (P i) (pieceState T a i) := by
  refine DiskCob3.eq_of_curve_eq ?_
  have h1 := h.isPlacing.actCurve_eq (fun i => (P i).isCollared)
    fun x => (DiskCob3.crossing ((T x.1).oddOver x.2) (a (finSigmaFinEquiv x))).curve
  refine Eq.trans ?_ h1.symm
  exact congrArg W.actCurve (funext fun c => congrArg (fun x => (DiskCob3.crossing
    ((T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2) (a x)).curve)
      (finSigmaFinEquiv.apply_symm_apply c).symm)

/-- The darts of the crossings of a composite. -/
theorem mark_eq (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    W.mark (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
      Q.inHole i (P i).toHoledDisc ((P i).mark (Sum.inr ⟨c, p⟩)) := by
  refine (h.isPlacing.mark_hole (finSigmaFinEquiv ⟨i, c⟩) p).trans ?_
  exact congrArg (fun x : Σ i, Fin (T i).numCrossings => Q.inHole x.1 (P x.1).toHoledDisc
    ((P x.1).mark (Sum.inr ⟨x.2, p⟩))) (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)

end Curves

end IsDrawnIn

/-! ### The closed curves of the smoothings -/

section PlacedCurves

variable (Q : D.toPlanarArcCode.Drawing) (P : ∀ i, (T i).NumberedDrawing)

/-- The closed curves of smoothings of the pieces that are placed into the holes. -/
def placedCurve (b : ∀ i, (T i).State) :
    (D.toPlanarArcCode.toArcDiagram.smoothing fun i => (T i).smoothing (b i)).Loop → Set ℂ :=
  ArcPicture.placedLoop D.toPlanarArcCode.toArcDiagram
    (fun i => ((T i).smoothing (b i)).toArcDiagram) Q.toArcPicture
    (fun i => ((T i).smoothingIn (P i) (b i)).picture) Q.loop fun i => (T i).curveIn (P i) (b i)

/-- The type of smoothings of the pieces that are placed into the holes. -/
theorem isReading_placedCurve (b : ∀ i, (T i).State) :
    (Q.cobOp.obj fun i => (T i).smoothingIn (P i) (b i)).IsReading
      (D.toPlanarArcCode.toArcDiagram.smoothing fun i => (T i).smoothing (b i))
      (placedCurve Q P b) :=
  ArcPicture.isReading_place Q.isCollared Q.isNumbering.pair
    (fun i => (T i).isReading_smoothingIn (P i) (b i)) Q.isNumbering.closed_arcs
    D.toPlanarArcCode.isRegions.1

theorem inHole_eq (i : Fin d) (b : (T i).State) (z : ℂ) : Q.inHole i (P i).toHoledDisc z =
    Q.inHole i ((T i).smoothingIn (P i) b).picture.toHoledDisc z := by
  rw [HoledDisc.inHole, HoledDisc.inHole, (P i).isCollared.start_none]
  rfl

variable {Q P} {W : (D.composite T J ν hJ).NumberedDrawing} (h : IsDrawnIn Q P W)
include h

/-- **The closed curves that `SameClosedCurve` matches are equal.** -/
theorem IsDrawnIn.curveIn_eq (a : (D.composite T J ν hJ).State) {x y}
    (hxy : D.SameClosedCurve T J ν hJ a x y) :
    (D.composite T J ν hJ).curveIn W a x = placedCurve Q P (pieceState T a) y := by
  have hW := (D.composite T J ν hJ).isReading_smoothingIn W a
  have hQ := isReading_placedCurve Q P (pieceState T a)
  rw [← h.smoothingIn_eq] at hQ
  rcases x with n | u | γ
  · rcases y with l | ⟨i, l | v | δ⟩ | δ
    · have hn : n = (D.loopKind T ν).symm (Sum.inl (Sum.inl l)) := Fin.ext hxy
      exact (congrArg W.loop hn).trans (h.loop_arc l)
    · have hn : n = (D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩)) := Fin.ext hxy
      refine (congrArg W.loop hn).trans ((h.loop_piece i l).trans ?_)
      exact image_congr fun z _ => inHole_eq Q P i _ z
    · exact hxy.elim
    · exact hxy.elim
    · obtain ⟨q, z, hn, h1, h2⟩ := hxy
      have hn : n = (D.loopKind T ν).symm (Sum.inr (ν q)) := by
        exact Fin.ext (hn.trans (congrArg (_ + ·) (congrArg Fin.val (ν.symm_apply_apply q)).symm))
      refine hW.eq_of_mem hQ (z := Q.mark z) ?_ ?_
      · refine ((congrArg W.loop hn).trans (h.loop_seam (ν q) h1)).symm.subset ?_
        exact ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt z)
      · refine (ArcPicture.seamCurve_eq (Quotient.exact (h2.trans δ.1.out_eq.symm))).subset ?_
        exact ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt z)
  · exact isEmptyElim u.2
  · rcases y with l | ⟨i, l | v | δ⟩ | δ
    · exact hxy.elim
    · exact hxy.elim
    · exact hxy.elim
    · obtain ⟨c, p, h1, h2⟩ := hxy
      refine hW.eq_of_mem hQ (z := W.mark (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) ?_ ?_
      · exact TangleDiagram.arcAt_subset_curveIn h1 (ArcPicture.mark_mem_arcAt _)
      · rw [h.mark_eq, inHole_eq Q P i (pieceState T a i)]
        exact mem_image_of_mem _
          (TangleDiagram.arcAt_subset_curveIn h2 (ArcPicture.mark_mem_arcAt _))
    · obtain ⟨i, c, p, z, h1, h2, h3⟩ := hxy
      refine hW.eq_of_mem hQ (z := Q.mark z) ?_ ?_
      · refine TangleDiagram.arcAt_subset_curveIn h1 ?_
        have h4 := h.isPlacing.arcs_eq Q.isNumbering.pair fun i => (P i).isNumbering.pair
        have h5 : W.mark (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) ∈ ArcPicture.seamCurve
            D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) Q.toArcPicture
            (fun i => (P i).toArcPicture) (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) := by
          rw [h.mark_eq]
          exact ArcPicture.seamArc_subset_seamCurve _
            (mem_image_of_mem _ (ArcPicture.mark_mem_arcAt (P := (P i).toArcPicture) _))
        have h6 := ArcPicture.arcAt_eq (P := W.toArcPicture) (h4.symm.subset (.inr ⟨_, rfl⟩)) h5
        exact h6.symm.subset ((ArcPicture.seamCurve_eq h2).symm.subset
          (ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt z)))
      · refine (ArcPicture.seamCurve_eq (Quotient.exact (h3.trans δ.1.out_eq.symm))).subset ?_
        exact ArcPicture.seamArc_subset_seamCurve _ (ArcPicture.mark_mem_arcAt z)

end PlacedCurves

end OrientedPlanarArcCode

end BarNatan
