/-
The composite record is a result of placing tangle diagrams into the holes of a planar arc diagram.
-/
import Canon.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleActRegions

/-!
# The record of a composite tangle diagram

The record `BarNatan.OrientedPlanarArcCode.composite` of the oriented tangle diagram obtained by
placing oriented tangle diagrams into the holes of an oriented planar arc diagram, for given
numberings of its regions and of its closed curves through the seams, is a result of placing the
diagrams into the holes in the sense of `BarNatan.OrientedPlanarArcCode.IsActOriented`; such
numberings exist, and every result is a record of the same diagram as the composite.

## Main results

* `BarNatan.OrientedPlanarArcCode.isActOriented_composite`: the composite record is a result.
* `BarNatan.OrientedPlanarArcCode.exists_isRegionGluing`: the regions can be numbered.
* `BarNatan.OrientedPlanarArcCode.IsActOriented.iso_composite`: every result is a record of the
  diagram of the composite record.
* `BarNatan.OrientedPlanarArcCode.composite_iso`: the composite records for two numberings are
  records of one diagram.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode (Fin d) ss s} {T : ∀ i, OrientedTangleDiagram (ss i)}
  {m : ℕ} {J : D.PieceRegion T → Fin m}

variable (D T) in
/-- The record of the oriented planar arc diagram that the composite diagram is outside small
disks around its crossings, its regions numbered by `J` and its closed arcs as in
`BarNatan.OrientedPlanarArcCode.loopKind`: the holes are the small disks around the crossings of
all the `T i`, numbered piece after piece; the arcs are the curves made of arcs of `D` and of
the `T i`; the region at a marked point or at a base point is the region of `D` or of the piece
`T i` there. -/
def compositeCode (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    OrientedPlanarArcCode (Fin (∑ i, (T i).numCrossings))
      (fun c => dartString fun p =>
        (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s :=
  .mk (.mk ((D.toPlanarArcCode.toArcDiagram.subst
        fun i => (T i).outside.toPlanarArcCode.toArcDiagram).reindex finSigmaFinEquiv) m
      (Sum.elim (fun q => J (Sum.inl (D.toPlanarArcCode.region (Sum.inl q))))
        fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
          (T (finSigmaFinEquiv.symm y.1).1).outside.toPlanarArcCode.region
            (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩))
      (fun c => c.elim (J (Sum.inl (D.toPlanarArcCode.base none)))
        fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
          (T (finSigmaFinEquiv.symm c).1).outside.toPlanarArcCode.base
            (some (finSigmaFinEquiv.symm c).2)⟩))
      (compositeSides hJ ν) (D.isRegions_composite T hJ ν))
    (compositeLeft hJ ν) (compositeLeft_mem hJ ν)
    ((IsOrientedBy.subst D.oriented fun i => (T i).outside.oriented).reindex finSigmaFinEquiv)

/-- The composite record is the oriented tangle diagram which, outside small disks around its
crossings, is the oriented planar arc diagram with the record `compositeCode`. -/
theorem composite_eq_ofOutside (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    D.composite T J ν hJ = OrientedTangleDiagram.ofOutside (n := ∑ i, (T i).numCrossings)
      (fun c p => (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩))
      (fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp (finSigmaFinEquiv.symm c).2 p)
      (D.compositeCode T J ν hJ)
      (fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2) :=
  rfl

/-- The two sides of a closed curve of the composite diagram, by its kind. -/
theorem compositeSides_symm (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
      (Σ i, Fin (T i).arcs.loops)) ⊕ D.SeamLoop T) :
    compositeSides hJ ν ((D.loopKind T ν).symm k) =
      Sum.elim (Sum.elim (fun l₀ => (D.toPlanarArcCode.sides l₀).map fun a => J (Sum.inl a))
          fun y => ((T y.1).sides y.2).map fun b => J (Sum.inr ⟨y.1, b⟩))
        (fun c => s((seamCrossing hJ c).1, (seamCrossing hJ c).2)) k := by
  rw [compositeSides, Equiv.apply_symm_apply]

/-- The left side of a closed curve of the composite diagram, by its kind. -/
theorem compositeLeft_symm (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
      (Σ i, Fin (T i).arcs.loops)) ⊕ D.SeamLoop T) :
    compositeLeft hJ ν ((D.loopKind T ν).symm k) =
      Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
          fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩))
        (fun c => (seamCrossing hJ c).2) k := by
  rw [compositeLeft, Equiv.apply_symm_apply]

/-- The two sides of a closed arc of the record `compositeCode`, by its kind. -/
theorem sides_compositeCode (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
      (Σ i, Fin (T i).arcs.loops)) ⊕ D.SeamLoop T) :
    (D.compositeCode T J ν hJ).toPlanarArcCode.sides ((D.loopKind T ν).symm k) =
      Sum.elim (Sum.elim (fun l₀ => (D.toPlanarArcCode.sides l₀).map fun a => J (Sum.inl a))
          fun y => ((T y.1).sides y.2).map fun b => J (Sum.inr ⟨y.1, b⟩))
        (fun c => s((seamCrossing hJ c).1, (seamCrossing hJ c).2)) k :=
  compositeSides_symm hJ ν k

/-- The left side of a closed arc of the record `compositeCode`, by its kind. -/
theorem left_compositeCode (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
      (Σ i, Fin (T i).arcs.loops)) ⊕ D.SeamLoop T) :
    (D.compositeCode T J ν hJ).left ((D.loopKind T ν).symm k) =
      Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
          fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩))
        (fun c => (seamCrossing hJ c).2) k :=
  compositeLeft_symm hJ ν k

/-- The regions on the right and on the left of the arc of `D` at a marked point of a hole. -/
theorem crossing_hole (J : D.PieceRegion T → Fin m) (i : Fin d) (p : Fin (ss i).length) :
    crossing D (fun i => (T i).outside) J (Sum.inl (Sum.inr ⟨i, p⟩)) =
      if isStart ss s (Sum.inr ⟨i, p⟩) = true then
        (J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))),
          J (Sum.inl (D.toPlanarArcCode.region
            (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))
      else
        (J (Sum.inl (D.toPlanarArcCode.region
            (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))),
          J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩)))) :=
  rfl

/-- The regions on the right and on the left of the closed curve through the seams that passes
through a marked point of a hole of `D` at which an arc of `D` starts: the region at that marked
point is on the right, and the region at the other end of the arc is on the left. -/
theorem seamCrossing_hole (hJ : D.IsRegionGluing T J) (i : Fin d) (p : Fin (ss i).length)
    (hst : isStart ss s (Sum.inr ⟨i, p⟩) = true)
    (hc : ∀ x, (⟦x⟧ : Quotient (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
        fun i => (T i).outside.toPlanarArcCode.toArcDiagram) substSeam_involutive)) =
      ⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧ → substSeam x ≠ x) :
    seamCrossing hJ ⟨⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧, hc⟩ =
      (J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))),
        J (Sum.inl (D.toPlanarArcCode.region
          (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) :=
  (D.arcSides_eq_crossing T J _).trans ((crossing_hole J i p).trans (if_pos hst))

/-- The record `compositeCode` is a record of the result of placing, into the holes of `D`, the
oriented planar arc diagrams that the `T i` are outside their crossings. -/
theorem isSubst_compositeCode (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    D.IsSubst (fun i => (T i).outside) finSigmaFinEquiv (D.compositeCode T J ν hJ) := by
  have hcl : ∀ {w : OSubstEnd ss s fun i c => dartString fun p => (T i).start (Sum.inr ⟨c, p⟩)}
      (hc : ∀ x, (⟦x⟧ : Quotient (curveSetoid (substArc_involutive D.toArcDiagram
          fun i => (T i).outside.toArcDiagram) substSeam_involutive)) = ⟦w⟧ → substSeam x ≠ x),
      ∀ x, (curveSetoid (substArc_involutive D.toArcDiagram
          fun i => (T i).outside.toArcDiagram) substSeam_involutive).r w x → substSeam x ≠ x :=
    fun hc x hx => hc x (Quotient.sound ((curveSetoid _ _).iseqv.symm hx))
  refine ⟨rfl, J, ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, fun q => rfl, fun c p => rfl, rfl,
    fun c => rfl, fun e => ⟨?_, ?_⟩⟩, fun e r => ⟨?_, ?_⟩⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨k, rfl⟩ := (D.loopKind T ν).symm.surjective l
    rw [sides_compositeCode]
    rcases k with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
    · exact Or.inl ⟨l₀, rfl⟩
    · exact Or.inr (Or.inl ⟨i, l₀, rfl⟩)
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      obtain ⟨i, p, hr, hst⟩ := exists_isStart_of_closed D (fun i => (T i).outside) (hcl hc)
      refine Or.inr (Or.inr ⟨i, p, fun x hx => hc x (Quotient.sound
        ((curveSetoid _ _).iseqv.trans ((curveSetoid _ _).iseqv.symm hx) hr)), ?_⟩)
      have h1 := (crossing_eq_of_curveSetoid D (fun i => (T i).outside) J hJ.2.1 hr).trans
        (D.arcSides_eq_crossing T J w).symm
      rw [crossing_hole, if_pos hst] at h1
      exact congrArg (fun q : Fin m × Fin m => s(q.1, q.2)) h1
  · rintro (⟨l₀, rfl⟩ | ⟨i, l₀, rfl⟩ | ⟨i, p, hO, rfl⟩)
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inl l₀))⟩
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩))⟩
    · refine ⟨_, (compositeSides_symm hJ ν (Sum.inr ⟨⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧,
        fun x hx => hO x ((curveSetoid _ _).iseqv.symm (Quotient.exact hx))⟩)).trans ?_⟩
      show s((crossing D (fun i => (T i).outside) J (Sum.inl (Sum.inr ⟨i, p⟩))).1,
        (crossing D (fun i => (T i).outside) J (Sum.inl (Sum.inr ⟨i, p⟩))).2) = _
      rw [crossing_hole]
      split
      · rfl
      · exact Sym2.eq_swap
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := (D.loopKind T ν).symm.surjective l
    rw [sides_compositeCode, left_compositeCode]
    rcases k with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
    · exact Or.inl ⟨l₀, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, l₀, rfl, rfl⟩)
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      obtain ⟨i, p, hr, hst⟩ := exists_isStart_of_closed D (fun i => (T i).outside) (hcl hc)
      have h1 := (crossing_eq_of_curveSetoid D (fun i => (T i).outside) J hJ.2.1 hr).trans
        (D.arcSides_eq_crossing T J w).symm
      rw [crossing_hole, if_pos hst] at h1
      exact Or.inr (Or.inr ⟨i, p, fun x hx => hc x (Quotient.sound
        ((curveSetoid _ _).iseqv.trans ((curveSetoid _ _).iseqv.symm hx) hr)), hst,
        congrArg (fun q : Fin m × Fin m => s(q.1, q.2)) h1, congrArg Prod.snd h1⟩)
  · rintro (⟨l₀, rfl, rfl⟩ | ⟨i, l₀, rfl, rfl⟩ | ⟨i, p, hO, hst, rfl, rfl⟩)
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inl l₀)),
        compositeLeft_symm hJ ν (Sum.inl (Sum.inl l₀))⟩
    · exact ⟨_, compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩)),
        compositeLeft_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩))⟩
    · have h1 := seamCrossing_hole hJ i p hst
        fun x hx => hO x ((curveSetoid _ _).iseqv.symm (Quotient.exact hx))
      exact ⟨_, (compositeSides_symm hJ ν (Sum.inr _)).trans
          (congrArg (fun q : Fin m × Fin m => s(q.1, q.2)) h1),
        (compositeLeft_symm hJ ν (Sum.inr _)).trans (congrArg Prod.snd h1)⟩

/-- **The composite record is a result of placing the tangle diagrams into the holes**, in the
sense of `BarNatan.OrientedPlanarArcCode.IsActOriented`. -/
theorem isActOriented_composite (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    D.IsActOriented T (D.composite T J ν hJ) :=
  ⟨_, isSubst_compositeCode hJ ν, composite_eq_ofOutside hJ ν⟩

variable (D T)

/-- The regions of the result of placing tangle diagrams into the holes of a planar arc diagram
can be numbered. -/
theorem exists_isRegionGluing : ∃ (m : ℕ) (J : D.PieceRegion T → Fin m), D.IsRegionGluing T J :=
  ⟨_, PlanarArcCode.glue D.toPlanarArcCode fun i => (T i).outside.toPlanarArcCode,
    PlanarArcCode.glue_surjective _ _, PlanarArcCode.glue_seam _ _, PlanarArcCode.glue_base _ _,
    fun f hseam hbase _ _ h => PlanarArcCode.apply_eq_of_glue_eq _ _ f hseam hbase h⟩

variable {D T}

/-- Every result of placing oriented tangle diagrams into the holes of an oriented planar arc
diagram is a record of the diagram of the composite record, for every numbering. -/
theorem IsActOriented.iso_composite {U : OrientedTangleDiagram s} (h : D.IsActOriented T U)
    (hJ : D.IsRegionGluing T J) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    U.Iso (D.composite T J ν hJ) :=
  h.iso (isActOriented_composite hJ ν)

/-- The composite records for two numberings of the regions and of the closed curves through the
seams are records of one oriented tangle diagram. -/
theorem composite_iso (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) {m' : ℕ}
    {J' : D.PieceRegion T → Fin m'} (hJ' : D.IsRegionGluing T J')
    (ν' : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    (D.composite T J ν hJ).Iso (D.composite T J' ν' hJ') :=
  (isActOriented_composite hJ ν).iso (isActOriented_composite hJ' ν')

/-- The numbering of the regions of a result of placing oriented tangle diagrams into the holes
of an oriented planar arc diagram: a result is, up to the order of its closed curves without
crossings, a composite record. -/
theorem IsActOriented.exists_isRegionGluing {U : OrientedTangleDiagram s}
    (h : D.IsActOriented T U) :
    ∃ (J : D.PieceRegion T → Fin U.regions), D.IsRegionGluing T J ∧
      (∀ q, U.region (Sum.inl q) = J (Sum.inl (D.toPlanarArcCode.region (Sum.inl q)))) ∧
      U.base none = J (Sum.inl (D.toPlanarArcCode.base none)) := by
  obtain ⟨F, ⟨-, J, hG, -⟩, rfl⟩ := h
  exact ⟨J, ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩, hG.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩

end OrientedPlanarArcCode

end BarNatan
