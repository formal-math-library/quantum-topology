/-
The regions of a saddle between two states as classes of points.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SideDart

/-!
# Regions of saddles as classes of points

The regions of the saddle between two states are the classes of points joined by the edges and by
the oriented arcs at the crossings that one of the two states resolves in the oriented way.  A
class through a crossing that both resolve in the disoriented way is a strip, with one boundary
curve, and any other class is an annulus, with two.

## Main results

* `Diagram.PD.CutClass`, `Diagram.PD.saddleRegionEquiv`.
* `Diagram.PD.two_mul_euler_saddleSurface`: twice the Euler characteristic of a region is the
  number of its darts at crossings that both states resolve in the disoriented way.
-/

noncomputable section

open scoped Classical

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum Relation

variable (D : PD) (o : D.Orientation)

/-- Follows the oriented arcs and stops at the cut crossings. -/
def cutStop (P : D.Crossing → Prop) (d : D.Dart) : D.Dart :=
  if P d.1 then d else D.smooth (D.orientedState o) d

/-- One step along a strand that stops at the cut crossings. -/
def CutStep (P : D.Crossing → Prop) (u v : D.Dart) : Prop :=
  D.edge u = v ∨ D.cutStop o P u = v

/-- Strands and circles of points cut at the given crossings. -/
def CutClass (P : D.Crossing → Prop) : Type := Quot (D.CutStep o P) ⊕ Fin D.loops

/-- The class of a point. -/
def cutClass (P : D.Crossing → Prop) : D.Dart ⊕ Fin D.loops → D.CutClass o P :=
  Sum.map (Quot.mk _) id

variable {D o} {P Q : D.Crossing → Prop} {s : D.State}

theorem markStop_eq_cutStop : D.markStop o s = D.cutStop o (D.IsDisorientedAt o s) := by
  funext d
  unfold markStop cutStop
  by_cases h : D.IsDisorientedAt o s d.1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, D.smooth_eq_of_not_isDisorientedAt o s h]

theorem cutClass_surjective : Surjective (D.cutClass o P) := by
  rintro (q | l)
  · obtain ⟨d, rfl⟩ := Quot.exists_rep q
    exact ⟨.inl d, rfl⟩
  · exact ⟨.inr l, rfl⟩

instance : Finite (D.CutClass o P) :=
  Finite.of_surjective (D.cutClass o P) cutClass_surjective

/-- The ends of an edge are in one class. -/
theorem cutClass_edge (d : D.Dart) :
    D.cutClass o P (.inl (D.edge d)) = D.cutClass o P (.inl d) :=
  congrArg Sum.inl (Quot.sound (.inl rfl)).symm

/-- The sides of the two marks of a crossing that is not cut are in one class. -/
theorem cutClass_sideDart {c : D.Crossing} (h : ¬ P c) (k b : Bool) :
    D.cutClass o P (.inl (D.sideDart o c (!k) b)) =
      D.cutClass o P (.inl (D.sideDart o c k b)) := by
  refine congrArg Sum.inl (Quot.sound (.inr ?_)).symm
  rw [cutStop, D.sideDart_fst, if_neg h, D.smooth_sideDart]

/-- What holds of equal classes follows from edges and uncut crossings. -/
theorem apply_eq_of_cutClass_eq {β : Type*} (g : D.Dart ⊕ Fin D.loops → β)
    (hedge : ∀ d, g (.inl (D.edge d)) = g (.inl d))
    (hside : ∀ c k b, ¬ P c →
      g (.inl (D.sideDart o c (!k) b)) = g (.inl (D.sideDart o c k b)))
    {p q : D.Dart ⊕ Fin D.loops}
    (h : D.cutClass o P p = D.cutClass o P q) : g p = g q := by
  rcases p with d | l <;> rcases q with d' | l'
  · have hd : EqvGen (D.CutStep o P) d d' := Quot.eqvGen_exact (Sum.inl.inj h)
    induction hd with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact (hedge u).symm
      · unfold cutStop
        split_ifs with hu
        · rfl
        · obtain ⟨k, b, hkb⟩ := D.exists_sideDart o u
          rw [hkb, D.smooth_sideDart]
          exact (hside _ k b hu).symm
    | refl u => rfl
    | symm u v _ ih => exact (ih (congrArg Sum.inl (Quot.eqvGen_sound ‹_›))).symm
    | trans u v w huv hvw ih ih' =>
      exact (ih (congrArg Sum.inl (Quot.eqvGen_sound huv))).trans
        (ih' (congrArg Sum.inl (Quot.eqvGen_sound hvw)))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · rw [show l = l' from Sum.inr.inj h]

/-- Classes cut at more crossings are finer. -/
theorem cutClass_eq_of_imp (hPQ : ∀ c, Q c → P c) {p q : D.Dart ⊕ Fin D.loops}
    (h : D.cutClass o P p = D.cutClass o P q) : D.cutClass o Q p = D.cutClass o Q q :=
  apply_eq_of_cutClass_eq (D.cutClass o Q) (fun _ => cutClass_edge _)
    (fun _ k b hc => cutClass_sideDart (fun hQ => hc (hPQ _ hQ)) k b) h

variable (D o) in
/-- The class of a coarser cutting. -/
def coarsen (_ : ∀ c, Q c → P c) (C : D.CutClass o P) : D.CutClass o Q :=
  D.cutClass o Q (surjInv cutClass_surjective C)

theorem coarsen_cutClass (hPQ : ∀ c, Q c → P c) (p : D.Dart ⊕ Fin D.loops) :
    D.coarsen o hPQ (D.cutClass o P p) = D.cutClass o Q p :=
  cutClass_eq_of_imp hPQ (surjInv_eq cutClass_surjective _)

variable (D o s) in
/-- A point of a piece of the smoothing of a state. -/
def pieceRep (a : Piece (D.disorientedSmoothing o s)) : D.Dart ⊕ Fin D.loops :=
  (exists_liesOn_piece a).choose

theorem liesOn_pieceRep (a : Piece (D.disorientedSmoothing o s)) :
    D.LiesOnPiece o s (D.pieceRep o s a) a :=
  (exists_liesOn_piece a).choose_spec

/-- Points of one piece of a state are in one class. -/
theorem cutClass_eq_of_liesOn (hP : ∀ c, P c → D.IsDisorientedAt o s c)
    {p q : D.Dart ⊕ Fin D.loops} {a : Piece (D.disorientedSmoothing o s)}
    (hp : D.LiesOnPiece o s p a) (hq : D.LiesOnPiece o s q a) : D.cutClass o P p = D.cutClass o P q := by
  have hstrand : ∀ u v, EqvGen (D.StrandStep o s) u v →
      D.cutClass o P (.inl u) = D.cutClass o P (.inl v) := by
    intro u v huv
    refine cutClass_eq_of_imp hP (congrArg Sum.inl (Quot.eqvGen_sound ?_))
    refine huv.mono fun a b hab => ?_
    rwa [StrandStep, markStop_eq_cutStop] at hab
  rcases a with C | x
  · have hcirc : ∀ u v, StateCircles.circleSetoid D.edge (D.smooth s) u v →
        (D.dartCircle s u = C.1 ↔ D.dartCircle s v = C.1) ∧
          (D.dartCircle s u = C.1 → D.cutClass o P (.inl u) = D.cutClass o P (.inl v)) := by
      intro u v huv
      induction huv with
      | rel u v h =>
        rcases h with rfl | rfl
        · exact ⟨by rw [D.dartCircle_edge], fun _ => (cutClass_edge u).symm⟩
        · refine ⟨by rw [D.dartCircle_smooth], fun hu => ?_⟩
          refine hstrand _ _ (.rel _ _ (.inr ?_))
          simp [markStop, show ¬ D.IsDisorientedAt o s u.1 from fun h => C.2 u h hu]
      | refl u => exact ⟨Iff.rfl, fun _ => rfl⟩
      | symm u v _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
      | trans u v w _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
    rcases p with u | l <;> rcases q with v | l'
    · exact (hcirc u v ((D.dartCircle_eq_iff_circleSetoid s u v).1 (hp.trans hq.symm))).2 hp
    · exact absurd (hp.trans hq.symm) (D.dartCircle_ne_loopCircle s u l')
    · exact absurd (hq.trans hp.symm) (D.dartCircle_ne_loopCircle s v l)
    · rw [D.loopCircle_injective s (hp.trans hq.symm)]
  · rcases p with u | l
    · rcases q with v | l'
      · exact hstrand _ _ (.trans _ _ _ (.symm _ _ hp) hq)
      · exact hq.elim
    · exact hp.elim

/-- The dart at a side of a source lies on the interval that starts there. -/
theorem liesOn_sideDart_source {c : {c // D.IsDisorientedAt o s c}} (b : Bool) :
    D.LiesOnPiece o s (.inl (D.sideDart o c.1 false b)) (.inr (c, b)) := by
  show EqvGen _ _ _
  rw [markDart_eq_sideDart]
  exact .refl _

/-- The dart at a side of a sink lies on the interval that ends there. -/
theorem liesOn_sideDart_sink (x : (D.disorientedSmoothing o s).Source × Bool) :
    D.LiesOnPiece o s (.inl (D.sideDart o ((D.disorientedSmoothing o s).interval x).1.1 true
      ((D.disorientedSmoothing o s).interval x).2)) (.inr x) := by
  show EqvGen _ _ _
  have h := eqvGen_farSide (D := D) (o := o) (s := s) ((x.1, false), x.2)
  have hfar : D.farSide o s ((x.1, false), x.2) =
      ((((D.disorientedSmoothing o s).interval x).1, true),
        ((D.disorientedSmoothing o s).interval x).2) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact D.isSink_farSide o s _
  rw [hfar] at h
  refine h.trans _ _ _ ?_
  erw [markDart_eq_sideDart]
  exact .refl _

variable {t u : D.State}

/-- The crossing and the kind of a mark at an end. -/
def markKey : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u) →
    D.Crossing × Bool :=
  Sum.elim (Sum.elim (fun c => (c.1, false)) fun c => (c.1, true))
    (Sum.elim (fun c => (c.1, false)) fun c => (c.1, true))

/-- The class at a side of a mark at an end. -/
def markClass (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) (b : Bool) :
    D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c :=
  D.cutClass o _ (.inl (D.sideDart o (markKey m).1 (markKey m).2 b))

theorem markKey_markEquiv_inl (y : D.StateMark o s) :
    markKey (u := u) (.inl (D.markEquiv o s y)) = (y.1.1, y.2) := by
  obtain ⟨c, k⟩ := y
  cases k <;> rfl

theorem markKey_markEquiv_inr (y : D.StateMark o u) :
    markKey (s := s) (.inr (D.markEquiv o u y)) = (y.1.1, y.2) := by
  obtain ⟨c, k⟩ := y
  cases k <;> rfl

/-- The mate of a mark at the first end: the same mark at the second end if that resolves the
crossing in the disoriented way too, and else the other mark of the crossing. -/
theorem stateMate_inl (y : D.StateMark o s) :
    stateMate (D.saddleMate o s u) (.inl (D.markEquiv o s y)) =
      if h : D.IsDisorientedAt o u y.1.1 then .inr (D.markEquiv o u (⟨y.1.1, h⟩, y.2))
      else .inl (D.markEquiv o s (y.1, !y.2)) := by
  by_cases h : D.IsDisorientedAt o u y.1.1 <;> simp [stateMate, saddleMate, h]

/-- The mate of a mark at the second end. -/
theorem stateMate_inr (y : D.StateMark o u) :
    stateMate (D.saddleMate o s u) (.inr (D.markEquiv o u y)) =
      if h : D.IsDisorientedAt o s y.1.1 then .inl (D.markEquiv o s (⟨y.1.1, h⟩, y.2))
      else .inr (D.markEquiv o u (y.1, !y.2)) := by
  by_cases h : D.IsDisorientedAt o s y.1.1 <;> simp [stateMate, saddleMate, h]

/-- A seam of a saddle stays in one class on either side. -/
theorem markClass_stateMate
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) (b : Bool) :
    markClass (stateMate (D.saddleMate o s u) m) b = markClass m b := by
  unfold markClass
  rcases m with m | m
  · obtain ⟨y, rfl⟩ := (D.markEquiv o s).surjective m
    rw [stateMate_inl]
    split_ifs with h
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inr]
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inl]
      exact cutClass_sideDart (fun hc => h hc.2) _ _
  · obtain ⟨y, rfl⟩ := (D.markEquiv o u).surjective m
    rw [stateMate_inr]
    split_ifs with h
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inr]
    · rw [markKey_markEquiv_inr, markKey_markEquiv_inr]
      exact cutClass_sideDart (fun hc => h hc.1) _ _

/-- A seam is named by either of its ends. -/
theorem seamOf_stateMate
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) :
    (D.saddleSurface o s u).seamOf (stateMate (D.saddleMate o s u) m) =
      (D.saddleSurface o s u).seamOf m := by
  refine ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff _ _).2 ?_
  rcases ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff m _).1 rfl with e | e
  · exact .inr (congrArg _ e)
  · exact .inl ((congrArg _ e).trans ((D.isSeamPairing_saddleMate o s u).1 _))

/-- A seam side is named by either end of its seam. -/
theorem sidePiece_stateMate
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) (b : Bool) :
    sidePiece (D.saddleSurface o s u).seamOf (stateMate (D.saddleMate o s u) m) b =
      sidePiece (D.saddleSurface o s u).seamOf m b :=
  congrArg (fun z => Sum.inr (Sum.inr (z, b))) (seamOf_stateMate m)

/-- The class of a piece of the boundary of the regions of a saddle. -/
def boundaryClass :
    BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
        (D.saddleSurface o s u).Seam →
      D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c
  | .inl C => D.cutClass o _ (D.pieceRep o s (.inl C))
  | .inr (.inl C) => D.cutClass o _ (D.pieceRep o u (.inl C))
  | .inr (.inr (z, b)) => markClass z.1 b

/-- At the side of a mark the class is that of its dart. -/
theorem boundaryClass_sidePiece
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) (b : Bool) :
    boundaryClass (sidePiece (D.saddleSurface o s u).seamOf m b) = markClass m b := by
  show markClass ((D.saddleSurface o s u).seamOf m).1 b = _
  rcases ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff m _).1 rfl with h | h
  · exact congrArg (markClass · b) h.symm
  · exact ((congrArg (markClass · b) h).trans (markClass_stateMate _ b)).symm

/-- A point on a piece of an end has the class of that piece. -/
theorem boundaryClass_endPiece {p : (D.Dart ⊕ Fin D.loops) ⊕ (D.Dart ⊕ Fin D.loops)}
    {a : Piece (D.disorientedSmoothing o s) ⊕ Piece (D.disorientedSmoothing o u)}
    (h : LiftRel (D.LiesOnPiece o s) (D.LiesOnPiece o u) p a) :
    boundaryClass (endPiece (D.saddleSurface o s u).seamOf a) =
      D.cutClass o _ (Sum.elim id id p) := by
  rcases h with ⟨ha⟩ | ⟨ha⟩ <;> rename_i p a <;> rcases a with C | x
  · exact cutClass_eq_of_liesOn (fun _ h => h.1) (liesOn_pieceRep _) ha
  · exact (boundaryClass_sidePiece _ _).trans
      (cutClass_eq_of_liesOn (fun _ h => h.1) (liesOn_sideDart_source x.2) ha)
  · exact cutClass_eq_of_liesOn (fun _ h => h.2) (liesOn_pieceRep _) ha
  · exact (boundaryClass_sidePiece _ _).trans
      (cutClass_eq_of_liesOn (fun _ h => h.2) (liesOn_sideDart_source x.2) ha)

theorem boundaryClass_intervalStep {p q}
    (h : IntervalStep (D.saddleSurface o s u).seamOf p q) :
    boundaryClass p = boundaryClass q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> rw [boundaryClass_sidePiece,
    boundaryClass_sidePiece]
  · exact cutClass_eq_of_liesOn (fun _ h => h.1) (liesOn_sideDart_source x.2)
      (liesOn_sideDart_sink x)
  · exact cutClass_eq_of_liesOn (fun _ h => h.2) (liesOn_sideDart_source x.2)
      (liesOn_sideDart_sink x)

/-- Every piece of boundary is joined along an interval to a piece along an end. -/
theorem exists_endPiece
    (p : BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
      (D.saddleSurface o s u).Seam) :
    ∃ a, EqvGen (IntervalStep (D.saddleSurface o s u).seamOf)
      (endPiece (D.saddleSurface o s u).seamOf a) p := by
  rcases p with C | C | ⟨z, b⟩
  · exact ⟨.inl (.inl C), .refl _⟩
  · exact ⟨.inr (.inl C), .refl _⟩
  · obtain ⟨m, rfl⟩ : ∃ m, (D.saddleSurface o s u).seamOf m = z :=
      ⟨z.1, ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff _ z).2 (.inl rfl)⟩
    rcases m with (c | c) | (c | c)
    · exact ⟨.inl (.inr (c, b)), .refl _⟩
    · exact ⟨.inl (.inr ((D.disorientedSmoothing o s).interval.symm (c, b))),
        .rel _ _ (.inl ⟨_, rfl, by simp [sidePiece]⟩)⟩
    · exact ⟨.inr (.inr (c, b)), .refl _⟩
    · exact ⟨.inr (.inr ((D.disorientedSmoothing o u).interval.symm (c, b))),
        .rel _ _ (.inr ⟨_, rfl, by simp [sidePiece]⟩)⟩

variable (D o s u) in
/-- The piece of the first end through a point, seen on the boundary. -/
def lowerPiece (p : D.Dart ⊕ Fin D.loops) :
    BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
      (D.saddleSurface o s u).Seam :=
  endPiece (D.saddleSurface o s u).seamOf (.inl (exists_liesOn p).choose)

variable (D o s u) in
/-- The piece of the second end through a point, seen on the boundary. -/
def upperPiece (p : D.Dart ⊕ Fin D.loops) :
    BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
      (D.saddleSurface o s u).Seam :=
  endPiece (D.saddleSurface o s u).seamOf (.inr (exists_liesOn p).choose)

theorem lowerPiece_eq {p : D.Dart ⊕ Fin D.loops} {a} (h : D.LiesOnPiece o s p a) :
    D.lowerPiece o s u p = endPiece (D.saddleSurface o s u).seamOf (.inl a) := by
  rw [lowerPiece, liesOn_unique (exists_liesOn p).choose_spec h]

theorem upperPiece_eq {p : D.Dart ⊕ Fin D.loops} {a} (h : D.LiesOnPiece o u p a) :
    D.upperPiece o s u p = endPiece (D.saddleSurface o s u).seamOf (.inr a) := by
  rw [upperPiece, liesOn_unique (exists_liesOn p).choose_spec h]

/-- At a side of a mark of the first end the piece of that end is joined to the side of the
seam. -/
theorem eqvGen_lowerPiece_sideDart {c : D.Crossing} (hc : D.IsDisorientedAt o s c) (k b : Bool) :
    EqvGen (IntervalStep (D.saddleSurface o s u).seamOf)
      (D.lowerPiece o s u (.inl (D.sideDart o c k b)))
      (sidePiece (D.saddleSurface o s u).seamOf (.inl (D.markEquiv o s (⟨c, hc⟩, k))) b) := by
  cases k
  · rw [lowerPiece_eq (liesOn_sideDart_source (c := ⟨c, hc⟩) b)]
    exact .refl _
  · obtain ⟨x, hx⟩ := (D.disorientedSmoothing o s).interval.surjective (⟨c, hc⟩, b)
    have h := liesOn_sideDart_sink x
    rw [hx] at h
    rw [lowerPiece_eq h]
    refine .rel _ _ (.inl ⟨x, rfl, ?_⟩)
    rw [hx]
    rfl

/-- At a side of a mark of the second end the piece of that end is joined to the side of the
seam. -/
theorem eqvGen_upperPiece_sideDart {c : D.Crossing} (hc : D.IsDisorientedAt o u c) (k b : Bool) :
    EqvGen (IntervalStep (D.saddleSurface o s u).seamOf)
      (D.upperPiece o s u (.inl (D.sideDart o c k b)))
      (sidePiece (D.saddleSurface o s u).seamOf (.inr (D.markEquiv o u (⟨c, hc⟩, k))) b) := by
  cases k
  · rw [upperPiece_eq (liesOn_sideDart_source (c := ⟨c, hc⟩) b)]
    exact .refl _
  · obtain ⟨x, hx⟩ := (D.disorientedSmoothing o u).interval.surjective (⟨c, hc⟩, b)
    have h := liesOn_sideDart_sink x
    rw [hx] at h
    rw [upperPiece_eq h]
    refine .rel _ _ (.inr ⟨x, rfl, ?_⟩)
    rw [hx]
    rfl

/-- The pieces through two ends of one edge are one. -/
theorem piece_edge (d : D.Dart) :
    D.lowerPiece o s u (.inl (D.edge d)) = D.lowerPiece o s u (.inl d) ∧
      D.upperPiece o s u (.inl (D.edge d)) = D.upperPiece o s u (.inl d) := by
  have key : ∀ (w : D.State) (a : Piece (D.disorientedSmoothing o w)),
      D.LiesOnPiece o w (.inl d) a → D.LiesOnPiece o w (.inl (D.edge d)) a := by
    rintro w (C | x) h
    · exact (D.dartCircle_edge w d).trans h
    · exact EqvGen.trans _ _ _ h (.rel _ _ (.inl rfl))
  obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) (.inl d)
  obtain ⟨a', ha'⟩ := exists_liesOn (o := o) (s := u) (.inl d)
  exact ⟨(lowerPiece_eq (key s a ha)).trans (lowerPiece_eq ha).symm,
    (upperPiece_eq (key u a' ha')).trans (upperPiece_eq ha').symm⟩

/-- The pieces of an end through the two darts of an oriented arc are one. -/
theorem liesOn_smooth_orientedState {w : D.State} {d : D.Dart}
    (hd : ¬ D.IsDisorientedAt o w d.1) {a : Piece (D.disorientedSmoothing o w)}
    (h : D.LiesOnPiece o w (.inl d) a) :
    D.LiesOnPiece o w (.inl (D.smooth (D.orientedState o) d)) a := by
  rcases a with C | x
  · show D.dartCircle w _ = C.1
    rw [← D.smooth_eq_of_not_isDisorientedAt o w hd, D.dartCircle_smooth]
    exact h
  · refine EqvGen.trans _ _ _ h (.rel _ _ (.inr ?_))
    rw [markStop_eq_cutStop, cutStop, if_neg hd]

/-- Points of one class are joined at the first end. -/
theorem eqvGen_lowerPiece {p q : D.Dart ⊕ Fin D.loops}
    (h : D.cutClass o (fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) p =
      D.cutClass o _ q) :
    EqvGen (IntervalStep (D.saddleSurface o s u).seamOf)
      (D.lowerPiece o s u p) (D.lowerPiece o s u q) := by
  refine Quot.eqvGen_exact (apply_eq_of_cutClass_eq
    (fun p => Quot.mk _ (D.lowerPiece o s u p)) (fun d => congrArg _ (piece_edge d).1)
    (fun c k b hc => ?_) h)
  by_cases hs : D.IsDisorientedAt o s c
  · refine Quot.eqvGen_sound ((eqvGen_lowerPiece_sideDart hs (!k) b).trans _ _ _ ?_)
    refine .symm _ _ ((eqvGen_lowerPiece_sideDart hs k b).trans _ _ _ ?_)
    have hu : ¬ D.IsDisorientedAt o u c := fun hu => hc ⟨hs, hu⟩
    have e := sidePiece_stateMate (u := u) (.inl (D.markEquiv o s (⟨c, hs⟩, k))) b
    rw [stateMate_inl, dif_neg hu] at e
    rw [e]
    exact .refl _
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) (.inl (D.sideDart o c k b))
    have ha' := liesOn_smooth_orientedState hs ha
    rw [D.smooth_sideDart] at ha'
    rw [lowerPiece_eq ha, lowerPiece_eq ha']

/-- Points of one class are joined at the second end. -/
theorem eqvGen_upperPiece {p q : D.Dart ⊕ Fin D.loops}
    (h : D.cutClass o (fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) p =
      D.cutClass o _ q) :
    EqvGen (IntervalStep (D.saddleSurface o s u).seamOf)
      (D.upperPiece o s u p) (D.upperPiece o s u q) := by
  refine Quot.eqvGen_exact (apply_eq_of_cutClass_eq
    (fun p => Quot.mk _ (D.upperPiece o s u p)) (fun d => congrArg _ (piece_edge d).2)
    (fun c k b hc => ?_) h)
  by_cases hu : D.IsDisorientedAt o u c
  · refine Quot.eqvGen_sound ((eqvGen_upperPiece_sideDart hu (!k) b).trans _ _ _ ?_)
    refine .symm _ _ ((eqvGen_upperPiece_sideDart hu k b).trans _ _ _ ?_)
    have hs : ¬ D.IsDisorientedAt o s c := fun hs => hc ⟨hs, hu⟩
    have e := sidePiece_stateMate (s := s) (.inr (D.markEquiv o u (⟨c, hu⟩, k))) b
    rw [stateMate_inr, dif_neg hs] at e
    rw [e]
    exact .refl _
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := u) (.inl (D.sideDart o c k b))
    have ha' := liesOn_smooth_orientedState hu ha
    rw [D.smooth_sideDart] at ha'
    rw [upperPiece_eq ha, upperPiece_eq ha']

variable (D o s u) in
/-- The regions of the saddle are the classes of points. -/
def saddleRegionEquiv : (D.saddleSurface o s u).Region ≃
    D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c where
  toFun := Quot.lift boundaryClass (by
    rintro p q (h | ⟨a, b, ⟨v, w, ⟨x, rfl, rfl⟩, ha, hb⟩, rfl, rfl⟩)
    · exact boundaryClass_intervalStep h
    · exact (boundaryClass_endPiece ha).trans (boundaryClass_endPiece hb).symm)
  invFun C := (D.saddleSurface o s u).regionOf
    (D.lowerPiece o s u (surjInv cutClass_surjective C))
  left_inv := by
    refine Quot.ind fun p => ?_
    have heqv : ∀ {p q}, EqvGen (IntervalStep (D.saddleSurface o s u).seamOf) p q →
        boundaryClass p = boundaryClass q ∧
          (D.saddleSurface o s u).regionOf p = (D.saddleSurface o s u).regionOf q := by
      intro p q h
      induction h with
      | rel p q h =>
        exact ⟨boundaryClass_intervalStep h, (D.saddleSurface o s u).regionOf_step _ _ h⟩
      | refl p => exact ⟨rfl, rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
      | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
    obtain ⟨a, ha⟩ := exists_endPiece p
    show (D.saddleSurface o s u).regionOf
      (D.lowerPiece o s u (surjInv cutClass_surjective (boundaryClass p))) =
        (D.saddleSurface o s u).regionOf p
    rw [← (heqv ha).1, ← (heqv ha).2]
    obtain ⟨x, hx⟩ : ∃ x, LiftRel (D.LiesOnPiece o s) (D.LiesOnPiece o u) x a := by
      rcases a with a | a
      · exact ⟨.inl _, .inl (liesOn_pieceRep a)⟩
      · exact ⟨.inr _, .inr (liesOn_pieceRep a)⟩
    rw [boundaryClass_endPiece hx]
    refine ((heqv (eqvGen_lowerPiece (surjInv_eq cutClass_surjective _))).2).trans ?_
    rcases hx with ⟨hx⟩ | ⟨hx⟩
    · rw [Sum.elim_inl, id_eq, lowerPiece_eq hx]
    · rw [Sum.elim_inr, id_eq]
      obtain ⟨b, hb⟩ := exists_liesOn (o := o) (s := s) _
      rw [lowerPiece_eq hb]
      exact Quot.sound (.inr ⟨_, _, ⟨_, _, ⟨_, rfl, rfl⟩, .inl hb, .inr hx⟩, rfl, rfl⟩)
  right_inv C := by
    obtain ⟨p, rfl⟩ := cutClass_surjective C
    exact (boundaryClass_endPiece (p := .inl _) (.inl (exists_liesOn _).choose_spec)).trans
      (surjInv_eq cutClass_surjective _)

theorem saddleRegionEquiv_regionOf
    (p : BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
      (D.saddleSurface o s u).Seam) :
    D.saddleRegionEquiv o s u ((D.saddleSurface o s u).regionOf p) = boundaryClass p :=
  rfl

/-- A cut strand has two darts at cut crossings, a circle none. -/
theorem natCard_cut_darts (C : D.CutClass o P) :
    Nat.card {d : D.Dart // P d.1 ∧ D.cutClass o P (.inl d) = C} =
      if ∃ d : D.Dart, P d.1 ∧ D.cutClass o P (.inl d) = C then 2 else 0 := by
  split_ifs with h
  · obtain ⟨d, hd, hC⟩ := h
    have hinv : Involutive (D.cutStop o P) := fun d => by
      by_cases h : P d.1
      · simp [cutStop, h]
      · simp [cutStop, h, smooth_fst, D.smooth_involutive _ d]
    have hfix : ∀ x : D.Dart, P x.1 → D.cutStop o P x = x := fun x hx => if_pos hx
    have hpres : ∀ x : D.Dart, P (D.cutStop o P x).1 ↔ P x.1 := fun x => by
      by_cases h : P x.1 <;> simp [cutStop, h, smooth_fst]
    let e := PathEnd.otherEnd (e := D.edge) D.edge_edge hinv hfix ⟨d, hd⟩
    have hcol : ∀ x : D.Dart, ¬ P x.1 → o.out (D.cutStop o P x) = !o.out x := by
      intro x hx
      obtain ⟨k, b, hkb⟩ := D.exists_sideDart o x
      rw [cutStop, if_neg hx, hkb, D.smooth_sideDart, (D.out_sideDart o _ _ _).1,
        (D.out_sideDart o _ _ _).1]
    have hne : e.1 ≠ d := fun he => by
      have := PathEnd.colour_otherEnd (e := D.edge) D.edge_edge hinv hfix o.out o.out_edge hcol
        ⟨d, hd⟩
      simp [e] at he
      rw [he] at this
      cases o.out d <;> simp at this
    have he : D.cutClass o P (.inl e.1) = C :=
      (congrArg Sum.inl (Quot.eqvGen_sound
        (PathEnd.eqvGen_otherEnd D.edge_edge hinv hfix ⟨d, hd⟩)).symm).trans hC
    refine Nat.card_eq_two_iff.2 ⟨⟨d, hd, hC⟩, ⟨e.1, e.2, he⟩,
      fun h => hne (congrArg Subtype.val h).symm, Set.eq_univ_of_forall fun y => ?_⟩
    obtain ⟨y, hy, hyC⟩ := y
    rcases PathEnd.eq_or_eq_otherEnd D.edge_edge hinv hfix hpres
      (x := ⟨d, hd⟩) (y := ⟨y, hy⟩)
      (Quot.eqvGen_exact (Sum.inl.inj (hC.trans hyC.symm))) with h | h
    · exact .inl (Subtype.ext (congrArg Subtype.val h :))
    · exact .inr (Subtype.ext (congrArg Subtype.val h :))
  · exact Nat.card_eq_zero.2 (.inl ⟨fun d => h ⟨d.1, d.2⟩⟩)

/-- Twice the Euler characteristic of a region of a saddle is the number of its darts at crossings
that both states resolve in the disoriented way. -/
theorem two_mul_euler_saddleSurface (r : (D.saddleSurface o s u).Region) :
    2 * (D.saddleSurface o s u).euler r =
      Nat.card {d : D.Dart // (D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1) ∧
        D.cutClass o _ (.inl d) = D.saddleRegionEquiv o s u r} := by
  refine Eq.trans ?_ (congrArg Nat.cast (natCard_cut_darts
    (P := fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) _)).symm
  obtain ⟨p, hp⟩ := cutClass_surjective (D.saddleRegionEquiv o s u r)
  have hmem : ∀ q, (D.saddleSurface o s u).regionOf q = r ↔
      boundaryClass q = D.cutClass o _ p := fun q =>
    (D.saddleRegionEquiv o s u).injective.eq_iff.symm.trans (by rw [hp]; rfl)
  let mk : {q // (D.saddleSurface o s u).regionOf q = r} →
      (D.saddleSurface o s u).BoundaryCurve r := Quot.mk _
  have hsound : ∀ {a b}, EqvGen (IntervalStep (D.saddleSurface o s u).seamOf) a b →
      boundaryClass a = boundaryClass b ∧ ∀ (ha : (D.saddleSurface o s u).regionOf a = r)
        (hb : (D.saddleSurface o s u).regionOf b = r), mk ⟨a, ha⟩ = mk ⟨b, hb⟩ := by
    intro a b h
    induction h with
    | rel a b h => exact ⟨boundaryClass_intervalStep h, fun _ _ => Quot.sound h⟩
    | refl a => exact ⟨rfl, fun _ _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha hc =>
        (ih.2 ha ((hmem b).2 (ih.1.symm.trans ((hmem a).1 ha)))).trans
          (ih'.2 ((hmem b).2 (ih.1.symm.trans ((hmem a).1 ha))) hc)⟩
  have hl : (D.saddleSurface o s u).regionOf (D.lowerPiece o s u p) = r :=
    (hmem _).2 (boundaryClass_endPiece (p := .inl p) (.inl (exists_liesOn p).choose_spec))
  have hu : (D.saddleSurface o s u).regionOf (D.upperPiece o s u p) = r :=
    (hmem _).2 (boundaryClass_endPiece (p := .inr p) (.inr (exists_liesOn p).choose_spec))
  have hrep : ∀ q : {q // (D.saddleSurface o s u).regionOf q = r},
      mk q = mk ⟨_, hl⟩ ∨ mk q = mk ⟨_, hu⟩ := by
    rintro ⟨q, hq⟩
    obtain ⟨a, ha⟩ := exists_endPiece q
    have hqC : boundaryClass (endPiece (D.saddleSurface o s u).seamOf a) = _ :=
      (hsound ha).1.trans ((hmem q).1 hq)
    rw [← (hsound ha).2 ((hmem _).2 hqC) hq]
    rcases a with a | a
    · rw [boundaryClass_endPiece (p := .inl _) (.inl (liesOn_pieceRep a))] at hqC
      refine .inl ((hsound ?_).2 _ hl)
      rw [← lowerPiece_eq (liesOn_pieceRep a)]
      exact eqvGen_lowerPiece hqC
    · rw [boundaryClass_endPiece (p := .inr _) (.inr (liesOn_pieceRep a))] at hqC
      refine .inr ((hsound ?_).2 _ hu)
      rw [← upperPiece_eq (liesOn_pieceRep a)]
      exact eqvGen_upperPiece hqC
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Nat.card ((D.saddleSurface o s u).BoundaryCurve r) :=
    ⟨_, rfl⟩
  have heuler : (D.saddleSurface o s u).euler r = 2 - (g : ℤ) := hg ▸ rfl
  rw [← hp]
  split_ifs with h
  · obtain ⟨d, ⟨hs, hu'⟩, hd⟩ := h
    obtain ⟨k, b, hkb⟩ := D.exists_sideDart o d
    have hlu : mk ⟨_, hl⟩ = mk ⟨_, hu⟩ := by
      refine (hsound ((eqvGen_lowerPiece hd.symm).trans _ _ _ ?_)).2 _ _
      refine .trans _ _ _ ?_ (eqvGen_upperPiece hd)
      rw [hkb]
      refine (eqvGen_lowerPiece_sideDart hs k b).trans _ _ _ ?_
      refine .symm _ _ ((eqvGen_upperPiece_sideDart hu' k b).trans _ _ _ ?_)
      have e := sidePiece_stateMate (s := s) (.inr (D.markEquiv o u (⟨d.1, hu'⟩, k))) b
      rw [stateMate_inr, dif_pos hs] at e
      rw [e]
      exact .refl _
    have h1 : g = 1 := hg.trans (Nat.card_eq_one_iff_exists.2 ⟨mk ⟨_, hl⟩, fun q => by
      obtain ⟨q, rfl⟩ := Quot.exists_rep q
      rcases hrep q with h | h
      · exact h
      · exact h.trans hlu.symm⟩)
    rw [heuler, h1]
    rfl
  · -- without a cut dart no step leaves an end
    let side : BoundaryPiece (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)
        (D.saddleSurface o s u).Seam → Bool :=
      Sum.elim (fun _ => true) (Sum.elim (fun _ => false) fun z => z.1.1.isLeft)
    have hmark : ∀ m b, (D.saddleSurface o s u).regionOf
        (sidePiece (D.saddleSurface o s u).seamOf m b) = r →
        side (sidePiece (D.saddleSurface o s u).seamOf m b) = m.isLeft := by
      intro m b hm
      show ((D.saddleSurface o s u).seamOf m).1.isLeft = m.isLeft
      rcases ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff m _).1 rfl with e | e
      · exact congrArg Sum.isLeft e.symm
      · have hmC := (boundaryClass_sidePiece m b).symm.trans ((hmem _).1 hm)
        have e' : stateMate (D.saddleMate o s u) m = ((D.saddleSurface o s u).seamOf m).1 :=
          (congrArg _ e).trans ((D.isSeamPairing_saddleMate o s u).1 _)
        rw [← e']
        rcases m with m | m
        · obtain ⟨y, rfl⟩ := (D.markEquiv o s).surjective m
          rw [stateMate_inl, dif_neg]
          · rfl
          · intro hy
            refine h ⟨_, ⟨?_, ?_⟩, hmC⟩ <;>
              rw [D.sideDart_fst, markKey_markEquiv_inl] <;> [exact y.1.2; exact hy]
        · obtain ⟨y, rfl⟩ := (D.markEquiv o u).surjective m
          rw [stateMate_inr, dif_neg]
          · rfl
          · intro hy
            refine h ⟨_, ⟨?_, ?_⟩, hmC⟩ <;>
              rw [D.sideDart_fst, markKey_markEquiv_inr] <;> [exact hy; exact y.1.2]
    let f : (D.saddleSurface o s u).BoundaryCurve r → Bool :=
      Quot.lift (fun q => side q.1) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;>
          exact (hmark _ _ ha).trans (hmark _ _ hb).symm)
    have hside : ∀ a (ha : (D.saddleSurface o s u).regionOf
        (endPiece (D.saddleSurface o s u).seamOf a) = r),
        side (endPiece (D.saddleSurface o s u).seamOf a) = a.isLeft := by
      rintro ((C | x) | (C | x)) ha
      exacts [rfl, hmark _ _ ha, rfl, hmark _ _ ha]
    have h2 : g = 2 := by
      rw [hg, Nat.card_eq_of_bijective f ⟨fun q q' e => ?_, fun b => ?_⟩]
      · simp
      · obtain ⟨q, rfl⟩ := Quot.exists_rep q
        obtain ⟨q', rfl⟩ := Quot.exists_rep q'
        have hl' : f (mk ⟨_, hl⟩) = true := hside (.inl _) hl
        have hu' : f (mk ⟨_, hu⟩) = false := hside (.inr _) hu
        change f (mk q) = f (mk q') at e
        show mk q = mk q'
        rcases hrep q with h1 | h1 <;> rcases hrep q' with h2 | h2 <;> rw [h1, h2] at e ⊢
        · exact absurd (hl'.symm.trans (e.trans hu')) Bool.false_ne_true.symm
        · exact absurd (hl'.symm.trans (e.symm.trans hu')) Bool.false_ne_true.symm
      · cases b
        · exact ⟨mk ⟨_, hu⟩, hside (.inr _) hu⟩
        · exact ⟨mk ⟨_, hl⟩, hside (.inl _) hl⟩
    rw [heuler, h2]
    rfl

end Diagram.PD

end
