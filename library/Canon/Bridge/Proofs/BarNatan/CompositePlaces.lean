/-
The marked points of a composite diagram, as marked points and circles of its code.
-/
import Canon.Bridge.Proofs.BarNatan.StepSurface
import Canon.Bridge.Proofs.BarNatan.PlanarSurface
import Canon.Lemmas.BarNatan.MovieSameCurve

/-!
# Places of a composite diagram

A marked point of an arc diagram or of a piece placed into it lies, in the composite, on an arc
that ends at a dart or on a closed curve without crossings.  In every state this gives a marked
point of the code and its circle, which is the loop matched by `SameCurve` with the loop through
that place in the smoothing composed from the pieces.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.placePoint`, `placeLoop`: the point and its loop;
* `BarNatan.OrientedPlanarArcCode.placeLoop_congr`, `placeLoop_smoothingCurve`: invariance;
* `BarNatan.OrientedPlanarArcCode.sameCurve_placeLoop`: the matching of loops.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- A marked point of the arc diagram or of one of the pieces. -/
abbrev Place : Type :=
  SubstEnd (Fin d) (fun i => (ss i).length) 0 (fun i => Fin (T i).numCrossings) (fun _ _ => 4)

/-- The number of a closed curve through the seams among the free circles of the composite. -/
def seamNumber (γ : D.SeamLoop T) : Fin (D.composite T J ν hJ).arcs.loops :=
  Fin.natAdd (D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops) (ν.symm γ)

/-- The number of a closed curve without crossings of a piece among those of the composite. -/
def pieceLoopNumber (i : Fin d) (l : Fin (T i).arcs.loops) :
    Fin (D.composite T J ν hJ).arcs.loops :=
  Fin.castAdd _ (Fin.natAdd D.toPlanarArcCode.toArcDiagram.loops (finSigmaFinEquiv ⟨i, l⟩))

/-- The number of a closed arc of the arc diagram among the free circles of the composite. -/
def arcLoopNumber (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    Fin (D.composite T J ν hJ).arcs.loops :=
  Fin.castAdd _ (Fin.castAdd _ l)

/-- The marked point of the code where the arc of the composite through a place ends, or its free
circle. -/
noncomputable def placePoint (z : Place T) :
    MarkedPoint (D.composite T J ν hJ).linkCode.toUnorientedDiagram :=
  Sum.elim
    (Sum.elim (fun q => q.elim0) fun y =>
      Sum.inl ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv y.1) y.2))
    (fun γ => Sum.inr (D.seamNumber T J ν hJ γ))
    (substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z)

variable (a : (D.composite T J ν hJ).State)

/-- The loop of a smoothing of the composite through a place. -/
noncomputable def placeLoop (z : Place T) : ((D.composite T J ν hJ).smoothing a).Loop :=
  Sum.elim
    (Sum.elim (fun q => q.elim0) fun y =>
      (D.composite T J ν hJ).dartLoop a (finSigmaFinEquiv y.1) y.2)
    (fun γ => Sum.inl (D.seamNumber T J ν hJ γ))
    (substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z)

theorem loopCircleEquiv_placeLoop (hX : (D.composite T J ν hJ).linkTangle.IsPlanar) (z : Place T) :
    (D.composite T J ν hJ).loopCircleEquiv hX a (D.placeLoop T J ν hJ a z) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a) (D.placePoint T J ν hJ z) := by
  unfold placeLoop placePoint
  rcases substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z with (q | y) | γ
  · exact q.elim0
  · rfl
  · rfl

theorem dartLoop_pair (x : Σ i, Fin (T i).numCrossings) (p : Fin 4)
    (y : Σ i, Fin (T i).numCrossings) (q : Fin 4)
    (h : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair (Sum.inr ⟨x, p⟩) =
      Sum.inr ⟨y, q⟩) :
    (D.composite T J ν hJ).dartLoop a (finSigmaFinEquiv x) p =
      (D.composite T J ν hJ).dartLoop a (finSigmaFinEquiv y) q := by
  refine congrArg (fun q => Sum.inr (Sum.inr q)) (Subtype.ext (Quotient.sound
    ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ?_)))))
  refine congrArg Sum.inl ?_
  have he := reindexEndSymm_reindexEnd (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) (k := 0)
    finSigmaFinEquiv (Sum.inr ⟨x, p⟩)
  exact (congrArg (reindexEnd finSigmaFinEquiv)
    ((congrArg (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair he).trans h)).symm

/-- Places on one arc of the composite lie on one loop. -/
theorem placeLoop_congr {z z' : Place T}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r z z') :
    D.placeLoop T J ν hJ a z = D.placeLoop T J ν hJ a z' := by
  unfold placeLoop
  rcases substEndOf_congr _ _ h with h | ⟨x, h, h'⟩
  · rw [h]
  · rw [h, h']
    rcases x with q | ⟨x, p⟩
    · exact q.elim0
    rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨x, p⟩) with q | ⟨y, q⟩
    · exact q.elim0
    · exact D.dartLoop_pair T J ν hJ a x p y q hx

/-- The loop through a dart. -/
theorem placeLoop_dart (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    D.placeLoop T J ν hJ a (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) =
      (D.composite T J ν hJ).dartLoop a (finSigmaFinEquiv ⟨i, c⟩) p := by
  unfold placeLoop
  rcases substEndOf_substIncl D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs)
      (Sum.inr ⟨⟨i, c⟩, p⟩) with h | h <;> erw [h]
  · rfl
  · rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨y, q⟩
    · exact q.elim0
    · exact (D.dartLoop_pair T J ν hJ a _ p y q hx).symm

/-- A smoothed crossing joins two darts of one loop. -/
theorem placeLoop_crossing (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    D.placeLoop T J ν hJ a (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) =
      D.placeLoop T J ν hJ a (Sum.inr ⟨i, Sum.inr
        ⟨c, (crossingSmoothing ((T i).oddOver c) (pieceState T a i c)).pair p⟩⟩) := by
  rw [placeLoop_dart, placeLoop_dart]
  refine congrArg (fun q => Sum.inr (Sum.inr q)) (Subtype.ext (Quotient.sound
    ((curveSetoid_iff_eqvGen _ _ _ _).2 ?_)))
  have hc : (D.composite T J ν hJ).oddOver (finSigmaFinEquiv ⟨i, c⟩) = (T i).oddOver c := by
    show (fun x : Σ i, Fin (T i).numCrossings => (T x.1).oddOver x.2)
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, c⟩)) = (T i).oddOver c
    rw [Equiv.symm_apply_apply]
  refine .trans _ (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, Sum.inl p⟩) _ (.rel _ _ (.inr rfl)) ?_
  refine .trans _ (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, Sum.inl
    ((crossingSmoothing ((T i).oddOver c) (pieceState T a i c)).pair p)⟩) _
    (.rel _ _ (.inl ?_)) (.rel _ _ (.inr rfl))
  rw [← hc]
  rfl

/-- Places on one curve of the smoothing of a piece lie on one loop. -/
theorem placeLoop_smoothingCurve (i : Fin d) {z z' : SubstEnd (Fin (T i).numCrossings)
      (fun _ => 4) (ss i).length (fun _ => Fin 0) (fun _ j => j.elim0)}
    (h : ((T i).arcs.smoothingCurve fun c =>
      crossingSmoothing ((T i).oddOver c) (pieceState T a i c)).r z z') :
    D.placeLoop T J ν hJ a (Sum.inr ⟨i, seamEnd z⟩) =
      D.placeLoop T J ν hJ a (Sum.inr ⟨i, seamEnd z'⟩) := by
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 h
  clear h
  induction h' with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · rcases u with x | ⟨c, p | y⟩
      · exact D.placeLoop_congr T J ν hJ a ((curveSetoid_iff_eqvGen _ _ _ _).2
          (.rel _ _ (.inl rfl)))
      · exact D.placeLoop_crossing T J ν hJ a i c p
      · exact y.1.elim0
    · rcases u with (q | ⟨c, p⟩) | ⟨c, p | y⟩
      · rfl
      · rfl
      · rfl
      · exact y.1.elim0
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The loop through a place of the arc diagram is the loop through it in the smoothing composed
from the pieces. -/
theorem sameCurve_placeLoop (z : ArcEnd (Fin d) (fun i => (ss i).length) 0) :
    D.SameCurve T J ν hJ a (D.placeLoop T J ν hJ a (Sum.inl z))
      (Sum.inr (Sum.inr (D.toPlanarArcCode.toArcDiagram.curveLoop
        (fun i => (T i).smoothing (pieceState T a i)) (Sum.inl z)))) := by
  unfold placeLoop
  rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) (Sum.inl z) with
    (q | ⟨⟨i, c⟩, p⟩) | γ
  · exact q.elim0
  · exact ⟨i, c, p, z, rfl,
      (curveSetoid _ _).symm (curveSetoid_of_substEndOf_eq_inl _ _ hs), rfl⟩
  · refine ⟨ν.symm γ, z, rfl, ?_, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (substEndOf_eq_inr_iff _ _).1 hs

/-- The matching of loops, as an isomorphism. -/
noncomputable def worldIso : ((D.composite T J ν hJ).smoothing a).Iso
    (D.toPlanarArcCode.toArcDiagram.smoothing fun i => (T i).smoothing (pieceState T a i)) :=
  Smoothing.Iso.ofRel (D.SameCurve T J ν hJ a)
    (by rw [D.sameCurve_eq T J ν hJ a]; exact (existsUnique_sameCurve _ _ _ _).1)
    (by rw [D.sameCurve_eq T J ν hJ a]; exact (existsUnique_sameCurve _ _ _ _).2)

theorem ofRel_sameCurve : Cobordism.ofRel (D.SameCurve T J ν hJ a) =
    Cobordism.ofIso (D.worldIso T J ν hJ a) :=
  Cobordism.ofRel_eq_ofIso _ fun l l' => (Smoothing.Iso.ofRel_loop_eq_iff _ _ _ l l').symm

theorem worldIso_symm_eq_iff (l : ((D.composite T J ν hJ).smoothing a).Loop) (l' : _) :
    (D.worldIso T J ν hJ a).loop.symm l' = l ↔ D.SameCurve T J ν hJ a l l' :=
  (Equiv.symm_apply_eq _).trans (eq_comm.trans (Smoothing.Iso.ofRel_loop_eq_iff _ _ _ l l'))

variable (hX : (D.composite T J ν hJ).linkTangle.IsPlanar)

/-- The circle of the code of a loop of the smoothing composed from the pieces. -/
noncomputable def worldCircle
    (l : (D.toPlanarArcCode.toArcDiagram.smoothing fun i =>
      (T i).smoothing (pieceState T a i)).Loop) :=
  (D.composite T J ν hJ).loopCircleEquiv hX a ((D.worldIso T J ν hJ a).loop.symm l)

theorem worldCircle_curve (z : ArcEnd (Fin d) (fun i => (ss i).length) 0) :
    D.worldCircle T J ν hJ a hX (Sum.inr (Sum.inr (D.toPlanarArcCode.toArcDiagram.curveLoop
        (fun i => (T i).smoothing (pieceState T a i)) (Sum.inl z)))) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (D.placePoint T J ν hJ (Sum.inl z)) := by
  unfold worldCircle
  rw [(D.worldIso_symm_eq_iff T J ν hJ a _ _).2 (D.sameCurve_placeLoop T J ν hJ a z)]
  exact D.loopCircleEquiv_placeLoop T J ν hJ a hX _

theorem worldCircle_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.worldCircle T J ν hJ a hX (Sum.inl l) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (Sum.inr (D.arcLoopNumber T J ν hJ l)) := by
  unfold worldCircle
  rw [(D.worldIso_symm_eq_iff T J ν hJ a (Sum.inl (D.arcLoopNumber T J ν hJ l))
    (Sum.inl l)).2 rfl]
  rfl

theorem worldCircle_pieceLoop (i : Fin d) (l : Fin (T i).arcs.loops) :
    D.worldCircle T J ν hJ a hX (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩)) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (Sum.inr (D.pieceLoopNumber T J ν hJ i l)) := by
  unfold worldCircle
  rw [(D.worldIso_symm_eq_iff T J ν hJ a (Sum.inl (D.pieceLoopNumber T J ν hJ i l))
    (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩))).2 rfl]
  rfl

theorem worldCircle_inner (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4)
    (δ : (T i).arcs.SubstLoop fun c =>
      (crossingSmoothing ((T i).oddOver c) (pieceState T a i c)).toArcDiagram)
    (hδ : Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1) :
    D.worldCircle T J ν hJ a hX (Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩)) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (Sum.inl ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p)) := by
  unfold worldCircle
  rw [(D.worldIso_symm_eq_iff T J ν hJ a
    ((D.composite T J ν hJ).dartLoop a (finSigmaFinEquiv ⟨i, c⟩) p)
    (Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩))).2 ⟨c, p, rfl, hδ⟩]
  rfl

/-- A dart whose curve in the smoothing of its piece reaches the boundary. -/
theorem closedCircleOf_dartSlot_of_boundary (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4)
    (q : Fin (ss i).length)
    (h : ((T i).arcs.smoothingCurve fun c =>
      crossingSmoothing ((T i).oddOver c) (pieceState T a i c)).r
        (Sum.inl (Sum.inr ⟨c, p⟩)) (Sum.inl (Sum.inl q))) :
    closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (Sum.inl ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p)) =
      closedCircleOf hX ((D.composite T J ν hJ).stateSet a)
        (D.placePoint T J ν hJ (Sum.inl (Sum.inr ⟨i, q⟩))) := by
  refine (((D.composite T J ν hJ).loopCircleEquiv_dartLoop hX a _ _).symm.trans ?_).trans
    (D.loopCircleEquiv_placeLoop T J ν hJ a hX _)
  rw [← placeLoop_dart]
  refine congrArg _ ((D.placeLoop_smoothingCurve T J ν hJ a i h).trans ?_)
  refine D.placeLoop_congr T J ν hJ a ?_
  exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))

end BarNatan.OrientedPlanarArcCode
