/-
The outside of a hole with four ends, in all the diagrams that fill it without crossings.
-/
import Canon.Bridge.Proofs.BarNatan.HoleCircles
import Canon.Lemmas.BarNatan.TangleAct

/-!
# A hole left open

With radial arcs in the hole `0` the composite ends there at four ports.  The outside pairs the
darts and the ports; two places that it joins are joined in every composite with a piece without
crossings in the hole, and a property of the outside that is kept by the arcs in the hole is kept
along the curves of the composite.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.OpenSlot`, `outPair`, `endPlace`: the ports and darts;
* `BarNatan.OrientedPlanarArcCode.onCurve_outPair`: paired slots lie on one curve;
* `BarNatan.OrientedPlanarArcCode.openPlace_invariant`: invariance along the curves;
* `BarNatan.OrientedPlanarArcCode.Reaches`, `reaches_iff`: places that reach the hole;
* `BarNatan.OrientedPlanarArcCode.port_outPair_ne_opposite`: two ports joined outside are directed
  oppositely.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

/-- The directions at four ends that alternate. -/
abbrev flatEnds (a : Bool) : List Bool := [a, !a, a, !a]

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The number of vertices of a piece when the hole `0` is open: one there. -/
abbrev openCount (i : Fin (d + 1)) : ℕ :=
  Fin.cases (motive := fun _ => ℕ) 1 (fun j => (T j).numCrossings) i

/-- The arcs of the pieces when the hole `0` is open. -/
def openPiece (i : Fin (d + 1)) :
    ArcDiagram (Fin (openCount T i)) (fun _ => 4) (withActiveString (flatEnds a) ss i).length :=
  Fin.cases (motive := fun i => ArcDiagram (Fin (openCount T i)) (fun _ => 4)
    (withActiveString (flatEnds a) ss i).length) (radial 4) (fun j => (T j).arcs) i

/-- A dart outside the hole or a port at it. -/
abbrev OpenSlot : Type := Σ _ : (Σ i, Fin (openCount T i)), Fin 4

/-- The port at an end of the hole. -/
def port (k : Fin 4) : OpenSlot T := ⟨⟨0, (0 : Fin 1)⟩, k⟩

/-- A dart outside the hole. -/
def outDart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) : OpenSlot T := ⟨⟨j.succ, c⟩, p⟩

theorem openSlot_cases (w : OpenSlot T) :
    (∃ k, w = port T k) ∨ ∃ j c p, w = outDart T j c p := by
  obtain ⟨⟨i, c⟩, p⟩ := w
  cases i using Fin.cases with
  | zero =>
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    exact .inl ⟨p, rfl⟩
  | succ j => exact .inr ⟨j, c, p, rfl⟩

/-- The slot to which the outside leads from a slot. -/
def outPair (w : OpenSlot T) : OpenSlot T :=
  Sum.elim (fun q => q.elim0) id
    ((D.toPlanarArcCode.toArcDiagram.subst (openPiece (a := a) T)).pair (Sum.inr w))

theorem inr_outPair (w : OpenSlot T) :
    Sum.inr (outPair D T w) =
      (D.toPlanarArcCode.toArcDiagram.subst (openPiece (a := a) T)).pair (Sum.inr w) := by
  unfold outPair
  rcases (D.toPlanarArcCode.toArcDiagram.subst (openPiece (a := a) T)).pair (Sum.inr w) with q | v
  · exact q.elim0
  · rfl

theorem outPair_outPair (w : OpenSlot T) : outPair D T (outPair D T w) = w :=
  Sum.inr_injective (by rw [inr_outPair, inr_outPair, ArcDiagram.pair_pair])

theorem outPair_ne (w : OpenSlot T) : outPair D T w ≠ w := fun h =>
  (D.toPlanarArcCode.toArcDiagram.subst (openPiece (a := a) T)).pair_ne (Sum.inr w)
    (by rw [← inr_outPair, h])

/-- A place of the open diagram. -/
abbrev OpenPlace : Type :=
  SubstEnd (Fin (d + 1)) (fun i => (withActiveString (flatEnds a) ss i).length) 0
    (fun i => Fin (openCount T i)) (fun _ _ => 4)

variable {L : OrientedTangleDiagram (flatEnds a)}

/-- A place of the open diagram in the composite with `L`: a port is its end. -/
def liftPlace (L : OrientedTangleDiagram (flatEnds a)) :
    OpenPlace (a := a) T → Place (withActive L T) :=
  Sum.map id fun y => ⟨y.1, Fin.cases (motive := fun i =>
      ArcEnd (Fin (openCount T i)) (fun _ => 4) (withActiveString (flatEnds a) ss i).length →
        ArcEnd (Fin (withActive L T i).numCrossings) (fun _ => 4)
          (withActiveString (flatEnds a) ss i).length)
    (Sum.elim Sum.inl fun v => Sum.inl v.2) (fun _ => id) y.1 y.2⟩

/-- The end of an open slot in the composite with `L`. -/
def endPlace (L : OrientedTangleDiagram (flatEnds a)) (w : OpenSlot T) : Place (withActive L T) :=
  liftPlace T L (substIncl (Sum.inr w))

theorem endPlace_port (k : Fin 4) :
    endPlace T L (port T k) = Sum.inr ⟨0, Sum.inl k⟩ :=
  rfl

theorem endPlace_outDart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    endPlace T L (outDart T j c p) = Sum.inr ⟨j.succ, Sum.inr ⟨c, p⟩⟩ :=
  rfl

/-- Two places are joined in the open diagram. -/
abbrev OpenCurve (u v : OpenPlace (a := a) T) : Prop :=
  (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram (openPiece (a := a) T))
    substSeam_involutive).r u v

/-- Places joined outside are joined in the composite. -/
theorem onCurve_liftPlace {u v : OpenPlace (a := a) T}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram (openPiece (a := a) T))
      substSeam_involutive).r u v) :
    D.OnCurve (withActive L T) (liftPlace T L u) (liftPlace T L v) := by
  refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 h
  clear h
  induction h' with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · rcases u with x | ⟨i, y⟩
      · exact .rel _ _ (.inl rfl)
      · cases i using Fin.cases with
        | zero =>
          rcases y with q | ⟨c, p⟩
          · exact .refl _
          · exact .refl _
        | succ j => exact .rel _ _ (.inl rfl)
    · rcases u with (q | ⟨i, q⟩) | ⟨i, q | ⟨c, p⟩⟩
      · exact .refl _
      · refine .rel _ _ (.inr ?_)
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      · refine .rel _ _ (.inr ?_)
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      · exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Slots paired outside lie on one curve. -/
theorem onCurve_outPair (w : OpenSlot T) :
    D.OnCurve (withActive L T) (endPlace T L w) (endPlace T L (outPair D T w)) := by
  refine onCurve_liftPlace D T ?_
  rw [inr_outPair, substIncl_subst_pair]
  exact curveSetoid_through _ _ (substSeam_substIncl _)

/-- The two ends of an arc in the hole lie on one curve. -/
theorem onCurve_endPlace_port (k l : Fin 4) (h : L.arcs.pair (Sum.inl k) = Sum.inl l) :
    D.OnCurve (withActive L T) (endPlace T L (port T k)) (endPlace T L (port T l)) := by
  refine (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ?_))
  rw [endPlace_port, endPlace_port]
  exact congrArg (fun e => (Sum.inr ⟨0, e⟩ : Place (withActive L T))) h.symm

variable (hL : L.numCrossings = 0)

include hL

/-- A place of a composite as a place of the open diagram. -/
def openPlace (z : Place (withActive L T)) : OpenPlace (a := a) T :=
  Sum.map id (fun y => ⟨y.1, Fin.cases (motive := fun i =>
      ArcEnd (Fin (withActive L T i).numCrossings) (fun _ => 4)
          (withActiveString (flatEnds a) ss i).length →
        ArcEnd (Fin (openCount T i)) (fun _ => 4) (withActiveString (flatEnds a) ss i).length)
    (Sum.elim Sum.inl fun v => (hL ▸ v.1 : Fin 0).elim0) (fun _ => id) y.1 y.2⟩) z

theorem liftPlace_openPlace (z : Place (withActive L T)) :
    liftPlace T L (openPlace T hL z) = z := by
  rcases z with x | ⟨i, y⟩
  · rfl
  · cases i using Fin.cases with
    | zero =>
      rcases y with q | ⟨c, p⟩
      · rfl
      · exact (hL ▸ c : Fin 0).elim0
    | succ j => rfl

theorem openPlace_endPlace (w : OpenSlot T) :
    OpenCurve D T (openPlace T hL (endPlace T L w)) (substIncl (Sum.inr w)) := by
  rcases openSlot_cases T w with ⟨k, rfl⟩ | ⟨j, c, p, rfl⟩
  · exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))
  · exact (curveSetoid _ _).refl _

/-- A property of the outside that is kept by the arcs in the hole is kept along the curves of
the composite. -/
theorem openPlace_invariant {G : OpenPlace (a := a) T → Prop}
    (hG : ∀ u v, OpenCurve D T u v → G u → G v)
    (hport : ∀ k l, L.arcs.pair (Sum.inl k) = Sum.inl l →
      G (substIncl (Sum.inr (port T k))) → G (substIncl (Sum.inr (port T l))))
    {z z' : Place (withActive L T)} (h : D.OnCurve (withActive L T) z z') :
    G (openPlace T hL z) ↔ G (openPlace T hL z') := by
  have hstep : ∀ u v, (v = substArc D.toPlanarArcCode.toArcDiagram
      (fun i => (withActive L T i).arcs) u ∨ v = substSeam u) →
      G (openPlace T hL u) → G (openPlace T hL v) := by
    intro u v huv hu
    rcases huv with rfl | rfl
    · rcases u with x | ⟨i, y⟩
      · exact hG _ _ ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) hu
      · cases i using Fin.cases with
        | zero =>
          rcases y with q | ⟨c, p⟩
          · rcases hq : L.arcs.pair (Sum.inl q) with q' | ⟨c, p⟩
            · have harc : ∀ r, OpenCurve D T (Sum.inr ⟨0, Sum.inl r⟩)
                  (substIncl (Sum.inr (port T r))) := fun r =>
                (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))
              show G (openPlace T hL (Sum.inr ⟨0, L.arcs.pair (Sum.inl q)⟩))
              rw [hq]
              exact hG _ _ ((curveSetoid _ _).symm (harc q'))
                (hport q q' hq (hG _ _ (harc q) hu))
            · exact (hL ▸ c : Fin 0).elim0
          · exact (hL ▸ c : Fin 0).elim0
        | succ j => exact hG _ _ ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) hu
    · refine hG _ _ ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr ?_))) hu
      rcases u with (q | ⟨i, q⟩) | ⟨i, q | ⟨c, p⟩⟩
      · exact q.elim0
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      · cases i using Fin.cases with
        | zero => exact (hL ▸ c : Fin 0).elim0
        | succ j => rfl
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 h
  clear h
  induction h' with
  | rel u v huv =>
    refine ⟨hstep u v huv, hstep v u ?_⟩
    rcases huv with rfl | rfl
    · exact .inl ((substArc_involutive _ _) u).symm
    · exact .inr (substSeam_involutive u).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit hL in
/-- A place of the open diagram that leads to a port. -/
def Reaches (u : OpenPlace (a := a) T) : Prop :=
  ∃ k, OpenCurve D T u (substIncl (Sum.inr (port T k)))

/-- A place that does not reach the hole has one curve, whatever lies there. -/
theorem openCurve_of_onCurve {z z' : Place (withActive L T)}
    (hz : ¬Reaches D T (openPlace T hL z)) (h : D.OnCurve (withActive L T) z z') :
    OpenCurve D T (openPlace T hL z) (openPlace T hL z') :=
  (openPlace_invariant D T hL (G := OpenCurve D T (openPlace T hL z))
    (fun _ _ huv hu => (curveSetoid _ _).trans hu huv) (fun k _ _ hk => absurd ⟨k, hk⟩ hz) h).1
      ((curveSetoid _ _).refl _)

/-- Reaching the hole is seen in every composite. -/
theorem reaches_iff (z : Place (withActive L T)) :
    Reaches D T (openPlace T hL z) ↔
      ∃ k, D.OnCurve (withActive L T) z (endPlace T L (port T k)) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := onCurve_liftPlace D T (L := L) hk
    rwa [liftPlace_openPlace] at this
  · rintro ⟨k, hk⟩
    by_contra hz
    exact hz ⟨k, (curveSetoid _ _).trans (openCurve_of_onCurve D T hL hz hk)
      (openPlace_endPlace D T hL _)⟩

/-- A set of slots that is kept by the outside and by the arcs in the hole is a union of
curves. -/
theorem mem_of_onCurve {S : Set (OpenSlot T)} (hS : ∀ w ∈ S, outPair D T w ∈ S)
    (hport : ∀ k l, L.arcs.pair (Sum.inl k) = Sum.inl l → port T k ∈ S → port T l ∈ S)
    {w v : OpenSlot T} (hw : w ∈ S)
    (h : D.OnCurve (withActive L T) (endPlace T L w) (endPlace T L v)) : v ∈ S := by
  let G : OpenPlace (a := a) T → Prop := fun u => ∃ s ∈ S, OpenCurve D T u (substIncl (Sum.inr s))
  have hmem : ∀ v, G (substIncl (Sum.inr v)) → v ∈ S := by
    rintro v ⟨s, hs, hsv⟩
    rcases eq_or_eq_of_curveSetoid_inc _ _ _ substIncl_injective substSeam_substIncl
        (D.toPlanarArcCode.toArcDiagram.subst (openPiece (a := a) T)).pair
        (substIncl_subst_pair D.toPlanarArcCode.toArcDiagram (openPiece (a := a) T))
          ((curveSetoid _ _).symm hsv) with he | he
    · exact (Sum.inr_injective he) ▸ hs
    · exact (Sum.inr_injective (he.trans (inr_outPair D T s).symm)) ▸ hS s hs
  have hGclosed : ∀ u u', OpenCurve D T u u' → G u → G u' := fun _ _ huv ⟨s, hs, hus⟩ =>
    ⟨s, hs, (curveSetoid _ _).trans ((curveSetoid _ _).symm huv) hus⟩
  refine hmem v (hGclosed _ _ (openPlace_endPlace D T hL v)
    ((openPlace_invariant D T hL hGclosed (fun k l hkl hk => ?_) h).1 ?_))
  · exact ⟨_, hport k l hkl (hmem _ hk), (curveSetoid _ _).refl _⟩
  · exact ⟨w, hw, openPlace_endPlace D T hL w⟩

omit hL

/-- Whether the arc at a slot starts there. -/
def openStart (w : OpenSlot T) : Bool :=
  Fin.cases (motive := fun i => Fin (openCount T i) → Fin 4 → Bool)
    (fun _ k => !(flatEnds a).get k) (fun j c p => (T j).start (Sum.inr ⟨c, p⟩))
    w.1.1 w.1.2 w.2

/-- Slots paired outside are directed oppositely. -/
theorem openStart_outPair (w : OpenSlot T) :
    openStart (a := a) T (outPair D T w) = !openStart (a := a) T w := by
  let F : OpenPlace (a := a) T → Bool := Sum.elim (isStart (withActiveString (flatEnds a) ss) [])
    fun y => Fin.cases (motive := fun i =>
        ArcEnd (Fin (openCount T i)) (fun _ => 4) (withActiveString (flatEnds a) ss i).length →
          Bool)
      (Sum.elim (fun q => (flatEnds a).get q) fun v => !(flatEnds a).get v.2)
      (fun j => (T j).start) y.1 y.2
  have hF : ∀ w, F (substIncl (Sum.inr w)) = openStart (a := a) T w := by
    rintro ⟨⟨i, c⟩, p⟩
    cases i using Fin.cases <;> rfl
  have hFa : ∀ z, F (substArc D.toPlanarArcCode.toArcDiagram (openPiece (a := a) T) z) =
      !F z := by
    rintro (x | ⟨i, y⟩)
    · exact D.oriented x
    · cases i using Fin.cases with
      | zero =>
        rcases y with q | ⟨c, p⟩
        · rfl
        · exact (Bool.not_not _).symm
      | succ j => exact (T j).start_pair y
  have hFb : ∀ z, substSeam z ≠ z → F (substSeam z) = !F z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, p | y⟩) hz
    · exact absurd rfl hz
    · cases i using Fin.cases with
      | zero => exact (Bool.not_not _).symm
      | succ j => exact ((T j).start_outer p).trans (Bool.not_not _).symm
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => exact congrArg (! ·) ((T j).start_outer p).symm
    · exact absurd rfl hz
  rw [← hF, ← hF, inr_outPair, substIncl_subst_pair]
  exact through_flip hFa hFb _

/-- Two ports joined outside are neighbours. -/
theorem port_outPair_ne_opposite (k : Fin 4) : outPair D T (port T k) ≠ port T (k + 2) := by
  intro h
  have := openStart_outPair D T (port T k)
  rw [h] at this
  revert this
  revert k
  intro k _
  fin_cases k <;> cases a <;> simp [openStart, port, flatEnds]

end BarNatan.OrientedPlanarArcCode
