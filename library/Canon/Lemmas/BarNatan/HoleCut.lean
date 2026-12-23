/-
A link diagram cut open at an empty hole inside one of its regions.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.CrossedStrands
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.RelabelOfMap

/-!
# A hole in a region

A record without ends is cut into small disks around its crossings and one more small disk, free
of the diagram, inside a chosen region.  Circles side by side in that disk give the records of a
birth and of a death, and they are the record with these circles, up to a relabelling.

## Main definitions

* `BarNatan.OrientedTangleDiagram.crossingPiece`: one crossing with given directions.
* `BarNatan.OrientedTangleDiagram.holeCode`: the diagram outside these disks.
* `BarNatan.OrientedTangleDiagram.holeRecord`: the composite with circles in the extra disk.
* `BarNatan.OrientedTangleDiagram.holeBirth`, `BarNatan.OrientedTangleDiagram.holeDeath`: the
  steps.

## Main results

* `BarNatan.OrientedTangleDiagram.isRelabelling_holeRecord`: what the composite relabels to.
* `BarNatan.OrientedTangleDiagram.actDart_hole`, `BarNatan.OrientedTangleDiagram.actLoop_hole`,
  `BarNatan.OrientedTangleDiagram.not_loopOnStrand_hole`: the relations of the steps.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram

/-- One crossing in a disk with the given directions at its darts. -/
def crossingPiece (o : Bool) (st : Fin 4 → Bool) (hst : ∀ p, st (p + 2) = !st p) :
    OrientedTangleDiagram (dartString st) :=
  { TangleDiagram.crossing o with
    start := dartStart (dartString st) fun _ : Fin 1 => st
    start_pair := fun x => by
      rcases x with q | ⟨c, p⟩
      · fin_cases q <;> exact (Bool.not_not _).symm
      · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        fin_cases p <;> rfl
    start_opp := fun _ p => hst p
    start_outer := fun _ => rfl
    left := Fin.elim0
    left_mem := fun l => l.elim0 }

variable (o : Bool) (st : Fin 4 → Bool) (hst : ∀ p, st (p + 2) = !st p) (p : Fin 4)

theorem crossingPiece_pair : (crossingPiece o st hst).arcs.pair (Sum.inl p) =
      Sum.inr ⟨(0 : Fin 1), p⟩ ∧
    (crossingPiece o st hst).arcs.pair (Sum.inr ⟨(0 : Fin 1), p⟩) = Sum.inl p := by
  change (TangleDiagram.tableArcs 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) (by decide)).pair
        (Sum.inl p) = (Sum.inr ⟨(0 : Fin 1), p⟩ : ArcEnd (Fin 1) (fun _ => 4) 4) ∧
      (TangleDiagram.tableArcs 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) (by decide)).pair
        (Sum.inr ⟨(0 : Fin 1), p⟩) = (Sum.inl p : ArcEnd (Fin 1) (fun _ => 4) 4)
  revert p
  decide

theorem crossingPiece_region :
    (crossingPiece o st hst).region (Sum.inl p) = p ∧
      (crossingPiece o st hst).region (Sum.inr ⟨(0 : Fin 1), p⟩) = (p - 1 : Fin 4) := by
  show (![0, 1, 2, 3, 3, 0, 1, 2] : Fin (4 + 1 * 4) → Fin 4)
        (TangleDiagram.pointEquiv 4 1 (Sum.inl p)) = p ∧
      (![0, 1, 2, 3, 3, 0, 1, 2] : Fin (4 + 1 * 4) → Fin 4)
        (TangleDiagram.pointEquiv 4 1 (Sum.inr ⟨(0 : Fin 1), p⟩)) = p - 1
  revert p
  decide

variable (R : OrientedTangleDiagram []) (r₀ : Fin R.regions)

/-- The strings around the crossings. -/
abbrev crossingStrings (j : Fin R.numCrossings) : List Bool :=
  dartString fun p => R.start (Sum.inr ⟨j, p⟩)

/-- The strings around the holes: none at the first. -/
abbrev holeStrings : Fin (R.numCrossings + 1) → List Bool := withActiveString [] R.crossingStrings

/-- The marked points at the crossings, as marked points at the holes. -/
def holeEnd : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ≃
    ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.holeStrings i).length) 0 where
  toFun := Sum.elim Sum.inl fun y => Sum.inr ⟨y.1.succ, y.2⟩
  invFun := Sum.elim Sum.inl fun y =>
    Fin.cases (motive := fun i => Fin (R.holeStrings i).length →
        ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)
      (fun p => Fin.elim0 p) (fun j p => Sum.inr ⟨j, p⟩) y.1 y.2
  left_inv x := by rcases x with q | ⟨j, p⟩ <;> rfl
  right_inv x := by
    rcases x with q | ⟨i, p⟩
    · rfl
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 p
      | succ j => rfl

theorem rotPerm_holeEnd (x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0) :
    R.holeEnd (rotPerm _ _ _ x) = rotPerm _ _ _ (R.holeEnd x) := by
  rcases x with q | ⟨j, p⟩ <;> rfl

/-- The arcs outside the disks. -/
def holeArcs : ArcDiagram (Fin (R.numCrossings + 1)) (fun i => (R.holeStrings i).length) 0 where
  pair x := R.holeEnd (R.arcs.pair (R.holeEnd.symm x))
  pair_pair x := by simp [R.arcs.pair_pair]
  pair_ne x h := R.arcs.pair_ne _ ((Equiv.eq_symm_apply _).2 h)
  loops := R.arcs.loops

theorem holeArcs_counts : R.holeArcs.numFaces = R.arcs.numFaces ∧
    R.holeArcs.numPieces = R.arcs.numPieces :=
  numFaces_congr R.holeEnd R.rotPerm_holeEnd fun x => by simp [holeArcs]

theorem numCycles_hole {f : Equiv.Perm (ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)}
    {g : Equiv.Perm (ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.holeStrings i).length) 0)}
    (h : ∀ x, R.holeEnd (f x) = g (R.holeEnd x)) :
    Diagram.numCycles g = Diagram.numCycles f := by
  have hg : g = R.holeEnd.permCongr f := by
    ext y
    rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
  rw [Diagram.numCycles_eq_numOrbits, Diagram.numCycles_eq_numOrbits, hg,
    ← numOrbits_image_permCongr R.holeEnd {f}, Set.image_singleton]

/-- The regions outside the disks: those of the record, the first hole in the chosen one. -/
theorem isRegions_hole : R.holeArcs.IsRegions R.regions (fun x => R.region (R.holeEnd.symm x))
    (fun c => c.elim (R.base none) (Fin.cases r₀ fun j => R.base (some j))) R.sides := by
  obtain ⟨hd, hrot, ⟨-, hbase⟩, hconn, hcount⟩ := R.isRegions
  have hsymm : ∀ x, R.holeEnd.symm (R.holeArcs.pair x) = R.arcs.pair (R.holeEnd.symm x) :=
    fun x => R.holeEnd.symm_apply_apply _
  refine ⟨?_, fun x => ?_, ⟨fun q => q.elim0, fun i p hp => ?_⟩,
    fun f hf hl => hconn f ?_ hl, ?_⟩
  · show Diagram.numCycles _ + _ = Diagram.numCycles _ + _
    rw [R.holeArcs_counts.1, R.holeArcs_counts.2, R.numCycles_hole R.rotPerm_holeEnd,
      R.numCycles_hole (f := R.arcs.pairPerm) (g := R.holeArcs.pairPerm) fun x =>
        (congrArg R.holeEnd (congrArg R.arcs.pair (R.holeEnd.symm_apply_apply x).symm)).trans rfl]
    exact hd
  · obtain ⟨x, rfl⟩ := R.holeEnd.surjective x
    show R.region (R.holeEnd.symm (rotPerm _ _ _ (R.holeEnd (R.arcs.pair (R.holeEnd.symm _))))) = _
    rw [Equiv.symm_apply_apply, ← rotPerm_holeEnd, Equiv.symm_apply_apply]
    exact (hrot x).trans (congrArg R.region (R.holeEnd.symm_apply_apply x).symm)
  · cases i using Fin.cases with
    | zero => exact Fin.elim0 p
    | succ j => exact hbase j p hp
  · intro x
    have h := hf (R.holeEnd x)
    beta_reduce at h
    rwa [hsymm, Equiv.symm_apply_apply] at h
  · show _ + R.arcs.loops + 1 = _
    rw [R.holeArcs_counts.1, R.holeArcs_counts.2]
    exact hcount

/-- The diagram outside the small disks around the crossings and one more in the region `r₀`. -/
def holeCode : OrientedPlanarArcCode (Fin (R.numCrossings + 1)) R.holeStrings [] :=
  .mk (.mk R.holeArcs R.regions (fun x => R.region (R.holeEnd.symm x))
    (fun c => c.elim (R.base none) (Fin.cases r₀ fun j => R.base (some j))) R.sides
    (R.isRegions_hole r₀)) R.left R.left_mem
    fun x => by
      have hs : ∀ y, isStart R.holeStrings [] (R.holeEnd y) = R.start y := fun y => by
        rcases y with q | ⟨j, p⟩
        · exact q.elim0
        · exact (isStart_dartString_eq (s := []) (fun j p => R.start (Sum.inr ⟨j, p⟩))
            (Sum.inr ⟨j, p⟩))
      obtain ⟨y, rfl⟩ := R.holeEnd.surjective x
      show isStart R.holeStrings [] (R.holeEnd (R.arcs.pair (R.holeEnd.symm (R.holeEnd y)))) = _
      rw [Equiv.symm_apply_apply, hs, hs]
      exact R.start_pair y

/-- The pieces around the crossings. -/
def holePieces (j : Fin R.numCrossings) : OrientedTangleDiagram (R.crossingStrings j) :=
  crossingPiece (R.oddOver j) _ (R.start_opp j)

theorem holePieces_pair (j : Fin R.numCrossings) (p : Fin 4) :
    (R.holePieces j).arcs.pair (Sum.inl p) = Sum.inr ⟨(0 : Fin 1), p⟩ ∧
    (R.holePieces j).arcs.pair (Sum.inr ⟨(0 : Fin 1), p⟩) = Sum.inl p :=
  crossingPiece_pair _ _ _ p

theorem holePieces_region (j : Fin R.numCrossings) (p : Fin 4) :
    (R.holePieces j).region (Sum.inl p) = p ∧
      (R.holePieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩) = (p - 1 : Fin 4) :=
  crossingPiece_region _ _ _ p

/-- A marked point of the piece at a crossing, among the marked points of the composite. -/
abbrev pieceEnd (j : Fin R.numCrossings) (y : ArcEnd (Fin 1) (fun _ => 4) 4) :
    ArcEnd (Fin (R.holePieces j).numCrossings) (fun _ => 4) (R.holeStrings j.succ).length := y

variable (k : ℕ) (ccw : Fin k → Bool)

/-- The pieces: circles in the first hole, the crossings in the others. -/
abbrev holeFill : ∀ i, OrientedTangleDiagram (R.holeStrings i) :=
  withActive (OrientedTangleDiagram.circles k ccw) R.holePieces

/-- A marked point of the composite before the seams are closed. -/
abbrev HolePoint : Type :=
  SubstEnd (Fin (R.numCrossings + 1)) (fun i => (R.holeStrings i).length) 0
    (fun i => Fin (R.holeFill k ccw i).numCrossings) fun _ _ => 4

/-- The regions of the composite: those of the record and the insides of the circles. -/
def holeRegion : (R.holeCode r₀).PieceRegion (R.holeFill k ccw) → Fin (R.regions + k) :=
  Sum.elim (Fin.castAdd k) fun y =>
    Fin.cases (motive := fun i => Fin (R.holeFill k ccw i).regions → Fin (R.regions + k))
      (fun q : Fin (k + 1) => Fin.cases (Fin.castAdd k r₀) (Fin.natAdd R.regions) q)
      (fun j (q : Fin 4) => Fin.castAdd k (R.region (Sum.inr ⟨j, q + 1⟩))) y.1 y.2

theorem isRegionGluing_holeRegion :
    (R.holeCode r₀).IsRegionGluing (R.holeFill k ccw) (R.holeRegion r₀ k ccw) := by
  refine ⟨fun r => ?_, fun i p => ?_, fun i => ?_, fun f hseam hbase => ?_⟩
  · induction r using Fin.addCases with
    | left r => exact ⟨Sum.inl r, rfl⟩
    | right l => exact ⟨Sum.inr ⟨0, (l.succ : Fin (k + 1))⟩, rfl⟩
  · cases i using Fin.cases with
    | zero => exact Fin.elim0 p
    | succ j =>
      let q : Fin 4 := (R.holePieces j).region (Sum.inl ((finRotate 4).symm p))
      show Fin.castAdd k (R.region (Sum.inr ⟨j, p⟩)) =
        Fin.castAdd k (R.region (Sum.inr ⟨j, q + 1⟩))
      have hq : q + 1 = (p : Fin 4) := by
        dsimp only [q]
        rw [(R.holePieces_region j _).1, ← finRotate_apply]
        exact (finRotate 4).apply_symm_apply _
      exact congrArg (fun a : Fin 4 => Fin.castAdd k (R.region (Sum.inr ⟨j, a⟩))) hq.symm
  · cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      show Fin.castAdd k (R.base (some j)) =
        Fin.castAdd k (R.region (Sum.inr ⟨j, (3 : Fin 4) + 1⟩))
      rw [show (3 : Fin 4) + 1 = 0 from rfl, R.isRegions.2.2.1.2 j (0 : Fin 4) rfl]
  · let F : Fin (R.regions + k) → Bool := Fin.addCases (fun r => f (Sum.inl r))
      fun l => f (Sum.inr ⟨0, (l.succ : Fin (k + 1))⟩)
    have hl : ∀ r, F (Fin.castAdd k r) = f (Sum.inl r) := fun r => Fin.addCases_left r
    have hr : ∀ l, F (Fin.natAdd R.regions l) = f (Sum.inr ⟨0, (l.succ : Fin (k + 1))⟩) :=
      fun l => Fin.addCases_right l
    suffices key : ∀ a, f a = F (R.holeRegion r₀ k ccw a) from
      fun a b hab => (key a).trans ((congrArg F hab).trans (key b).symm)
    rintro (r | ⟨i, q⟩)
    · exact (hl r).symm
    · cases i using Fin.cases with
      | zero =>
        cases (q : Fin (k + 1)) using Fin.cases with
        | zero => exact ((hbase 0).symm).trans (hl r₀).symm
        | succ l => exact (hr l).symm
      | succ j =>
        let q' : Fin 4 := q
        refine Eq.trans ?_ (hl (R.region (Sum.inr ⟨j, q' + 1⟩))).symm
        refine Eq.trans ?_ (hseam j.succ (q' + 1 : Fin 4)).symm
        show f (Sum.inr ⟨j.succ, q⟩) = f (Sum.inr ⟨j.succ,
          (R.holePieces j).region
            (Sum.inl ((finRotate 4).symm (q' + 1)))⟩)
        rw [(R.holePieces_region j _).1, ← finRotate_apply,
          Equiv.symm_apply_apply]

/-- No closed curve runs through the seams. -/
instance isEmpty_seamLoop : IsEmpty ((R.holeCode r₀).SeamLoop (R.holeFill k ccw)) := by
  have ha := substArc_involutive (R.holeCode r₀).toPlanarArcCode.toArcDiagram
    fun i => (R.holeFill k ccw i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.holeStrings i).length) (k := 0)
    (κ := fun i => Fin (R.holeFill k ccw i).numCrossings) (ls := fun _ _ => 4)
  refine ⟨fun c => ?_⟩
  obtain ⟨c, hc⟩ : ClosedCurve ha hb := c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact Fin.elim0 q
  · cases i using Fin.cases with
    | zero => exact Fin.elim0 p
    | succ j =>
      refine hc (Sum.inr ⟨j.succ, Sum.inr ⟨(0 : Fin 1), p⟩⟩) (Quotient.sound ?_) rfl
      exact (curveSetoid ha hb).symm (Or.inl ⟨1, by
        rw [zpow_one, throughPerm_apply]
        exact congrArg
          (fun y => (Sum.inr ⟨j.succ, R.pieceEnd j y⟩ : R.HolePoint k ccw))
          (R.holePieces_pair j p).1⟩)
  · cases i using Fin.cases with
    | zero => exact Fin.elim0 p
    | succ j =>
      refine hc (Sum.inr ⟨j.succ, Sum.inr ⟨(0 : Fin 1), p⟩⟩) (Quotient.sound ?_) rfl
      exact (curveSetoid ha hb).symm (Or.inr ⟨1, by
        rw [zpow_one, throughPerm_apply, hb]
        exact congrArg
          (fun y => (Sum.inr ⟨j.succ, R.pieceEnd j y⟩ : R.HolePoint k ccw))
          (R.holePieces_pair j p).1⟩)
  · exact hc _ rfl rfl

/-- The order of the closed curves through the seams, of which there is none. -/
def holeOrder : Fin (Fintype.card ((R.holeCode r₀).SeamLoop (R.holeFill k ccw))) ≃
    (R.holeCode r₀).SeamLoop (R.holeFill k ccw) :=
  (Fintype.equivFin _).symm

/-- The record with circles in the extra disk. -/
def holeRecord : OrientedTangleDiagram [] :=
  (R.holeCode r₀).composite (R.holeFill k ccw) (R.holeRegion r₀ k ccw) (R.holeOrder r₀ k ccw)
    (R.isRegionGluing_holeRegion r₀ k ccw)

/-- The birth of a circle in the extra disk. -/
def holeBirth (b : Bool) :
    MovieStep (R.holeRecord r₀ 0 Fin.elim0) (R.holeRecord r₀ 1 fun _ => b) :=
  .act (R.holeCode r₀) (.birth b) R.holePieces _ _ _ _ _ _

/-- The death of a circle in the extra disk. -/
def holeDeath (b : Bool) :
    MovieStep (R.holeRecord r₀ 1 fun _ => b) (R.holeRecord r₀ 0 Fin.elim0) :=
  .act (R.holeCode r₀) (.death b) R.holePieces _ _ _ _ _ _

/-- The crossing of the composite that a crossing of the record becomes. -/
def holeCrossing : Fin R.numCrossings ≃ Fin (R.holeRecord r₀ k ccw).numCrossings :=
  Equiv.trans
    { toFun := fun j => (⟨j.succ, (0 : Fin 1)⟩ : Σ i, Fin (R.holeFill k ccw i).numCrossings)
      invFun := fun y => Fin.cases
        (motive := fun i => Fin (R.holeFill k ccw i).numCrossings → Fin R.numCrossings)
        (fun c => Fin.elim0 c) (fun j _ => j) y.1 y.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, c⟩
        cases i using Fin.cases with
        | zero => exact Fin.elim0 c
        | succ j =>
          obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl } finSigmaFinEquiv

/-- The closed curves of the composite: those of the record and the circles. -/
def holeLoop : Fin R.arcs.loops ⊕ Fin k ≃ Fin (R.holeRecord r₀ k ccw).arcs.loops :=
  Equiv.trans
    { toFun := Sum.elim (fun l => Sum.inl (Sum.inl l))
        fun c => Sum.inl (Sum.inr (⟨0, c⟩ : Σ i, Fin (R.holeFill k ccw i).arcs.loops))
      invFun := Sum.elim (Sum.elim Sum.inl fun y => Fin.cases
          (motive := fun i => Fin (R.holeFill k ccw i).arcs.loops → Fin R.arcs.loops ⊕ Fin k)
          Sum.inr (fun j l => Fin.elim0 l) y.1 y.2)
        fun γ => isEmptyElim γ
      left_inv := by rintro (l | c) <;> rfl
      right_inv := by
        rintro ((l | ⟨i, l⟩) | γ)
        · rfl
        · cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 l
        · exact isEmptyElim γ }
    ((R.holeCode r₀).loopKind (R.holeFill k ccw) (R.holeOrder r₀ k ccw)).symm

/-- The piece and the crossing in it of a crossing of the composite. -/
theorem symm_holeCrossing (j : Fin R.numCrossings) :
    finSigmaFinEquiv.symm
        (R.holeCrossing r₀ k ccw j : Fin (∑ i, (R.holeFill k ccw i).numCrossings)) =
      ⟨j.succ, (0 : Fin 1)⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

theorem holeRecord_pair (x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0) :
    (R.holeRecord r₀ k ccw).arcs.pair
        (TangleDiagram.relabel (R.holeCrossing r₀ k ccw) (fun _ => 0) x) =
      TangleDiagram.relabel (R.holeCrossing r₀ k ccw) (fun _ => 0) (R.arcs.pair x) := by
  have hsum : ∀ y : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0,
      TangleDiagram.relabel (R.holeCrossing r₀ k ccw) (fun _ => 0) y =
        reindexEnd (ks := fun _ => 4) finSigmaFinEquiv
          (Sum.elim Sum.inl (fun y : Σ _ : Fin R.numCrossings, Fin 4 => (Sum.inr
            ⟨(⟨y.1.succ, (0 : Fin 1)⟩ : Σ i, Fin (R.holeFill k ccw i).numCrossings), y.2⟩ :
              ArcEnd (Σ i, Fin (R.holeFill k ccw i).numCrossings) (fun _ => 4) 0)) y :
            ArcEnd (Σ i, Fin (R.holeFill k ccw i).numCrossings) (fun _ => 4) 0) := by
    rintro (q | ⟨j, p⟩)
    · rfl
    · show (Sum.inr ⟨R.holeCrossing r₀ k ccw j, (p + 0 : Fin 4)⟩ :
        ArcEnd (Fin (R.holeRecord r₀ k ccw).numCrossings) (fun _ => 4) 0) = _
      rw [add_zero]
      rfl
  rw [hsum, hsum]
  rcases x with q | ⟨j, p⟩
  · exact q.elim0
  rcases hx : R.arcs.pair (Sum.inr ⟨j, p⟩) with q | ⟨j', p'⟩
  · exact q.elim0
  show reindexEnd finSigmaFinEquiv (((R.holeCode r₀).toPlanarArcCode.toArcDiagram.subst
    fun i => (R.holeFill k ccw i).arcs).pair _) = _
  rw [reindexEndSymm_reindexEnd]
  refine congrArg _ ?_
  have ha := substArc_involutive (R.holeCode r₀).toPlanarArcCode.toArcDiagram
    fun i => (R.holeFill k ccw i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.holeStrings i).length) (k := 0)
    (κ := fun i => Fin (R.holeFill k ccw i).numCrossings) (ls := fun _ _ => 4)
  have hmid : (R.holeCode r₀).toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨j.succ, p⟩) =
      Sum.inr ⟨j'.succ, p'⟩ := congrArg R.holeEnd hx
  have key : through (substArc (R.holeCode r₀).toPlanarArcCode.toArcDiagram
      fun i => (R.holeFill k ccw i).arcs) substSeam
        (substIncl (ls := fun _ _ => 4) (Sum.inr ⟨⟨j.succ, (0 : Fin 1)⟩, p⟩)) =
      substIncl (Sum.inr ⟨⟨j'.succ, (0 : Fin 1)⟩, p'⟩) := by
    refine through_eq_of_iterate ha hb rfl 2 ?_ rfl
    have h1 : substArc (R.holeCode r₀).toPlanarArcCode.toArcDiagram
        (fun i => (R.holeFill k ccw i).arcs)
        (substIncl (ls := fun _ _ => 4) (Sum.inr ⟨⟨j.succ, (0 : Fin 1)⟩, p⟩)) =
        Sum.inr ⟨j.succ, Sum.inl p⟩ :=
      congrArg
        (fun y => (Sum.inr ⟨j.succ, R.pieceEnd j y⟩ : R.HolePoint k ccw))
        (R.holePieces_pair j p).2
    have h2 : substArc (R.holeCode r₀).toPlanarArcCode.toArcDiagram
        (fun i => (R.holeFill k ccw i).arcs) (Sum.inr ⟨j'.succ, Sum.inl p'⟩) =
        substIncl (ls := fun _ _ => 4) (Sum.inr ⟨⟨j'.succ, (0 : Fin 1)⟩, p'⟩) :=
      congrArg
        (fun y => (Sum.inr ⟨j'.succ, R.pieceEnd j' y⟩ : R.HolePoint k ccw))
        (R.holePieces_pair j' p').1
    rw [h1]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h3 : throughStep (substArc (R.holeCode r₀).toPlanarArcCode.toArcDiagram
        fun i => (R.holeFill k ccw i).arcs) substSeam (Sum.inr ⟨j.succ, Sum.inl p⟩) =
        Sum.inl (Sum.inr ⟨j'.succ, p'⟩) :=
      (if_neg Sum.inl_ne_inr).trans (congrArg Sum.inl hmid)
    rw [h3]
    exact (if_neg Sum.inr_ne_inl).trans h2
  rw [← substIncl_subst_pair] at key
  exact substIncl_injective key

/-- **The record with circles in the extra disk relabels** to any record that has the arcs of the
given one, these circles as further closed curves and corresponding regions. -/
theorem isRelabelling_holeRecord {U : OrientedTangleDiagram []}
    (e : Fin R.numCrossings ≃ Fin U.numCrossings) (r : Fin R.numCrossings → Fin 4)
    (π : Fin R.arcs.loops ⊕ Fin k ≃ Fin U.arcs.loops)
    (hpair : ∀ x, U.arcs.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (R.arcs.pair x))
    (hover : ∀ c, U.oddOver (e c) = (R.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hstart : ∀ x, U.start (TangleDiagram.relabel e r x) = R.start x)
    (g : Fin R.regions → Fin U.regions) (new : Fin k → Fin U.regions)
    (hregion : ∀ x, U.region (TangleDiagram.relabel e r x) = g (R.region x))
    (hbase : U.base none = g (R.base none))
    (hsides : ∀ l, U.sides (π (Sum.inl l)) = (R.sides l).map g)
    (hleft : ∀ l, U.left (π (Sum.inl l)) = g (R.left l))
    (hnew : ∀ c, U.sides (π (Sum.inr c)) = s(g r₀, new c))
    (hnewLeft : ∀ c, U.left (π (Sum.inr c)) = if ccw c then new c else g r₀) :
    (R.holeRecord r₀ k ccw).IsRelabelling U ((R.holeCrossing r₀ k ccw).symm.trans e)
      (fun c => r ((R.holeCrossing r₀ k ccw).symm c))
      ((R.holeLoop r₀ k ccw).symm.trans π) := by
  have hsurj : ∀ y : ArcEnd (Fin (R.holeRecord r₀ k ccw).numCrossings) (fun _ => 4) 0,
      ∃ x, y = TangleDiagram.relabel (R.holeCrossing r₀ k ccw) (fun _ => 0) x := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨j, rfl⟩ := (R.holeCrossing r₀ k ccw).surjective c
      exact ⟨Sum.inr ⟨j, p⟩, by simp [TangleDiagram.relabel]⟩
  have hrl : ∀ x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0,
      TangleDiagram.relabel ((R.holeCrossing r₀ k ccw).symm.trans e)
        (fun c => r ((R.holeCrossing r₀ k ccw).symm c))
        (TangleDiagram.relabel (R.holeCrossing r₀ k ccw) (fun _ => 0) x) =
      TangleDiagram.relabel e r x := by
    rintro (q | ⟨j, p⟩)
    · rfl
    · simp [TangleDiagram.relabel]
  have hloop : ∀ z, (R.holeCode r₀).loopKind (R.holeFill k ccw) (R.holeOrder r₀ k ccw)
      (R.holeLoop r₀ k ccw z) = Sum.elim (fun l => Sum.inl (Sum.inl l))
        (fun c => Sum.inl (Sum.inr ⟨0, c⟩)) z := fun z => Equiv.apply_symm_apply _ _
  refine isRelabelling_of_map (fun y => ?_) (fun c => ?_) (fun y => ?_) (Fin.addCases g new)
    (fun y => ?_) ?_ (fun l => ?_) fun l => ?_
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [holeRecord_pair, hrl, hrl, hpair]
  · obtain ⟨j, rfl⟩ := (R.holeCrossing r₀ k ccw).surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hover]
    refine congrArg (· != _) ?_
    show _ = (R.holeFill k ccw (finSigmaFinEquiv.symm (R.holeCrossing r₀ k ccw j)).1).oddOver _
    rw [symm_holeCrossing]
    rfl
  · obtain ⟨x, rfl⟩ := hsurj y
    rcases x with q | ⟨j, p⟩
    · exact q.elim0
    rw [hrl, hstart]
    show _ = (R.holeFill k ccw (finSigmaFinEquiv.symm _).1).start _
    simp only [add_zero]
    rw [symm_holeCrossing]
    rfl
  · obtain ⟨x, rfl⟩ := hsurj y
    rcases x with q | ⟨j, p⟩
    · exact q.elim0
    rw [hrl, hregion]
    show _ = (Fin.addCases g new : Fin (R.regions + k) → Fin U.regions)
      (R.holeRegion r₀ k ccw (Sum.inr ⟨_, _⟩))
    simp only [add_zero]
    rw [symm_holeCrossing]
    refine (congrArg g ?_).trans (Fin.addCases_left (motive := fun _ => Fin U.regions) _).symm
    let q : Fin 4 := (R.holePieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
    show R.region (Sum.inr ⟨j, p⟩) = R.region (Sum.inr ⟨j, q + 1⟩)
    dsimp only [q]
    rw [(R.holePieces_region j p).2, sub_add_cancel]
  · exact hbase.trans (Fin.addCases_left (motive := fun _ => Fin U.regions) _).symm
  · obtain ⟨z, rfl⟩ := (R.holeLoop r₀ k ccw).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = Sym2.map _ (OrientedPlanarArcCode.compositeSides _ _ _)
    unfold OrientedPlanarArcCode.compositeSides
    rw [hloop]
    rcases z with l | c
    · refine (hsides l).trans ?_
      show _ = Sym2.map _ ((R.sides l).map fun a => Fin.castAdd k a)
      rw [Sym2.map_map]
      exact congrArg (fun f => Sym2.map f _)
        (funext fun a => (Fin.addCases_left (motive := fun _ => Fin U.regions) a).symm)
    · refine (hnew c).trans ?_
      show _ = Sym2.map _ (Sym2.map _ s((0 : Fin (k + 1)), c.succ))
      refine Eq.trans ?_ ((congrArg _ (Sym2.map_mk _ _ _)).trans (Sym2.map_mk _ _ _)).symm
      exact congrArg₂ (fun a b => s(a, b))
        (Fin.addCases_left (motive := fun _ => Fin U.regions) r₀).symm
        (Fin.addCases_right (motive := fun _ => Fin U.regions) c).symm
  · obtain ⟨z, rfl⟩ := (R.holeLoop r₀ k ccw).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = (Fin.addCases g new : Fin (R.regions + k) → Fin U.regions)
      (OrientedPlanarArcCode.compositeLeft _ _ _)
    unfold OrientedPlanarArcCode.compositeLeft
    rw [hloop]
    rcases z with l | c
    · exact (hleft l).trans (Fin.addCases_left (motive := fun _ => Fin U.regions) _).symm
    · refine (hnewLeft c).trans ?_
      show _ = (Fin.addCases g new : Fin (R.regions + k) → Fin U.regions)
        (R.holeRegion r₀ k ccw
          (Sum.inr ⟨0, if ccw c then Fin.succ (n := k) c else (0 : Fin (k + 1))⟩))
      cases ccw c
      · exact (Fin.addCases_left (motive := fun _ => Fin U.regions) r₀).symm
      · exact (Fin.addCases_right (motive := fun _ => Fin U.regions) c).symm

variable (k' : ℕ) (ccw' : Fin k' → Bool)

/-- The darts persist between two composites. -/
theorem actDart_hole (x : Fin R.numCrossings × ZMod 4) (y : Fin R.numCrossings × ZMod 4) :
    actDart (OrientedTangleDiagram.circles k ccw) (OrientedTangleDiagram.circles k' ccw')
        R.holePieces (R.holeCrossing r₀ k ccw x.1, x.2) (R.holeCrossing r₀ k' ccw' y.1, y.2) ↔
      y = x := by
  constructor
  · rintro (⟨j, c, h1, h2, h3⟩ | ⟨c, -⟩)
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have e1 : x.1 = j := (R.holeCrossing r₀ k ccw).injective (Fin.ext h1)
      have e2 : y.1 = j := (R.holeCrossing r₀ k' ccw').injective (Fin.ext h2)
      exact Prod.ext (e2.trans e1.symm) h3
    · exact Fin.elim0 c
  · rintro rfl
    exact Or.inl ⟨y.1, (0 : Fin 1), rfl, rfl, rfl⟩

theorem le_holeLoop_inr (c : Fin k) :
    R.arcs.loops ≤ (R.holeLoop r₀ k ccw (Sum.inr c) : ℕ) :=
  Nat.le_add_right _ _

/-- The closed curves of the record persist between two composites, the circles do not. -/
theorem actLoop_hole (z : Fin R.arcs.loops ⊕ Fin k) (z' : Fin R.arcs.loops ⊕ Fin k') :
    actLoop (R.holeCode r₀).toPlanarArcCode.toArcDiagram (OrientedTangleDiagram.circles k ccw)
        (OrientedTangleDiagram.circles k' ccw') R.holePieces (R.holeOrder r₀ k ccw)
        (R.holeOrder r₀ k' ccw') (R.holeLoop r₀ k ccw z) (R.holeLoop r₀ k' ccw' z') ↔
      ∃ l, z = Sum.inl l ∧ z' = Sum.inl l := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨j, l, -⟩ | ⟨q, -⟩)
    · rcases z with l | c
      · rcases z' with l' | c'
        · exact ⟨l, rfl, congrArg Sum.inl (Fin.ext h2)⟩
        · exact absurd h1 (not_lt.2 (h2 ▸ R.le_holeLoop_inr r₀ k' ccw' c'))
      · exact absurd h1 (not_lt.2 (R.le_holeLoop_inr r₀ k ccw c))
    · exact Fin.elim0 l
    · exact isEmptyElim (R.holeOrder r₀ k ccw q)
  · rintro ⟨l, rfl, rfl⟩
    exact Or.inl ⟨l.isLt, rfl⟩

/-- No closed curve of a composite joins a strand. -/
theorem not_loopOnStrand_hole (through : Bool) (n : Fin (R.holeRecord r₀ k ccw).arcs.loops)
    (y : Fin (∑ i,
      (pieces (OrientedTangleDiagram.circles k' ccw') R.holePieces i).numCrossings) × ZMod 4) :
    ¬ (R.holeCode r₀).toPlanarArcCode.toArcDiagram.LoopOnStrand
        (pieces (OrientedTangleDiagram.circles k ccw) R.holePieces)
        (pieces (OrientedTangleDiagram.circles k' ccw') R.holePieces)
        (R.holeOrder r₀ k ccw) through n y :=
  fun ⟨q, _⟩ => isEmptyElim (R.holeOrder r₀ k ccw q)

end BarNatan.OrientedTangleDiagram

end
