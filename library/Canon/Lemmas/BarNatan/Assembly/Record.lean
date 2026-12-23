/-
Records of oriented tangle diagrams put together by an oriented planar arc diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.Sides
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# Records put together from records

A record of an oriented tangle diagram is put together from the records `V i` in the holes of `D`
when its crossings are those of the `V i`, and its curves and regions are those of `D` and of the
`V i`, identified along the seams.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Strand`, `BarNatan.OrientedTangleDiagram.rightLeft`: the curves of
  a record and the regions on their sides.
* `BarNatan.OrientedPlanarArcCode.Assembly`: a record put together from records.
* `BarNatan.OrientedPlanarArcCode.compositeAssembly`: the record of a composite diagram.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The curves of a record, cut at the crossings. -/
abbrev Strand : Type := Curves T.arcs.pair (Fin T.arcs.loops)

/-- The regions on the right and on the left of a curve. -/
noncomputable def rightLeft : T.Strand → Fin T.regions × Fin T.regions := T.outside.rightLeft

theorem rightLeft_thru (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    T.rightLeft (Curves.thru x) = if T.start x then (T.region x, T.region (T.arcs.pair x))
      else (T.region (T.arcs.pair x), T.region x) := by
  rw [← T.isStart_dartString x]
  rfl

/-- The region at an end of a curve. -/
theorem region_eq_rightLeft (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    T.region x = if T.start x then (T.rightLeft (Curves.thru x)).1
      else (T.rightLeft (Curves.thru x)).2 := by
  refine (T.outside.region_eq_rightLeft x).trans ?_
  rw [T.isStart_dartString x]
  rfl

theorem rightLeft_closed_eq_iff (l : Fin T.arcs.loops) (a b : Fin T.regions) :
    T.rightLeft (Curves.closed l) = (a, b) ↔ T.sides l = s(a, b) ∧ T.left l = b :=
  T.outside.rightLeft_closed_eq_iff l a b

/-- The regions along the boundary of the disk: at the base point, and between the ends. -/
def rim (o : Option (Fin s.length)) : Fin T.regions :=
  o.elim (T.base none) fun p => T.region (Sum.inl ((finRotate s.length).symm p))

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The regions along the outer circle: at the base point, and between the marked points. -/
def outerRim (D : OrientedPlanarArcCode ι ss s) (o : Option (Fin s.length)) : Fin D.regions :=
  o.elim (D.toPlanarArcCode.base none) fun p => D.region (Sum.inl ((finRotate s.length).symm p))

/-- The regions along the boundary of a hole: at the base point, and between the marked points. -/
def holeRim (D : OrientedPlanarArcCode ι ss s) (x : Σ i, Option (Fin (ss i).length)) :
    Fin D.regions :=
  x.2.elim (D.toPlanarArcCode.base (some x.1)) fun p => D.region (Sum.inr ⟨x.1, p⟩)

/-- The record `U` is put together from the records `V i` in the holes of `D`: its crossings are
those of the `V i`, and its curves and regions are those of `D` and of the `V i`, identified along
the seams. -/
structure Assembly (D : OrientedPlanarArcCode ι ss s) (V : ∀ i, OrientedTangleDiagram (ss i))
    (U : OrientedTangleDiagram s) where
  /-- The crossings. -/
  cross : (Σ i, Fin (V i).numCrossings) ≃ Fin U.numCrossings
  /-- The curves of `D`. -/
  outer : D.Strand → U.Strand
  /-- The curves of the `V i`. -/
  inner : (Σ i, (V i).Strand) → U.Strand
  /-- The regions of `D`. -/
  outerRegion : Fin D.regions → Fin U.regions
  /-- The regions of the `V i`. -/
  innerRegion : (Σ i, Fin (V i).regions) → Fin U.regions
  oddOver_cross : ∀ x, U.oddOver (cross x) = (V x.1).oddOver x.2
  start_cross : ∀ x p, U.start (Sum.inr ⟨cross x, p⟩) = (V x.1).start (Sum.inr ⟨x.2, p⟩)
  isGlued : IsGlued (fun x : Σ i, Fin (ss i).length => Curves.thru (Sum.inr x))
    (fun x => (⟨x.1, Curves.thru (Sum.inl x.2)⟩ : Σ i, (V i).Strand)) outer inner
  outer_end : ∀ q, outer (Curves.thru (Sum.inl q)) = Curves.thru (Sum.inl q)
  inner_dart : ∀ i c p, inner ⟨i, Curves.thru (Sum.inr ⟨c, p⟩)⟩ =
    Curves.thru (Sum.inr ⟨cross ⟨i, c⟩, p⟩)
  isGlued_region : IsGlued D.holeRim
    (fun x => (⟨x.1, (V x.1).rim x.2⟩ : Σ i, Fin (V i).regions)) outerRegion innerRegion
  base_none : U.base none = outerRegion (D.toPlanarArcCode.base none)
  rightLeft_outer : ∀ c, U.rightLeft (outer c) = (D.rightLeft c).map outerRegion outerRegion
  rightLeft_inner : ∀ i c, U.rightLeft (inner ⟨i, c⟩) =
    ((V i).rightLeft c).map (fun a => innerRegion ⟨i, a⟩) fun a => innerRegion ⟨i, a⟩

section Composite

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The curves of the composite diagram. -/
noncomputable def compositeJoint :
    Joint D.toArcDiagram (fun i => (T i).arcs) (fun i => Fin (T i).arcs.loops)
      (D.composite T J ν hJ).arcs.pair (Fin (D.composite T J ν hJ).arcs.loops) :=
  D.toArcDiagram.reindexJoint (fun i => (T i).arcs) finSigmaFinEquiv (D.loopKind T ν).symm

theorem rightLeft_composite_closed (k : (Fin D.toArcDiagram.loops ⊕ (Σ i, Fin (T i).arcs.loops)) ⊕
      D.SeamLoop T) (a b : Fin m) :
    (D.composite T J ν hJ).rightLeft (Curves.closed ((D.compositeJoint T J ν hJ).label k)) =
        (a, b) ↔
      Sum.elim (Sum.elim (fun l₀ => (D.sides l₀).map fun a => J (Sum.inl a))
          fun y => ((T y.1).sides y.2).map fun b => J (Sum.inr ⟨y.1, b⟩))
        (fun c => s((seamCrossing hJ c).1, (seamCrossing hJ c).2)) k = s(a, b) ∧
      Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
          fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩)) (fun c => (seamCrossing hJ c).2) k = b := by
  rw [← compositeSides_symm hJ ν, ← compositeLeft_symm hJ ν]
  exact (D.composite T J ν hJ).rightLeft_closed_eq_iff _ a b

theorem rightLeft_composite_seam (γ : D.SeamLoop T) (z) (hz : Quotient.mk _ z = γ.1) :
    (D.composite T J ν hJ).rightLeft
        (Curves.closed ((D.compositeJoint T J ν hJ).label (Sum.inr γ))) =
      crossing D (fun i => (T i).outside) J z := by
  obtain ⟨γ, hγ⟩ := γ
  obtain rfl : Quotient.mk _ z = γ := hz
  exact ((D.rightLeft_composite_closed T J ν hJ (Sum.inr ⟨_, hγ⟩) _ _).2 ⟨rfl, rfl⟩).trans
    (D.arcSides_eq_crossing T J z)

theorem region_composite (x) : (D.compositeCode T J ν hJ).region x =
    J (substRegion D (fun i => (T i).outside) ((D.compositeJoint T J ν hJ).inc x)) := by
  rcases x with q | ⟨c, p⟩ <;> rfl

theorem substStart_composite (x) :
    substStart ss s (fun i c => dartString fun p => (T i).start (Sum.inr ⟨c, p⟩))
      ((D.compositeJoint T J ν hJ).inc x) =
    isStart (fun c => dartString fun p => (T (finSigmaFinEquiv.symm c).1).start
      (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s x := by
  rcases x with q | ⟨c, p⟩ <;> rfl

/-- The record of a composite diagram is put together from the records of the pieces. -/
noncomputable def compositeAssembly : D.Assembly T (D.composite T J ν hJ) where
  cross := finSigmaFinEquiv
  outer := (D.compositeJoint T J ν hJ).outer
  inner := (D.compositeJoint T J ν hJ).inner
  outerRegion a := J (Sum.inl a)
  innerRegion b := J (Sum.inr b)
  oddOver_cross x := congrArg (fun y : Σ i, Fin (T i).numCrossings => (T y.1).oddOver y.2)
    (finSigmaFinEquiv.symm_apply_apply x)
  start_cross x p := congrArg
    (fun y : Σ i, Fin (T i).numCrossings => (T y.1).start (Sum.inr ⟨y.2, p⟩))
    (finSigmaFinEquiv.symm_apply_apply x)
  isGlued := (D.compositeJoint T J ν hJ).isGlued
  outer_end q := (D.compositeJoint T J ν hJ).curveAt_inc (Sum.inl q)
  inner_dart i c p := (congrArg (fun y : Σ i, Fin (T i).numCrossings =>
      (D.compositeJoint T J ν hJ).curveAt (Sum.inr ⟨y.1, Sum.inr ⟨y.2, p⟩⟩))
      (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩).symm).trans
    ((D.compositeJoint T J ν hJ).curveAt_inc (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩))
  isGlued_region := by
    refine .of_forall_bool hJ.1 (fun ⟨i, o⟩ => ?_) fun k hk a b => hJ.2.2.2 k
      (fun i p => hk ⟨i, some p⟩) (fun i => hk ⟨i, none⟩) a b
    cases o with
    | none => exact hJ.2.2.1 i
    | some p => exact hJ.2.1 i p
  base_none := rfl
  rightLeft_outer := D.rightLeft_outer (fun i => (T i).outside) (D.compositeCode T J ν hJ) J
    (D.compositeJoint T J ν hJ) hJ.2.1 (D.substStart_composite T J ν hJ)
    (D.region_composite T J ν hJ) (D.rightLeft_composite_seam T J ν hJ)
    fun l => (D.rightLeft_composite_closed T J ν hJ _ _ _).2
      ⟨(congrArg (Sym2.map _) (D.sides_eq_rightLeft l)).trans (Sym2.map_mk _ _ _), rfl⟩
  rightLeft_inner := D.rightLeft_inner (fun i => (T i).outside) (D.compositeCode T J ν hJ) J
    (D.compositeJoint T J ν hJ) hJ.2.1 (D.substStart_composite T J ν hJ)
    (D.region_composite T J ν hJ) (D.rightLeft_composite_seam T J ν hJ)
    fun i l => (D.rightLeft_composite_closed T J ν hJ _ _ _).2
      ⟨(congrArg (Sym2.map _) ((T i).outside.sides_eq_rightLeft l)).trans (Sym2.map_mk _ _ _), rfl⟩

end Composite

end OrientedPlanarArcCode

end BarNatan
