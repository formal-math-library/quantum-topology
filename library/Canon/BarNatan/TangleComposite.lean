/-
The record of the oriented tangle diagram obtained by placing oriented tangle diagrams into the
holes of an oriented planar arc diagram.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.RegionRenumber

/-!
# Composite tangle diagrams

Oriented tangle diagrams placed into the holes of an oriented planar arc diagram make up an
oriented tangle diagram.  A record of it has to number its regions, which are the regions of the
arc diagram and of the pieces glued along the boundaries of the holes, and its closed curves
without crossings, among which are the closed curves made of arcs of the arc diagram and of the
pieces.  This file gives the record for every such numbering.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.IsRegionGluing`: a map numbers the regions of the composite
  diagram.
* `BarNatan.OrientedPlanarArcCode.composite`: the record of the composite diagram with given
  numberings of its regions and of its closed curves through the seams.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))

/-- The regions of the oriented planar arc diagram with the record `D` together with the
regions of the oriented tangle diagrams `T i` placed into its holes. -/
abbrev PieceRegion : Type :=
  Fin D.toPlanarArcCode.regions ⊕ Σ i, Fin (T i).regions

/-- The closed curves made of arcs of `D` and of arcs of the oriented tangle diagrams `T i`
placed into its holes, joined along the boundaries of the holes. -/
abbrev SeamLoop : Type :=
  SubstLoop D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs

/-- The map `J` numbers the `m` regions of the diagram obtained by placing the oriented tangle
diagrams `T i` into the holes of the oriented planar arc diagram with the record `D`: these are
the regions of `D` and of the `T i`, glued along the boundaries of the holes.  The conditions
are, in this order: every number is used; the piece of the boundary of the hole `i` that ends at
its marked point `p` is the piece of the outer circle of `T i` that starts at its end `p`,
counterclockwise, so that the regions bordering them are one region; the base point of the hole
`i` is the base point of the disk of `T i`; and regions are glued only along these seams, so
that a colouring of the regions of `D` and of the `T i` with two colours that agrees across every
seam takes one value on regions with the same number. -/
def IsRegionGluing {m : ℕ} (J : D.PieceRegion T → Fin m) : Prop :=
  Function.Surjective J ∧
  (∀ i p, J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) =
    J (Sum.inr ⟨i, (T i).region (rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩)) ∧
  (∀ i, J (Sum.inl (D.toPlanarArcCode.base (some i))) = J (Sum.inr ⟨i, (T i).base none⟩)) ∧
  ∀ f : D.PieceRegion T → Bool,
    (∀ i p, f (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (T i).region
        (rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩)) →
    (∀ i, f (Sum.inl (D.toPlanarArcCode.base (some i))) = f (Sum.inr ⟨i, (T i).base none⟩)) →
    ∀ a b, J a = J b → f a = f b

/-- The closed curves without crossings of the diagram obtained by placing the oriented tangle
diagrams `T i` into the holes of `D`, by their kinds, in this order: the closed arcs of `D`, the
closed curves without crossings of `T 0`, of `T 1` and so on, and the closed curves made of arcs
of `D` and of the `T i` joined along the seams, in the order given by `ν`. -/
def loopKind (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops ≃
      (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ (Σ i, Fin (T i).arcs.loops)) ⊕ D.SeamLoop T :=
  (finSumFinEquiv (m := D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (T i).arcs.loops)
    (n := Fintype.card (D.SeamLoop T))).symm.trans
    (Equiv.sumCongr
      ((finSumFinEquiv (m := D.toPlanarArcCode.toArcDiagram.loops)
        (n := ∑ i, (T i).arcs.loops)).symm.trans
        (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv.symm)) ν)

variable {m : ℕ}

/-- The regions, numbered by `J`, on the right and on the left of the arc of `D` or of some
`T i` that ends at the marked point `z`, run through in its direction: the arc has on its right
the region at the marked point where it starts, and on its left the region at its other end. -/
def arcSides (J : D.PieceRegion T → Fin m)
    (z : SubstEnd (Fin d) (fun i => (ss i).length) s.length (fun i => Fin (T i).numCrossings)
      fun _ _ => 4) : Fin m × Fin m :=
  let r := fun w => J (Sum.map D.toPlanarArcCode.region (Sigma.map id fun i => (T i).region) w)
  let w := substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z
  if Sum.elim (isStart ss s) (Sigma.uncurry fun i => (T i).start) z then (r z, r w)
  else (r w, r z)

/-- The regions on the right and on the left of an arc of `D` or of some `T i` are those of the
arc of `D` or of the oriented planar arc diagram that `T i` is outside its crossings. -/
theorem arcSides_eq_crossing (J : D.PieceRegion T → Fin m)
    (z : SubstEnd (Fin d) (fun i => (ss i).length) s.length (fun i => Fin (T i).numCrossings)
      fun _ _ => 4) :
    D.arcSides T J z = crossing D (fun i => (T i).outside) J z := by
  have key : ∀ {b b' : Bool} (u v : Fin m × Fin m), b = b' →
      (if b = true then u else v) = if b' = true then u else v := by
    rintro b b' u v rfl
    rfl
  rcases z with x | ⟨i, x⟩
  · rfl
  · exact key _ _ ((T i).isStart_dartString x).symm

variable {D T} {J : D.PieceRegion T → Fin m}

/-- All the arcs of one curve made of arcs of `D` and of the `T i` joined along the seams have
the same regions, numbered by `J`, on their right and on their left. -/
theorem arcSides_eq_of_curveSetoid (hJ : D.IsRegionGluing T J)
    {z z' : SubstEnd (Fin d) (fun i => (ss i).length) s.length (fun i => Fin (T i).numCrossings)
      fun _ _ => 4}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r z z') : D.arcSides T J z = D.arcSides T J z' :=
  (D.arcSides_eq_crossing T J z).trans
    ((crossing_eq_of_curveSetoid D (fun i => (T i).outside) J hJ.2.1 h).trans
      (D.arcSides_eq_crossing T J z').symm)

/-- The regions, numbered by `J`, on the right and on the left of a closed curve made of arcs of
`D` and of the `T i` joined along the seams, run through in the direction of its arcs: those of
any one of its arcs. -/
def seamCrossing (hJ : D.IsRegionGluing T J) (c : D.SeamLoop T) : Fin m × Fin m :=
  Quotient.lift (D.arcSides T J) (fun _ _ h => arcSides_eq_of_curveSetoid hJ h) c.1

/-- The two regions, numbered by `J`, that a closed curve without crossings of the composite
diagram separates: those of the closed arc of `D` or of the closed curve of `T i` that it is, or
those on the two sides of the arcs of a closed curve through the seams. -/
def compositeSides (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (l : Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops) : Sym2 (Fin m) :=
  Sum.elim (Sum.elim (fun l₀ => (D.toPlanarArcCode.sides l₀).map fun a => J (Sum.inl a))
      fun y => ((T y.1).sides y.2).map fun b => J (Sum.inr ⟨y.1, b⟩))
    (fun c => s((seamCrossing hJ c).1, (seamCrossing hJ c).2)) (D.loopKind T ν l)

/-- The region, numbered by `J`, on the left of a closed curve without crossings of the
composite diagram: that of the closed arc of `D` or of the closed curve of `T i` that it is, or
the region on the left of the arcs of a closed curve through the seams. -/
def compositeLeft (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (l : Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops) : Fin m :=
  Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
      fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩))
    (fun c => (seamCrossing hJ c).2) (D.loopKind T ν l)

/-- The region on the left of a closed curve of the composite diagram is one of the two regions
that it separates. -/
theorem compositeLeft_mem (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (l : Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops) :
    compositeLeft hJ ν l ∈ compositeSides hJ ν l := by
  unfold compositeLeft compositeSides
  rcases D.loopKind T ν l with (l₀ | ⟨i, l₀⟩) | c
  · exact Sym2.mem_map.2 ⟨_, D.left_mem l₀, rfl⟩
  · exact Sym2.mem_map.2 ⟨_, (T i).left_mem l₀, rfl⟩
  · exact Sym2.mem_mk_right _ _

/-- A numbering of the regions of the composite diagram is the numbering by the glued regions,
up to a bijection. -/
theorem IsRegionGluing.exists_equiv (hJ : D.IsRegionGluing T J) :
    ∃ eR : Fin (PlanarArcCode.gluedCard D.toPlanarArcCode
        fun i => (T i).outside.toPlanarArcCode) ≃ Fin m,
      ∀ a, J a = eR (PlanarArcCode.glue D.toPlanarArcCode
        (fun i => (T i).outside.toPlanarArcCode) a) := by
  classical
  obtain ⟨hsurj, hseam, hbase, hexact⟩ := hJ
  have hg := PlanarArcCode.glue_surjective D.toPlanarArcCode
    fun i => (T i).outside.toPlanarArcCode
  have key : ∀ a, J (Function.surjInv hg (PlanarArcCode.glue D.toPlanarArcCode
      (fun i => (T i).outside.toPlanarArcCode) a)) = J a := fun a =>
    PlanarArcCode.apply_eq_of_glue_eq _ _ J hseam hbase (Function.surjInv_eq hg _)
  refine ⟨Equiv.ofBijective (fun r => J (Function.surjInv hg r)) ⟨fun r r' h => ?_, fun y => ?_⟩,
    fun a => (key a).symm⟩
  · have h2 := hexact (fun x => decide (PlanarArcCode.glue D.toPlanarArcCode
        (fun i => (T i).outside.toPlanarArcCode) x = r))
      (fun i p => congrArg (fun x => decide (x = r)) (PlanarArcCode.glue_seam D.toPlanarArcCode
        (fun i => (T i).outside.toPlanarArcCode) i p))
      (fun i => congrArg (fun x => decide (x = r)) (PlanarArcCode.glue_base D.toPlanarArcCode
        (fun i => (T i).outside.toPlanarArcCode) i)) _ _ h
    have h3 : decide (r = r) = decide (r' = r) :=
      (congrArg (fun x => decide (x = r)) (Function.surjInv_eq hg r)).symm.trans
        (h2.trans (congrArg (fun x => decide (x = r)) (Function.surjInv_eq hg r')))
    exact (by simpa using h3 : r' = r).symm
  · obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨_, key a⟩

/-- The two sides of a closed curve of the composite diagram are those of the same closed curve
in the record with the glued regions, renumbered. -/
theorem compositeSides_eq (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    {eR : Fin (PlanarArcCode.gluedCard D.toPlanarArcCode
      fun i => (T i).outside.toPlanarArcCode) ≃ Fin m}
    (heR : ∀ a, J a = eR (PlanarArcCode.glue D.toPlanarArcCode
      (fun i => (T i).outside.toPlanarArcCode) a))
    (l : Fin (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops) :
    compositeSides hJ ν l = (((PlanarArcCode.substCode D.toPlanarArcCode
      fun i => (T i).outside.toPlanarArcCode).reindex finSigmaFinEquiv).sides
      ((PlanarArcCode.substLoopEquiv D.toPlanarArcCode
        fun i => (T i).outside.toPlanarArcCode).symm (D.loopKind T ν l))).map eR := by
  refine Eq.trans ?_ (congrArg (Sym2.map eR) (PlanarArcCode.sides_substCode D.toPlanarArcCode
    (fun i => (T i).outside.toPlanarArcCode) finSigmaFinEquiv (D.loopKind T ν l))).symm
  unfold compositeSides
  rcases D.loopKind T ν l with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
  · exact (congrArg (fun g => Sym2.map g (D.toPlanarArcCode.sides l₀))
      (funext fun a => heR (Sum.inl a))).trans (Sym2.map_map _).symm
  · exact (congrArg (fun g => Sym2.map g ((T i).outside.toPlanarArcCode.sides l₀))
      (funext fun b => heR (Sum.inr ⟨i, b⟩))).trans (Sym2.map_map _).symm
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    have key : ∀ (b : Bool) (u v : Fin m),
        s((if b = true then (u, v) else (v, u)).1, (if b = true then (u, v) else (v, u)).2) =
          s(u, v) := by
      rintro (_ | _) u v
      · exact Sym2.eq_swap
      · rfl
    have h1 : s((D.arcSides T J w).1, (D.arcSides T J w).2) =
        s(J (PlanarArcCode.endRegion D.toPlanarArcCode (fun i => (T i).outside.toPlanarArcCode) w),
          J (PlanarArcCode.endRegion D.toPlanarArcCode (fun i => (T i).outside.toPlanarArcCode)
            (substArc D.toPlanarArcCode.toArcDiagram
              (fun i => (T i).outside.toPlanarArcCode.toArcDiagram) w))) :=
      key _ _ _
    exact h1.trans (congrArg₂ (fun a b => s(a, b)) (heR _) (heR _))

variable (D T)

/-- The regions of the composite diagram, numbered by `J`, are the regions of a picture in the
disk with the small disks around the crossings removed. -/
theorem isRegions_composite (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).reindex
        finSigmaFinEquiv).IsRegions m
      (Sum.elim (fun q => J (Sum.inl (D.toPlanarArcCode.region (Sum.inl q))))
        fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
          (T (finSigmaFinEquiv.symm y.1).1).region (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩))
      (fun c => c.elim (J (Sum.inl (D.toPlanarArcCode.base none)))
        fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
          (T (finSigmaFinEquiv.symm c).1).base (some (finSigmaFinEquiv.symm c).2)⟩))
      (compositeSides hJ ν) := by
  obtain ⟨eR, heR⟩ := hJ.exists_equiv
  have hS := ((PlanarArcCode.substCode D.toPlanarArcCode
    fun i => (T i).outside.toPlanarArcCode).reindex finSigmaFinEquiv).isRegions
  refine hS.renumber eR ((D.loopKind T ν).trans (PlanarArcCode.substLoopEquiv D.toPlanarArcCode
    fun i => (T i).outside.toPlanarArcCode).symm) (fun x => ?_) (fun c => ?_)
    (fun l => compositeSides_eq hJ ν heR l)
  · rcases x with q | ⟨c, p⟩
    · exact heR _
    · exact heR _
  · rcases c with _ | c
    · exact heR _
    · exact heR _

/-- The strands of the composite diagram are directed: the curve that leaves a marked point
arrives at its other end. -/
theorem start_pair_composite
    (x : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    Sum.elim (fun q => s.get q)
        (fun y => (T (finSigmaFinEquiv.symm y.1).1).start
          (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩))
        (((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).reindex
          finSigmaFinEquiv).pair x) =
      !Sum.elim (fun q => s.get q)
        (fun y => (T (finSigmaFinEquiv.symm y.1).1).start
          (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)) x := by
  have h1 := (IsOrientedBy.subst D.oriented fun i => (T i).outside.oriented).reindex
    finSigmaFinEquiv x
  have h2 := OrientedTangleDiagram.isStart_dartString_eq (s := s) (n := ∑ i, (T i).numCrossings)
    (fun c p => (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩))
  exact (h2 _).symm.trans (h1.trans (congrArg (fun b => !b) (h2 x)))

/-- The record of the oriented tangle diagram obtained by placing the oriented tangle diagram
`T i` into the hole `i` of the oriented planar arc diagram with the record `D`, for every `i`,
base point on base point, in which the regions are numbered by `J` and the closed curves made
of arcs of `D` and of the `T i` are listed in the order `ν`.  Its crossings are those of `T 0`,
followed by those of `T 1`, and so on, with their over strands and the directions of the
strands at their darts; its arcs are the curves made of arcs of `D` and of the `T i` joined
along the boundaries of the holes; its regions are the regions of `D` and of the `T i`, glued
along these boundaries and numbered by `J`; the region at an end of the disk or at its base
point is the region of `D` there, and the region at a dart is the region of its piece there; its
closed curves without crossings are, in this order, the closed arcs of `D`, the closed curves
without crossings of `T 0`, of `T 1` and so on, and the closed curves through the seams in the
order `ν`, each with the two regions that it separates and the one of them on its left.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23
Convention: a record numbers the regions and the closed curves without crossings of a diagram: the numbering `J` of the regions and the order `ν` of the closed curves through the seams are given, the other numbers follow the pieces in their order; all choices give records of one diagram. -/
def composite (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    OrientedTangleDiagram s where
  numCrossings := ∑ i, (T i).numCrossings
  arcs := (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).reindex finSigmaFinEquiv
  oddOver := fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2
  regions := m
  region := Sum.elim (fun q => J (Sum.inl (D.toPlanarArcCode.region (Sum.inl q))))
    fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
      (T (finSigmaFinEquiv.symm y.1).1).region (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩)
  base := fun c => c.elim (J (Sum.inl (D.toPlanarArcCode.base none)))
    fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
      (T (finSigmaFinEquiv.symm c).1).base (some (finSigmaFinEquiv.symm c).2)⟩)
  sides := compositeSides hJ ν
  isRegions := D.isRegions_composite T hJ ν
  start := Sum.elim (fun q => s.get q)
    fun y => (T (finSigmaFinEquiv.symm y.1).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)
  start_pair := D.start_pair_composite T
  start_opp := fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp (finSigmaFinEquiv.symm c).2 p
  start_outer := fun _ => rfl
  left := compositeLeft hJ ν
  left_mem := compositeLeft_mem hJ ν

end OrientedPlanarArcCode

end BarNatan
