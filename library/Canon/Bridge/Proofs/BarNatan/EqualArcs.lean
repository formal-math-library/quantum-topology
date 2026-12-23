/-
Two composites whose pieces in the hole `0` have the same crossings and arcs.
-/
import Canon.Bridge.Proofs.BarNatan.ActSurface

/-!
# Composites that differ in free circles only

If the two diagrams in the hole `0` have the same crossings and arcs, and differ only in their
closed curves without crossings, the two composites have the same places: their crossings, their
arcs and their closed curves through the seams correspond.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.placeMap`, `actCrossingEquiv`, `seamLoopEquiv`;
* `BarNatan.OrientedPlanarArcCode.subst_pair_placeMap`;
* `BarNatan.OrientedPlanarArcCode.edge_actCrossingEquiv`, `closedCircleOf_placePoint_placeMap`.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)
open Canon.LinkHomology (MarkedPoint)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  (h : L.numCrossings = L'.numCrossings)

/-- A crossing of a piece as a crossing of the other family of pieces. -/
def pieceCrossingEquiv (i : Fin (d + 1)) :
    Fin (withActive L T i).numCrossings ≃ Fin (withActive L' T i).numCrossings :=
  Fin.cases (motive := fun i =>
    Fin (withActive L T i).numCrossings ≃ Fin (withActive L' T i).numCrossings)
    (finCongr h) (fun _ => Equiv.refl _) i

/-- The crossings of the two composites. -/
def actCrossingEquiv :
    Fin (∑ i, (withActive L T i).numCrossings) ≃ Fin (∑ i, (withActive L' T i).numCrossings) :=
  finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight (pieceCrossingEquiv T h)).trans finSigmaFinEquiv)

theorem actCrossingEquiv_apply (i : Fin (d + 1)) (c : Fin (withActive L T i).numCrossings) :
    actCrossingEquiv T h (finSigmaFinEquiv ⟨i, c⟩) =
      finSigmaFinEquiv ⟨i, pieceCrossingEquiv T h i c⟩ := by
  simp [actCrossingEquiv, Equiv.sigmaCongrRight]

/-- A marked point of a piece as one of the other family. -/
def pieceEndMap (i : Fin (d + 1))
    (x : ArcEnd (Fin (withActive L T i).numCrossings) (fun _ => 4)
      (withActiveString s₀ ss i).length) :
    ArcEnd (Fin (withActive L' T i).numCrossings) (fun _ => 4)
      (withActiveString s₀ ss i).length :=
  Sum.map id (fun y => ⟨pieceCrossingEquiv T h i y.1, y.2⟩) x

/-- A place as a place of the other family. -/
def placeMap : Place (withActive L T) → Place (withActive L' T) :=
  Sum.map id fun y => ⟨y.1, pieceEndMap T h y.1 y.2⟩

theorem placeMap_placeMap (z : Place (withActive L T)) :
    placeMap T h.symm (placeMap T h z) = z := by
  rcases z with x | ⟨i, q | ⟨c, p⟩⟩
  · rfl
  · rfl
  · have hc : pieceCrossingEquiv (L := L') (L' := L) T h.symm i
        (pieceCrossingEquiv T h i c) = c := by
      cases i using Fin.cases with
      | zero => exact Fin.ext rfl
      | succ i => rfl
    exact congrArg (fun e : Fin (withActive L T i).numCrossings =>
      (Sum.inr ⟨i, Sum.inr ⟨e, p⟩⟩ : Place (withActive L T))) hc

/-- Both families have the same arcs. -/
def SameArcs : Prop :=
  ∀ x, L'.arcs.pair (pieceEndMap (ss := ss) T h 0 x) =
    pieceEndMap (ss := ss) T h 0 (L.arcs.pair x)

section SameArcs

variable {T h} (harc : SameArcs T h)

include harc

theorem substArc_placeMap (z : Place (withActive L T)) :
    substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L' T i).arcs)
        (placeMap T h z) =
      placeMap T h
        (substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs) z) := by
  rcases z with x | ⟨i, y⟩
  · rfl
  · refine congrArg (fun w => (Sum.inr ⟨i, w⟩ : Place (withActive L' T))) ?_
    cases i using Fin.cases with
    | zero => exact harc y
    | succ i =>
      have hid : ∀ x, pieceEndMap (L := L) (L' := L') T h i.succ x = x := by
        rintro (q | ⟨c, p⟩) <;> rfl
      show (T i).arcs.pair (pieceEndMap T h i.succ y) = pieceEndMap T h i.succ ((T i).arcs.pair y)
      erw [hid, hid]

theorem curveSetoid_placeMap {z w : Place (withActive L T)}
    (hzw : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L T i).arcs) substSeam_involutive).r z w) :
    (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
      fun i => (withActive L' T i).arcs) substSeam_involutive).r (placeMap T h z)
        (placeMap T h w) := by
  refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 hzw
  clear hzw
  induction h' with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact .rel _ _ (.inl (substArc_placeMap D harc u).symm)
    · refine .rel _ _ (.inr ?_)
      rcases u with (q | ⟨i, q⟩) | ⟨i, q | y⟩ <;> rfl
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

omit harc in
theorem placeMap_substIncl (i : Fin (d + 1)) (c : Fin (withActive L T i).numCrossings) (p : Fin 4) :
    placeMap (L' := L') T h (substIncl (Sum.inr ⟨⟨i, c⟩, p⟩)) =
      substIncl (Sum.inr ⟨⟨i, pieceCrossingEquiv T h i c⟩, p⟩) :=
  rfl

/-- The arcs of the composites correspond. -/
theorem subst_pair_placeMap (x : Σ i, Fin (withActive L T i).numCrossings) (p : Fin 4)
    (y : Σ i, Fin (withActive L T i).numCrossings) (q : Fin 4)
    (hxy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
      (Sum.inr ⟨x, p⟩) = Sum.inr ⟨y, q⟩) :
    (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L' T i).arcs).pair
        (Sum.inr ⟨⟨x.1, pieceCrossingEquiv T h x.1 x.2⟩, p⟩) =
      Sum.inr ⟨⟨y.1, pieceCrossingEquiv T h y.1 y.2⟩, q⟩ := by
  set E := D.toPlanarArcCode.toArcDiagram
  have h0 : (curveSetoid (substArc_involutive E fun i => (withActive L T i).arcs)
      substSeam_involutive).r (substIncl (Sum.inr ⟨x, p⟩)) (substIncl (Sum.inr ⟨y, q⟩)) := by
    rw [← hxy, substIncl_subst_pair]
    exact curveSetoid_through _ _ (substSeam_substIncl _)
  have h' := curveSetoid_placeMap D harc h0
  obtain ⟨i, c⟩ := x
  obtain ⟨j, e⟩ := y
  rw [placeMap_substIncl, placeMap_substIncl] at h'
  rcases eq_or_eq_of_curveSetoid_inc _ _ _ substIncl_injective substSeam_substIncl
      (E.subst fun i => (withActive L' T i).arcs).pair
      (substIncl_subst_pair E fun i => (withActive L' T i).arcs) h' with he | he
  · have he := Sum.inr_injective he
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨rfl, hc⟩, rfl⟩ := he
    obtain rfl := (pieceCrossingEquiv T h j).injective (eq_of_heq hc)
    exact absurd hxy ((E.subst fun i => (withActive L T i).arcs).pair_ne _)
  · exact he.symm

omit harc in
theorem substSeam_placeMap (z : Place (withActive L T)) :
    substSeam (placeMap T h z) = placeMap T h (substSeam z) := by
  rcases z with (q | ⟨i, q⟩) | ⟨i, q | y⟩ <;> rfl

/-- The relation between the arcs of the two pieces is symmetric. -/
theorem SameArcs.symm : SameArcs (L := L') (L' := L) T h.symm := by
  intro x
  have hinv : ∀ x, pieceEndMap (ss := ss) T h 0
      (pieceEndMap (L := L') (L' := L) (ss := ss) T h.symm 0 x) = x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun e : Fin L'.numCrossings =>
        (Sum.inr ⟨e, p⟩ : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s₀.length)) (Fin.ext rfl)
  have hinv' : ∀ x, pieceEndMap (L := L') (L' := L) (ss := ss) T h.symm 0
      (pieceEndMap (ss := ss) T h 0 x) = x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun e : Fin L.numCrossings =>
        (Sum.inr ⟨e, p⟩ : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length)) (Fin.ext rfl)
  have h1 := harc (pieceEndMap (L := L') (L' := L) (ss := ss) T h.symm 0 x)
  rw [hinv] at h1
  rw [h1]
  exact (hinv' _).symm

/-- The closed curve through the seams that a closed curve goes to. -/
def seamLoopMap (γ : D.SeamLoop (withActive L T)) : D.SeamLoop (withActive L' T) :=
  ⟨Quotient.map (placeMap T h) (fun _ _ => curveSetoid_placeMap D harc) γ.1, fun w hw hfix => by
    obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    rw [← hz, Quotient.map_mk] at hw
    have h2 := curveSetoid_placeMap D (SameArcs.symm harc) (Quotient.exact hw)
    rw [placeMap_placeMap] at h2
    refine γ.2 _ ((Quotient.sound h2).trans hz) ?_
    rw [substSeam_placeMap, hfix]⟩

theorem seamLoopMap_val {γ : D.SeamLoop (withActive L T)} {z : Place (withActive L T)}
    (hz : Quotient.mk _ z = γ.1) :
    (seamLoopMap D harc γ).1 = Quotient.mk _ (placeMap T h z) :=
  (congrArg (Quotient.map (placeMap T h) fun _ _ => curveSetoid_placeMap D harc) hz.symm).trans
    (Quotient.map_mk _ _ _)

theorem seamLoopMap_seamLoopMap (γ : D.SeamLoop (withActive L T)) :
    seamLoopMap D (SameArcs.symm harc) (seamLoopMap D harc γ) = γ := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  refine Subtype.ext ?_
  rw [seamLoopMap_val D (SameArcs.symm harc) (seamLoopMap_val D harc hz).symm, placeMap_placeMap]
  exact hz

/-- The closed curves through the seams of the two composites. -/
def seamLoopEquiv : D.SeamLoop (withActive L T) ≃ D.SeamLoop (withActive L' T) where
  toFun := seamLoopMap D harc
  invFun := seamLoopMap D (SameArcs.symm harc)
  left_inv := seamLoopMap_seamLoopMap D harc
  right_inv := seamLoopMap_seamLoopMap D (SameArcs.symm harc)

theorem seamLoopEquiv_mk {γ : D.SeamLoop (withActive L T)} {z : Place (withActive L T)}
    (hz : Quotient.mk _ z = γ.1) :
    Quotient.mk _ (placeMap T h z) = (seamLoopEquiv D harc γ).1 :=
  (seamLoopMap_val D harc hz).symm

omit harc in
/-- A closed curve through the seams passes through a marked point of the arc diagram. -/
theorem exists_inl_of_seamLoop (γ : D.SeamLoop (withActive L T)) :
    ∃ z, Quotient.mk _ (Sum.inl z) = γ.1 := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases z with z | ⟨i, q | y⟩
  · exact ⟨z, hz⟩
  · exact ⟨Sum.inr ⟨i, q⟩, (Quotient.sound ((curveSetoid_iff_eqvGen _ _ _ _).2
      (.rel _ _ (.inr rfl)))).symm.trans hz⟩
  · exact absurd rfl (γ.2 _ hz)

end SameArcs

section Composite

variable {T h} {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The crossings of the composites keep their order. -/
theorem actCrossingEquiv_strictMono : StrictMono (actCrossingEquiv T h) := by
  have hval : ∀ x, (actCrossingEquiv T h x : ℕ) = x := by
    intro x
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    rw [actCrossingEquiv_apply, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · generalize Fin.castLE _ j = j
      cases j using Fin.cases with
      | zero => exact h.symm
      | succ j => rfl
    · cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl
  intro x y hxy
  exact Fin.lt_def.2 (by rw [hval, hval]; exact hxy)

/-- An arc of the composite between two darts. -/
theorem pair_composite {x : Σ i, Fin (withActive L T i).numCrossings} {p : Fin 4}
    {y : Σ i, Fin (withActive L T i).numCrossings} {q : Fin 4}
    (hxy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
      (Sum.inr ⟨x, p⟩) = Sum.inr ⟨y, q⟩) :
    ((D.composite (withActive L T) J ν hJ)).arcs.pair (Sum.inr ⟨finSigmaFinEquiv x, p⟩) =
      Sum.inr ⟨finSigmaFinEquiv y, q⟩ := by
  have he := reindexEndSymm_reindexEnd
    (ks := fun _ : Σ i, Fin (withActive L T i).numCrossings => 4) (k := 0) finSigmaFinEquiv
    (Sum.inr ⟨x, p⟩)
  exact congrArg (reindexEnd finSigmaFinEquiv)
    ((congrArg (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
      he).trans hxy)

variable (hL : L.numCrossings = 0)

include hL

/-- The crossings of the composites have the same strands on top and the same directions. -/
theorem crossing_actCrossingEquiv (x : Fin ((D.composite (withActive L T) J ν hJ)).numCrossings) :
    ((D.composite (withActive L' T) J' ν' hJ')).oddOver (actCrossingEquiv T h x) = ((D.composite
        (withActive L T) J ν hJ)).oddOver x ∧
      ∀ p, ((D.composite (withActive L' T) J' ν' hJ')).start (Sum.inr ⟨actCrossingEquiv T h x, p⟩) =
        ((D.composite (withActive L T) J ν hJ)).start (Sum.inr ⟨x, p⟩) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [actCrossingEquiv_apply]
  constructor
  · show (fun z : Σ i, Fin (withActive L' T i).numCrossings =>
        (withActive L' T z.1).oddOver z.2) (finSigmaFinEquiv.symm (finSigmaFinEquiv _)) =
      (fun z : Σ i, Fin (withActive L T i).numCrossings =>
        (withActive L T z.1).oddOver z.2) (finSigmaFinEquiv.symm (finSigmaFinEquiv _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases i using Fin.cases with
    | zero => exact (hL ▸ c : Fin 0).elim0
    | succ i => rfl
  · intro p
    show (fun z : Σ i, Fin (withActive L' T i).numCrossings =>
        (withActive L' T z.1).start (Sum.inr ⟨z.2, p⟩))
          (finSigmaFinEquiv.symm (finSigmaFinEquiv _)) =
      (fun z : Σ i, Fin (withActive L T i).numCrossings =>
        (withActive L T z.1).start (Sum.inr ⟨z.2, p⟩))
          (finSigmaFinEquiv.symm (finSigmaFinEquiv _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases i using Fin.cases with
    | zero => exact (hL ▸ c : Fin 0).elim0
    | succ i => rfl

/-- Slots go to slots: the codes number the darts in the same way. -/
theorem slotDart_actCrossingEquiv (x : Fin ((D.composite (withActive L T) J ν hJ)).numCrossings ×
    Fin 4) :
    (OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ'))
        (Prod.map (actCrossingEquiv T h) id x) =
      (actCrossingEquiv T h x.1, ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν
          hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x).2) := by
  obtain ⟨ho, hs⟩ := D.crossing_actCrossingEquiv J ν hJ J' ν' hJ' hL x.1
  refine Prod.ext rfl ?_
  show Diagram.PD.underInPos _ _ _ + _ = Diagram.PD.underInPos _ _ _ + _
  refine congrArg₂ (· + ·) ?_ rfl
  unfold Diagram.PD.underInPos
  have hover : (OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).oddOver
      (actCrossingEquiv T h x.1) =
      (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).oddOver x.1 := by
    show Diagram.PD.overOfOdd _ _ = Diagram.PD.overOfOdd _ _
    exact congrArg (_ == ·) ho
  have hout : ∀ i, (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν'
      hJ')).out
      (actCrossingEquiv T h x.1, i) =
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)).out (x.1, i) :=
            hs
  erw [hover, hout 0, hout 1]

theorem dartSlot_actCrossingEquiv (c : Fin ((D.composite (withActive L T) J ν hJ)).numCrossings) (p
    : Fin 4) :
    ((D.composite (withActive L' T) J' ν' hJ')).dartSlot (actCrossingEquiv T h c) p =
      Prod.map (actCrossingEquiv T h) id (((D.composite (withActive L T) J ν hJ)).dartSlot c p) :=
          by
  apply ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
    (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ'))).injective
  refine (((D.composite (withActive L' T) J' ν' hJ')).slotDart_dartSlot _ _).trans (Eq.symm ?_)
  refine (D.slotDart_actCrossingEquiv (h := h) J ν hJ J' ν' hJ' hL
    (((D.composite (withActive L T) J ν hJ)).dartSlot c p)).trans
    (Prod.ext ?_ ?_)
  · rfl
  · exact (congrArg Prod.snd (((D.composite (withActive L T) J ν hJ)).slotDart_dartSlot c p) :)

theorem isPositiveAt_actCrossingEquiv (c : Fin ((D.composite (withActive L T) J ν
    hJ)).numCrossings) :
    ((D.composite (withActive L' T) J' ν' hJ')).linkCode.isPositive (actCrossingEquiv T h c) =
      ((D.composite (withActive L T) J ν hJ)).linkCode.isPositive c := by
  obtain ⟨ho, hs⟩ := D.crossing_actCrossingEquiv J ν hJ J' ν' hJ' hL c
  show Diagram.PD.isPositiveAt _ _ _ = Diagram.PD.isPositiveAt _ _ _
  unfold Diagram.PD.isPositiveAt
  have hover : (OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).oddOver
      (actCrossingEquiv T h c) =
      (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).oddOver c := by
    show Diagram.PD.overOfOdd _ _ = Diagram.PD.overOfOdd _ _
    exact congrArg (_ == ·) ho
  have hout : ∀ i, (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν'
      hJ')).out
      (actCrossingEquiv T h c, i) =
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)).out (c, i) := hs
  erw [hover, hout 0, hout 1]

variable (harc : SameArcs T h)

include harc

theorem edge_actCrossingEquiv (x : Fin ((D.composite (withActive L T) J ν hJ)).numCrossings × Fin
    4) :
    Prod.map (actCrossingEquiv T h) id (((D.composite (withActive L T) J ν hJ)).linkCode.edge x) =
      ((D.composite (withActive L' T) J' ν' hJ')).linkCode.edge (Prod.map (actCrossingEquiv T h) id
          x) := by
  have key : ∀ d : (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).Dart,
      (OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).edge (actCrossingEquiv
          T h d.1, d.2) =
        (actCrossingEquiv T h ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν
            hJ)).edge d).1,
          ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).edge d).2) := by
    rintro ⟨c, p⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    rcases hy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
        (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨⟨j, e⟩, q⟩
    · exact q.elim0
    · show OrientedTangleDiagram.dartOf (((D.composite (withActive L' T) J' ν' hJ')).arcs.pair
        (Sum.inr ⟨actCrossingEquiv T h (finSigmaFinEquiv ⟨i, c⟩), p⟩)) =
        (actCrossingEquiv T h (OrientedTangleDiagram.dartOf (((D.composite (withActive L T) J ν
            hJ)).arcs.pair
            (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩))).1,
          (OrientedTangleDiagram.dartOf (((D.composite (withActive L T) J ν hJ)).arcs.pair
            (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩))).2)
      rw [actCrossingEquiv_apply, D.pair_composite J ν hJ hy,
        D.pair_composite J' ν' hJ' (subst_pair_placeMap D harc _ p _ q hy)]
      exact Prod.ext (actCrossingEquiv_apply T h j e).symm rfl
  apply ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
    (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ'))).injective
  have h1 := D.slotDart_actCrossingEquiv (h := h) J ν hJ J' ν' hJ' hL x
  have h2 := D.slotDart_actCrossingEquiv (h := h) J ν hJ J' ν' hJ' hL (((D.composite (withActive L
      T) J ν hJ)).linkCode.edge x)
  have h3 := Diagram.PD.slotDart_toLinkDiagram_edge (OrientedTangleDiagram.toPD (D.composite
      (withActive L T) J ν hJ))
    (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x
  refine h2.trans (Eq.trans ?_ (Diagram.PD.slotDart_toLinkDiagram_edge _ _ _).symm)
  refine Eq.trans ?_ (congrArg _ h1).symm
  refine Eq.trans ?_ (key ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν
      hJ)).slotDart
    (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x)).symm
  refine Prod.ext (congrArg (actCrossingEquiv T h) ?_) ?_
  · exact (congrArg Prod.fst h3 :)
  · exact (congrArg Prod.snd h3 :)

/-- The circle of the mapped marked point at a place. -/
theorem closedCircleOf_placePoint_placeMap (hY : ((D.composite (withActive L' T) J' ν'
    hJ')).linkTangle.IsPlanar)
    (a' : ((D.composite (withActive L' T) J' ν' hJ')).State)
    (φ : MarkedPoint ((D.composite (withActive L T) J ν hJ)).linkCode.toUnorientedDiagram →
      MarkedPoint ((D.composite (withActive L' T) J' ν' hJ')).linkCode.toUnorientedDiagram)
    (hd : ∀ x, φ (Sum.inl x) = Sum.inl (Prod.map (actCrossingEquiv T h) id x))
    (hs : ∀ γ, φ (Sum.inr (D.seamNumber (withActive L T) J ν hJ γ)) =
      Sum.inr (D.seamNumber (withActive L' T) J' ν' hJ' (seamLoopEquiv D harc γ)))
    (z : Place (withActive L T)) :
    closedCircleOf hY (((D.composite (withActive L' T) J' ν' hJ')).stateSet a') (φ (D.placePoint
        (withActive L T) J ν hJ z)) =
      closedCircleOf hY (((D.composite (withActive L' T) J' ν' hJ')).stateSet a')
        (D.placePoint (withActive L' T) J' ν' hJ' (placeMap T h z)) := by
  rcases hz : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs) z with
    (q | ⟨⟨i, c⟩, p⟩) | γ
  · exact q.elim0
  · have hr := curveSetoid_placeMap D harc (curveSetoid_of_substEndOf_eq_inl _ _ hz)
    rw [placeMap_substIncl] at hr
    rw [show D.placePoint (withActive L T) J ν hJ z =
        Sum.inl (((D.composite (withActive L T) J ν hJ)).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p) by
            rw [placePoint, hz]; rfl]
    erw [hd, ← D.dartSlot_actCrossingEquiv J ν hJ J' ν' hJ' hL, actCrossingEquiv_apply,
      ← OrientedTangleDiagram.loopCircleEquiv_dartLoop, ← D.loopCircleEquiv_placeLoop,
      ← D.placeLoop_dart (withActive L' T) J' ν' hJ' a']
    exact congrArg _ (D.placeLoop_congr _ J' ν' hJ' a' ((curveSetoid _ _).symm hr))
  · have hγ := seamLoopEquiv_mk D harc ((substEndOf_eq_inr_iff _ _).1 hz)
    rw [show D.placePoint (withActive L T) J ν hJ z =
        Sum.inr (D.seamNumber (withActive L T) J ν hJ γ) by rw [placePoint, hz]; rfl,
]
    erw [hs]
    rw [placePoint, (substEndOf_eq_inr_iff _ _).2 hγ]
    rfl

end Composite

end BarNatan.OrientedPlanarArcCode
