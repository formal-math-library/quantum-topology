/-
The strands of a composite diagram, in its pieces and on its code.
-/
import Canon.BarNatan.MovieCode
import Canon.Bridge.Proofs.BarNatan.CompositeColour
import Canon.Other.Proofs.Lemmas.Knot.Erasure

/-!
# Strands of a composite diagram

Strands that run straight through the crossings of some of the pieces join the places of a
composite exactly as the edges of its code and the passages through these crossings join the
marked points at them.  So the components of the code are the strands, together with the closed
arcs of the arc diagram and of the pieces.

## Main results

* `BarNatan.OrientedPlanarArcCode.placeRel_iff`: the comparison of the two relations;
* `BarNatan.OrientedPlanarArcCode.numComponents_composite`: the count of components.
-/

namespace Canon.LinkHomology

/-- Two marked points are joined by edges and by passages straight through the crossings in
`S`. -/
def SameThrough (E : UnorientedDiagram) (S : Finset (Fin E.numCrossings))
    (p q : MarkedPoint E) : Prop :=
  p = q ∨ ∃ x y, p = .inl x ∧ q = .inl y ∧ E.throughSetoid S x y

namespace SameThrough

variable {E : UnorientedDiagram} {S : Finset (Fin E.numCrossings)} {p q r : MarkedPoint E}

theorem symm (h : SameThrough E S p q) : SameThrough E S q p := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  exacts [.inl rfl, .inr ⟨y, x, rfl, rfl, (E.throughSetoid S).symm h⟩]

theorem trans (h : SameThrough E S p q) (h' : SameThrough E S q r) : SameThrough E S p r := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact h'
  rcases h' with rfl | ⟨y', z, hy, rfl, h'⟩
  · exact .inr ⟨x, y, rfl, rfl, h⟩
  · obtain rfl := Sum.inl_injective hy
    exact .inr ⟨x, z, rfl, rfl, (E.throughSetoid S).trans h h'⟩

end SameThrough

end Canon.LinkHomology

namespace BarNatan

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough)

namespace OrientedTangleDiagram

variable (X : OrientedTangleDiagram [])

/-- Straight on through a crossing of the code is straight on through that of the diagram. -/
theorem dartSlot_opposite (c : Fin X.numCrossings) (p : Fin 4) :
    X.linkCode.opposite (X.dartSlot c p) = X.dartSlot c (p + 2) := by
  apply ((toPD X).slotDart (toOrientation X)).injective
  erw [X.slotDart_dartSlot]
  have h := X.slotDart_dartSlot c p
  generalize X.dartSlot c p = x at h
  obtain ⟨c', s⟩ := x
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext h1 ?_
  have key : (toPD X).underInPos (toOrientation X) c' + (ZMod.finEquiv 4) (s + 2) =
      ((toPD X).underInPos (toOrientation X) c' + (ZMod.finEquiv 4) s) + 2 := by
    rw [map_add, ← add_assoc]
    rfl
  exact key.trans (congrArg (· + 2) h2)

/-- An edge of the code is an arc of the diagram. -/
theorem edge_dartSlot {c c' : Fin X.numCrossings} {p p' : Fin 4}
    (h : X.arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c', p'⟩) :
    X.linkCode.edge (X.dartSlot c p) = X.dartSlot c' p' := by
  apply ((toPD X).slotDart (toOrientation X)).injective
  erw [Diagram.PD.slotDart_toLinkDiagram_edge, X.slotDart_dartSlot, X.slotDart_dartSlot]
  exact congrArg dartOf h

theorem exists_dartSlot_eq (x : Fin X.numCrossings × Fin 4) :
    ∃ c p, X.dartSlot c p = x :=
  ⟨_, _, ((toPD X).slotDart (toOrientation X)).symm_apply_apply x⟩

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
  (S : Finset (Fin d))

/-- The seam, extended straight through the crossings of the pieces in `S`. -/
def passSeam : Place T → Place T
  | Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ =>
    Sum.inr ⟨i, Sum.inr ⟨c, (if i ∈ S then (p : Fin 4) + 2 else p : Fin 4)⟩⟩
  | z => substSeam z

/-- Two places on one strand, run straight through the crossings of the pieces in `S`. -/
def PlaceRel : Place T → Place T → Prop :=
  Relation.EqvGen fun u v =>
    v = substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u ∨ v = passSeam T S u

/-- With all pieces passed through these are the strands of the composite. -/
theorem onStrand_iff_placeRel (u v : Place T) :
    D.toPlanarArcCode.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true u v ↔
      D.PlaceRel T Finset.univ u v := by
  unfold OnStrand PlaceRel
  refine (curveSetoid_iff_eqvGen _ _ u v).trans (Iff.of_eq ?_)
  congr 1
  funext a b
  rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;>
    simp [passSeam, strandSeam]

variable {T S}

/-- Places on one arc of the composite are on one strand. -/
theorem placeRel_of_curve {u v : Place T}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r u v) : D.PlaceRel T S u v := by
  replace h := (curveSetoid_iff_eqvGen _ _ u v).1 h
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact .rel _ _ (.inl rfl)
    · rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      iterate 3 exact .rel _ _ (.inr rfl)
      exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable (T S)

/-- The crossings of the composite in the pieces in `S`. -/
def crossingsIn : Finset (Fin (D.composite T J ν hJ).numCrossings) :=
  Finset.univ.filter fun c => (finSigmaFinEquiv.symm c).1 ∈ S

/-- The place of a slot of the code. -/
def slotPlace (x : Fin (D.composite T J ν hJ).numCrossings × Fin 4) : Place T :=
  let y := (OrientedTangleDiagram.toPD (D.composite T J ν hJ)).slotDart
    (OrientedTangleDiagram.toOrientation (D.composite T J ν hJ)) x
  Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1, Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩⟩

theorem slotPlace_dartSlot (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    D.slotPlace T J ν hJ ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p) =
      Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ := by
  unfold slotPlace
  erw [(D.composite T J ν hJ).slotDart_dartSlot]
  exact congrArg (fun w : Σ i, Fin (T i).numCrossings =>
    (Sum.inr ⟨w.1, Sum.inr ⟨w.2, p⟩⟩ : Place T)) (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)

theorem exists_dart_eq (x : Fin (D.composite T J ν hJ).numCrossings × Fin 4) :
    ∃ (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4),
      (D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p = x := by
  obtain ⟨k, p, rfl⟩ := (D.composite T J ν hJ).exists_dartSlot_eq x
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  exact ⟨i, c, p, rfl⟩

/-- An arc of the composite is an edge of the code. -/
theorem edge_dartSlot_subst {x : Σ i, Fin (T i).numCrossings} {p : Fin 4}
    {y : Σ i, Fin (T i).numCrossings} {q : Fin 4}
    (h : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair (Sum.inr ⟨x, p⟩) =
      Sum.inr ⟨y, q⟩) :
    (D.composite T J ν hJ).linkCode.edge
        ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv x) p) =
      (D.composite T J ν hJ).dartSlot (finSigmaFinEquiv y) q := by
  refine OrientedTangleDiagram.edge_dartSlot _ ?_
  have he := congrArg (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
    (reindexEndSymm_reindexEnd (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) (k := 0)
      finSigmaFinEquiv (Sum.inr ⟨x, p⟩))
  exact congrArg (reindexEnd finSigmaFinEquiv) (he.trans h)

/-- Places on one arc give one point of the code or the two ends of an edge. -/
theorem sameThrough_placePoint_of_curve {u v : Place T}
    (h : (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r u v) (S' : Finset (Fin (D.composite T J ν hJ).numCrossings)) :
    SameThrough (D.composite T J ν hJ).linkCode.toUnorientedDiagram S'
      (D.placePoint T J ν hJ u) (D.placePoint T J ν hJ v) := by
  unfold placePoint
  rcases substEndOf_congr _ _ h with h | ⟨x, h, h'⟩
  · exact .inl (by rw [h])
  · rw [h, h']
    rcases x with q | ⟨x, p⟩
    · exact q.elim0
    rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨x, p⟩) with q | ⟨y, q⟩
    · exact q.elim0
    exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inl (D.edge_dartSlot_subst T J ν hJ hx))⟩

/-- A dart gives its slot or the slot at the other end of its edge. -/
theorem sameThrough_placePoint_dart (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4)
    (S' : Finset (Fin (D.composite T J ν hJ).numCrossings)) :
    SameThrough (D.composite T J ν hJ).linkCode.toUnorientedDiagram S'
      (D.placePoint T J ν hJ (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩))
      (Sum.inl ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p)) := by
  unfold placePoint
  rcases substEndOf_substIncl D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs)
      (Sum.inr ⟨⟨i, c⟩, p⟩) with h | h <;> erw [h]
  · exact .inl rfl
  · rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨y, q⟩
    · exact q.elim0
    refine SameThrough.symm ?_
    exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inl (D.edge_dartSlot_subst T J ν hJ hx))⟩

/-- A passage through a crossing of `S`. -/
theorem passThrough_dartSlot (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    (D.composite T J ν hJ).linkCode.passThrough (D.crossingsIn T J ν hJ S)
        ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p) =
      (D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) (if i ∈ S then p + 2 else p) := by
  have h1 : ((D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p).1 =
      finSigmaFinEquiv ⟨i, c⟩ := rfl
  have h : finSigmaFinEquiv ⟨i, c⟩ ∈ D.crossingsIn T J ν hJ S ↔ i ∈ S := by
    refine (@Finset.mem_filter _ _ _ _ _).trans ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
    · simpa using h.2
    · simpa using h
  unfold Canon.UnorientedDiagram.passThrough
  by_cases hi : i ∈ S
  · erw [h1, if_pos (h.2 hi), if_pos hi]
    exact OrientedTangleDiagram.dartSlot_opposite _ _ _
  · erw [h1, if_neg fun e => hi (h.1 e), if_neg hi]

/-- Strands through pieces and paths of the code through their crossings. -/
theorem placeRel_iff (u v : Place T) :
    D.PlaceRel T S u v ↔
      SameThrough (D.composite T J ν hJ).linkCode.toUnorientedDiagram (D.crossingsIn T J ν hJ S)
        (D.placePoint T J ν hJ u) (D.placePoint T J ν hJ v) := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact D.sameThrough_placePoint_of_curve T J ν hJ
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) _
      · rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
        iterate 3
          exact D.sameThrough_placePoint_of_curve T J ν hJ
            ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) _
        refine (D.sameThrough_placePoint_dart T J ν hJ i c p _).trans (.trans ?_
          (D.sameThrough_placePoint_dart T J ν hJ i c _ _).symm)
        exact .inr ⟨_, _, rfl, rfl, .rel _ _ (.inr (D.passThrough_dartSlot T J ν hJ S i c p))⟩
    | refl => exact .inl rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · have hend : ∀ (u : Place T) x, D.placePoint T J ν hJ u = Sum.inl x →
        D.PlaceRel T S u (D.slotPlace T J ν hJ x) := by
      intro u x h
      unfold placePoint at h
      rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u with
        (q | ⟨⟨i, c⟩, p⟩) | γ <;> rw [hs] at h
      · exact q.elim0
      · obtain rfl := Sum.inl_injective h
        erw [D.slotPlace_dartSlot T J ν hJ]
        exact D.placeRel_of_curve (curveSetoid_of_substEndOf_eq_inl _ _ hs)
      · exact absurd h Sum.inr_ne_inl
    have hslot : ∀ x y, (D.composite T J ν hJ).linkCode.throughSetoid
        (D.crossingsIn T J ν hJ S) x y →
        D.PlaceRel T S (D.slotPlace T J ν hJ x) (D.slotPlace T J ν hJ y) := by
      intro x y h
      induction h with
      | rel a b h =>
        obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq T J ν hJ a
        rcases h with rfl | rfl
        · rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
              (Sum.inr ⟨⟨i, c⟩, p⟩) with q | ⟨⟨j, e⟩, q⟩
          · exact q.elim0
          erw [D.edge_dartSlot_subst T J ν hJ hx, D.slotPlace_dartSlot, D.slotPlace_dartSlot]
          refine D.placeRel_of_curve ?_
          have h2 := substIncl_subst_pair D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs)
            (Sum.inr ⟨⟨i, c⟩, p⟩)
          rw [hx] at h2
          refine ((curveSetoid _ _).symm ?_)
          erw [show (Sum.inr ⟨j, Sum.inr ⟨e, q⟩⟩ : Place T) = _ from h2]
          exact (curveSetoid _ _).trans (curveSetoid_iterate_throughStep (substArc_involutive _ _)
            substSeam_involutive _ _) (curveSetoid_arc (substArc_involutive _ _)
              substSeam_involutive _)
        · erw [D.passThrough_dartSlot, D.slotPlace_dartSlot, D.slotPlace_dartSlot]
          by_cases hi : i ∈ S
          · exact .rel _ _ (.inr (by simp [passSeam, hi]))
          · rw [if_neg hi]
            exact .refl _
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    rintro (h | ⟨x, y, hx, hy, h⟩)
    · cases hp : D.placePoint T J ν hJ u with
      | inl x => exact .trans _ _ _ (hend u x hp) (.symm _ _ (hend v x (h.symm.trans hp)))
      | inr n =>
        refine D.placeRel_of_curve ?_
        have hγ : ∀ w, D.placePoint T J ν hJ w = Sum.inr n →
            ∃ γ, Quotient.mk _ w = γ.1 ∧ n = D.seamNumber T J ν hJ γ := by
          intro w hw
          unfold placePoint at hw
          rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) w with
            (q | y) | γ <;> rw [hs] at hw
          · exact q.elim0
          · exact absurd hw Sum.inl_ne_inr
          · exact ⟨γ, (substEndOf_eq_inr_iff _ _).1 hs, (Sum.inr_injective hw).symm⟩
        obtain ⟨γ, hu, hn⟩ := hγ u hp
        obtain ⟨γ', hv, hn'⟩ := hγ v (h.symm.trans hp)
        have : ν.symm γ = ν.symm γ' := Fin.natAdd_injective _ _ (hn.symm.trans hn')
        obtain rfl := ν.symm.injective this
        exact Quotient.exact (hu.trans hv.symm)
    · exact .trans _ _ _ (hend u x hx) (.trans _ _ _ (hslot x y h) (.symm _ _ (hend v y hy)))

/-- The strands through all crossings, as an equivalence of places. -/
def strandSetoid : Setoid (Place T) := Relation.EqvGen.setoid fun u v =>
  v = substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u ∨
    v = passSeam T Finset.univ u

theorem crossingsIn_univ : D.crossingsIn T J ν hJ Finset.univ = Finset.univ := by
  simp [crossingsIn]

theorem passThrough_univ (E : Canon.UnorientedDiagram) :
    E.passThrough Finset.univ = E.opposite := by
  funext x
  simp [Canon.UnorientedDiagram.passThrough]

theorem placePoint_of_seamLoop (γ : D.SeamLoop T) :
    ∃ u, D.placePoint T J ν hJ u = Sum.inr (D.seamNumber T J ν hJ γ) := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep γ.1
  refine ⟨u, ?_⟩
  unfold placePoint
  rw [(substEndOf_eq_inr_iff _ _).2 hu]
  rfl

theorem placePoint_ne_inr_of_loop {u : Place T} {n : Fin (D.composite T J ν hJ).arcs.loops}
    {a : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (T i).arcs.loops}
    (hn : D.loopKind T ν n = Sum.inl a) : D.placePoint T J ν hJ u ≠ Sum.inr n := by
  intro h
  unfold placePoint at h
  rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u with
    (q | y) | γ <;> rw [hs] at h
  · exact q.elim0
  · exact absurd h Sum.inl_ne_inr
  · have := congrArg (D.loopKind T ν) (Sum.inr_injective h)
    rw [D.loopKind_seamNumber T J ν hJ γ, hn] at this
    exact absurd this Sum.inr_ne_inl

/-- The components of the code are the strands and the closed arcs of the arc diagram and of the
pieces. -/
theorem numComponents_composite :
    (D.composite T J ν hJ).linkCode.numComponents =
      Nat.card (Quotient (D.strandSetoid T)) + D.toPlanarArcCode.toArcDiagram.loops +
        ∑ i, (T i).arcs.loops := by
  classical
  set E := (D.composite T J ν hJ).linkCode.toUnorientedDiagram
  have hE : E.throughSetoid Finset.univ = Canon.generatedSetoid E.edge E.opposite := by
    unfold Canon.UnorientedDiagram.throughSetoid
    rw [passThrough_univ]
  let cls : MarkedPoint E → Quotient (Canon.generatedSetoid E.edge E.opposite) ⊕ Fin
      E.numFreeCircles :=
    Sum.map (Quotient.mk _) id
  have hcls : ∀ {p q : MarkedPoint E}, SameThrough E Finset.univ p q ↔ cls p = cls q := by
    intro p q
    constructor
    · rintro (rfl | ⟨x, y, rfl, rfl, h⟩)
      · rfl
      · exact congrArg Sum.inl (Quotient.sound (hE ▸ h))
    · intro h
      rcases p with x | n <;> rcases q with y | n'
      · exact .inr ⟨x, y, rfl, rfl, hE ▸ Quotient.exact (Sum.inl_injective h)⟩
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact .inl (congrArg Sum.inr (Sum.inr_injective h))
  have hiff : ∀ u v, (D.strandSetoid T).r u v ↔
      cls (D.placePoint T J ν hJ u) = cls (D.placePoint T J ν hJ v) := by
    intro u v
    refine Iff.trans ?_ hcls
    have := D.placeRel_iff T J ν hJ Finset.univ u v
    rw [crossingsIn_univ] at this
    exact this
  let g : Quotient (D.strandSetoid T) ⊕
      (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (T i).arcs.loops) →
        Quotient (Canon.generatedSetoid E.edge E.opposite) ⊕ Fin E.numFreeCircles :=
    Sum.elim (Quotient.lift (fun u => cls (D.placePoint T J ν hJ u)) fun u v h => (hiff u v).1 h)
      fun a => Sum.inr ((D.loopKind T ν).symm (Sum.inl a))
  have hg : Function.Bijective g := by
    constructor
    · rintro (u | a) (v | b) h
      · induction u using Quotient.ind with
        | _ u => induction v using Quotient.ind with
          | _ v => exact congrArg Sum.inl (Quotient.sound ((hiff u v).2 h))
      · induction u using Quotient.ind with
        | _ u =>
          exfalso
          cases hp : D.placePoint T J ν hJ u with
          | inl x =>
            have h' : cls (D.placePoint T J ν hJ u) = Sum.inr _ := h
            rw [hp] at h'
            exact Sum.inl_ne_inr h'
          | inr n =>
            have h' : cls (D.placePoint T J ν hJ u) = Sum.inr _ := h
            rw [hp] at h'
            refine D.placePoint_ne_inr_of_loop T J ν hJ (a := b) ?_ hp
            exact (Equiv.eq_symm_apply _).1 (Sum.inr_injective h')
      · induction v using Quotient.ind with
        | _ v =>
          exfalso
          cases hp : D.placePoint T J ν hJ v with
          | inl x =>
            have h' : Sum.inr _ = cls (D.placePoint T J ν hJ v) := h
            rw [hp] at h'
            exact Sum.inr_ne_inl h'
          | inr n =>
            have h' : Sum.inr _ = cls (D.placePoint T J ν hJ v) := h
            rw [hp] at h'
            refine D.placePoint_ne_inr_of_loop T J ν hJ (a := a) ?_ hp
            exact (Equiv.eq_symm_apply _).1 (Sum.inr_injective h').symm
      · exact congrArg Sum.inr
          (Sum.inl_injective ((D.loopKind T ν).symm.injective (Sum.inr_injective h)))
    · rintro (x | n)
      · induction x using Quotient.ind with
        | _ x =>
          obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq T J ν hJ x
          exact ⟨Sum.inl (Quotient.mk _ (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)),
            hcls.1 (D.sameThrough_placePoint_dart T J ν hJ i c p _)⟩
      · rcases hn : D.loopKind T ν n with a | γ
        · exact ⟨Sum.inr a, congrArg Sum.inr ((Equiv.symm_apply_eq _).2 hn.symm)⟩
        · obtain ⟨u, hu⟩ := D.placePoint_of_seamLoop T J ν hJ γ
          refine ⟨Sum.inl (Quotient.mk _ u), ?_⟩
          show cls (D.placePoint T J ν hJ u) = _
          rw [hu]
          exact congrArg Sum.inr ((D.loopKind T ν).injective
            ((D.loopKind_seamNumber T J ν hJ γ).trans hn.symm))
  have h := Nat.card_congr (Equiv.ofBijective g hg)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Σ i, Fin (T i).arcs.loops), Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  show E.numComponents = _
  rw [Canon.UnorientedDiagram.numComponents_eq_card_quotient, ← h]
  omega

end OrientedPlanarArcCode

end BarNatan
