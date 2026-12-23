/-
The circles of the states of a link diagram, in the two parts of the library.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.PlanarComposition
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSurface

/-!
# The circles of the states of a link diagram

An oriented tangle diagram without ends gives the code `Canon.LinkDiagram` of its link diagram.
The closed curves of its smoothing in a state are the circles of that state of the code.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.linkCode`: the code of the link diagram.
* `BarNatan.OrientedTangleDiagram.loopCircleEquiv`: the curves of a smoothing are the circles of
  the state.
-/

namespace BarNatan.OrientedTangleDiagram

open Canon.UnorientedVirtualTangleDiagram (stateSmoothing)

variable (T : OrientedTangleDiagram [])

/-- The code, with slots counted from the incoming under strand, of the link diagram of a tangle
diagram without ends. -/
abbrev linkCode : Canon.LinkDiagram :=
  (toPD T).toLinkDiagram (toOrientation T)

/-- That code, as a tangle code without ends. -/
abbrev linkTangle : Canon.VirtualTangleDiagram 0 :=
  Canon.VirtualTangleDiagram.ofLinkDiagram T.linkCode

/-- The crossings with the `1`-smoothing in a state. -/
def stateSet (s : T.State) : Finset (Fin T.numCrossings) :=
  Finset.univ.filter fun c => s c = true

@[simp] theorem mem_stateSet {s : T.State} {c : Fin T.numCrossings} :
    c ∈ T.stateSet s ↔ s c = true := by
  simp [stateSet]

theorem decide_mem_stateSet (s : T.State) :
    (fun c => decide (c ∈ T.stateSet s)) = s := by
  funext c
  cases h : s c <;> simp [h]

/-- The place of the code at a dart. -/
def dartPlace (c : Fin T.numCrossings) (p : Fin 4) :
    (Fin T.numCrossings × Fin 4) ⊕ Fin 0 :=
  Sum.inl (((toPD T).slotDart (toOrientation T)).symm (c, p))

theorem exists_dartPlace_eq (x : (Fin T.numCrossings × Fin 4) ⊕ Fin 0) :
    ∃ c p, T.dartPlace c p = x := by
  rcases x with x | i
  · exact ⟨((toPD T).slotDart (toOrientation T) x).1, ((toPD T).slotDart (toOrientation T) x).2,
      congrArg Sum.inl (Equiv.symm_apply_apply _ x)⟩
  · exact i.elim0

/-- The place of a marked point of the pieces. -/
def seamPlace :
    ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
        (fun _ i => i.elim0) →
      (Fin T.numCrossings × Fin 4) ⊕ Fin 0
  | Sum.inl (Sum.inl q) => q.elim0
  | Sum.inl (Sum.inr ⟨c, p⟩) => T.dartPlace c p
  | Sum.inr ⟨c, Sum.inl p⟩ => T.dartPlace c p
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

theorem seamPlace_pair (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) 0) :
    T.seamPlace (Sum.inl (T.arcs.pair x)) = T.linkTangle.edge (T.seamPlace (Sum.inl x)) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  show _ = Sum.inl (T.linkCode.edge (((toPD T).slotDart (toOrientation T)).symm (c, p)))
  have h : T.linkCode.edge (((toPD T).slotDart (toOrientation T)).symm (c, p)) =
      ((toPD T).slotDart (toOrientation T)).symm ((toPD T).edge (c, p)) := by
    apply ((toPD T).slotDart (toOrientation T)).injective
    erw [Diagram.PD.slotDart_toLinkDiagram_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h]
  rcases hy : T.arcs.pair (Sum.inr ⟨c, p⟩) with q | ⟨c', p'⟩
  · exact q.elim0
  refine congrArg (fun d => Sum.inl (((toPD T).slotDart (toOrientation T)).symm d)) ?_
  show ((c', p') : Fin T.numCrossings × ZMod 4) = dartOf (T.arcs.pair (Sum.inr ⟨c, p⟩))
  rw [hy]
  rfl

theorem smoothPartner_dartPlace (s : T.State) (c : Fin T.numCrossings) (p : Fin 4) :
    T.linkTangle.smoothPartner (T.stateSet s) (T.dartPlace c p) =
      T.dartPlace c ((crossingSmoothing (T.oddOver c) (s c)).pair p) := by
  show Sum.inl (T.linkCode.smoothPartner (T.stateSet s)
    (((toPD T).slotDart (toOrientation T)).symm (c, p))) = _
  refine congrArg Sum.inl ?_
  apply ((toPD T).slotDart (toOrientation T)).injective
  erw [Diagram.PD.slotDart_smoothPartner, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Eq.trans (congrArg (fun f => (toPD T).smooth f (c, (p : ZMod 4)))
    (T.decide_mem_stateSet s)) ?_
  show (if (toPD T).isOver (c, (p : ZMod 4)) = s c then (c, (p : ZMod 4) + 1)
    else (c, (p : ZMod 4) - 1)) = _
  exact (apply_ite (Prod.mk c) _ _ _).symm

theorem seamPlace_substSeam
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    T.seamPlace (ArcDiagram.substSeam z) = T.seamPlace z := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact q.elim0
  · rfl
  · rfl
  · exact y.1.elim0

theorem seamPlace_substArc (s : T.State)
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    T.linkTangle.stateSetoid (T.stateSet s) (T.seamPlace z)
      (T.seamPlace (ArcDiagram.substArc T.arcs
        (fun c => (crossingSmoothing (T.oddOver c) (s c)).toArcDiagram) z)) := by
  rcases z with x | ⟨c, (p | y)⟩
  · exact .rel _ _ (.inl (T.seamPlace_pair x).symm)
  · exact .rel _ _ (.inr (T.smoothPartner_dartPlace s c p))
  · exact y.1.elim0

/-- The curves of the smoothing in a state. -/
abbrev seamSetoid (s : T.State) :=
  curveSetoid (ArcDiagram.substArc_involutive T.arcs
      fun c => (crossingSmoothing (T.oddOver c) (s c)).toArcDiagram)
    (ArcDiagram.substSeam_involutive (ι := Fin T.numCrossings) (ks := fun _ => 4) (k := 0)
      (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0))

theorem stateSetoid_of_curve {s : T.State}
    {z w : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)}
    (h : (T.seamSetoid s).r z w) :
    T.linkTangle.stateSetoid (T.stateSet s) (T.seamPlace z) (T.seamPlace w) := by
  rw [seamSetoid, curveSetoid_iff_eqvGen] at h
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact T.seamPlace_substArc s u
    · exact (T.seamPlace_substSeam u).symm ▸ Setoid.refl' _ _
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The marked point of the diagram at a place. -/
def placeSeam (x : (Fin T.numCrossings × Fin 4) ⊕ Fin 0) :
    ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0) :=
  Sum.elim (fun x => Sum.inl (Sum.inr ⟨((toPD T).slotDart (toOrientation T) x).1,
    ((toPD T).slotDart (toOrientation T) x).2⟩)) (fun i => i.elim0) x

theorem placeSeam_dartPlace (c : Fin T.numCrossings) (p : Fin 4) :
    T.placeSeam (T.dartPlace c p) = Sum.inl (Sum.inr ⟨c, p⟩) := by
  exact congrArg (fun d : Fin T.numCrossings × ZMod 4 =>
      (Sum.inl (Sum.inr ⟨d.1, d.2⟩) : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0
        (fun _ => Fin 0) (fun _ i => i.elim0)))
    (((toPD T).slotDart (toOrientation T)).apply_symm_apply (c, p))

theorem seamPlace_placeSeam (x : (Fin T.numCrossings × Fin 4) ⊕ Fin 0) :
    T.seamPlace (T.placeSeam x) = x := by
  obtain ⟨c, p, rfl⟩ := T.exists_dartPlace_eq x
  rw [placeSeam_dartPlace]
  rfl

theorem seamSetoid_placeSeam (s : T.State)
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    (T.seamSetoid s).r z (T.placeSeam (T.seamPlace z)) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact q.elim0
  · rw [show T.seamPlace (Sum.inl (Sum.inr ⟨c, p⟩)) = T.dartPlace c p from rfl,
      placeSeam_dartPlace]
  · rw [show T.seamPlace (Sum.inr ⟨c, Sum.inl p⟩) = T.dartPlace c p from rfl,
      placeSeam_dartPlace]
    exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))
  · exact y.1.elim0

theorem curve_of_stateSetoid {s : T.State} {x y : (Fin T.numCrossings × Fin 4) ⊕ Fin 0}
    (h : T.linkTangle.stateSetoid (T.stateSet s) x y) :
    (T.seamSetoid s).r (T.placeSeam x) (T.placeSeam y) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨c, p, rfl⟩ := T.exists_dartPlace_eq x
    rcases hxy with rfl | rfl
    · have hp := T.seamPlace_pair (Sum.inr ⟨c, p⟩)
      refine Eq.mpr (congrArg (fun w => (T.seamSetoid s).r _ (T.placeSeam w)) hp.symm) ?_
      refine (T.seamSetoid s).trans ?_ (T.seamSetoid_placeSeam s _)
      rw [placeSeam_dartPlace]
      exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))
    · erw [T.smoothPartner_dartPlace]
      rw [placeSeam_dartPlace, placeSeam_dartPlace]
      exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.trans _ _ _ (.rel _ _ (.inr rfl))
        (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))))
  | refl => exact (T.seamSetoid s).refl _
  | symm _ _ _ ih => exact (T.seamSetoid s).symm ih
  | trans _ _ _ _ _ ih ih' => exact (T.seamSetoid s).trans ih ih'

variable (hD : T.linkTangle.IsPlanar)

/-- The curve of the smoothing through a marked point. -/
def seamLoop (s : T.State)
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) : (T.smoothing s).Loop :=
  Sum.inr (Sum.inr ⟨Quotient.mk _ z, fun y _ hy => by
    obtain ⟨q, -⟩ := ArcDiagram.exists_eq_inl_inl_of_substSeam_eq hy
    exact q.elim0⟩)

/-- The circle of the state through a place. -/
def placeCircle (s : T.State) (x : (Fin T.numCrossings × Fin 4) ⊕ Fin 0) :
    (stateSmoothing hD (T.stateSet s)).Circle :=
  Sum.inl ⟨Canon.closureUnder T.linkTangle.edge (T.linkTangle.smoothPartner (T.stateSet s)) x,
    Canon.UnorientedVirtualTangleDiagram.mem_circleSet_iff.2 ⟨x, rfl, fun i => i.elim0⟩⟩

theorem placeCircle_eq_iff (s : T.State) {x y : (Fin T.numCrossings × Fin 4) ⊕ Fin 0} :
    T.placeCircle hD s x = T.placeCircle hD s y ↔
      T.linkTangle.stateSetoid (T.stateSet s) x y := by
  constructor
  · intro h
    have h' := congrArg Subtype.val (Sum.inl_injective h)
    exact (Canon.UnorientedVirtualTangleDiagram.mem_stateClass_iff _ _).1
      ((congrArg (y ∈ ·) h').mpr
        ((Canon.UnorientedVirtualTangleDiagram.mem_stateClass_iff _ _).2 (Setoid.refl' _ y)))
  · exact fun h => congrArg Sum.inl
      (Subtype.ext (Canon.UnorientedVirtualTangleDiagram.closure_eq_of_stateSetoid h))

/-- The circle of the state of a curve of the smoothing. -/
def loopCircle (s : T.State) : (T.smoothing s).Loop → (stateSmoothing hD (T.stateSet s)).Circle
  | Sum.inl l => Sum.inr l
  | Sum.inr (Sum.inl ⟨_, l⟩) => Fin.elim0 l
  | Sum.inr (Sum.inr γ) => Quotient.liftOn γ.1 (fun z => T.placeCircle hD s (T.seamPlace z))
      fun _ _ h => (T.placeCircle_eq_iff hD s).2 (T.stateSetoid_of_curve h)

theorem loopCircle_seamLoop (s : T.State)
    (z : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    T.loopCircle hD s (T.seamLoop s z) = T.placeCircle hD s (T.seamPlace z) :=
  rfl

theorem exists_seamLoop_eq (s : T.State) (l : (T.smoothing s).Loop) :
    (∃ j, l = Sum.inl j) ∨ ∃ z, l = T.seamLoop s z := by
  rcases l with j | ⟨_, l⟩ | ⟨γ, hγ⟩
  · exact .inl ⟨j, rfl⟩
  · exact Fin.elim0 l
  · induction γ using Quotient.ind with
    | _ z => exact .inr ⟨z, rfl⟩

theorem loopCircle_bijective (s : T.State) : Function.Bijective (T.loopCircle hD s) := by
  constructor
  · intro l l' h
    rcases T.exists_seamLoop_eq s l with ⟨j, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases T.exists_seamLoop_eq s l' with ⟨j', rfl⟩ | ⟨z', rfl⟩
    · exact congrArg Sum.inl (Sum.inr_injective h)
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · rw [loopCircle_seamLoop, loopCircle_seamLoop, placeCircle_eq_iff] at h
      refine congrArg (fun q => Sum.inr (Sum.inr q)) (Subtype.ext (Quotient.sound ?_))
      exact (T.seamSetoid s).trans (T.seamSetoid_placeSeam s z)
        ((T.seamSetoid s).trans (T.curve_of_stateSetoid h)
          ((T.seamSetoid s).symm (T.seamSetoid_placeSeam s z')))
  · rintro (⟨K, hK⟩ | j)
    · obtain ⟨x, rfl, -⟩ := Canon.UnorientedVirtualTangleDiagram.mem_circleSet_iff.1 hK
      exact ⟨T.seamLoop s (T.placeSeam x),
        (T.loopCircle_seamLoop hD s _).trans (congrArg (T.placeCircle hD s)
            (T.seamPlace_placeSeam x))⟩
    · exact ⟨Sum.inl j, rfl⟩

/-- The curves of the smoothing in a state are the circles of that state of the code. -/
noncomputable def loopCircleEquiv (s : T.State) :
    (T.smoothing s).Loop ≃ (stateSmoothing hD (T.stateSet s)).Circle :=
  Equiv.ofBijective _ (T.loopCircle_bijective hD s)

end BarNatan.OrientedTangleDiagram
