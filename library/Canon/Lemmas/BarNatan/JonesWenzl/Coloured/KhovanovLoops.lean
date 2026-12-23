/-
The circles of the states of a link code as the loops of the smoothings of its arcs.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The loops of the smoothings of a link code

The smoothings of the crossings of a code `Q`, placed into the holes of `ArcDiagram.ofPD Q`, form
the circles of the state of `Q`.

## Main results

* `BarNatan.ArcDiagram.curveSetoid_ofPD_iff`: two marked points lie on one curve exactly when
  their darts lie on one circle.
* `BarNatan.ArcDiagram.circleLoopEquiv`: the circles of a state are the loops of the smoothing.
-/

namespace BarNatan

open Diagram

namespace ArcDiagram

variable (Q : PD)

/-- The smoothings of the crossings of a code in a state. -/
abbrev stateSmoothings (s : Q.State) : Fin Q.numCrossings → Smoothing 4 :=
  fun c => crossingSmoothing (Q.oddOver c) (s c)

/-- The dart at a marked point of the arcs or of a smoothed crossing. -/
def seamDart : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
    (fun _ i => i.elim0) → Q.Dart
  | Sum.inl (Sum.inl q) => q.elim0
  | Sum.inl (Sum.inr y) => (y.1, y.2)
  | Sum.inr ⟨c, Sum.inl p⟩ => (c, p)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- The marked point of the arcs at a dart. -/
def dartEnd (d : Q.Dart) : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
    (fun _ i => i.elim0) :=
  Sum.inl (Sum.inr ⟨d.1, d.2⟩)

/-- The two sides of a seam carry one dart. -/
theorem seamDart_substSeam (z : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
    (fun _ i => i.elim0)) : seamDart Q (substSeam z) = seamDart Q z := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact q.elim0
  · rfl
  · rfl
  · exact y.1.elim0

/-- A smoothed crossing pairs its points as the state smooths the darts. -/
theorem stateSmoothings_pair (s : Q.State) (c : Q.Crossing) (p : Fin 4) :
    ((c, (stateSmoothings Q s c).pair p) : Q.Dart) = Q.smooth s (c, p) := by
  have key : ∀ (ov b : Bool) (q : ZMod 4), ((crossingSmoothing ov b).pair q : ZMod 4) =
      if (decide (q = 1 ∨ q = 3) == ov) = b then q + 1 else q - 1 := fun _ _ _ => rfl
  refine (congrArg (fun q : ZMod 4 => ((c, q) : Q.Dart)) (key (Q.oddOver c) (s c) p)).trans ?_
  unfold PD.smooth
  refine (apply_ite (fun q : ZMod 4 => ((c, q) : Q.Dart)) _ _ _).trans ?_
  exact if_congr (by rw [Q.isOver_eq c p]) rfl rfl

/-- Curves through darts are circles of the state. -/
theorem curveSetoid_ofPD_iff (s : Q.State)
    (z z' : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    (curveSetoid (substArc_involutive (ofPD Q) fun c => (stateSmoothings Q s c).toArcDiagram)
      substSeam_involutive).r z z' ↔
    StateCircles.circleSetoid Q.edge (Q.smooth s) (seamDart Q z) (seamDart Q z') := by
  have hstd : ∀ w : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0),
      (curveSetoid (substArc_involutive (ofPD Q) fun c => (stateSmoothings Q s c).toArcDiagram)
        substSeam_involutive).r w (dartEnd Q (seamDart Q w)) := by
    rintro ((q | ⟨c, p⟩) | ⟨c, (p | y)⟩)
    · exact q.elim0
    · exact (curveSetoid _ _).refl _
    · exact curveSetoid_seam (substArc_involutive _ _) substSeam_involutive (dartEnd Q (c, p))
    · exact y.1.elim0
  constructor
  · intro h
    rw [curveSetoid_iff_eqvGen] at h
    induction h with
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rcases x with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
        · exact q.elim0
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr (stateSmoothings_pair Q s c p))
        · exact y.1.elim0
      · rw [seamDart_substSeam]
  · intro h
    have key : ∀ d d', StateCircles.circleSetoid Q.edge (Q.smooth s) d d' →
        (curveSetoid (substArc_involutive (ofPD Q) fun c => (stateSmoothings Q s c).toArcDiagram)
          substSeam_involutive).r (dartEnd Q d) (dartEnd Q d') := by
      intro d d' hd
      induction hd with
      | refl => exact (curveSetoid _ _).refl _
      | symm _ _ _ ih => exact (curveSetoid _ _).symm ih
      | trans _ _ _ _ _ ih ih' => exact (curveSetoid _ _).trans ih ih'
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · rw [curveSetoid_iff_eqvGen]
          exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · obtain ⟨c, p⟩ := x
          rw [← stateSmoothings_pair Q s c p, curveSetoid_iff_eqvGen]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
              (Relation.EqvGen.rel _ _ (Or.inr rfl)))
    exact (curveSetoid _ _).trans (hstd z)
      ((curveSetoid _ _).trans (key _ _ h) ((curveSetoid _ _).symm (hstd z')))

/-- The closed curve of the smoothing through a dart. -/
def dartCurve (s : Q.State) (d : Q.Dart) :
    (ofPD Q).SubstLoop fun c => (stateSmoothings Q s c).toArcDiagram :=
  ⟨Quotient.mk _ (dartEnd Q d), by
    rintro ((q | ⟨c, p⟩) | ⟨c, (p | y)⟩) _ h
    · exact q.elim0
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact y.1.elim0⟩

/-- A curve is the curve through the dart of each of its points. -/
theorem dartCurve_seamDart (s : Q.State)
    (γ : (ofPD Q).SubstLoop fun c => (stateSmoothings Q s c).toArcDiagram)
    (z : SubstEnd (Fin Q.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0) (fun _ i => i.elim0))
    (hz : Quotient.mk _ z = γ.1) : dartCurve Q s (seamDart Q z) = γ := by
  refine Subtype.ext (Eq.trans ?_ hz)
  exact Quotient.sound ((curveSetoid_ofPD_iff Q s _ _).2 (Setoid.refl' _ _))

/-- The loop of the smoothing that a circle of the state becomes. -/
def circleLoop (s : Q.State) : Q.Circle s → (ofPD Q).SmoothingLoop (stateSmoothings Q s) :=
  Sum.elim (fun d => Sum.inr (Sum.inr (dartCurve Q s d.1))) Sum.inl

/-- The loop of the circle through a dart. -/
theorem circleLoop_dartCircle (s : Q.State) (d : Q.Dart) :
    circleLoop Q s (Q.dartCircle s d) = Sum.inr (Sum.inr (dartCurve Q s d)) :=
  congrArg (fun γ => Sum.inr (Sum.inr γ)) (Subtype.ext (Quotient.sound
    ((curveSetoid_ofPD_iff Q s _ _).2 (Setoid.symm' _ (Q.circleSetoid_circleRoot s d)))))

/-- The circles of a state are the loops of the smoothing. -/
theorem circleLoop_bijective (s : Q.State) : Function.Bijective (circleLoop Q s) := by
  refine ⟨fun C C' h => ?_, ?_⟩
  · rcases Q.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases Q.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · rw [circleLoop_dartCircle, circleLoop_dartCircle] at h
      exact (Q.dartCircle_eq_iff_circleSetoid s d d').2 ((curveSetoid_ofPD_iff Q s _ _).1
        (Quotient.exact (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)))))
    · rw [circleLoop_dartCircle] at h
      exact absurd h Sum.inr_ne_inl
    · rw [circleLoop_dartCircle] at h
      exact absurd h Sum.inl_ne_inr
    · exact congrArg (Q.loopCircle s) (Sum.inl.inj h)
  · rintro (l | ⟨c, x⟩ | γ)
    · exact ⟨Q.loopCircle s l, rfl⟩
    · exact Fin.elim0 x
    · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
      exact ⟨Q.dartCircle s (seamDart Q z),
        (circleLoop_dartCircle Q s _).trans
          (congrArg (fun γ => Sum.inr (Sum.inr γ)) (dartCurve_seamDart Q s γ z hz))⟩

/-- The circles of a state as the loops of the smoothing of the arcs of the code. -/
noncomputable def circleLoopEquiv (s : Q.State) :
    Q.Circle s ≃ ((ofPD Q).smoothing (stateSmoothings Q s)).Loop :=
  Equiv.ofBijective (circleLoop Q s) (circleLoop_bijective Q s)

end ArcDiagram

end BarNatan
