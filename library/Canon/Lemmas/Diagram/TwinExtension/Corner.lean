/-
A crossing pinched into a corner of another crossing as its twin.
-/
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.FaceExtension.Dependent
import Canon.Lemmas.Diagram.PartialStates
import Canon.Lemmas.Diagram.Resolve

/-!
# A twin in a corner

Pinch the arcs on the two sides of a corner of a crossing that the smoothing of a state separates.
With the smoothing that pulls them apart nothing changes; with the other one the two crossings
have the circles of the changed crossing, so the new crossing is a twin of the old one.

## Main definitions

* `Diagram.PD.SameCircles`: states of two diagrams whose circles correspond along a map of points.
* `Diagram.PD.cornerPoint`: the points of a diagram in the diagram with a corner pinched.

## Main results

* `Diagram.PD.sameCircles_corner`: the twin with the smoothing that pulls the arcs apart.
* `Diagram.PD.sameCircles_corner_toggle`: the twin acts as a change of the crossing.
* `Diagram.PD.isSelfMeet_corner_last`, `Diagram.PD.isSelfMeet_corner_crossing`: with the corner
  joined the changed twin closes a circle of its own.
* `Diagram.PD.sameCircles_crossingChange`: a changed crossing exchanges the two smoothings.
-/

namespace Diagram

namespace PD

variable {D E F : PD}

/-! ### Corresponding circles -/

/-- The circles of the state `s` correspond to those of the state `t` along a map of points. -/
def SameCircles (s : D.State) (t : E.State) (pt : D.Point → E.Point) : Prop :=
  (∀ a b, E.circleAt t (pt a) = E.circleAt t (pt b) ↔ D.circleAt s a = D.circleAt s b) ∧
    ∀ C, ∃ a, E.circleAt t (pt a) = C

/-- Correspondences compose. -/
theorem SameCircles.trans {s : D.State} {t : E.State} {u : F.State} {pt : D.Point → E.Point}
    {pt' : E.Point → F.Point} (h : SameCircles s t pt) (h' : SameCircles t u pt') :
    SameCircles s u (pt' ∘ pt) := by
  refine ⟨fun a b => (h'.1 _ _).trans (h.1 a b), fun C => ?_⟩
  obtain ⟨b, rfl⟩ := h'.2 C
  obtain ⟨a, ha⟩ := h.2 (E.circleAt t b)
  exact ⟨a, (h'.1 _ _).2 ha⟩

/-- A map of points may be changed along the circles. -/
theorem SameCircles.congr {s : D.State} {t : E.State} {pt pt' : D.Point → E.Point}
    (h : SameCircles s t pt) (he : ∀ a, E.circleAt t (pt' a) = E.circleAt t (pt a)) :
    SameCircles s t pt' :=
  ⟨fun a b => by rw [he, he]; exact h.1 a b, fun C => (h.2 C).imp fun a ha => (he a).trans ha⟩

/-- Corresponding states have equally many circles. -/
theorem SameCircles.card_eq {s : D.State} {t : E.State} {pt : D.Point → E.Point}
    (h : SameCircles s t pt) : Fintype.card (E.Circle t) = Fintype.card (D.Circle s) := by
  refine (Fintype.card_of_bijective
    (f := fun C => E.circleAt t (pt (Function.surjInv (D.circleAt_surjective s) C)))
    ⟨fun C C' e => ?_, fun C => ?_⟩).symm
  · have := (h.1 _ _).1 e
    rwa [Function.surjInv_eq (D.circleAt_surjective s),
      Function.surjInv_eq (D.circleAt_surjective s)] at this
  · obtain ⟨a, rfl⟩ := h.2 C
    exact ⟨D.circleAt s a, (h.1 _ _).2 (Function.surjInv_eq (D.circleAt_surjective s) _)⟩

/-- Changes that correspond have the same behaviour. -/
theorem SameCircles.isSelfMeet_iff {s : D.State} {t : E.State} {pt pt' : D.Point → E.Point}
    {c : D.Crossing} {k : E.Crossing} (h : SameCircles s t pt)
    (h' : SameCircles (toggle s c) (toggle t k) pt') : E.IsSelfMeet t k ↔ D.IsSelfMeet s c := by
  have e := h.card_eq
  have e' := h'.card_eq
  rcases card_circle_toggle s c with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases card_circle_toggle t k with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    first
      | omega
      | exact iff_of_true b a
      | exact iff_of_false b a

/-- The circles of a face correspond. -/
theorem FaceMap.sameCircles (f : FaceMap D E) (s : D.State) : SameCircles s (f.ext s) f.pt :=
  ⟨f.sep s, f.surj s⟩

/-! ### A changed crossing -/

/-- The smoothings of a changed crossing exchanged. -/
theorem smooth_crossingChange_toggle (D : PD) (c : D.Crossing) (t : D.State) :
    (D.crossingChange c).smooth t = D.smooth (toggle t c) :=
  funext fun d => D.smooth_crossingChange c t d

/-- Changing a crossing exchanges its smoothings. -/
theorem sameCircles_crossingChange (D : PD) (c : D.Crossing) (t : D.State) :
    SameCircles (D := D) (E := D.crossingChange c) (toggle t c) t id := by
  have key : ∀ d d' : D.Dart, (D.crossingChange c).dartCircle t d =
      (D.crossingChange c).dartCircle t d' ↔
        D.dartCircle (toggle t c) d = D.dartCircle (toggle t c) d' := fun d d' => by
    refine ((D.crossingChange c).dartCircle_eq_iff_circleSetoid t d d').trans
      (Iff.trans (iff_of_eq ?_) (D.dartCircle_eq_iff_circleSetoid (toggle t c) d d').symm)
    exact congrArg (fun σ => StateCircles.circleSetoid D.edge σ d d')
      (smooth_crossingChange_toggle D c t)
  refine ⟨?_, fun C => (D.crossingChange c).circleAt_surjective t C⟩
  rintro (d | l) (d' | l')
  · exact key d d'
  · exact ⟨fun h => absurd h ((D.crossingChange c).dartCircle_ne_loopCircle t d l'),
      fun h => absurd h (D.dartCircle_ne_loopCircle _ d l')⟩
  · exact ⟨fun h => absurd h.symm ((D.crossingChange c).dartCircle_ne_loopCircle t d' l),
      fun h => absurd h.symm (D.dartCircle_ne_loopCircle _ d' l)⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg (D.loopCircle _) ((D.crossingChange c).loopCircle_injective t h)
    · exact congrArg ((D.crossingChange c).loopCircle t) (D.loopCircle_injective _ h)

/-- The behaviour of a crossing of a changed diagram. -/
theorem isSelfMeet_crossingChange_iff (D : PD) (c : D.Crossing) (t : D.State) (k : D.Crossing) :
    (D.crossingChange c).IsSelfMeet t k ↔ D.IsSelfMeet (toggle t c) k :=
  (sameCircles_crossingChange D c t).1 (Sum.inl (k, 0)) (Sum.inl (k, 2))

/-- Dependence survives a change of a crossing. -/
theorem Dependent.crossingChange {a b : D.Crossing} (h : D.Dependent a b) (c : D.Crossing) :
    (D.crossingChange c).Dependent a b := by
  obtain ⟨hne, u, hu⟩ := h
  refine ⟨hne, toggle u c, ?_⟩
  intro h
  have h' := ((isSelfMeet_crossingChange_iff D c (toggle (toggle u c) b) a).symm.trans h).trans
    (isSelfMeet_crossingChange_iff D c (toggle u c) a)
  rw [toggle_comm (D := D) (toggle u c) b c, toggle_toggle] at h'
  exact hu h'

/-! ### A pinched corner -/

variable (D) in
/-- The diagram with a twin pinched into the corner after the dart `y`. -/
abbrev pinchCorner (y : D.Dart) : PD :=
  D.pinch (D.rot y) y (D.isPlanarPairing_pinch_rot y)

/-- The points of a diagram in the diagram with a corner pinched: the two darts of the corner are
moved beyond the new crossing. -/
def cornerPoint (D : PD) (y : D.Dart) : D.Point → (D.pinchCorner y).Point :=
  Sum.map (fun d => if d = y then (Fin.last D.numCrossings, 2)
    else if d = D.rot y then (Fin.last D.numCrossings, 3) else liftDart d) id

/-- Every state of a pinched diagram with the `0`-smoothing at the new crossing is extended. -/
theorem eq_extState_of_last {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}
    (u : (D.pinch x y hp).State) (hu : u (Fin.last D.numCrossings) = false) :
    u = extState (E := D.pinch x y hp) Fin.castSucc fun c => u c.castSucc := by
  funext k
  rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
  · exact ((Fin.castSucc_injective _).extend_apply (fun c => u c.castSucc) (fun _ => false) j).symm
  · rw [pinch_ext_last]
    exact hu

/-- **The twin with the smoothing that pulls the arcs apart changes nothing.** -/
theorem sameCircles_corner (D : PD) (y : D.Dart) (u : (D.pinchCorner y).State)
    (hu : u (Fin.last D.numCrossings) = false) :
    SameCircles (fun c => u c.castSucc) u (D.cornerPoint y) := by
  have hxy := D.rot_ne y
  obtain ⟨v0, v1, -, -, -, -, -⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  have hs : SameCircles (E := D.pinchCorner y) (fun c => u c.castSucc) u
      (mapPoint Fin.castSucc Sum.inr) := by
    have h := pinch_circles (hp := D.isPlanarPairing_pinch_rot y) hxy fun c => u c.castSucc
    rw [← eq_extState_of_last u hu] at h
    exact h
  refine hs.congr ?_
  rintro (d | l)
  · show (D.pinchCorner y).dartCircle u (if d = y then _ else if d = D.rot y then _ else _) =
      (D.pinchCorner y).dartCircle u (liftDart d)
    split_ifs with h1 h2
    · rw [h1, ← (D.pinchCorner y).dartCircle_smooth u (Fin.last D.numCrossings, 2),
        pinch_smooth_last hu, show (3 : ZMod 4) - 2 = 1 by decide,
        ← (D.pinchCorner y).dartCircle_edge u (Fin.last D.numCrossings, 1)]
      exact congrArg _ v1
    · rw [h2, ← (D.pinchCorner y).dartCircle_smooth u (Fin.last D.numCrossings, 3),
        pinch_smooth_last hu, show (3 : ZMod 4) - 3 = 0 by decide,
        ← (D.pinchCorner y).dartCircle_edge u (Fin.last D.numCrossings, 0)]
      exact congrArg _ v0
    · rfl
  · rfl

/-- The smoothing of an old dart in a pinched diagram, at any state. -/
theorem pinch_smooth_liftDart' {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}
    (u : (D.pinch x y hp).State) (d : D.Dart) :
    (D.pinch x y hp).smooth u (liftDart d) = liftDart (D.smooth (fun c => u c.castSucc) d) := by
  show (if (D.pinch x y hp).isOver (d.1.castSucc, d.2) = u d.1.castSucc
      then (d.1.castSucc, d.2 + 1) else (d.1.castSucc, d.2 - 1)) = _
  simp only [Fin.lastCases_castSucc]
  unfold smooth
  split <;> rfl

/-- The smoothing of the new crossing that does not pull the arcs apart joins its darts `0` and
`1`, and `2` and `3`. -/
theorem pinch_smooth_last_true {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}
    {t : (D.pinch x y hp).State} (ht : t (Fin.last D.numCrossings) = true) (i : ZMod 4) :
    (D.pinch x y hp).smooth t (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, 1 - i) := by
  have key : ∀ i : ZMod 4,
      (if (!decide (i = 1 ∨ i = 3)) = true then i + 1 else i - 1) = 1 - i := by decide
  show (if (D.pinch x y hp).isOver (Fin.last D.numCrossings, i) = t (Fin.last D.numCrossings)
    then (Fin.last D.numCrossings, i + 1) else (Fin.last D.numCrossings, i - 1)) = _
  simp only [Fin.lastCases_last, ht]
  rw [← key i]
  split <;> rfl

/-- The smoothing at a crossing with the state changed there joins the other neighbours. -/
theorem smooth_toggle_of_isOver_ne (D : PD) {s : D.State} {c : D.Crossing} {i : ZMod 4}
    (h : D.isOver (c, i) ≠ s c) :
    D.smooth s (c, i) = (c, i - 1) ∧ D.smooth (toggle s c) (c, i) = (c, i + 1) ∧
      D.smooth s (c, i + 1) = (c, i + 2) ∧ D.smooth (toggle s c) (c, i + 2) = (c, i + 3) := by
  have h1 : D.isOver (c, i) = toggle s c c := by
    rw [toggle_self]
    revert h
    cases D.isOver (c, i) <;> cases s c <;> simp
  have h2 : D.isOver (c, i + 1) = s c := by
    rw [D.isOver_rot, h1, toggle_self, Bool.not_not]
  have h3 : D.isOver (c, i + 2) = toggle s c c := by
    rw [show i + 2 = i + 1 + 1 by rw [add_assoc]; rfl, D.isOver_rot, h2, toggle_self]
  have e1 : (i + 1 + 1 : ZMod 4) = i + 2 := by rw [add_assoc]; rfl
  have e2 : (i + 2 + 1 : ZMod 4) = i + 3 := by rw [add_assoc]; rfl
  refine ⟨if_neg h, if_pos h1, (if_pos h2).trans (by rw [e1]), (if_pos h3).trans (by rw [e2])⟩

/-- **The twin acts as a change of the crossing**: when the state separates the corner, the other
smoothing of the twin has the circles of the changed crossing. -/
theorem sameCircles_corner_toggle (D : PD) (c : D.Crossing) (i : ZMod 4)
    (u : (D.pinchCorner (c, i)).State) (hu : u (Fin.last D.numCrossings) = true)
    (hc : D.isOver (c, i) ≠ u c.castSucc) :
    SameCircles (toggle (fun k => u k.castSucc) c) u (D.cornerPoint (c, i)) := by
  let y : D.Dart := (c, i)
  let s : D.State := fun k => u k.castSucc
  let P := D.pinchCorner (c, i)
  let t := toggle s c
  have hxy : ((c, i + 1) : D.Dart) ≠ y := D.rot_ne y
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values (x := (c, i + 1)) (y := y)
    D.edge_edge D.edge_ne hxy
  obtain ⟨sy, ty, sx, tz⟩ := D.smooth_toggle_of_isOver_ne (s := s) hc
  let L : ZMod 4 → P.Dart := fun j => (Fin.last D.numCrossings, j)
  have hcy : ∀ d : D.Dart, d.1 ≠ c → D.smooth t d = D.smooth s d := fun d hd => by
    unfold smooth
    rw [show t d.1 = s d.1 from toggle_of_ne s hd]
  have four : ∀ j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 :=
    (by decide : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) i
  have tx : D.smooth t (c, i + 1) = y := by rw [← ty, D.smooth_involutive]
  have sz : D.smooth s (c, i + 3) = y := by
    rw [show i + 3 = i - 1 by rw [sub_eq_add_neg]; rfl, ← sy, D.smooth_involutive]
  have sy' : D.smooth s y = (c, i + 3) := by rw [← sz, D.smooth_involutive]
  have sz2 : D.smooth s (c, i + 2) = (c, i + 1) := by rw [← sx, D.smooth_involutive]
  have tz3 : D.smooth t (c, i + 3) = (c, i + 2) := by rw [← tz, D.smooth_involutive]
  -- the arcs of the new diagram
  have ey : ∀ C, P.dartCircle u (L 2) = C ↔ P.dartCircle u (L 3) = C := fun C => by
    rw [← P.dartCircle_smooth u (L 2), pinch_smooth_last_true hu,
      show (1 : ZMod 4) - 2 = 3 by decide]
  have e23 : P.dartCircle u (L 2) = P.dartCircle u (L 3) := (ey _).2 rfl
  have e01 : P.dartCircle u (L 0) = P.dartCircle u (L 1) := by
    rw [← P.dartCircle_smooth u (L 0), pinch_smooth_last_true hu,
      show (1 : ZMod 4) - 0 = 1 by decide]
  have e0x : P.dartCircle u (L 0) = P.dartCircle u (liftDart (c, i + 1)) := by
    rw [← P.dartCircle_edge u (L 0)]
    exact congrArg (P.dartCircle u) v0
  have e1y : P.dartCircle u (L 1) = P.dartCircle u (liftDart y) := by
    rw [← P.dartCircle_edge u (L 1)]
    exact congrArg (P.dartCircle u) v1
  have eold : ∀ d, P.dartCircle u (liftDart (D.smooth s d)) = P.dartCircle u (liftDart d) :=
    fun d => by
      rw [← P.dartCircle_smooth u (liftDart d)]
      exact congrArg (P.dartCircle u) (pinch_smooth_liftDart' u d).symm
  let g : D.Dart → P.Dart := fun d =>
    if d = y then L 2 else if d = (c, i + 1) then L 3 else liftDart d
  let f : D.Dart → P.Circle u := fun d => P.dartCircle u (g d)
  have fy : f y = P.dartCircle u (L 2) := congrArg (P.dartCircle u) (if_pos rfl)
  have fx : f (c, i + 1) = P.dartCircle u (L 3) :=
    congrArg (P.dartCircle u) ((if_neg hxy).trans (if_pos rfl))
  have fd : ∀ d, d ≠ y → d ≠ (c, i + 1) → f d = P.dartCircle u (liftDart d) := fun d h1 h2 =>
    congrArg (P.dartCircle u) ((if_neg h1).trans (if_neg h2))
  have fey : f (D.edge y) = f y := by
    by_cases h : D.edge y = (c, i + 1)
    · rw [h, fy, fx, e23]
    · rw [fy, fd _ (D.edge_ne y) h, ← P.dartCircle_edge u (L 2)]
      exact congrArg (P.dartCircle u) (v2.trans (if_neg h)).symm
  have fex : f (D.edge (c, i + 1)) = f (c, i + 1) := by
    by_cases h : D.edge (c, i + 1) = y
    · rw [h, fy, fx, e23]
    · rw [fx, fd _ h (D.edge_ne _), ← P.dartCircle_edge u (L 3)]
      exact congrArg (P.dartCircle u) (v3.trans (if_neg h)).symm
  have fedge : ∀ d, f (D.edge d) = f d := by
    intro d
    by_cases h1 : d = y
    · rw [h1]; exact fey
    by_cases h2 : d = (c, i + 1)
    · rw [h2]; exact fex
    by_cases h3 : D.edge d = y
    · rw [h3, show d = D.edge y by rw [← h3, D.edge_edge]]
      exact fey.symm
    by_cases h4 : D.edge d = (c, i + 1)
    · rw [h4, show d = D.edge (c, i + 1) by rw [← h4, D.edge_edge]]
      exact fex.symm
    rw [fd d h1 h2, fd _ h3 h4, ← P.dartCircle_edge u (liftDart d)]
    exact congrArg (P.dartCircle u) (((vd d h2 h1).trans (if_neg h4)).trans (if_neg h3)).symm
  have ne : ∀ a b : ZMod 4, a ≠ b → ((c, i + a) : D.Dart) ≠ (c, i + b) := fun a b h e =>
    h (add_left_cancel (congrArg Prod.snd e))
  have hy0 : y = (c, i + 0) := Prod.ext rfl (add_zero i).symm
  have n2 : ((c, i + 2) : D.Dart) ≠ y ∧ ((c, i + 2) : D.Dart) ≠ (c, i + 1) :=
    ⟨by rw [hy0]; exact ne 2 0 (by decide), ne 2 1 (by decide)⟩
  have n3 : ((c, i + 3) : D.Dart) ≠ y ∧ ((c, i + 3) : D.Dart) ≠ (c, i + 1) :=
    ⟨by rw [hy0]; exact ne 3 0 (by decide), ne 3 1 (by decide)⟩
  have f32 : f (c, i + 3) = f (c, i + 2) := by
    rw [fd _ n3.1 n3.2, fd _ n2.1 n2.2, ← eold (c, i + 3), sz, ← e1y, ← e01, e0x,
      ← eold (c, i + 1), sx]
  have fsmooth : ∀ d, f (D.smooth t d) = f d := by
    rintro ⟨e, j⟩
    by_cases he : e = c
    · subst he
      rcases four j with e1 | e1 | e1 | e1 <;> rw [e1]
      · rw [ty, fx, ← e23, ← fy]
      · rw [tx, fx, ← e23, ← fy]
      · rw [tz]; exact f32
      · rw [tz3]; exact f32.symm
    · have hne : ∀ (k : ZMod 4) (x : D.Dart), x.1 ≠ e → (e, k) ≠ x := fun k x hx h =>
        hx (congrArg Prod.fst h).symm
      have hsm : (D.smooth s (e, j)).1 = e := D.smooth_fst s (e, j)
      rw [hcy (e, j) he, fd (e, j) (hne j y (Ne.symm he)) (hne j _ (Ne.symm he)),
        fd (D.smooth s (e, j)) (fun h => he (hsm.symm.trans (congrArg Prod.fst h)))
          (fun h => he (hsm.symm.trans (congrArg Prod.fst h)))]
      exact eold _
  have fwd : ∀ d d', D.dartCircle t d = D.dartCircle t d' → f d = f d' := fun d d' =>
    D.eq_of_dartCircle_eq t f fedge fsmooth
  -- the circles of the new diagram in the changed state
  let k : P.Dart → D.Circle t := fun w => D.dartCircle t
    (Fin.lastCases (motive := fun _ => D.Dart)
      (if w.2 = 2 then y else if w.2 = 3 then (c, i + 1) else (c, i + 2))
      (fun e => if (e, w.2) = y ∨ (e, w.2) = (c, i + 1) then (c, i + 2) else (e, w.2)) w.1)
  have kL : ∀ j, k (L j) = D.dartCircle t
      (if j = 2 then y else if j = 3 then (c, i + 1) else (c, i + 2)) := fun j => by
    simp [k, L]
  have kyx : ∀ d, d = y ∨ d = (c, i + 1) → k (liftDart d) = D.dartCircle t (c, i + 2) :=
    fun d h => by
      show D.dartCircle t (Fin.lastCases (motive := fun _ => D.Dart) _ _ d.1.castSucc) = _
      rw [Fin.lastCases_castSucc]
      exact congrArg (D.dartCircle t) (if_pos h)
  have kd : ∀ d, d ≠ y → d ≠ (c, i + 1) → k (liftDart d) = D.dartCircle t d := fun d h1 h2 => by
    show D.dartCircle t (Fin.lastCases (motive := fun _ => D.Dart) _ _ d.1.castSucc) = _
    rw [Fin.lastCases_castSucc]
    exact congrArg (D.dartCircle t) (if_neg (not_or.2 ⟨h1, h2⟩))
  have k0 : k (L 0) = D.dartCircle t (c, i + 2) := by rw [kL]; rfl
  have k1 : k (L 1) = D.dartCircle t (c, i + 2) := by rw [kL]; rfl
  have k2 : k (L 2) = D.dartCircle t y := by rw [kL]; rfl
  have k3 : k (L 3) = D.dartCircle t (c, i + 1) := by rw [kL]; rfl
  have tyx : D.dartCircle t y = D.dartCircle t (c, i + 1) := by
    rw [← D.dartCircle_smooth t y, ty]
  have kedge : ∀ w, k (P.edge w) = k w := by
    intro w
    show k (insEdge D.edge (c, i + 1) y w) = k w
    rcases exists_liftDart_or_last w with ⟨d, rfl⟩ | ⟨j, rfl⟩
    · by_cases h2 : d = (c, i + 1)
      · rw [h2, vx, k0, kyx _ (Or.inr rfl)]
      by_cases h1 : d = y
      · rw [h1, vy, k1, kyx _ (Or.inl rfl)]
      rw [vd d h2 h1, kd d h1 h2]
      split_ifs with h3 h4
      · rw [k3, ← h3, dartCircle_edge]
      · rw [k2, ← h4, dartCircle_edge]
      · rw [kd _ h4 h3, dartCircle_edge]
    · rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl
      · rw [v0, k0, kyx _ (Or.inr rfl)]
      · rw [v1, k1, kyx _ (Or.inl rfl)]
      · rw [v2]
        split_ifs with h
        · rw [k2, k3, tyx]
        · rw [kd _ (D.edge_ne y) h, k2, dartCircle_edge]
      · rw [v3]
        split_ifs with h
        · rw [k2, k3, tyx]
        · rw [kd _ h (D.edge_ne _), k3, dartCircle_edge]
  have ksmooth : ∀ w, k (P.smooth u w) = k w := by
    intro w
    rcases exists_liftDart_or_last w with ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [show P.smooth u (liftDart (e, j)) = liftDart (D.smooth s (e, j)) from
        pinch_smooth_liftDart' u (e, j)]
      by_cases he : e = c
      · subst he
        rcases four j with e1 | e1 | e1 | e1 <;> rw [e1]
        · rw [sy', kd _ n3.1 n3.2, kyx _ (Or.inl rfl), ← D.dartCircle_smooth t (e, i + 3), tz3]
        · rw [sx, kd _ n2.1 n2.2, kyx _ (Or.inr rfl)]
        · rw [sz2, kd _ n2.1 n2.2, kyx _ (Or.inr rfl)]
        · rw [sz, kd _ n3.1 n3.2, kyx _ (Or.inl rfl), ← D.dartCircle_smooth t (e, i + 3), tz3]
      · have hsm : (D.smooth s (e, j)).1 = e := D.smooth_fst s (e, j)
        rw [kd (e, j) (fun h => he (congrArg Prod.fst h)) (fun h => he (congrArg Prod.fst h)),
          kd _ (fun h => he (hsm.symm.trans (congrArg Prod.fst h)))
            (fun h => he (hsm.symm.trans (congrArg Prod.fst h))), ← hcy (e, j) he,
          dartCircle_smooth]
    · rw [show P.smooth u (Fin.last D.numCrossings, j) = L (1 - j) from
        pinch_smooth_last_true hu j]
      rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl
      · exact k1.trans k0.symm
      · exact k0.trans k1.symm
      · rw [show (1 : ZMod 4) - 2 = 3 by decide]; exact k3.trans (tyx.symm.trans k2.symm)
      · rw [show (1 : ZMod 4) - 3 = 2 by decide]; exact k2.trans (tyx.trans k3.symm)
  have kf : ∀ d, k (g d) = D.dartCircle t d := fun d => by
    by_cases h1 : d = y
    · rw [show g d = L 2 from if_pos h1, k2, h1]
    by_cases h2 : d = (c, i + 1)
    · rw [show g d = L 3 from (if_neg h1).trans (if_pos h2), k3, h2]
    rw [show g d = liftDart d from (if_neg h1).trans (if_neg h2), kd d h1 h2]
  have hd : ∀ d, P.circleAt u (D.cornerPoint (c, i) (Sum.inl d)) = f d := fun d => by
    show P.dartCircle u (if d = y then L 2 else if d = (c, i + 1) then L 3 else liftDart d) = _
    rfl
  have hl : ∀ l, P.circleAt u (D.cornerPoint (c, i) (Sum.inr l)) = P.loopCircle u l := fun l => rfl
  refine ⟨?_, fun C => ?_⟩
  · rintro (d | l) (d' | l')
    · rw [hd, hd]
      refine ⟨fun h => ?_, fun h => fwd d d' h⟩
      have := P.eq_of_dartCircle_eq u k kedge ksmooth h
      rw [kf d, kf d'] at this
      exact this
    · rw [hd, hl]
      exact ⟨fun h => absurd h (P.dartCircle_ne_loopCircle u _ l'),
        fun h => absurd h (D.dartCircle_ne_loopCircle t d l')⟩
    · rw [hd, hl]
      exact ⟨fun h => absurd h.symm (P.dartCircle_ne_loopCircle u _ l),
        fun h => absurd h.symm (D.dartCircle_ne_loopCircle t d' l)⟩
    · rw [hl, hl]
      exact ⟨fun h => congrArg (D.loopCircle t) (P.loopCircle_injective u h),
        fun h => congrArg (P.loopCircle u) (D.loopCircle_injective t h)⟩
  · obtain ⟨p, rfl⟩ := P.circleAt_surjective u C
    rcases p with w | l
    · rw [circleAt_inl]
      have hz : P.dartCircle u (liftDart (c, i + 2)) = P.dartCircle u (L 0) := by
        rw [← eold (c, i + 2), sz2, e0x]
      have hz2 := (hd _).trans ((fd _ n2.1 n2.2).trans hz)
      rcases exists_liftDart_or_last w with ⟨d, rfl⟩ | ⟨j, rfl⟩
      · by_cases h1 : d = y
        · subst h1
          exact ⟨Sum.inl (c, i + 2), hz2.trans (e01.trans e1y)⟩
        by_cases h2 : d = (c, i + 1)
        · subst h2
          exact ⟨Sum.inl (c, i + 2), hz2.trans e0x⟩
        exact ⟨Sum.inl d, (hd d).trans (fd d h1 h2)⟩
      · rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
          rfl | rfl | rfl | rfl
        exacts [⟨Sum.inl (c, i + 2), hz2⟩, ⟨Sum.inl (c, i + 2), hz2.trans e01⟩,
          ⟨Sum.inl y, (hd y).trans fy⟩, ⟨Sum.inl (c, i + 1), (hd _).trans fx⟩]
    · exact ⟨Sum.inr l, hl l⟩

/-- A twin with the other smoothing in a joined corner closes a circle of its own. -/
theorem not_isSelfMeet_corner (D : PD) (c : D.Crossing) (i : ZMod 4)
    (u : (D.pinchCorner (c, i)).State) (hu : u (Fin.last D.numCrossings) = true)
    (hc : D.isOver (c, i) = u c.castSucc) :
    ¬ (D.pinchCorner (c, i)).IsSelfMeet u (Fin.last D.numCrossings) ∧
      ¬ (D.pinchCorner (c, i)).IsSelfMeet u c.castSucc := by
  let P := D.pinchCorner (c, i)
  have hxy : ((c, i + 1) : D.Dart) ≠ (c, i) := D.rot_ne (c, i)
  obtain ⟨v0, v1, vx, vy, -, -, -⟩ := insEdge_values (x := (c, i + 1)) (y := (c, i))
    D.edge_edge D.edge_ne hxy
  have hsm := D.smooth_eq_rot_of_isOver (s := fun k => u k.castSucc) hc
  let S : Finset P.Dart := {liftDart (c, i), liftDart (c, i + 1), (Fin.last D.numCrossings, 0),
    (Fin.last D.numCrossings, 1)}
  have he : ∀ d ∈ S, P.edge d ∈ S := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inr (Or.inr vy)), Or.inr (Or.inr (Or.inl vx)), Or.inr (Or.inl v0),
      Or.inl v1]
  have hs : ∀ d ∈ S, P.smooth u d ∈ S := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ((pinch_smooth_liftDart' u _).trans (congrArg liftDart hsm.1)))
    · exact Or.inl ((pinch_smooth_liftDart' u _).trans (congrArg liftDart hsm.2))
    · exact Or.inr (Or.inr (Or.inr ((pinch_smooth_last_true hu 0).trans (by rw [sub_zero]))))
    · exact Or.inr (Or.inr (Or.inl ((pinch_smooth_last_true hu 1).trans (by rw [sub_self]))))
  constructor
  · refine P.not_isSelfMeet_of_closed (i := 0) S he hs fun j => ?_
    simp [S, liftDart, (Fin.castSucc_ne_last c).symm]
  · refine P.not_isSelfMeet_of_closed (i := i) S he hs fun j => ?_
    simp [S, liftDart, Fin.castSucc_ne_last c]

/-- In a joined corner the twin pulling apart meets one circle. -/
theorem isSelfMeet_corner_last (D : PD) (c : D.Crossing) (i : ZMod 4)
    (u : (D.pinchCorner (c, i)).State) (hu : u (Fin.last D.numCrossings) = false)
    (hc : D.isOver (c, i) = u c.castSucc) :
    (D.pinchCorner (c, i)).IsSelfMeet u (Fin.last D.numCrossings) :=
  by_contra fun h => (not_isSelfMeet_corner D c i (toggle u (Fin.last D.numCrossings))
    (by rw [toggle_self, hu]; rfl) (by rw [toggle_of_ne u (Fin.castSucc_ne_last c), hc])).1
    ((isSelfMeet_toggle_self u _).2 h)

/-- With the twin changed in a separated corner the crossing meets one circle. -/
theorem isSelfMeet_corner_crossing (D : PD) (c : D.Crossing) (i : ZMod 4)
    (u : (D.pinchCorner (c, i)).State) (hu : u (Fin.last D.numCrossings) = true)
    (hc : D.isOver (c, i) ≠ u c.castSucc) :
    (D.pinchCorner (c, i)).IsSelfMeet u c.castSucc :=
  by_contra fun h => (not_isSelfMeet_corner D c i (toggle u c.castSucc)
    (by rw [toggle_of_ne u (Fin.castSucc_ne_last c).symm, hu])
    (by
      rw [toggle_self]
      revert hc
      cases D.isOver (c, i) <;> cases u c.castSucc <;> simp)).2
    ((isSelfMeet_toggle_self u _).2 h)

/-- A crossing beside a twin that pulls apart behaves as in the diagram. -/
theorem isSelfMeet_corner_iff (D : PD) (y : D.Dart) (u : (D.pinchCorner y).State)
    (hu : u (Fin.last D.numCrossings) = false) (k : D.Crossing) :
    (D.pinchCorner y).IsSelfMeet u k.castSucc ↔ D.IsSelfMeet (fun j => u j.castSucc) k := by
  refine (sameCircles_corner D y u hu).isSelfMeet_iff
    (pt' := D.cornerPoint y) ?_
  have h := sameCircles_corner D y (toggle u k.castSucc)
    ((toggle_of_ne u (Fin.castSucc_ne_last k).symm).trans hu)
  have he : (fun j : D.Crossing => toggle u k.castSucc j.castSucc) =
      toggle (fun j => u j.castSucc) k := funext fun j => by
    rcases eq_or_ne j k with rfl | hj
    · rw [toggle_self, toggle_self]
    · rw [toggle_of_ne _ hj, toggle_of_ne u ((Fin.castSucc_injective _).ne hj)]
  rw [he] at h
  exact h

/-- A crossing beside a changed twin behaves as with the crossing of the twin changed. -/
theorem isSelfMeet_corner_toggle_iff (D : PD) (c : D.Crossing) (i : ZMod 4)
    (u : (D.pinchCorner (c, i)).State) (hu : u (Fin.last D.numCrossings) = true)
    (hc : D.isOver (c, i) ≠ u c.castSucc) {k : D.Crossing} (hk : k ≠ c) :
    (D.pinchCorner (c, i)).IsSelfMeet u k.castSucc ↔
      D.IsSelfMeet (toggle (fun j => u j.castSucc) c) k := by
  refine (sameCircles_corner_toggle D c i u hu hc).isSelfMeet_iff
    (pt' := D.cornerPoint (c, i)) ?_
  have h := sameCircles_corner_toggle D c i (toggle u k.castSucc)
    ((toggle_of_ne u (Fin.castSucc_ne_last k).symm).trans hu)
    (by rw [toggle_of_ne u ((Fin.castSucc_injective _).ne hk.symm)]; exact hc)
  have he : (fun j : D.Crossing => toggle u k.castSucc j.castSucc) =
      toggle (fun j => u j.castSucc) k := funext fun j => by
    rcases eq_or_ne j k with rfl | hj
    · rw [toggle_self, toggle_self]
    · rw [toggle_of_ne _ hj, toggle_of_ne u ((Fin.castSucc_injective _).ne hj)]
  rw [he, toggle_comm] at h
  exact h

end PD

end Diagram
