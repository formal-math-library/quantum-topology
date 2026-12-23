/-
One more crossing that the 0-smoothing undoes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCode
import Canon.Lemmas.Diagram.FaceExtension.Basic

/-!
# Pinching two arcs, curling a circle

Two arcs that can be brought together without crossing the diagram are pinched into a new
crossing whose `0`-smoothing pulls them apart again, and a component without crossings gets a
curl that the `0`-smoothing undoes.  In both cases the old diagram is a face of the new one.

## Main definitions

* `Diagram.PD.pinch`, `Diagram.PD.pinchFace`.
* `Diagram.PD.curlTop`, `Diagram.PD.curlTopFace`.

## Main results

* `Diagram.PD.isPlanarPairing_pinch_rot`: the two arcs at a corner can be pinched.
* `Diagram.PD.isPlanarPairing_pinch_edge`: an arc can be pinched with itself.
* `Diagram.PD.isPlanarPairing_pinch_of_not_joined`: arcs of two pieces can be pinched.
-/

namespace Diagram

namespace PD

/-- Whether two darts belong to one piece of a diagram. -/
def Joined (D : PD) : D.Dart → D.Dart → Prop :=
  Relation.EqvGen fun a b => b = D.edge a ∨ b = D.rot a

/-- Which dart of the old diagram a dart of the new crossing of a pinch continues. -/
def pinchBack {D : PD} (x y : D.Dart) (d : Fin (D.numCrossings + 1) × ZMod 4) : D.Dart :=
  Fin.lastCases (motive := fun _ => D.Dart) (if d.2 = 1 ∨ d.2 = 2 then y else x)
    (fun c => (c, d.2)) d.1

/-- An old dart continues itself. -/
theorem pinchBack_liftDart {D : PD} (x y d : D.Dart) : pinchBack x y (liftDart d) = d := by
  simp [pinchBack, liftDart]

/-- The new darts continue the two pinched ones. -/
theorem pinchBack_last {D : PD} (x y : D.Dart) (i : ZMod 4) :
    pinchBack x y (Fin.last D.numCrossings, i) = if i = 1 ∨ i = 2 then y else x := by
  simp [pinchBack]

/-- The diagram with the arc leaving `x` and the arc arriving at `y` pinched into a crossing, the
last one, whose `0`-smoothing pulls them apart. -/
abbrev pinch (D : PD) (x y : D.Dart) (hp : IsPlanarPairing (insEdge D.edge x y)) : PD where
  numCrossings := D.numCrossings + 1
  edge := insEdge D.edge x y
  edge_edge := insEdge_insEdge D.edge_edge x y
  edge_ne := insEdge_ne D.edge_ne x y
  isOver d := Fin.lastCases (motive := fun _ => Bool) (!decide (d.2 = 1 ∨ d.2 = 3))
    (fun c => D.isOver (c, d.2)) d.1
  isOver_rot c i := by
    have key : ∀ j : ZMod 4,
        (!decide (j + 1 = 1 ∨ j + 1 = 3)) = !(!decide (j = 1 ∨ j = 3)) := by decide
    induction c using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact key i
    | cast c => simp only [Fin.lastCases_castSucc]; exact D.isOver_rot c i
  loops := D.loops
  planar := ⟨hp⟩

variable {D : PD} {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}

/-- The extension of a state has the `0`-smoothing at the new crossing. -/
theorem extState_castSucc_last {E : PD} (hE : E.numCrossings = D.numCrossings + 1)
    (s : D.State) :
    extState (E := E) (fun c => Fin.cast hE.symm c.castSucc) s
      (Fin.cast hE.symm (Fin.last D.numCrossings)) = false :=
  Function.extend_apply' s (fun _ => false) _ fun ⟨c, hc⟩ =>
    Fin.castSucc_ne_last c (Fin.cast_injective _ hc)

/-- A new crossing added last whose smoothing at `false` is given on the darts. -/
theorem smooth_extState_liftDart {E : PD} (hE : E.numCrossings = D.numCrossings + 1)
    (hover : ∀ c i, E.isOver (Fin.cast hE.symm (Fin.castSucc c), i) = D.isOver (c, i))
    (s : D.State) (d : D.Dart) :
    E.smooth (extState (fun c => Fin.cast hE.symm c.castSucc) s)
        (Fin.cast hE.symm d.1.castSucc, d.2) =
      (Fin.cast hE.symm (D.smooth s d).1.castSucc, (D.smooth s d).2) := by
  have hinj : Function.Injective fun c : D.Crossing => Fin.cast hE.symm c.castSucc :=
    fun a b h => Fin.castSucc_injective _ (Fin.cast_injective _ h)
  have hs : extState (E := E) (fun c => Fin.cast hE.symm c.castSucc) s
      (Fin.cast hE.symm d.1.castSucc) = s d.1 := hinj.extend_apply s (fun _ => false) d.1
  unfold smooth
  rw [hover, hs]
  split <;> rfl

/-- The smoothing of an old dart in a pinched diagram. -/
theorem pinch_smooth_liftDart (s : D.State) (d : D.Dart) :
    (D.pinch x y hp).smooth (extState Fin.castSucc s) (liftDart d) = liftDart (D.smooth s d) :=
  smooth_extState_liftDart (E := D.pinch x y hp) rfl (fun c i => by simp) s d

/-- The smoothing at the new crossing joins its darts `0` and `3`, and `1` and `2`. -/
theorem pinch_smooth_last {t : (D.pinch x y hp).State} (ht : t (Fin.last D.numCrossings) = false)
    (i : ZMod 4) :
    (D.pinch x y hp).smooth t (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, 3 - i) := by
  have key : ∀ i : ZMod 4,
      (if (!decide (i = 1 ∨ i = 3)) = false then i + 1 else i - 1) = 3 - i := by decide
  show (if (D.pinch x y hp).isOver (Fin.last D.numCrossings, i) = t (Fin.last D.numCrossings)
    then (Fin.last D.numCrossings, i + 1) else (Fin.last D.numCrossings, i - 1)) = _
  simp only [Fin.lastCases_last, ht]
  rw [← key i]
  split <;> rfl

/-- The extended state at the new crossing of a pinch. -/
theorem pinch_ext_last (s : D.State) :
    extState (E := D.pinch x y hp) Fin.castSucc s (Fin.last D.numCrossings) = false :=
  extState_castSucc_last (E := D.pinch x y hp) rfl s

/-- **The diagram is a face of the pinched one.** -/
theorem pinch_circles (hxy : x ≠ y) (s : D.State) :
    (∀ a b : D.Point,
      (D.pinch x y hp).circleAt (extState Fin.castSucc s) (mapPoint Fin.castSucc Sum.inr a) =
          (D.pinch x y hp).circleAt (extState Fin.castSucc s) (mapPoint Fin.castSucc Sum.inr b) ↔
        D.circleAt s a = D.circleAt s b) ∧
    ∀ C, ∃ a, (D.pinch x y hp).circleAt (extState Fin.castSucc s)
      (mapPoint Fin.castSucc Sum.inr a) = C := by
  set E := D.pinch x y hp with hE
  set t : E.State := extState Fin.castSucc s
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  have hlast := extState_castSucc_last (E := E) (D := D) rfl s
  have esm : ∀ d, E.dartCircle t (E.edge d) = E.dartCircle t d := E.dartCircle_edge t
  have e03 : E.dartCircle t (Fin.last D.numCrossings, 3) =
      E.dartCircle t (Fin.last D.numCrossings, 0) := by
    have h := E.dartCircle_smooth t (Fin.last D.numCrossings, 0)
    rwa [pinch_smooth_last (pinch_ext_last s), show (3 : ZMod 4) - 0 = 3 by decide] at h
  have e12 : E.dartCircle t (Fin.last D.numCrossings, 2) =
      E.dartCircle t (Fin.last D.numCrossings, 1) := by
    have h := E.dartCircle_smooth t (Fin.last D.numCrossings, 1)
    rwa [pinch_smooth_last (pinch_ext_last s), show (3 : ZMod 4) - 1 = 2 by decide] at h
  have e0x : E.dartCircle t (Fin.last D.numCrossings, 0) = E.dartCircle t (liftDart x) := by
    rw [← esm (Fin.last D.numCrossings, 0)]
    exact congrArg _ v0
  have e1y : E.dartCircle t (Fin.last D.numCrossings, 1) = E.dartCircle t (liftDart y) := by
    rw [← esm (Fin.last D.numCrossings, 1)]
    exact congrArg _ v1
  have fwd_edge : ∀ d, E.dartCircle t (liftDart (D.edge d)) = E.dartCircle t (liftDart d) := by
    have hx : E.dartCircle t (liftDart (D.edge x)) = E.dartCircle t (liftDart x) := by
      by_cases h : D.edge x = y
      · rw [h, ← e1y, ← e12, ← e0x, ← e03]
        have h3 : E.edge (Fin.last D.numCrossings, 3) = (Fin.last D.numCrossings, 2) := by
          rw [if_pos h] at v3
          exact v3
        rw [← h3]
        exact esm _
      · rw [if_neg h] at v3
        rw [← e0x, ← e03, ← esm (Fin.last D.numCrossings, 3)]
        exact congrArg _ v3.symm
    have hy : E.dartCircle t (liftDart (D.edge y)) = E.dartCircle t (liftDart y) := by
      by_cases h : D.edge y = x
      · rw [h]
        rw [show D.edge x = y from by rw [← h, D.edge_edge]] at hx
        exact hx.symm
      · rw [if_neg h] at v2
        rw [← e1y, ← e12, ← esm (Fin.last D.numCrossings, 2)]
        exact congrArg _ v2.symm
    intro d
    by_cases h1 : d = x
    · rw [h1]; exact hx
    by_cases h2 : d = y
    · rw [h2]; exact hy
    by_cases h3 : D.edge d = x
    · rw [h3, show d = D.edge x from by rw [← h3, D.edge_edge]]; exact hx.symm
    by_cases h4 : D.edge d = y
    · rw [h4, show d = D.edge y from by rw [← h4, D.edge_edge]]; exact hy.symm
    have h := vd d h1 h2
    rw [if_neg h3, if_neg h4] at h
    rw [← esm (liftDart d)]
    exact congrArg _ h.symm
  have fwd : ∀ d d', D.dartCircle s d = D.dartCircle s d' →
      E.dartCircle t (liftDart d) = E.dartCircle t (liftDart d') := fun d d' =>
    D.eq_of_dartCircle_eq s (fun d => E.dartCircle t (liftDart d)) fwd_edge fun d => by
      show E.dartCircle t (liftDart (D.smooth s d)) = _
      rw [← pinch_smooth_liftDart (hp := hp) s d]
      exact E.dartCircle_smooth t _
  let back : E.Dart → D.Dart := pinchBack x y
  have back_circ : ∀ d d', E.dartCircle t d = E.dartCircle t d' →
      D.dartCircle s (back d) = D.dartCircle s (back d') := fun d d' =>
    E.eq_of_dartCircle_eq t (fun d => D.dartCircle s (back d))
      (fun d => by
        show D.dartCircle s (back (insEdge D.edge x y d)) = D.dartCircle s (back d)
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · by_cases h1 : d = x
          · simp [back, h1, vx, pinchBack_liftDart, pinchBack_last,
              show ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) by decide]
          by_cases h2 : d = y
          · simp [back, h2, vy, pinchBack_liftDart, pinchBack_last]
          have h := vd d h1 h2
          by_cases h3 : D.edge d = x
          · rw [if_pos h3] at h
            simp [back, h, pinchBack_liftDart, pinchBack_last,
              show ¬((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 2) by decide]
            rw [← h3, dartCircle_edge]
          by_cases h4 : D.edge d = y
          · rw [if_neg h3, if_pos h4] at h
            simp [back, h, pinchBack_liftDart, pinchBack_last]
            rw [← h4, dartCircle_edge]
          rw [if_neg h3, if_neg h4] at h
          simp [back, h, pinchBack_liftDart, dartCircle_edge]
        · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
            (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
          · simp [back, v0, pinchBack_liftDart, pinchBack_last,
              show ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) by decide]
          · simp [back, v1, pinchBack_liftDart, pinchBack_last]
          · rw [v2]
            split_ifs with h
            · simp [back, pinchBack_last,
                show ¬((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 2) by decide]
              rw [← h, dartCircle_edge]
            · simp [back, pinchBack_liftDart, pinchBack_last, dartCircle_edge]
          · rw [v3]
            split_ifs with h
            · simp [back, pinchBack_last,
                show ¬((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 2) by decide]
              rw [← h, dartCircle_edge]
            · simp [back, pinchBack_liftDart, pinchBack_last, dartCircle_edge,
                show ¬((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 2) by decide])
      fun d => by
        show D.dartCircle s (back (E.smooth t d)) = D.dartCircle s (back d)
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · rw [pinch_smooth_liftDart]
          simp [back, pinchBack_liftDart, dartCircle_smooth]
        · rw [pinch_smooth_last (pinch_ext_last s)]
          have key : ∀ i : ZMod 4, ((3 - i = 1 ∨ 3 - i = 2) ↔ (i = 1 ∨ i = 2)) := by decide
          simp [back, pinchBack_last, key i]
  refine ⟨fun a b => ?_, fun C => ?_⟩
  · rcases a with d | l <;> rcases b with d' | l'
    · refine ⟨fun h => ?_, fun h => fwd d d' h⟩
      have h' := back_circ (liftDart d) (liftDart d') h
      simp only [back, pinchBack_liftDart] at h'
      exact h'
    · exact ⟨fun h => absurd h (E.dartCircle_ne_loopCircle t _ l'),
        fun h => absurd h (D.dartCircle_ne_loopCircle s d l')⟩
    · exact ⟨fun h => absurd h.symm (E.dartCircle_ne_loopCircle t _ l),
        fun h => absurd h.symm (D.dartCircle_ne_loopCircle s d' l)⟩
    · exact ⟨fun h => by rw [E.loopCircle_injective t h],
        fun h => by rw [D.loopCircle_injective s h]⟩
  · obtain ⟨p, rfl⟩ := E.circleAt_surjective t C
    rcases p with d | l
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨Sum.inl d, rfl⟩
      · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
          (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
        · exact ⟨Sum.inl x, e0x.symm⟩
        · exact ⟨Sum.inl y, e1y.symm⟩
        · exact ⟨Sum.inl y, (e12.trans e1y).symm⟩
        · exact ⟨Sum.inl x, (e03.trans e0x).symm⟩
    · exact ⟨Sum.inr l, rfl⟩

variable (D x y hp)

/-- The face map of a pinch. -/
noncomputable def pinchFace (hxy : x ≠ y) : FaceMap D (D.pinch x y hp) where
  cr := Fin.castSucc
  cr_injective := Fin.castSucc_injective _
  lp := Sum.inr
  sep s := (pinch_circles hxy s).1
  surj s := (pinch_circles hxy s).2

/-- The new crossing is not a crossing of the face. -/
theorem pinchFace_last_notMem (hxy : x ≠ y) :
    Fin.last D.numCrossings ∉ Set.range (pinchFace D x y hp hxy).cr :=
  fun ⟨c, hc⟩ => Fin.castSucc_ne_last c hc

/-- **The pinched darts are linked**: at the new crossing, the `0`-smoothing of which meets the
circles of the two darts. -/
theorem linked_pinch (hxy : x ≠ y) {t : (D.pinch x y hp).State}
    (ht : t (Fin.last D.numCrossings) = false) :
    (D.pinch x y hp).Linked t ((D.pinch x y hp).dartCircle t (liftDart x))
      ((D.pinch x y hp).dartCircle t (liftDart y)) := by
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  have h := (D.pinch x y hp).linked_of_zero ht
  have h12 := (D.pinch x y hp).dartCircle_smooth t (Fin.last D.numCrossings, 1)
  rw [pinch_smooth_last ht, show (3 : ZMod 4) - 1 = 2 by decide] at h12
  rw [h12, ← (D.pinch x y hp).dartCircle_edge t (Fin.last D.numCrossings, 0),
    ← (D.pinch x y hp).dartCircle_edge t (Fin.last D.numCrossings, 1)] at h
  rwa [show (D.pinch x y hp).edge (Fin.last D.numCrossings, 0) = liftDart x from v0,
    show (D.pinch x y hp).edge (Fin.last D.numCrossings, 1) = liftDart y from v1] at h

/-! ### Arcs that can be pinched -/

/-- The arcs on the two sides of a corner can be pinched. -/
theorem isPlanarPairing_pinch_rot : IsPlanarPairing (insEdge D.edge (D.rot y) y) :=
  isPlanarPairing_insEdge D.edge_edge D.edge_ne
    (fun h => (by decide : ∀ j : ZMod 4, j + 1 ≠ j) _ (congrArg Prod.snd h))
    fun z hz hc => by
      obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential z hz hc
      refine ⟨g, h1, h2, ?_⟩
      have h := h1 (D.edge y)
      rwa [D.edge_edge] at h

/-- An arc can be pinched with itself. -/
theorem isPlanarPairing_pinch_edge : IsPlanarPairing (insEdge D.edge x (D.edge x)) :=
  isPlanarPairing_insEdge D.edge_edge D.edge_ne (D.edge_ne x).symm fun z hz hc => by
    obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential z hz hc
    exact ⟨g, h1, h2, by rw [D.edge_edge]⟩

/-- **Two pieces can be pinched together**: a face potential may be shifted on one of them. -/
theorem isPlanarPairing_pinch_of_not_joined (h : ¬ D.Joined x y) :
    IsPlanarPairing (insEdge D.edge x y) := by
  classical
  have hxy : x ≠ y := fun e => h (e ▸ Relation.EqvGen.refl x)
  refine isPlanarPairing_insEdge D.edge_edge D.edge_ne hxy fun z hz hc => ?_
  obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential z hz hc
  have hedge : ∀ d, D.Joined y (D.edge d) ↔ D.Joined y d := fun d =>
    ⟨fun hd => hd.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel d (D.edge d) (Or.inl rfl))),
      fun hd => hd.trans _ _ _ (Relation.EqvGen.rel d (D.edge d) (Or.inl rfl))⟩
  have hrot : ∀ d, D.Joined y (D.rot d) ↔ D.Joined y d := fun d =>
    ⟨fun hd => hd.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel d (D.rot d) (Or.inr rfl))),
      fun hd => hd.trans _ _ _ (Relation.EqvGen.rel d (D.rot d) (Or.inr rfl))⟩
  let a : ℚ := g x - g (D.edge y)
  refine ⟨fun d => g d + if D.Joined y d then a else 0, fun d => ?_, fun d => ?_, ?_⟩
  · show g (D.rot (D.edge d)) + (if D.Joined y (D.rot (D.edge d)) then a else 0) = _
    rw [h1, if_congr ((hrot _).trans (hedge d)) rfl rfl]
  · show _ = (g d + if D.Joined y d then a else 0) -
      (g (D.edge d) + if D.Joined y (D.edge d) then a else 0)
    rw [h2, if_congr (hedge d) rfl rfl]
    ring
  · show g x + _ = g (D.edge y) + _
    have hx : ¬ D.Joined y x := fun hx => h (Relation.EqvGen.symm _ _ hx)
    rw [if_neg hx,
      if_pos ((hedge y).2 (Relation.EqvGen.refl y))]
    ring

/-! ### Curls on circles -/

/-- Which point of the diagram a dart of a curl on its last component without crossings
continues. -/
def curlBack {D : PD} (hl : 0 < D.loops) (d : Fin (D.numCrossings + 1) × ZMod 4) : D.Point :=
  Fin.lastCases (motive := fun _ => D.Point) (Sum.inr ⟨D.loops - 1, by omega⟩)
    (fun c => Sum.inl (c, d.2)) d.1

/-- The diagram with a curl on its last component without crossings, undone by the
`0`-smoothing. -/
abbrev curlTop (hl : 0 < D.loops) : PD :=
  D.curlAt (Sum.inr ⟨D.loops - 1, Nat.sub_lt hl Nat.one_pos⟩)

/-- The smoothing at the curl joins its darts `0` and `1`, and `2` and `3`. -/
theorem curlTop_smooth_last (hl : 0 < D.loops) {t : (D.curlTop hl).State} (ht : t (Fin.last D.numCrossings) = false)
    (i : ZMod 4) :
    (D.curlTop hl).smooth t (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings, 1 - i) := by
  have key : ∀ i : ZMod 4,
      (if decide (i = 1 ∨ i = 3) = false then i + 1 else i - 1) = 1 - i := by decide
  show (if (D.curlTop hl).isOver (Fin.last D.numCrossings, i) = t (Fin.last D.numCrossings)
    then (Fin.last D.numCrossings, i + 1) else (Fin.last D.numCrossings, i - 1)) = _
  simp only [Fin.lastCases_last, ht]
  rw [← key i]
  split <;> rfl

/-- The points of the components without crossings after the curl. -/
def curlPoint (hl : 0 < D.loops) (l : Fin D.loops) : (D.curlTop hl).Point :=
  if h : l.1 < D.loops - 1 then Sum.inr ⟨l.1, h⟩ else Sum.inl (Fin.last D.numCrossings, 0)

/-- The point of the diagram that a point of the curled diagram continues. -/
def curlPointBack (hl : 0 < D.loops) : (D.curlTop hl).Point → D.Point :=
  Sum.elim (curlBack hl) fun l => Sum.inr ⟨l.1, by
    have : l.1 < D.loops - 1 := l.2
    omega⟩

/-- An old dart continues itself. -/
theorem curlBack_liftDart (hl : 0 < D.loops) (d : D.Dart) :
    curlBack hl (liftDart d) = Sum.inl d := by
  simp [curlBack, liftDart]

/-- The darts of the curl continue the last component without crossings. -/
theorem curlBack_last (hl : 0 < D.loops) (i : ZMod 4) :
    curlBack hl (Fin.last D.numCrossings, i) = Sum.inr ⟨D.loops - 1, by omega⟩ := by
  simp [curlBack]

/-- The point that a dart of the curled diagram continues. -/
theorem curlPointBack_inl (hl : 0 < D.loops) (d : (D.curlTop hl).Dart) :
    D.curlPointBack hl (Sum.inl d) = curlBack hl d :=
  rfl

/-- **The diagram is a face of the curled one.** -/
theorem curlTop_circles (hl : 0 < D.loops) (s : D.State) :
    (∀ a b : D.Point,
      (D.curlTop hl).circleAt (extState Fin.castSucc s)
          (mapPoint Fin.castSucc (D.curlPoint hl) a) =
          (D.curlTop hl).circleAt (extState Fin.castSucc s)
            (mapPoint Fin.castSucc (D.curlPoint hl) b) ↔
        D.circleAt s a = D.circleAt s b) ∧
    ∀ C, ∃ a, (D.curlTop hl).circleAt (extState Fin.castSucc s)
      (mapPoint Fin.castSucc (D.curlPoint hl) a) = C := by
  set E := D.curlTop hl
  set t : E.State := extState Fin.castSucc s
  have ht : t (Fin.last D.numCrossings) = false := extState_castSucc_last (E := E) (D := D) rfl s
  have hsm : ∀ d, E.smooth t (liftDart d) = liftDart (D.smooth s d) := fun d =>
    smooth_extState_liftDart (E := E) rfl (fun c i => by simp [E]) s d
  let top : Fin D.loops := ⟨D.loops - 1, by omega⟩
  have fwd : ∀ d d', D.dartCircle s d = D.dartCircle s d' →
      E.dartCircle t (liftDart d) = E.dartCircle t (liftDart d') := fun d d' =>
    D.eq_of_dartCircle_eq s (fun d => E.dartCircle t (liftDart d))
      (fun d => by
        show E.dartCircle t (liftDart (D.edge d)) = _
        rw [← insBase_liftDart D.edge d]
        exact E.dartCircle_edge t _)
      fun d => by
        show E.dartCircle t (liftDart (D.smooth s d)) = _
        rw [← hsm]
        exact E.dartCircle_smooth t _
  have hlast : ∀ i, E.dartCircle t (Fin.last D.numCrossings, i) =
      E.dartCircle t (Fin.last D.numCrossings, 0) := by
    have a1 := E.dartCircle_smooth t (Fin.last D.numCrossings, 0)
    rw [curlTop_smooth_last D hl ht, show (1 : ZMod 4) - 0 = 1 by decide] at a1
    have a2 := E.dartCircle_edge t (Fin.last D.numCrossings, 1)
    rw [show E.edge (Fin.last D.numCrossings, 1) = (Fin.last D.numCrossings, 2) from
      (insBase_last D.edge 1).trans (by rw [show (3 : ZMod 4) - 1 = 2 by decide])] at a2
    have a3 := E.dartCircle_edge t (Fin.last D.numCrossings, 0)
    rw [show E.edge (Fin.last D.numCrossings, 0) = (Fin.last D.numCrossings, 3) from
      (insBase_last D.edge 0).trans (by rw [show (3 : ZMod 4) - 0 = 3 by decide])] at a3
    intro i
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    exacts [rfl, a1, a2.trans a1, a3]
  have hback : ∀ {a b : E.Point}, E.circleAt t a = E.circleAt t b →
      D.circleAt s (D.curlPointBack hl a) = D.circleAt s (D.curlPointBack hl b) := fun {a b} =>
    E.eq_of_circleAt_eq t (fun a => D.circleAt s (D.curlPointBack hl a))
      (fun d => by
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · show D.circleAt s (curlBack hl (insBase D.edge (liftDart d))) = _
          rw [insBase_liftDart, curlPointBack_inl, curlBack_liftDart, curlBack_liftDart]
          exact D.dartCircle_edge s d
        · show D.circleAt s (curlBack hl (insBase D.edge (Fin.last D.numCrossings, i))) = _
          rw [insBase_last, curlPointBack_inl, curlBack_last, curlBack_last])
      (fun d => by
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · rw [hsm, curlPointBack_inl, curlPointBack_inl, curlBack_liftDart, curlBack_liftDart]
          exact D.dartCircle_smooth s d
        · rw [curlTop_smooth_last D hl ht, curlPointBack_inl, curlPointBack_inl, curlBack_last,
            curlBack_last])
  have hpt : ∀ a : D.Point, D.curlPointBack hl (mapPoint Fin.castSucc (D.curlPoint hl) a) = a := by
    rintro (⟨c, i⟩ | l)
    · exact curlBack_liftDart D hl (c, i)
    · show D.curlPointBack hl (D.curlPoint hl l) = Sum.inr l
      unfold curlPoint
      split_ifs with h
      · rfl
      · exact (curlBack_last D hl 0).trans
          (congrArg Sum.inr (Fin.ext (show D.loops - 1 = l.1 by have := l.2; omega)))
  refine ⟨fun a b => ⟨fun h => ?_, fun h => ?_⟩, fun C => ?_⟩
  · have h' := hback h
    rwa [hpt, hpt] at h'
  · rcases a with d | l <;> rcases b with d' | l'
    · exact fwd d d' h
    · exact absurd h (D.dartCircle_ne_loopCircle s d l')
    · exact absurd h.symm (D.dartCircle_ne_loopCircle s d' l)
    · rw [D.loopCircle_injective s h]
  · obtain ⟨p, rfl⟩ := E.circleAt_surjective t C
    rcases p with d | l
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨Sum.inl d, rfl⟩
      · refine ⟨Sum.inr top, ?_⟩
        have : mapPoint Fin.castSucc (D.curlPoint hl) (Sum.inr top) =
            (Sum.inl (Fin.last D.numCrossings, 0) : E.Point) := dif_neg (by simp [top])
        rw [this]
        exact (hlast i).symm
    · have hl' : l.1 < D.loops - 1 := l.2
      refine ⟨Sum.inr ⟨l.1, by omega⟩, ?_⟩
      exact congrArg (E.circleAt t) (dif_pos hl')

/-- The face map of a curl. -/
noncomputable def curlTopFace (hl : 0 < D.loops) : FaceMap D (D.curlTop hl) where
  cr := Fin.castSucc
  cr_injective := Fin.castSucc_injective _
  lp := D.curlPoint hl
  sep s := (D.curlTop_circles hl s).1
  surj s := (D.curlTop_circles hl s).2

end PD

end Diagram
