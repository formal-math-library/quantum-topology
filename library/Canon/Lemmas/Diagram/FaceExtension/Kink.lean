/-
Split kinks of a diagram.
-/
import Canon.Lemmas.Diagram.FaceExtension.Pinch
import Canon.Lemmas.Diagram.FaceExtension.Smoothing

/-!
# Split kinks

A split kink is a curl whose `0`-smoothing is the arc without it and whose `1`-smoothing cuts off a
small circle.  Two of them can be put on any arc, the diagram staying a face of the new one.

## Main definitions

* `Diagram.PD.IsSplitKink D k q`: the crossing `k` is a split kink on the arc of the dart `q`.

## Main results

* `Diagram.PD.IsSplitKink.dartCircle_eq_of_false`: without the cut there is one circle at `k`.
* `Diagram.PD.IsSplitKink.dartCircle_eq_loop_iff`: the small circle has two darts.
* `Diagram.PD.exists_two_kinks`: two split kinks on an arc.
-/

namespace Diagram

namespace PD

/-- The crossing `k` is a split kink on the arc of `q`: its darts `2` and `3` are joined by an
arc, which the `1`-smoothing closes up, and its dart `0` lies on the circle of `q`. -/
structure IsSplitKink (D : PD) (k : D.Crossing) (q : D.Dart) : Prop where
  /-- The loop of the kink. -/
  edge_loop : D.edge (k, 3) = (k, 2)
  /-- Which strand passes over. -/
  isOver_eq : ∀ i : ZMod 4, D.isOver (k, i) = !decide (i = 1 ∨ i = 3)
  /-- The kink sits on the arc of `q`. -/
  dartCircle_zero : ∀ t, D.dartCircle t (k, 0) = D.dartCircle t q

namespace IsSplitKink

variable {D : PD} {k : D.Crossing} {q : D.Dart}

/-- The smoothings at a split kink. -/
theorem smooth_eq (h : D.IsSplitKink k q) (t : D.State) (i : ZMod 4) :
    D.smooth t (k, i) = (k, if t k = false then 3 - i else 1 - i) := by
  have key : ∀ (b : Bool) (i : ZMod 4),
      (if (!decide (i = 1 ∨ i = 3)) = b then i + 1 else i - 1) =
        if b = false then 3 - i else 1 - i := by decide
  show (if D.isOver (k, i) = t k then (k, i + 1) else (k, i - 1)) = _
  rw [h.isOver_eq, ← key (t k) i]
  split <;> rfl

/-- The dart `1` lies on the circle of the arc. -/
theorem dartCircle_one (h : D.IsSplitKink k q) (t : D.State) :
    D.dartCircle t (k, 1) = D.dartCircle t q := by
  rw [← h.dartCircle_zero t]
  rcases hk : t k with _ | _
  · have a := D.dartCircle_smooth t (k, 0)
    have b := D.dartCircle_edge t (k, 3)
    have c := D.dartCircle_smooth t (k, 1)
    rw [h.smooth_eq, if_pos hk, show (3 : ZMod 4) - 0 = 3 by decide] at a
    rw [h.edge_loop] at b
    rw [h.smooth_eq, if_pos hk, show (3 : ZMod 4) - 1 = 2 by decide] at c
    exact c.symm.trans (b.trans a)
  · have a := D.dartCircle_smooth t (k, 0)
    rw [h.smooth_eq, if_neg (by simp [hk]), show (1 : ZMod 4) - 0 = 1 by decide] at a
    exact a

/-- At the `0`-smoothing all four darts lie on the circle of the arc. -/
theorem dartCircle_eq_of_false (h : D.IsSplitKink k q) {t : D.State} (hk : t k = false)
    (i : ZMod 4) : D.dartCircle t (k, i) = D.dartCircle t q := by
  have a := D.dartCircle_smooth t (k, 0)
  have b := D.dartCircle_edge t (k, 3)
  rw [h.smooth_eq, if_pos hk, show (3 : ZMod 4) - 0 = 3 by decide] at a
  rw [h.edge_loop] at b
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  exacts [h.dartCircle_zero t, h.dartCircle_one t, b.trans (a.trans (h.dartCircle_zero t)),
    a.trans (h.dartCircle_zero t)]

/-- At the `1`-smoothing the small circle consists of the darts `2` and `3`. -/
theorem dartCircle_eq_loop_iff (h : D.IsSplitKink k q) {t : D.State} (hk : t k = true)
    (d : D.Dart) : D.dartCircle t d = D.dartCircle t (k, 2) ↔ d = (k, 2) ∨ d = (k, 3) := by
  have hsm : ∀ i, D.smooth t (k, i) = (k, 1 - i) := fun i => by
    rw [h.smooth_eq, if_neg (by simp [hk])]
  have s2 : D.smooth t (k, 2) = (k, 3) := by
    rw [hsm, show (1 : ZMod 4) - 2 = 3 by decide]
  have s3 : D.smooth t (k, 3) = (k, 2) := by
    rw [hsm, show (1 : ZMod 4) - 3 = 2 by decide]
  have e2 : D.edge (k, 2) = (k, 3) := by rw [← h.edge_loop, D.edge_edge]
  refine ⟨fun hd => ?_, ?_⟩
  · have := D.eq_of_dartCircle_eq t (fun d => d = (k, 2) ∨ d = (k, 3))
      (fun x => propext ⟨fun hx => ?_, fun hx => ?_⟩)
      (fun x => propext ⟨fun hx => ?_, fun hx => ?_⟩) hd
    · exact this.mpr (Or.inl rfl)
    · rw [← D.edge_edge x]
      rcases hx with hx | hx <;> rw [hx]
      exacts [Or.inr e2, Or.inl h.edge_loop]
    · rcases hx with rfl | rfl
      exacts [Or.inr e2, Or.inl h.edge_loop]
    · rw [← D.smooth_involutive t x]
      rcases hx with hx | hx <;> rw [hx]
      exacts [Or.inr s2, Or.inl s3]
    · rcases hx with rfl | rfl
      exacts [Or.inr s2, Or.inl s3]
  · rintro (rfl | rfl)
    · rfl
    · rw [← e2]
      exact D.dartCircle_edge t _

/-- **The `1`-smoothing cuts off a circle.** -/
theorem dartCircle_two_ne (h : D.IsSplitKink k q) {t : D.State} (hk : t k = true) :
    D.dartCircle t (k, 2) ≠ D.dartCircle t q := by
  intro he
  rcases (h.dartCircle_eq_loop_iff hk (k, 0)).1 ((h.dartCircle_zero t).trans he.symm) with h0 | h0
  · exact absurd (congrArg Prod.snd h0) (show (0 : ZMod 4) ≠ 2 by decide)
  · exact absurd (congrArg Prod.snd h0) (show (0 : ZMod 4) ≠ 3 by decide)

end IsSplitKink

/-- Pinching an arc with itself makes a split kink on it. -/
theorem isSplitKink_pinch (D : PD) (x : D.Dart) :
    (D.pinch x (D.edge x) (D.isPlanarPairing_pinch_edge x)).IsSplitKink (Fin.last D.numCrossings)
      (liftDart x) := by
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ :=
    insEdge_values D.edge_edge D.edge_ne (D.edge_ne x).symm
  refine ⟨?_, fun i => ?_, fun t => ?_⟩
  · rw [if_pos rfl] at v3
    exact v3
  · simp
  · rw [← (D.pinch x (D.edge x) (D.isPlanarPairing_pinch_edge x)).dartCircle_edge t
      (Fin.last D.numCrossings, 0)]
    exact congrArg _ v0

/-- **Two split kinks on an arc.** -/
theorem exists_two_kinks (D : PD) (x : D.Dart) :
    ∃ (E : PD) (f : FaceMap D E) (k₁ k₂ : E.Crossing),
      k₁ ≠ k₂ ∧ k₁ ∉ Set.range f.cr ∧ k₂ ∉ Set.range f.cr ∧ E.loops = D.loops ∧
        E.IsSplitKink k₁ (f.cr x.1, x.2) ∧ E.IsSplitKink k₂ (f.cr x.1, x.2) ∧
        SmoothsTo E D f.cr fun _ => false := by
  have h₁ := D.isSplitKink_pinch x
  set D₁ := D.pinch x (D.edge x) (D.isPlanarPairing_pinch_edge x)
  let f₁ := pinchFace D x (D.edge x) (D.isPlanarPairing_pinch_edge x) (D.edge_ne x).symm
  set x₁ : D₁.Dart := liftDart x
  set E := D₁.pinch x₁ (D₁.edge x₁) (D₁.isPlanarPairing_pinch_edge x₁)
  let f₂ := pinchFace D₁ x₁ (D₁.edge x₁) (D₁.isPlanarPairing_pinch_edge x₁) (D₁.edge_ne x₁).symm
  have h₂ : E.IsSplitKink (Fin.last D₁.numCrossings) (liftDart x₁) := D₁.isSplitKink_pinch x₁
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ :=
    insEdge_values D₁.edge_edge D₁.edge_ne (D₁.edge_ne x₁).symm
  have hx₁ : D₁.edge x₁ = (Fin.last D.numCrossings, 0) :=
    (insEdge_values D.edge_edge D.edge_ne (D.edge_ne x).symm).2.2.1
  refine ⟨E, f₁.trans f₂, Fin.castSucc (Fin.last D.numCrossings), Fin.last D₁.numCrossings,
    Fin.castSucc_ne_last _, ?_, ?_, rfl, ⟨?_, fun i => ?_, fun t => ?_⟩, h₂,
    (D₁.smoothsTo_pinch _ (D₁.edge_ne x₁).symm).trans (D.smoothsTo_pinch _ (D.edge_ne x).symm)
      fun _ _ => rfl⟩
  · rintro ⟨c, hc⟩
    exact Fin.castSucc_ne_last c (Fin.castSucc_injective _ hc)
  · rintro ⟨c, hc⟩
    exact Fin.castSucc_ne_last _ hc
  · have hn : ∀ i : ZMod 4, ((Fin.last D.numCrossings, i) : D₁.Dart) ≠ x₁ :=
      fun i => last_ne_liftDart _ _
    have hn' : ((Fin.last D.numCrossings, 3) : D₁.Dart) ≠ D₁.edge x₁ := by
      rw [hx₁]
      exact last_ne_last (by decide)
    have hn'' : ((Fin.last D.numCrossings, 2) : D₁.Dart) ≠ D₁.edge x₁ := by
      rw [hx₁]
      exact last_ne_last (by decide)
    have h := vd (Fin.last D.numCrossings, 3) (hn 3) hn'
    rw [h₁.edge_loop, if_neg (hn 2), if_neg hn''] at h
    exact h
  · show Fin.lastCases (motive := fun _ => Bool) _ (fun c => D₁.isOver (c, i))
      (Fin.castSucc (Fin.last D.numCrossings)) = _
    rw [Fin.lastCases_castSucc]
    exact h₁.isOver_eq i
  · have h := E.dartCircle_edge t (Fin.last D₁.numCrossings, 1)
    have e : E.edge (Fin.last D₁.numCrossings, 1) = liftDart (D₁.edge x₁) := v1
    rw [e, congrArg liftDart hx₁] at h
    exact h.trans (h₂.dartCircle_one t)

end PD

end Diagram
