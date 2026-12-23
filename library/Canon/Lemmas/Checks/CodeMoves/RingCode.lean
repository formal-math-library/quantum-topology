/-
The code of a diagram with a ring around one of its faces.
-/
import Canon.Lemmas.Checks.CodeMoves.RingArcs

/-!
# Codes with a ring

The arcs with a ring around a face are those of a code.  The ring passes under all the strands that
it meets, and pulling the strands straight through the crossings of the ring gives the arcs of the
first code back.

## Main definitions and results

* `Checks.CodeMoves.IsRing`: a code is another one with a ring around a face.
* `Checks.CodeMoves.exists_isRing`: there is such a code for every face with its corners at
  different crossings.
-/

open Diagram Diagram.PD

noncomputable section

namespace Checks.CodeMoves

variable {Y Z : PD} {n : ℕ}

/-- The code `Z` is the code `Y` with a ring around the face with the corners `a`: the crossings of
`Y` are crossings of `Z` by `u`, and the ring crosses the leg `l` at the crossing `w l`. -/
structure IsRing (a : ZMod n → Y.Dart) (u : Y.Crossing → Z.Crossing)
    (w : ZMod n × Bool → Z.Crossing) : Prop where
  /-- The crossings are those of `Y` and those of the ring. -/
  bijective : Function.Bijective (Sum.elim u w)
  /-- The components without crossings are those of `Y`. -/
  loops : Z.loops = Y.loops
  /-- The over strands are kept. -/
  isOver_old : ∀ d : Y.Dart, Z.isOver (u d.1, d.2) = Y.isOver d
  /-- The ring cuts the legs, the darts `0` of its crossings pointing to the face. -/
  edge_leg : ∀ l, Z.edge (u (leg a l).1, (leg a l).2) = (w l, 0)
  /-- The ring runs counterclockwise around the face. -/
  edge_ring : ∀ l, Z.edge (w l, 3) = (w (next l), 1)
  /-- The sides of the face are kept. -/
  edge_face : ∀ j, Z.edge (u (a j).1, (a j).2 + 1) = (u (a (j + 1)).1, (a (j + 1)).2)
  /-- Straight through the ring the arcs are those of `Y`. -/
  exits : ∀ cs : List Z.Crossing, (∀ c, c ∈ cs ↔ ∃ l, w l = c) → ∀ d : Y.Dart,
    Exits Z cs (Z.edge (u d.1, d.2)) (u (Y.edge d).1, (Y.edge d).2)
  /-- Directions of `Y` extend to the ring. -/
  orientation : ∀ o : Y.Orientation, ∃ o' : Z.Orientation, ∀ d : Y.Dart,
    o'.out (u d.1, d.2) = o.out d

/-- **A ring around a face exists.** -/
theorem exists_isRing [NeZero n] {a : ZMod n → Y.Dart} (h : IsFace a) :
    ∃ (Z : PD) (u : Y.Crossing → Z.Crossing) (w : ZMod n × Bool → Z.Crossing), IsRing a u w := by
  classical
  obtain ⟨Z, e, hl, hedge, hov⟩ := exists_code (ringEdge a) (ringEdge_ringEdge h) (ringEdge_ne h)
    (exists_potential_ringEdge h) (fun x => match x with
      | (.inl c, i) => Y.isOver (c, i)
      | (.inr _, i) => decide (i = 0 ∨ i = 2))
    (by
      rintro (c | l) i
      · exact Y.isOver_rot c i
      · have key : ∀ i : ZMod 4, decide (i + 1 = 0 ∨ i + 1 = 2) = !decide (i = 0 ∨ i = 2) := by
          decide
        exact key i)
    Y.loops
  let E : RingCrossing Y n × ZMod 4 → Z.Dart := fun x => (e x.1, x.2)
  have hE : ∀ x, Z.edge (E x) = E (ringEdge a x) := hedge
  have hfar : ∀ (cs : List Z.Crossing), (∀ c, c ∈ cs ↔ ∃ l, e (.inr l) = c) → ∀ d : Y.Dart,
      Exits Z cs (E (ringFar a d)) (E (ringLift n d)) := by
    intro cs hcs d
    have hold : (E (ringLift n d)).1 ∉ cs := fun hd => by
      obtain ⟨l, hl⟩ := (hcs _).1 hd
      exact absurd (e.injective hl) (by simp [ringLift])
    by_cases hd : ∃ l, leg a l = d
    · obtain ⟨l, rfl⟩ := hd
      rw [ringFar_leg h]
      refine Exits.step ((hcs _).2 ⟨l, rfl⟩) ?_
      have h1 : Z.edge (Z.opp (E (.inr l, 2))) = E (ringLift n (leg a l)) := hE (.inr l, 0)
      rw [h1]
      exact Exits.done hold
    · rw [ringFar_of_ne (by simpa using hd)]
      exact Exits.done hold
  refine ⟨Z, fun c => e (.inl c), fun l => e (.inr l), ⟨?_, hl, fun d => hov (ringLift n d),
    fun l => (hE _).trans (congrArg E (ringEdge_leg h l)), fun l => hE (.inr l, 3), fun j => ?_,
    fun cs hcs d => ?_, fun o => ?_⟩⟩
  · have : Sum.elim (fun c => e (.inl c)) (fun l => e (.inr l)) = e :=
      funext fun x => by cases x <;> rfl
    rw [this]
    exact e.bijective
  · have h1 := ringEdge_far h (Y.rot (a j))
    rw [ringFar_of_ne fun l => (h.leg_ne l j).2, h.edge,
      ringFar_of_ne fun l => (h.leg_ne l _).1] at h1
    exact (hE _).trans (congrArg E h1)
  · show Exits Z cs (Z.edge (E (ringLift n d))) (E (ringLift n (Y.edge d)))
    by_cases hd : ∃ l, leg a l = d
    · obtain ⟨l, rfl⟩ := hd
      rw [hE, ringEdge_leg h]
      refine Exits.step ((hcs _).2 ⟨l, rfl⟩) ?_
      have h1 : Z.edge (Z.opp (E (.inr l, 0))) = E (ringFar a (Y.edge (leg a l))) :=
        hE (.inr l, 2)
      rw [h1]
      exact hfar cs hcs _
    · have h1 := ringEdge_far h d
      rw [ringFar_of_ne (by simpa using hd)] at h1
      rw [hE, h1]
      exact hfar cs hcs _
  · let out : RingCrossing Y n × ZMod 4 → Bool := fun x => match x with
      | (.inl c, i) => o.out (c, i)
      | (.inr l, i) => if i = 0 then !o.out (leg a l) else if i = 2 then o.out (leg a l)
          else decide (i = 3)
    have hof : ∀ d, out (ringFar a d) = o.out d := fun d => by
      by_cases hd : ∃ l, leg a l = d
      · obtain ⟨l, rfl⟩ := hd
        rw [ringFar_leg h]
        rfl
      · rw [ringFar_of_ne (by simpa using hd)]
        rfl
    have hoe : ∀ x, out (ringEdge a x) = !out x := fun x => by
      rcases ring_cases h x with ⟨d, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl | rfl | rfl⟩
      · rw [ringEdge_far h, hof, hof, o.out_edge]
      · rw [ringEdge_leg h]
        rfl
      · show o.out (leg a l) = !!o.out (leg a l)
        rw [Bool.not_not]
      · rfl
      · rfl
    refine ⟨{ out := fun d => out (e.symm d.1, d.2)
              out_edge := fun d => ?_
              out_opp := fun d => ?_
              loopDir := fun _ => true }, fun d => ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x, E x = d := ⟨(e.symm d.1, d.2), by simp [E]⟩
      rw [hE]
      show out (e.symm (e _), _) = !out (e.symm (e _), _)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hoe x
    · obtain ⟨c, i⟩ := d
      show out (e.symm c, i + 2) = !out (e.symm c, i)
      rcases e.symm c with c' | l
      · exact o.out_opp (c', i)
      · have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases key i with rfl | rfl | rfl | rfl
        · show o.out (leg a l) = !!o.out (leg a l)
          rw [Bool.not_not]
        · rfl
        · rfl
        · rfl
    · show out (e.symm (e _), _) = _
      rw [Equiv.symm_apply_apply]

end Checks.CodeMoves
