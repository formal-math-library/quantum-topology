/-
Values of functions of Gauss codes at the chord diagrams with at most one chord.
-/
import Canon.Lemmas.ChordDiagram.Splice

/-!
# Functions of Gauss codes at the smallest chord diagrams

A function of chord diagrams that is defined through Gauss codes (`ChordDiagram.OnCircles.lift`)
takes its value at some Gauss code of the diagram.  For the diagram without chords this is the
empty code (`ChordDiagram.OnCircles.lift_mk_empty`), and for the diagram `Θ` with one chord on
one circle it is a code `[a, a]` (`ChordDiagram.OnCircles.exists_lift_mk_theta`).  Nothing is
assumed on the function, so that these values are also available for a rule that does not respect
rotations or renamings.
-/

namespace ChordDiagram

variable {k : ℕ}

/-- A function of chord diagrams defined through Gauss codes takes, at the diagram without chords,
its value at the empty code: this diagram has no other Gauss code. -/
theorem OnCircles.lift_mk_empty {β : Type*} (F : (Fin k → List ℕ) → β) :
    OnCircles.lift F (OnCircles.mk (fun _ => []) isCode_empty) = F fun _ => [] := by
  obtain ⟨w, hw, h, hF⟩ :=
    OnCircles.lift_eq_apply_code F (OnCircles.mk (fun _ => []) isCode_empty)
  obtain ⟨r, f, -, hwc⟩ := (OnCircles.mk_eq_mk_iff isCode_empty hw).mp h
  rw [hF]
  congr 1
  funext c
  rw [hwc c, List.rotate_nil, List.map_nil]

/-- A word with one letter written twice is a Gauss code on one circle, a code of the diagram
`Θ` with one chord. -/
theorem isCode_theta (a : ℕ) : IsCode ![[a, a]] := by
  intro c x hx
  have hx' : x = a := by simpa using hx
  subst hx'
  simp

/-- A function of chord diagrams on one circle defined through Gauss codes takes, at the diagram
`Θ` with one chord, its value at a code `[a, a]`: the Gauss codes of this diagram are the words
with one letter written twice. -/
theorem OnCircles.exists_lift_mk_theta {β : Type*} (F : (Fin 1 → List ℕ) → β)
    (h : IsCode ![[0, 0]]) :
    ∃ a, OnCircles.lift F (OnCircles.mk ![[0, 0]] h) = F ![[a, a]] := by
  obtain ⟨w, hw, hD, hF⟩ := OnCircles.lift_eq_apply_code F (OnCircles.mk ![[0, 0]] h)
  obtain ⟨r, f, -, hwc⟩ := (OnCircles.mk_eq_mk_iff h hw).mp hD
  refine ⟨f 0, ?_⟩
  rw [hF]
  congr 1
  funext c
  rw [hwc c, Subsingleton.elim c 0]
  show ((List.replicate 2 0).rotate (r 0)).map f = [f 0, f 0]
  rw [List.rotate_replicate]
  rfl

end ChordDiagram
