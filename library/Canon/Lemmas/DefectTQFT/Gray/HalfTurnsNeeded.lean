/-
Diagrams with folds in which all lines point down.
-/
import Canon.DefectTQFT.Gray.DualDiagram
import Canon.Lemmas.DefectTQFT.Gray.OneWayLines

/-!
# Duals need lines that point up

The dagger dual of a 2-morphism is its diagram after a half turn, so that its lines point the other
way.  If the lines of the diagrams all had to point down, some 2-morphisms would have no dual: on a
line on which a surface only begins, the surface never ends again, folded or not.

## Main results

* `DefectTQFT.OneWayLines.isEmpty_verticesAndFolds`: a surface comes into being but never ends.
-/

namespace DefectTQFT.OneWayLines

variable (A : AdjacencyReading edge) {a b : A.data.D3}

/-- A fold does not change the number of surfaces, counted with their orientations. -/
theorem degree_fold {v w : SurfaceWord A.data a b} (x : FoldLabel v w) :
    degree A w = degree A v := by
  have key : ∀ l : Unit × ℤˣ, ([(l.1, -l.2), l].map fun y => (y.2 : ℤ)).sum = 0 := by simp
  rcases x.ends_eq with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ((degree_of_letters A h').trans (key _)).trans (degree_of_letters A h).symm
  · exact (degree_of_letters A h).trans ((degree_of_letters A h').trans (key _)).symm

/-- Vertices drawn as lines that point down, and folds, never take a surface away. -/
theorem degree_le {v : SurfaceWord A.data a b} : ∀ {w : SurfaceWord A.data a b},
    StepSequence (fun src tgt => LineVertex src tgt ⊕ FoldLabel src tgt) v w →
      degree A v ≤ degree A w
  | _, .nil => le_rfl
  | _, .cons p s => by
    have h : degree A s.src ≤ degree A s.tgt := by
      rcases s.gen with x | x
      · have := degree_line A (⟨x.label, -1, x.fold_eq.trans (if_neg (by decide)).symm⟩ :
          LineLabel s.src s.tgt)
        push_cast at this
        linarith
      · exact (degree_fold A x).ge
    have hp := degree_le p
    have e₁ := congrArg (degree A) s.src_eq
    have e₂ := congrArg (degree A) s.tgt_eq
    simp only [degree_comp] at e₁ e₂
    linarith

/-- **Duals of 2-morphisms need lines that point up.**  In one phase with one surface `s` and one
kind of line, on which it begins, a diagram of folds and of vertices drawn as lines that point down
leads from the empty word `e` to the surface, but none leads back. -/
theorem isEmpty_verticesAndFolds {e s : SurfaceWord A.data () ()} (he : e.letters = [])
    (hs : s.letters = [((), 1)]) :
    Nonempty (StepSequence (fun src tgt => LineVertex src tgt ⊕ FoldLabel src tgt) e s) ∧
      IsEmpty (StepSequence (fun src tgt => LineVertex src tgt ⊕ FoldLabel src tgt) s e) := by
  refine ⟨?_, ⟨fun X => ?_⟩⟩
  · obtain rfl : s = ⟨[((), 1)], rfl, rfl⟩ := SurfaceWord.ext' hs
    obtain rfl : e = .id (D := A.data) () := SurfaceWord.ext' he
    let w := SurfaceWord.id (D := A.data) ()
    let u : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
    exact ⟨.single ⟨(), (), w, w, u, w, .inl ⟨(), fold_eq A _⟩, rfl, rfl⟩⟩
  · have h := degree_le A X
    rw [(degree_of_letters A he).trans List.sum_nil,
      (degree_of_letters A hs).trans List.sum_singleton] at h
    exact absurd h (by decide)

end DefectTQFT.OneWayLines
