/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Virtual.DiagramMoves

/-!
# The classical moves of virtual diagrams and the Reidemeister moves

Dye and Kauffman (p. 1) take over the Reidemeister moves of classical diagrams as the classical
moves of virtual ones, for all directions of the strands.  On diagrams without virtual crossings
the second and the third classical move are the moves `Ω₂` and `Ω₃` of codes, whatever the
directions: every orientation of the diagram with the bigon, or with the triangle, is that of one
oriented move.

## Main results

* `Checks.addsBigon_iff_addsClassicalBigon`: the second move.
* `Checks.flipsTriangle_iff_flipsClassicalTriangle`: the third move.
-/

open Diagram Virtual Virtual.OrientedDiagram

namespace Checks

/-- An oriented code, read as a virtual diagram without virtual crossings. -/
def withoutVirtual (D : PD) (o : D.Orientation) : OrientedDiagram where
  code := D
  isVirtual _ := false
  oddOver_of_isVirtual _ h := absurd h Bool.false_ne_true
  orientation := o

variable {D D' : PD}

/-- **The second move.**  A code results from another by pushing one strand over another exactly
if, for any directions of its strands, it does so as an oriented diagram. -/
theorem addsBigon_iff_addsClassicalBigon (o' : D'.Orientation) :
    D.AddsBigon D' ↔
      ∃ o : D.Orientation, AddsClassicalBigon (withoutVirtual D o) (withoutVirtual D' o') := by
  constructor
  · rintro ⟨a, b, hab, h1, h2, hover, f, r, h⟩
    obtain ⟨o, ho⟩ := PD.ErasesVia.exists_orientation h o'
    exact ⟨o, a, b, ⟨hab, h1, h2⟩, rfl, rfl, hover, h.1, f, r, h.2.1, h.2.2.1, h.2.2.2.1,
      fun _ => rfl, fun x i _ => h.2.2.2.2 x i, ho⟩
  · rintro ⟨o, a, b, ⟨hab, h1, h2⟩, -, -, hover, hl, f, r, hf, hcs, he, -, ho, -⟩
    exact ⟨a, b, hab, h1, h2, hover, f, r, hl, hf, hcs, he, fun x i => ho x i rfl⟩

/-- **The third move.**  A strand of a code is moved across a crossing exactly if, for any
directions of the strands, this is a move of oriented diagrams. -/
theorem flipsTriangle_iff_flipsClassicalTriangle (o : D.Orientation) :
    D.FlipsTriangle D' ↔
      ∃ o' : D'.Orientation,
        FlipsClassicalTriangle (withoutVirtual D o) (withoutVirtual D' o') := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hlayer, hl, e, r, he, hover⟩
    have hflip : ∀ d, o.out (D.flipEdge a b c d) = !o.out d := fun d => by
      rw [PD.flipEdge, o.out_trianglePerm h1 h2 h3, o.out_edge,
        ← o.out_trianglePerm h1 h2 h3 ((D.trianglePerm a b c).symm d), Equiv.apply_symm_apply]
    let s : D'.Dart → Bool := fun d => o.out (e.symm d.1, d.2 - r (e.symm d.1))
    have hs : ∀ x i, s (e x, i + r x) = o.out (x, i) := fun x i => by simp [s]
    have hd : ∀ d : D'.Dart, ∃ x i, d = (e x, i + r x) := fun d =>
      ⟨e.symm d.1, d.2 - r (e.symm d.1), by simp⟩
    let o' : D'.Orientation :=
      { out := s
        out_edge := fun d => by
          obtain ⟨x, i, rfl⟩ := hd d
          rw [he, hs, hs, Prod.mk.eta, hflip]
        out_opp := fun d => by
          obtain ⟨x, i, rfl⟩ := hd d
          have : D'.opp (e x, i + r x) = (e x, i + 2 + r x) :=
            congrArg (Prod.mk (e x)) (add_right_comm _ _ _)
          rw [this, hs, hs]
          exact o.out_opp (x, i)
        loopDir := fun _ => true }
    exact ⟨o', a, b, c, ⟨hab, hbc, hac, h1, h2, h3⟩, rfl, rfl, rfl, hlayer, hl, e, r, he,
      fun _ => rfl, fun x i _ => hover x i, hs⟩
  · rintro ⟨o', a, b, c, ⟨hab, hbc, hac, h1, h2, h3⟩, -, -, -, hlayer, hl, e, r, he, -, hover, -⟩
    exact ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hlayer, hl, e, r, he, fun x i => hover x i rfl⟩

end Checks
