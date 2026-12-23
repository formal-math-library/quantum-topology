/-
Cubes in a graph with two-cells.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus

/-!
# Cubes in a graph with two-cells

If five faces of a cube commute up to homotopy, so does the sixth.

## Main results

* `SimpleGraph.WalkHomotopic.cancel_right`, `SimpleGraph.WalkHomotopic.turn`
* `SimpleGraph.WalkHomotopic.cube`, `SimpleGraph.WalkHomotopic.prism`,
  `SimpleGraph.WalkHomotopic.hexagon`
-/

namespace SimpleGraph.WalkHomotopic

open Walk

variable {V : Type*} {G : SimpleGraph V} {F : ∀ u, Set (G.Walk u u)} {a b c d a' b' c' d' : V}

/-- A common last edge may be left out. -/
theorem cancel_right {p q : G.Walk a b} (h : G.Adj b c)
    (hpq : WalkHomotopic F (p.append (.cons h .nil)) (q.append (.cons h .nil))) :
    WalkHomotopic F p q := by
  have h1 : ∀ r : G.Walk a b,
      WalkHomotopic F ((r.append (.cons h .nil)).append (.cons h.symm .nil)) r := fun r => by
    simpa [← Walk.append_assoc] using append_left r (step_back (F := F) h)
  exact (h1 p).symm.trans ((hpq.append_right _).trans (h1 q))

variable {ab : G.Adj a b} {bd : G.Adj b d} {ac : G.Adj a c} {cd : G.Adj c d} {ab' : G.Adj a' b'}
  {bd' : G.Adj b' d'} {ac' : G.Adj a' c'} {cd' : G.Adj c' d'} {va : G.Adj a a'} {vb : G.Adj b b'}
  {vc : G.Adj c c'} {vd : G.Adj d d'} {ad : G.Adj a d} {ad' : G.Adj a' d'}

/-- A square begun at its next vertex. -/
theorem turn (h : WalkHomotopic F (.cons ab (.cons bd .nil)) (.cons ac (.cons cd .nil))) :
    WalkHomotopic F (.cons ab.symm (.cons ac .nil)) (.cons bd (.cons cd.symm .nil)) := by
  refine cancel_right cd ?_
  calc
    WalkHomotopic F _ (.cons ab.symm (.cons ab (.cons bd .nil))) := (h.cons ab.symm).symm
    WalkHomotopic F _ (.cons bd .nil) := (step_back ab.symm).append_right (.cons bd .nil)
    WalkHomotopic F _ _ := ((step_back cd.symm).cons bd).symm

/-- The sixth face of a cube. -/
theorem cube (h₁ : WalkHomotopic F (.cons ab (.cons vb .nil)) (.cons va (.cons ab' .nil)))
    (h₂ : WalkHomotopic F (.cons bd (.cons vd .nil)) (.cons vb (.cons bd' .nil)))
    (h₃ : WalkHomotopic F (.cons ac (.cons vc .nil)) (.cons va (.cons ac' .nil)))
    (h₄ : WalkHomotopic F (.cons cd (.cons vd .nil)) (.cons vc (.cons cd' .nil)))
    (h : WalkHomotopic F (.cons ab' (.cons bd' .nil)) (.cons ac' (.cons cd' .nil))) :
    WalkHomotopic F (.cons ab (.cons bd .nil)) (.cons ac (.cons cd .nil)) := by
  refine cancel_right vd ?_
  calc
    WalkHomotopic F _ (.cons ab (.cons vb (.cons bd' .nil))) := h₂.cons ab
    WalkHomotopic F _ (.cons va (.cons ab' (.cons bd' .nil))) := h₁.append_right (.cons bd' .nil)
    WalkHomotopic F _ (.cons va (.cons ac' (.cons cd' .nil))) := h.cons va
    WalkHomotopic F _ (.cons ac (.cons vc (.cons cd' .nil))) :=
        (h₃.append_right (.cons cd' .nil)).symm
    WalkHomotopic F _ _ := (h₄.cons ac).symm

/-- The second triangle of a prism. -/
theorem prism (h₁ : WalkHomotopic F (.cons ab (.cons vb .nil)) (.cons va (.cons ab' .nil)))
    (h₂ : WalkHomotopic F (.cons bd (.cons vd .nil)) (.cons vb (.cons bd' .nil)))
    (h₃ : WalkHomotopic F (.cons ad (.cons vd .nil)) (.cons va (.cons ad' .nil)))
    (h : WalkHomotopic F (.cons ab' (.cons bd' .nil)) (.cons ad' .nil)) :
    WalkHomotopic F (.cons ab (.cons bd .nil)) (.cons ad .nil) := by
  refine cancel_right vd ?_
  calc
    WalkHomotopic F _ (.cons ab (.cons vb (.cons bd' .nil))) := h₂.cons ab
    WalkHomotopic F _ (.cons va (.cons ab' (.cons bd' .nil))) := h₁.append_right (.cons bd' .nil)
    WalkHomotopic F _ (.cons va (.cons ad' .nil)) := h.cons va
    WalkHomotopic F _ _ := h₃.symm

/-- Six moves are null-homotopic if each of three pairs of them may be led through one vertex. -/
theorem hexagon {a b c d e f t : V} {ab : G.Adj a b} {bc : G.Adj b c} {cd : G.Adj c d}
    {de : G.Adj d e} {ef : G.Adj e f} {fa : G.Adj f a} {ta : G.Adj a t} {tc : G.Adj c t}
    {te : G.Adj e t}
    (h₁ : WalkHomotopic F (.cons ab (.cons bc .nil)) (.cons ta (.cons tc.symm .nil)))
    (h₂ : WalkHomotopic F (.cons cd (.cons de .nil)) (.cons tc (.cons te.symm .nil)))
    (h₃ : WalkHomotopic F (.cons ef (.cons fa .nil)) (.cons te (.cons ta.symm .nil))) :
    WalkHomotopic F (.cons ab (.cons bc (.cons cd (.cons de (.cons ef (.cons fa .nil)))))) .nil :=
  calc
    WalkHomotopic F _ (.cons ta (.cons tc.symm (.cons tc (.cons te.symm (.cons te (.cons ta.symm
        .nil)))))) := h₁.append (h₂.append h₃)
    WalkHomotopic F _ (.cons ta (.cons te.symm (.cons te (.cons ta.symm .nil)))) :=
        ((step_back tc.symm).append_right (.cons te.symm (.cons te (.cons ta.symm .nil)))).cons ta
    WalkHomotopic F _ (.cons ta (.cons ta.symm .nil)) :=
        ((step_back te.symm).append_right (.cons ta.symm .nil)).cons ta
    WalkHomotopic F _ .nil := step_back ta

end SimpleGraph.WalkHomotopic
