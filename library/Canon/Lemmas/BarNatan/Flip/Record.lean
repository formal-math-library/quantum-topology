/-
Records of link diagrams with some components run through backwards.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Mathlib.Data.Sym.Sym2

/-!
# Records with flipped components

A choice of components of a link diagram, given on the marked points and on the closed curves
without crossings of a record, gives the record of the same diagram with these components run
through backwards.  It has the same crossings, smoothings and cube; only its signs of crossings
change.

## Main definitions

* `BarNatan.OrientedTangleDiagram.Flip`: a choice of components.
* `BarNatan.OrientedTangleDiagram.flip`: the record with these components run backwards.
-/

namespace BarNatan.OrientedTangleDiagram

/-- A choice of components of a link diagram: constant along the arcs and straight through the
crossings. -/
structure Flip (X : OrientedTangleDiagram []) : Type where
  /-- Whether the component through a marked point is chosen. -/
  point : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 → Bool
  /-- Whether a closed curve without crossings is chosen. -/
  loop : Fin X.arcs.loops → Bool
  /-- The two ends of an arc lie on one component. -/
  point_pair : ∀ x, point (X.arcs.pair x) = point x
  /-- Opposite darts of a crossing lie on one component. -/
  point_opp : ∀ c p, point (Sum.inr ⟨c, p + 2⟩) = point (Sum.inr ⟨c, p⟩)

namespace Flip

variable {X : OrientedTangleDiagram []}

@[ext]
theorem ext {f g : X.Flip} (hp : ∀ c p, f.point (Sum.inr ⟨c, p⟩) = g.point (Sum.inr ⟨c, p⟩))
    (hl : ∀ l, f.loop l = g.loop l) : f = g := by
  obtain ⟨p, l, h₁, h₂⟩ := f
  obtain ⟨p', l', h₁', h₂'⟩ := g
  obtain rfl : p = p' := funext fun x => by
    rcases x with q | ⟨c, i⟩
    · exact q.elim0
    · exact hp c i
  obtain rfl : l = l' := funext hl
  rfl

/-- No component is chosen. -/
def none (X : OrientedTangleDiagram []) : X.Flip where
  point _ := false
  loop _ := false
  point_pair _ := rfl
  point_opp _ _ := rfl

end Flip

/-- The record with the chosen components run through backwards. -/
def flip (X : OrientedTangleDiagram []) (f : X.Flip) : OrientedTangleDiagram [] where
  toTangleDiagram := X.toTangleDiagram
  start x := X.start x != f.point x
  start_pair x := by
    rw [X.start_pair, f.point_pair]
    cases X.start x <;> cases f.point x <;> rfl
  start_opp c p := by
    rw [X.start_opp, f.point_opp]
    cases X.start (Sum.inr ⟨c, p⟩) <;> cases f.point (Sum.inr ⟨c, p⟩) <;> rfl
  start_outer q := q.elim0
  left l := if f.loop l then Sym2.Mem.other' (X.left_mem l) else X.left l
  left_mem l := by
    split
    · exact Sym2.other_mem' (X.left_mem l)
    · exact X.left_mem l

variable (X : OrientedTangleDiagram [])

@[simp]
theorem flip_start (f : X.Flip) (x) : (X.flip f).start x = (X.start x != f.point x) :=
  rfl

/-- Choosing no component changes nothing. -/
theorem flip_none : X.flip (Flip.none X) = X := by
  obtain ⟨T, s, h₁, h₂, h₃, l, h₄⟩ := X
  show OrientedTangleDiagram.mk _ _ _ _ _ _ _ = _
  congr 1
  · funext x
    exact Bool.xor_false _

/-- The sign of a crossing changes when exactly one of its two strands is chosen. -/
theorem sign_flip (f : X.Flip) (c : Fin X.numCrossings) :
    (X.flip f).sign c =
      (if f.point (Sum.inr ⟨c, 0⟩) == f.point (Sum.inr ⟨c, 1⟩) then 1 else -1) * X.sign c := by
  have key : ∀ a b p q o : Bool, (if ((a != p) == (b != q)) != o then (1 : ℤ) else -1) =
      (if p == q then 1 else -1) * if (a == b) != o then 1 else -1 := by decide
  exact key _ _ _ _ _

end BarNatan.OrientedTangleDiagram
