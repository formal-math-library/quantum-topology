/-
The ribbon graph of a Gauss diagram.
-/
import Canon.GaussDiagram.States
import Canon.Combinatorics.RibbonGraph.BollobasRiordan

/-!
# The ribbon graph of a Gauss diagram

A Gauss diagram says which arcs join which crossings, and at each crossing the sign fixes the
counterclockwise order of the four ends of strands.  This is a ribbon graph with one vertex of
valence four for each arrow; capping its surface gives the surface on which the virtual link
diagram is drawn without virtual crossings.

## Main definitions

* `GaussDiagramB.ribbonGraph`: the ribbon graph of a Gauss diagram.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The quarter turn counterclockwise at a crossing of sign `u`, on the four sides of the two
ends of its arrow.  The pair `(b, s)` is the side of the tail (`b = false`, the upper branch) or
of the head (`b = true`, the lower branch) that comes before (`s = false`) or after (`s = true`)
the end.  At a positive crossing the side after the head follows the side after the tail; at a
negative one the side before the head does. -/
def crossingTurn (u : ℤˣ) : Equiv.Perm (Bool × Bool) where
  toFun x := (!x.1, if decide (u = 1) = x.1 then !x.2 else x.2)
  invFun x := (!x.1, if decide (u = 1) = !x.1 then !x.2 else x.2)
  left_inv x := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> obtain ⟨_ | _, _ | _⟩ := x <;> decide
  right_inv x := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> obtain ⟨_ | _, _ | _⟩ := x <;> decide

/-- The quarter turns at all crossings, on the sides of the arrow ends. -/
def sideTurn (D : GaussDiagramB n) : Equiv.Perm ((Fin D.arrows × Bool) × Bool) :=
  (Equiv.prodAssoc _ _ _).symm.permCongr (Equiv.prodCongrRight fun a => crossingTurn (D.sign a))

/-- The quarter turn keeps the crossing. -/
theorem sideTurn_apply (D : GaussDiagramB n) (a : Fin D.arrows) (x : Bool × Bool) :
    D.sideTurn ((a, x.1), x.2) =
      ((a, (crossingTurn (D.sign a) x).1), (crossingTurn (D.sign a) x).2) :=
  rfl

/-- Repeated quarter turns at one crossing reach each of its four sides. -/
theorem exists_pow_crossingTurn_eq (u : ℤˣ) (x y : Bool × Bool) :
    ∃ k : ℕ, (crossingTurn u ^ k) x = y := by
  suffices h : ∃ k : Fin 4, (crossingTurn u ^ (k : ℕ)) x = y by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> revert x y <;> decide

/-- Repeated quarter turns stay at the crossing and act there as the turn of its sign. -/
theorem sideTurn_pow_apply (D : GaussDiagramB n) (a : Fin D.arrows) (x : Bool × Bool) (k : ℕ) :
    (D.sideTurn ^ k) ((a, x.1), x.2) =
      ((a, ((crossingTurn (D.sign a) ^ k) x).1), ((crossingTurn (D.sign a) ^ k) x).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, sideTurn_apply, pow_succ', Equiv.Perm.mul_apply]

/-- An arc leads from a side after an end to a side before an end, or back. -/
theorem snd_arcPerm (D : GaussDiagramB n) (x : (Fin D.arrows × Bool) × Bool) :
    (D.arcPerm x).2 = !x.2 := by
  obtain ⟨e, b⟩ := x
  cases b <;> simp [arcPerm]

/-- The ribbon graph of a Gauss diagram, read as a virtual link diagram: one vertex for each
arrow, that is for each crossing; four half-edges at a vertex, the two sides of each of the two
ends of the arrow; and one edge for each arc of a circle between successive ends.  The cyclic
order at a vertex is the counterclockwise order of the four ends of strands at a crossing of the
sign of the arrow, the tail lying on the upper branch: from the side after the tail it goes to
the side after the head at a positive crossing and to the side before the head at a negative one.
The diagram is planar when this graph has genus zero; in general its genus is that of the surface
on which the diagram is drawn without virtual crossings.

See more: standard textbooks
Convention: a crossing is positive when the lower branch points to the left of the upper one, as for `Diagram.PlaneDiagram.localWrithe`, and a cyclic order runs counterclockwise; a circle without arrow ends gives no vertex and no edge, so it adds nothing to the genus. -/
def ribbonGraph (D : GaussDiagramB n) :
    Combinatorics.RibbonGraph (Fin D.arrows) ((Fin D.arrows × Bool) × Bool) where
  vert x := x.1.1
  flip := D.arcPerm
  flip_flip x := D.arcPerm.left_inv x
  flip_ne x h := by
    have hx := congrArg Prod.snd h
    rw [snd_arcPerm] at hx
    cases hb : x.2 <;> rw [hb] at hx <;> exact absurd hx (by decide)
  next := D.sideTurn
  vert_next x := congrArg (fun y => y.1.1) (D.sideTurn_apply x.1.1 (x.1.2, x.2))
  exists_pow_next_eq := by
    rintro ⟨⟨a, b⟩, s⟩ ⟨⟨a', b'⟩, s'⟩ h
    obtain rfl : a = a' := h
    obtain ⟨k, hk⟩ := exists_pow_crossingTurn_eq (D.sign a) (b, s) (b', s')
    exact ⟨k, by rw [show ((a, b), s) = ((a, (b, s).1), (b, s).2) from rfl,
      sideTurn_pow_apply, hk]⟩

end GaussDiagramB
