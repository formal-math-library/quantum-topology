/-
The framing scalar of a sweep.
-/
import Canon.Lemmas.CGP.Sweep.Basic
import Canon.Lemmas.CGP.QPow

/-!
# The framing scalar of a sweep

For a function `A` from colours to complex numbers, every crossing of a sweep between strands
coloured `V` and `W` carries the scalar `i ^ (ε (A V * A W - 1) / 2)`, where `ε` is the sign of
the crossing and `i ^ x = exp (π i x / 2)`, and a curl is a crossing of a strand with itself.
The product of these scalars over the events of a sweep is its framing scalar.

## Main definitions

* `RibbonDiagramB.SweepStep.framing`, `RibbonDiagramB.Sweep.framing`: the framing scalars.
* `RibbonDiagramB.potentialVariable`: the variable `i ^ (1 - A V)` of a colour `V`.
-/

universe u

namespace RibbonDiagramB

variable {C : Type u}

/-- The framing scalar of an event: `i ^ (ε (A V * A W - 1) / 2)` for a crossing of sign `ε`
between strands coloured `V` and `W`, and for a curl, which is a crossing of sign `1`
(when positive) or `-1` of a strand with itself; `1` for a cup and for a cap.  A crossing of two
strands is positive when the first passes over the second and both are directed the same way,
or when it passes under and they are directed opposite ways. -/
noncomputable def SweepStep.framing (A : C → ℂ) :
    {r r' : List (C × Bool)} → SweepStep C r r' → ℂ
  | _, _, SweepStep.cross o a b _ =>
    CGP.qPow 2 ((if (a.2 == b.2) != o then 1 else -1) * ((A a.1 * A b.1 - 1) / 2))
  | _, _, SweepStep.curl o a _ =>
    CGP.qPow 2 ((if o then -1 else 1) * ((A a.1 * A a.1 - 1) / 2))
  | _, _, SweepStep.shift _ s => s.framing A
  | _, _, _ => 1

/-- The framing scalar of a sweep: the product of the framing scalars of its events. -/
noncomputable def Sweep.framing (A : C → ℂ) : {r r' : List (C × Bool)} → Sweep C r r' → ℂ
  | _, _, Sweep.nil _ => 1
  | _, _, Sweep.cons s S => s.framing A * S.framing A

/-- The variable `i ^ (1 - A V)` attached to a colour `V`: the value at which the Conway
potential function is taken on the components coloured `V`. -/
noncomputable def potentialVariable (A : C → ℂ) (V : C) : ℂˣ :=
  Units.mk0 (CGP.qPow 2 (1 - A V)) (CGP.QPow.ne_zero 2 _)

end RibbonDiagramB
