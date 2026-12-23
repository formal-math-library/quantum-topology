/-
Framings and linking numbers of the closed components of framed tangle diagrams.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Framings and linking numbers

The blackboard framing of a closed component is the signed number of its crossings with itself,
and twice the linking number of two components is the signed number of their crossings with each
other.  The signs use the directions of the strands.

## Main definitions

* `FoamCat.FramedTangle.framing`: the framing of a closed component, as an integer.
* `FoamCat.FramedTangle.linkingNumber`: the linking number of two closed components.
-/

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The sign of a crossing of the strand `x` with the strand `y` after it, with `x` above when
`over` holds: positive when both run up and `x` is above. -/
def crossingSign (x y : TangleStrand r) (over : Bool) : ℤ :=
  (if over then 1 else -1) * if x.2 = y.2 then 1 else -1

/-- The sum of the signs of the crossings whose two components satisfy `P`. -/
def crossingSum (P : Option (Fin r) → Option (Fin r) → Prop)
    [DecidableRel P] (ls : List (TangleLayer r)) : ℤ :=
  (ls.map fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, over))) => if P x.1 y.1 then crossingSign x y over else 0
    | _ => 0).sum

/-- **The framing** of the closed component `i`: its writhe, the linking number with its
push-off in the blackboard framing.

See more: standard textbooks
Convention: a crossing of two upward strands whose left bottom strand is above is positive. -/
def FramedTangle.framing (T : FramedTangle r u v) (i : Fin r) : ℤ :=
  crossingSum (fun a b => a = some i ∧ b = some i) T.layers

/-- **The linking number** of two closed components: half the signed number of their crossings
with each other.  A component has its framing as linking number with itself.

See more: standard textbooks
Convention: the value on a component with itself is the self-linking number given by the framing; for two components the sum of signs that is halved is even, so nothing is rounded. -/
def FramedTangle.linkingNumber (T : FramedTangle r u v) (i j : Fin r) : ℤ :=
  if i = j then T.framing i
  else crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) T.layers / 2

end FoamCat
