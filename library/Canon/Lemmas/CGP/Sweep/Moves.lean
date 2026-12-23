/-
The moves of the events of a sweep, case by case.
-/
import Canon.Lemmas.CGP.Sweep.Label

/-!
# The moves of the events of a sweep, case by case

The defining equations of `RibbonDiagramB.SweepStep.moves`, one for each event, as rewriting
rules.
-/

universe u

namespace RibbonDiagramB

namespace SweepStep

variable {C : Type u} {R : Type*} [CommRing R]

/-- The moves of a cup on a labelling with first mark `x`. -/
theorem moves_cup (t : C → Rˣ) (V : C) (r : List (C × Bool)) (x : Bool) (l : List Bool) :
    (cup V r).moves (R := R) t (x :: l) =
      if x then [(true :: true :: false :: l, 1), (false :: true :: true :: l, 1)]
      else [(false :: true :: false :: l, 1)] := rfl

/-- The moves of a cap on a labelling with first marks `x`, `m`, `y`. -/
theorem moves_cap (t : C → Rˣ) (V : C) (r : List (C × Bool)) (x m y : Bool) (l : List Bool) :
    (cap V r).moves (R := R) t (x :: m :: y :: l) =
      if m then [] else if x && y then [(true :: l, 1)] else if x || y then [(false :: l, 1)]
      else [] := rfl

/-- The moves of a crossing on a labelling with first marks `x`, `m`, `y`. -/
theorem moves_cross (t : C → Rˣ) (o : Bool) (a b : C × Bool) (r : List (C × Bool))
    (x m y : Bool) (l : List Bool) :
    (cross o a b r).moves (R := R) t (x :: m :: y :: l) =
      if m then [(x :: true :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 1)]
      else (x :: false :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3) ::
        ((if x then [(false :: true :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 0)]
          else []) ++
        (if y then [(x :: true :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 2)]
          else [])) := rfl

/-- The move of a curl on a labelling. -/
theorem moves_curl (t : C → Rˣ) (o : Bool) (a : C × Bool) (r : List (C × Bool))
    (l : List Bool) :
    (curl o a r).moves (R := R) t l = [(l, cornerWeight o a.2 a.2 (t a.1) (t a.1) 2)] := rfl

/-- The moves of an event shifted past a strand, on a labelling with first mark `x₀`. -/
theorem moves_shift (t : C → Rˣ) (x : C × Bool) {r r' : List (C × Bool)}
    (s : SweepStep C r r') (x₀ : Bool) (l : List Bool) :
    (shift x s).moves (R := R) t (x₀ :: l) = (s.moves t l).map fun q => (x₀ :: q.1, q.2) := rfl

end SweepStep

end RibbonDiagramB
